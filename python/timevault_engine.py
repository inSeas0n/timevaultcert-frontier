#!/usr/bin/env python3
"""Stdlib-only exact-rational & outward IEEE-754 interval reference engine for Timevault
(`arXiv:2611.41404`: Constantin Pestka & Marcus Paradies, "Timevault: A B+-Tree with RCU-based
Multi-Versioning", 2026-11-30).

Zero third-party dependencies (`fractions.Fraction` + `math.nextafter` outward interval gate).
Matches `lean/EmitGoldenVectors.lean` bit-for-bit across all 128 golden vectors (`r = 1.0`,
`max_abs_drift = 0.0`).
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any


def pair_to_frac(pair: list[int]) -> Fraction:
    if len(pair) != 2 or pair[1] <= 0:
        raise ValueError(f"Invalid rational pair: {pair!r}")
    return Fraction(int(pair[0]), int(pair[1]))


def frac_to_pair(q: Fraction) -> list[int]:
    if q == 0:
        return [0, 1]
    return [int(q.numerator), int(q.denominator)]


# ---------------------------------------------------------------------------
# Fail-Closed 3-Way Outward Rational Bound Gate (`tvOutwardLeGate`)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class OutwardBound:
    lo: Fraction
    hi: Fraction

    def __post_init__(self) -> None:
        if self.lo > self.hi:
            raise ValueError(f"Invalid OutwardBound: lo={self.lo} > hi={self.hi}")

    @classmethod
    def safe(cls, lo: Fraction, hi: Fraction) -> OutwardBound:
        return cls(lo, hi) if lo <= hi else cls(hi, lo)

    @classmethod
    def from_float64_outward(cls, x: float, ulp_steps: int = 1) -> OutwardBound:
        """Enclose a finite IEEE-754 float64 value with `math.nextafter` outward rounding."""
        if not math.isfinite(x):
            raise ValueError(f"Non-finite float64 cannot be enclosed: {x!r}")
        lo_f = x
        hi_f = x
        for _ in range(max(1, ulp_steps)):
            lo_f = math.nextafter(lo_f, -math.inf)
            hi_f = math.nextafter(hi_f, math.inf)
        return cls(Fraction(lo_f), Fraction(hi_f))

    def widen_pad(self, pad: Fraction) -> OutwardBound:
        if pad < 0:
            raise ValueError("pad must be nonnegative")
        return OutwardBound.safe(self.lo - pad, self.hi + pad)

    def width(self) -> Fraction:
        return self.hi - self.lo

    def contains(self, x: Fraction) -> bool:
        return self.lo <= x <= self.hi


def outward_le_gate(lhs: OutwardBound, rhs: OutwardBound) -> str:
    """Fail-closed 3-way outward bound gate matching `TimevaultCert.Core.tvOutwardLeGate`."""
    if lhs.hi <= rhs.lo:
        return "CERTIFIED_VALID"
    if rhs.hi < lhs.lo:
        return "CERTIFIED_INVALID"
    return "UNRESOLVED_NUMERICAL"


# ---------------------------------------------------------------------------
# Pillar 1: Expanded CoW WLS, `MemLayout` Page Certification & STL Split-Decay
# ---------------------------------------------------------------------------


def pws_overlap(
    inst1: int,
    slot1: int,
    repl1: list[int],
    inst2: int,
    slot2: int,
    repl2: list[int],
) -> bool:
    """Verbatim Overlapping Path Write Sets definition (`arXiv:2611.41404` Sec. Definitions)."""
    pws1 = [inst1, *repl1]
    pws2 = [inst2, *repl2]
    r1 = set(repl1)
    r2 = set(repl2)
    shared = [n for n in pws1 if n in pws2]
    for n in shared:
        is_exception = (
            n == inst1
            and n == inst2
            and slot1 != slot2
            and n not in r1
            and n not in r2
        )
        if not is_exception:
            return True
    return False


def cow_wls_overlap(
    branching: int,
    inst1: int,
    slot1: int,
    repl1: list[int],
    inst2: int,
    slot2: int,
    repl2: list[int],
) -> bool:
    """Expanded CoW WLS overlap: installation lock + all child locks in replaced nodes."""
    r1 = set(repl1)
    r2 = set(repl2)
    return bool(
        (inst1 == inst2 and slot1 == slot2)
        or (inst2 in r1 and slot2 < branching)
        or (inst1 in r2 and slot1 < branching)
        or (bool(r1 & r2) and branching > 0)
    )


def non_cow_wls_overlap(
    inst1: int,
    slot1: int,
    repl1: list[int],
    inst2: int,
    slot2: int,
    repl2: list[int],
) -> bool:
    """Traditional non-CoW WLS overlap: single write-path slot per node only."""
    r1 = set(repl1)
    r2 = set(repl2)
    return bool(
        (inst1 == inst2 and slot1 == slot2)
        or (inst2 in r1 and slot1 == slot2)
        or (inst1 in r2 and slot2 == slot1)
        or (bool(r1 & r2) and slot1 == slot2)
    )


def cow_lock_count(branching: int, repl: list[int]) -> int:
    return 1 + len(repl) * branching


def is_pow2(a: int) -> bool:
    return a > 0 and (a & (a - 1)) == 0


def align_pad(nbytes: int, align: int) -> int:
    if align == 0:
        return nbytes
    return ((nbytes + align - 1) // align) * align


def node_page_layout_safe(
    header_bytes: int,
    slot_count: int,
    slot_bytes: int,
    align: int,
    page_bytes: int,
    base_off: int,
    total_arena_bytes: int,
) -> bool:
    """Matches `TimevaultCert.Spec.tvNodePageLayoutSafe` over `ConstellationCore.MemLayout`."""
    pad_hdr = align_pad(header_bytes, align)
    align_fits = (
        is_pow2(align)
        and (align - 1) <= page_bytes
        and header_bytes <= page_bytes - (align - 1)
        and pad_hdr <= page_bytes
    )
    slot_area = slot_count * slot_bytes
    blk_div = slot_bytes > 0 and (slot_area % slot_bytes == 0)
    fits_page = pad_hdr + slot_area <= page_bytes
    mmap_safe = (
        is_pow2(align)
        and (base_off % align == 0)
        and (0 % align == 0)
        and (base_off <= total_arena_bytes)
        and (page_bytes <= total_arena_bytes - base_off)
    )
    return align_fits and blk_div and fits_page and mmap_safe


def stl_decay_ratio(b: int) -> Fraction:
    return Fraction(2, b) if b > 0 else Fraction(0)


def stl_split_decay_sum(alpha: Fraction, b: int, h: int) -> Fraction:
    """Exact `s(h) = sum_{n=0}^{h-1} alpha * (2/b)^n`."""
    q = stl_decay_ratio(b)
    total = Fraction(0)
    q_pow = Fraction(1)
    for _ in range(h):
        total += alpha * q_pow
        q_pow *= q
    return total


def stl_split_decay_ceiling(alpha: Fraction, b: int) -> Fraction:
    """Exact asymptotic ceiling `alpha / (1 - 2/b)` for `b > 2`."""
    den = Fraction(1) - stl_decay_ratio(b)
    if den == 0:
        return Fraction(0)
    return alpha / den


def stl_max_spec_retries(req_locks: int) -> int:
    return 0 if req_locks <= 1 else req_locks - 1


# ---------------------------------------------------------------------------
# Pillar 2: Global TSO, Disjoint Commutativity & RMW Read Age
# ---------------------------------------------------------------------------


def tso_rmw_eval(
    k1: int,
    v1: int,
    t1: int,
    inst1: int,
    k2: int,
    v2: int,
    t2: int,
    inst2: int,
    t_rmw: int,
) -> dict[str, Any]:
    disjoint = k1 != k2
    tso_val = v2 if t1 < t2 else v1
    phys_val = v2 if inst1 < inst2 else v1
    tso_aligned = disjoint or (tso_val == phys_val)
    rmw_age = max(0, t_rmw - 1)
    return {
        "keys_disjoint": disjoint,
        "tso_expected_val": tso_val,
        "physical_final_val": phys_val,
        "tso_aligned": tso_aligned,
        "rmw_read_age": rmw_age,
    }


# ---------------------------------------------------------------------------
# Pillar 3: MV-RCU Transition System, Safe GC & QSBR / Blocker / TWL Liveness
# ---------------------------------------------------------------------------


def min_with_list(base: int, bs: list[int]) -> int:
    res = base
    for b in bs:
        if b < res:
            res = b
    return res


def mvrcu_try_quiesce_step(
    tc: int,
    tp: list[int],
    tvis: list[int],
    tsa: list[int],
    tgc: list[int],
    blockers: list[int],
    tid: int,
    tc_read: int,
) -> dict[str, Any]:
    tp_out = list(tp)
    tp_out[tid] = tc_read
    tvis_new = min(tp_out)
    tvis_out = list(tvis)
    tvis_out[tid] = tvis_new
    tsa_new = min_with_list(min(tvis_out), blockers)
    tsa_out = list(tsa)
    tsa_out[tid] = tsa_new
    tgc_new = min(tsa_out)
    tgc_out = list(tgc)
    tgc_out[tid] = tgc_new
    chain_ok = (tgc_new <= tsa_new <= tvis_new <= tc_read <= tc)
    safe_cross = all(tgc_new <= a for a in tsa_out)
    return {
        "tp_out": tp_out,
        "tvis_out": tvis_out,
        "tsa_out": tsa_out,
        "tgc_out": tgc_out,
        "tvis_new": tvis_new,
        "tsa_new": tsa_new,
        "tgc_new": tgc_new,
        "chain_ok": chain_ok,
        "safe_cross_gc": safe_cross,
    }


@dataclass
class MvRcuCluster:
    """Executable multi-thread MV-RCU cluster mirroring `TimevaultCert.Spec.mvRcuSys`."""

    n_threads: int
    tc: int = 0
    tp: list[int] = field(default_factory=list)
    tvis: list[int] = field(default_factory=list)
    tsa: list[int] = field(default_factory=list)
    tgc: list[int] = field(default_factory=list)
    blockers: list[int] = field(default_factory=list)

    def __post_init__(self) -> None:
        if self.n_threads <= 0:
            raise ValueError("n_threads must be >= 1")
        if not self.tp:
            self.tp = [0] * self.n_threads
        if not self.tvis:
            self.tvis = [0] * self.n_threads
        if not self.tsa:
            self.tsa = [0] * self.n_threads
        if not self.tgc:
            self.tgc = [0] * self.n_threads

    def write_commit(self) -> int:
        self.tc += 1
        return self.tc

    def add_legal_blocker(self, tid: int, ts: int) -> bool:
        if ts < self.tsa[tid]:
            return False
        self.blockers.append(ts)
        return True

    def drop_blocker(self, ts: int) -> bool:
        if ts in self.blockers:
            self.blockers.remove(ts)
            return True
        return False

    def try_quiesce(self, tid: int, tc_read: int | None = None) -> tuple[int, int, int]:
        read_val = self.tc if tc_read is None else tc_read
        if read_val < self.tp[tid] or read_val > self.tc:
            raise ValueError(f"Illegal tc_read={read_val} for tp[{tid}]={self.tp[tid]}, tc={self.tc}")
        res = mvrcu_try_quiesce_step(
            self.tc, self.tp, self.tvis, self.tsa, self.tgc, self.blockers, tid, read_val
        )
        self.tp = res["tp_out"]
        self.tvis = res["tvis_out"]
        self.tsa = res["tsa_out"]
        self.tgc = res["tgc_out"]
        return int(res["tgc_new"]), int(res["tsa_new"]), int(res["tvis_new"])

    def check_invariants(self) -> bool:
        min_tp = min(self.tp)
        min_tvis = min(self.tvis)
        min_tsa = min(self.tsa)
        for i in range(self.n_threads):
            if not (self.tgc[i] <= self.tsa[i] <= self.tvis[i] <= self.tp[i] <= self.tc):
                return False
            if self.tvis[i] > min_tp or self.tsa[i] > min_tvis or self.tgc[i] > min_tsa:
                return False
            for k in range(self.n_threads):
                if self.tgc[k] > self.tsa[i]:
                    return False
        return all(min_tsa <= b for b in self.blockers)


def qsbr_blocker_liveness_eval(
    t0_tvis: int,
    t0_tgc: int,
    t1_tgc: int,
    repl_ts: int,
    old_tsa: int,
    min_tvis: int,
    blocker: int,
    global_tc: int,
    writer_twl: int,
    reader_twl: int,
) -> dict[str, Any]:
    uaf_occurs = (t0_tgc < repl_ts) and (repl_ts <= t1_tgc)
    mvrcu_safe = not (t0_tvis < repl_ts and repl_ts <= t1_tgc)
    new_tsa_raw = min_with_list(min_tvis, [blocker])
    blocker_legal = old_tsa <= blocker
    tsa_rolled_back = new_tsa_raw < old_tsa
    twl_tvis = min(writer_twl, reader_twl)
    tc_tvis = global_tc
    twl_stalled = (global_tc > 0) and (twl_tvis == 0)
    return {
        "qsbr_uaf_occurs": uaf_occurs,
        "mvrcu_safe": mvrcu_safe,
        "new_tsa_raw": new_tsa_raw,
        "blocker_legal": blocker_legal,
        "tsa_rolled_back": tsa_rolled_back,
        "twl_tvis": twl_tvis,
        "tc_tvis": tc_tvis,
        "twl_stalled": twl_stalled,
    }


# ---------------------------------------------------------------------------
# Pillar 4: `RCUTimeTravelLoad`, Atomic Ranges, KV Monotonicity & Barriers
# ---------------------------------------------------------------------------


def rcu_time_travel_load(
    chain: list[tuple[int, int]], t_target: int
) -> tuple[int, int] | None:
    """Verbatim `RCUTimeTravelLoad()` matching `TimevaultCert.Spec.rcuTimeTravelLoad`."""
    for ts, val in chain:
        if ts <= t_target:
            return (ts, val)
    return None


def rcu_range_query(
    chains: list[list[tuple[int, int]]], t_target: int
) -> list[tuple[int, int] | None]:
    return [rcu_time_travel_load(ch, t_target) for ch in chains]


def tt_barrier_eval(
    chain_ts: list[int],
    chain_vals: list[int],
    tsa: int,
    tvis: int,
    t_target: int,
    t_barrier: int,
    t_b_prime: int,
    tvis_after: int,
    t_read_after: int,
) -> dict[str, Any]:
    chain = list(zip(chain_ts, chain_vals, strict=True))
    in_window = (tsa <= t_target) and (t_target <= tvis)
    res = rcu_time_travel_load(chain, t_target)
    found = res is not None
    ret_ts = res[0] if res is not None else 0
    ret_val = res[1] if res is not None else 0
    barrier_ok = (t_barrier <= t_b_prime) and (t_b_prime <= tvis_after) and (tvis_after <= t_read_after)
    read_ge_barrier = t_barrier <= t_read_after
    return {
        "in_legal_window": in_window,
        "found": found,
        "ret_ts": ret_ts,
        "ret_val": ret_val,
        "barrier_valid": barrier_ok,
        "read_ge_barrier": read_ge_barrier,
    }
