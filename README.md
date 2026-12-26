<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="TimevaultCert v1.0.0: Pure-Init Lean 4.37.0 Verification of Timevault B+-Tree & Multi-Version RCU (arXiv:2611.41404)" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core v1.8.0`](https://doi.org/10.5281/zenodo.25642332) · [Agent Index](llms.txt) · [Technical Report](docs/REPORT.md) · [Trusted Base](docs/TRUSTED_BASE.md)
<!-- fleet:constellation:end -->

# TimevaultCert: Pure-`Init` Lean `4.37.0` Verification of Timevault (`arXiv:2611.41404`)

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8)](lean/lean-toolchain)
[![ConstellationCore v1.8.0](https://img.shields.io/badge/ConstellationCore-v1.8.0%20(7%2F13%20Pillars)-0D7A44)](artifacts/constellation_core_pin.json)
[![Golden Parity](https://img.shields.io/badge/Golden%20Vectors-128%2F128%20(r%3D1.0)-7C3AED)](artifacts/parity_receipt.json)
[![Dual TCB](https://img.shields.io/badge/Tier--1%20Dual%20TCB-0.7605%25-C5221F)](docs/TRUSTED_BASE.md)

Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms `<= {propext}`, `autoImplicit = false` on owned libs) formal verification and stdlib-only Python exact-rational / outward-interval reference engine for **Constantin Pestka and Marcus Paradies (LMU Munich, [`arXiv:2611.41404`](https://arxiv.org/abs/2611.41404))**, *"Timevault: A B+-Tree with RCU-based Multi-Versioning"* (2026-11-30).

Consumes verbatim **`ConstellationCore v1.8.0`** (DOI [`10.5281/zenodo.25642332`](https://doi.org/10.5281/zenodo.25642332)) across **`7 / 13` pillars** (`Protocol`, `MemLayout`, `RatQ`, `CertComb`, `WireJson`, `PairwiseWitness`, `BugCert`; `30` canon refs, `0` duplicates, `PIN_VERIFIED`) to certify five pillars (`P1`–`P5`), `8 / 8` `BugCert` disproofs (`B01`–`B08`), `8 / 8` failing negative controls (`lean/neg/neg_01..08_*.lean`), `128 / 128` golden vectors (`r = 1.0`, `0.0` drift), `4 / 4` red-team suites (`RT1`–`RT4`), and a strictly read-only Channel-1 Connectome MV-RCU audit.

## Key Verified Results

| Gate | Measured Result | Artifact / Command |
| :--- | :--- | :--- |
| **Lean `4.37.0` Tower (`lean/`)** | **86 / 86** Lake jobs (`26` positive modules: `25` project + `1` vendored `Core v1.8.0`), **156** audited project theorems (`76 []`, `80 [propext]`, `0` choice/`Quot.sound`/`sorryAx`) | `cd lean && lake build` · [`VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Palomar `Challenge.lean`** | **45** anonymous headline `example`s, **45** `#guard_msgs` pins (`25 []`, `20 [propext]`), exact LF `file_sha256` lock across `29` Lean/Lake files (`lake_dir = "lean"`) | [`comparator.json`](comparator.json) · [`Challenge.lean`](lean/Challenge.lean) |
| **Golden-Vector Parity** | **128 / 128** balanced exact vectors (`8 × 16`, `868` scalar checks) via `WireJson` vs. stdlib-only `python/timevault_engine.py` (`agreement = 1.0`, `r = 1.0`, `0.0` drift) | [`parity_receipt.json`](artifacts/parity_receipt.json) · [`timevault_engine.py`](python/timevault_engine.py) |
| **Red-Team & Channel-1** | **4 / 4** classes (`RT1`: `500` CoW trials, `0` missed vs `455` non-CoW lost writes; `RT2`: `4,000` MV-RCU steps, `0` UAF/rollback; `RT3`: `400/400` exact ranges; `RT4`: `8/8` `B01`–`B08` + `math.nextafter` mirage); live RO Channel-1 (`76` events, `80` quiesces, `3/3` ranges, `0` UAF, `0` writes, `0 B` GPU) | [`redteam_receipt.json`](artifacts/redteam_receipt.json) · [`channel1_mvrcu_audit.json`](artifacts/channel1_mvrcu_audit.json) |
| **Anti-Goodhart Dual TCB** | **Tier-1:** `39` LOC (**`0.7605%`** `<= 5.00%` of `5,128` project LOC) · Tier-2 `834` · Proofs `2,171` · Host `2,084` · Vendor `5,169` excluded (`10,297` full-repo, `0.3788%`, `0`-LOC delta vs. `rc`) | [`TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) · [`trust_boundary_report.json`](artifacts/trust_boundary_report.json) |
| **Controls & Hygiene** | **8 / 8** `BugCert` (`B01`–`B08`), **8 / 8** `lean/neg/neg_01..08_*.lean` (`rc = 1`), **8 / 8** TCB self-tests, **12 / 12** pytest, `0` `ruff`/`ty`, `PIN_VERIFIED` (`0` duplicates) | [`verify_all.py`](scripts/verify_all.py) · [`verify_all_report.json`](artifacts/verify_all_report.json) |

## Five-Pillar Formal Tower (`lean/TimevaultCert/`)

| Pillar | Module | Certified Theorems & Witnesses (`arXiv:2611.41404`) | Thms (`[]`/`[propext]`) |
| :---: | :--- | :--- | :---: |
| **Spec** | [`SecuritySpec.lean`](lean/TimevaultCert/Spec/SecuritySpec.lean) | Tier-1 declarative spec (`39` LOC, `0.7605%`, `0` orphaned): 11 predicates across P1–P5 | Spec (`0`) |
| **Core** | [`Core.lean`](lean/TimevaultCert/Core.lean) | Exact `RatQ` algebra, telescoping geometric sum, `tvFinMin` / `tvMinWithList`, `tvOutwardLeGate_sound` | `53` (`1`/`52`) |
| **P1** | [`StlAndCowLocking.lean`](lean/TimevaultCert/Proofs/StlAndCowLocking.lean) | **Lemmas 1–3**, expanded CoW WLS, `MemLayout` page cert, STL `r_max < h` & `s(h) < alpha/(1-2/b)`, **W1/W2** | `15` (`8`/`7`) |
| **P2** | [`GlobalTsoAndPaths.lean`](lean/TimevaultCert/Proofs/GlobalTsoAndPaths.lean) | **Lemmas 4–5** (chained `W_Above` path invariance, disjoint commutativity), **Thms 1–2** (TSO, RMW `T_RW - 1`), **W3** | `8` (`6`/`2`) |
| **P3** | [`MvRcuAndSafeGc.lean`](lean/TimevaultCert/Proofs/MvRcuAndSafeGc.lean) | `Protocol.TransSys` MV-RCU `TryQuiesce()`, `EpochMono`, **Lemma 6**, **Thms 3–4**, QSBR singleton, **W4/W5/W7** | `18` (`7`/`11`) |
| **P4** | [`TimeTravelAndBarriers.lean`](lean/TimevaultCert/Proofs/TimeTravelAndBarriers.lean) | **Thms 5–8** (`RCUTimeTravelLoad`, atomic wait-free ranges, WW/RR/RW/WR mono, barriers), **W6/W8** | `9` (`6`/`3`) |
| **P5** | [`CompositionalSafety.lean`](lean/TimevaultCert/Proofs/CompositionalSafety.lean) + [`BugInjection/All.lean`](lean/TimevaultCert/BugInjection/All.lean) | `CertComb`, **TV09** safety, **TV10** Dual-TCB, `PairwiseWitness` W1–W8, `WireJson` LF, **8 / 8** `BugCert` (`B01`–`B08`) | `51` (`47`/`4`) |
| **Root** | [`TimevaultCert.lean`](lean/TimevaultCert.lean) | `WireJson` LF re-export & capstone `timevaultcert_frontier_complete_pack` | `2` (`1`/`1`) |

## Quick Local Verification (`0 B` GPU)

```powershell
$env:CUDA_VISIBLE_DEVICES='-1'; $env:HIPPO_TELEMETRY='0'; $env:CONNECTOME_DISABLE_LEDGER='1'; $env:ELAN_NO_UPDATE='1'; $env:PYTHONUTF8='1'; $env:PYTHONDONTWRITEBYTECODE='1'
Push-Location lean; lake build; Pop-Location
python -B python/verify_parity.py --strict; python -B python/redteam_suite.py --strict
python -B scripts/channel1_connectome_mvrcu_audit.py --read-only; python -B scripts/trust_audit.py --self-test --pretty
python -B scripts/verify_all.py --strict --skip-lean-build
pytest tests/ -v -p no:cacheprovider; ruff check --no-cache python/ scripts/ tests/; ty check
```

## Attribution, Licensing & Non-Affiliation

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))
- **AI Assistance:** Developed with **Gemini 4 Neon (XHigh)**; all Lean `4.37.0` proofs, negative controls, `BugCert` disproofs, golden-vector parity checks, and kernel replays are machine-verified.
- **Licenses:** Code [`MIT`](LICENSE) · Data [`CC0-1.0`](LICENSE-DATA-CC0) · Docs [`CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0).
- **Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by Constantin Pestka, Marcus Paradies, LMU Munich, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
