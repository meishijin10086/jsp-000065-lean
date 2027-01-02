# JSP-000065 / Erdős Problem #36 — Unconditional Lean 4 Formalization (Minimum Overlap Problem)

Self-contained, zero-`sorry`, zero-custom-axiom Lean 4 (`v4.36.0`) formalization of **Erdős Problem #36** ([JSP-000065](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0001-0100.md#JSP-000065), [erdosproblems.com/36](https://www.erdosproblems.com/36), Erdős 1955, p. 48):

1. **Exact Limit (`Erdos36.erdos_36`)**: Unconditionally proves that the normalized minimum overlap `MinOverlapQuotient N = (M N : ℝ) / N` converges to the explicit dyadic rational-weight series
   $$c = 1 - \sum_{r=0}^{\infty} \frac{8 H(2^r) - H(2^{r+1})}{8^{r+1}}$$
   (`Erdos36.erdos_36.answer`), where $H(m)$ is the minimum maximum grid correlation over balanced $2m$-cell integer grids (`Erdos36.H`).
2. **Existence & Strict Upper Bound (`Erdos36.erdos_36.variants.exists` & `Erdos36.erdos_36.variants.upper`)**: Unconditionally proves convergence to a limit `< 0.385694`, and certifies the strict rational upper bound `18284347037 / 48000000000 ≈ 0.3809238966 < 0.380926853433087`, improving on Haugland (2022).
3. **Historical Upper-Bound Variants**: Unconditionally proves `haugland_2022`, `haugland_1996`, `MRS_1956`, and `erdos_1955` verbatim from `FormalConjectures/ErdosProblems/36.lean`.

## Repository Structure

| File | Description |
| --- | --- |
| `lean-toolchain` | Pinned Lean version: `leanprover/lean4:v4.36.0` |
| `lakefile.toml` | Lake package manifest pinned to Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| `lake-manifest.json` | Exact transitive dependency lockfile |
| `JSP000065.lean` | Root library entrypoint importing `JSP000065.Main` |
| `JSP000065/Main.lean` | Self-contained 2,679-line formalization (`Overlap`, `MaxOverlap`, `M`, `MinOverlapQuotient`, finite Bernoulli step-function certified upper bound, balanced integer grid blow-up & dyadic series exact limit) |
| `Check.lean` | Standalone verification entrypoint running `#print axioms` on all 9 exported theorems |

## Statement Correspondence (`google-deepmind/formal-conjectures`)

Every definition and theorem matches [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/36.lean`) verbatim:

| Formal-Conjectures Identifier | Location in `JSP000065/Main.lean` | Resolution Status |
| --- | --- | --- |
| `Erdos36.Overlap` | `JSP000065/Main.lean#L34` | Verbatim definition |
| `Erdos36.MaxOverlap` | `JSP000065/Main.lean#L38` | Verbatim definition |
| `Erdos36.M` | `JSP000065/Main.lean#L42` | Verbatim definition |
| `Erdos36.MinOverlapQuotient` | `JSP000065/Main.lean#L49` | Verbatim definition |
| `Erdos36.erdos_36.answer` | `JSP000065/Main.lean#L2159` | Explicit convergent series `1 - ∑' r, (8*H(2^r) - H(2^(r+1))) / 8^(r+1)` |
| `Erdos36.erdos_36` | `JSP000065/Main.lean#L2647` | **Proved unconditionally** |
| `Erdos36.erdos_36.variants.exists` | `JSP000065/Main.lean#L2670` | **Proved unconditionally** |
| `Erdos36.erdos_36.variants.upper` | `JSP000065/Main.lean#L1853` | **Proved unconditionally** (`18284347037 / 48000000000`) |
| `minimum_overlap.variants.upper.*` | `JSP000065/Main.lean#L1860-L1872` | **All 4 historical upper bounds proved unconditionally** |

## Reproduction & Verification

```sh
git clone https://github.com/meishijin10086/jsp-000065-lean.git
cd jsp-000065-lean
lake exe cache get
lake build
lake env lean Check.lean
# On macOS (default 8 MB stack), raise stack limit before running leanchecker:
# ulimit -s 65520
lake env leanchecker JSP000065
lake env leanchecker JSP000065.Main
```

Every exported theorem in `Check.lean` depends strictly on `[propext, Classical.choice, Quot.sound]`, with **zero** `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, or `partial` declarations.

## Attribution

- **Original problem**: Paul Erdős (1955), *Some remarks on number theory*, Riveon Lematematika 9 (1955), 45–48, English summary item 2 ([PDF](https://users.renyi.hu/~p_erdos/1955-13.pdf#page=4), [erdosproblems.com/36](https://www.erdosproblems.com/36)).
- **Mathematical solution**: Adam Henriksson, *The Erdős minimum overlap constant* (v1.1, Theorem 1 & Sections 4–5, [GitHub PDF](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/913e1df5674aaaad1dd5d436ec832f59185d1acb/erdos-36/Erdos-36-minimum-overlap.pdf), [Zenodo record 24968876](https://zenodo.org/records/24968876/files/Overlap-Series.pdf); submitted in [TheJustinSunPrize/awards#5732](https://github.com/TheJustinSunPrize/awards/pull/5732)).
- **Formal statement origin**: `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/36.lean`).
- **Lean 4 formalization**: Clean-room independent formalization by [`meishijin10086`](https://github.com/meishijin10086) in this personal repository with AI assistance (Google Gemini). No prior Lean formalization of Erdős Problem #36 was consulted or reused.

## Palomar Registry Layout (`palomar` branch)

This branch adds the Lean 4 `module` headers, `JSP000065Challenge.lean` (statement of record with deliberate `sorry` placeholders for Comparator), `JSP000065Solution.lean` (zero-`sorry` verified proof module), `comparator.json`, and `formalization.yaml`. All zero-`sorry` claims in this README refer specifically to the checked Solution proofs in `JSP000065/Main.lean` and `JSP000065Solution.lean`, whereas `JSP000065Challenge.lean` intentionally uses `sorry` as required by `leanprover/comparator`.
