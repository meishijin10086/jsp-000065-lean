module

public import Mathlib

/-!
# JSP-000065 / Erdős Problem #36 — Statement of Record (`Challenge`)

Statement-of-record module for **Erdős Problem #36** (the Minimum Overlap Problem).
The core definitions `Overlap`, `MaxOverlap`, `M`, `MinOverlapQuotient` and the
theorems `erdos_36`, `erdos_36.variants.exists`, `erdos_36.variants.upper`, and
`minimum_overlap.variants.upper.{haugland_2022,haugland_1996,MRS_1956,erdos_1955}`
follow `FormalConjectures/ErdosProblems/36.lean`, with explicit answer definitions
`erdos_36.answer` (Henriksson's dyadic integer-grid series) and
`erdos_36.variants.upper.answer := 18284347037 / 48000000000`, plus the two
auxiliary exact-bound statements `erdos_36_upper_exact` and `erdos_36_answer_le_upper`.

Each theorem body in this Challenge file is a deliberate `sorry` placeholder verified
against the zero-`sorry` `JSP000065Solution` module by Comparator.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos36

/-- The overlap of two finite sets `A` and `B` at shift `k` is the number of pairs
`(a, b) ∈ A × B` with `a - b = k`. -/
def Overlap (A B : Finset ℤ) (k : ℤ) : ℕ :=
  ((A.product B).filter <| fun (a, b) => a - b = k).card

/-- The maximum overlap of `A` and `B` over all integer shifts `k`. -/
noncomputable def MaxOverlap (A B : Finset ℤ) : ℕ := iSup <| Overlap A B

/-- `M n` is the minimum of `MaxOverlap A B` over all balanced partitions
`A ∪ B = {1, ..., 2n}`. -/
noncomputable def M (n : ℕ) : ℕ :=
  sInf {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
    (_disjoint : Disjoint A B)
    (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (_same_card : A.card = B.card)}

/-- Normalized minimum overlap `M(N) / N`. -/
noncomputable def MinOverlapQuotient (N : ℕ) : ℝ := (M N : ℝ) / N

/-- Integer grid cross-correlation `S_d(a) = ∑_{i - j = d} a_i (m - a_j)`. -/
def gridCorr (m : ℕ) (a : Fin (2 * m) → ℕ) (d : ℤ) : ℕ :=
  ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
    if (i.val : ℤ) - (j.val : ℤ) = d then a i * (m - a j) else 0

/-- Maximum integer grid cross-correlation over all relevant shifts `|d| ≤ 2 * m`. -/
def maxGridCorr (m : ℕ) (a : Fin (2 * m) → ℕ) : ℕ :=
  (Finset.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ))).sup (gridCorr m a)

/-- Admissible balanced integer grid profiles `A_m`. -/
def IsBalancedGrid (m : ℕ) (a : Fin (2 * m) → ℕ) : Prop :=
  (∀ i, a i ≤ m) ∧ (∑ i : Fin (2 * m), a i = m * m)

/-- Minimum possible maximum grid correlation `H(m) = min_{a ∈ A_m} max_d S_d(a)`. -/
noncomputable def H (m : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ (a : Fin (2 * m) → ℕ), IsBalancedGrid m a ∧ maxGridCorr m a = k}

/-- Explicit certified upper bound `18284347037 / 48000000000 < 0.380924`. -/
noncomputable def erdos_36.variants.upper.answer : ℝ := 18284347037 / 48000000000

/-- Exact dyadic integer-coefficient series for the Erdős minimum overlap constant. -/
noncomputable def erdos_36.answer : ℝ :=
  1 - ∑' r : ℕ, ((8 * H (2 ^ r) - H (2 ^ (r + 1)) : ℕ) : ℝ) / ((8 : ℕ) : ℝ) ^ (r + 1)

theorem erdos_36_upper_exact :
    atTop.limsup MinOverlapQuotient ≤ 18284347037 / 48000000000 := by
  sorry

theorem erdos_36.variants.upper :
    ∃ c < (0.380926853433087 : ℝ),
      atTop.limsup MinOverlapQuotient ≤ c ∧ c = erdos_36.variants.upper.answer := by
  sorry

theorem minimum_overlap.variants.upper.haugland_2022 :
    atTop.limsup MinOverlapQuotient ≤ 0.380926853433087 := by
  sorry

theorem minimum_overlap.variants.upper.haugland_1996 :
    atTop.limsup MinOverlapQuotient ≤ 0.38200298812318988 := by
  sorry

theorem minimum_overlap.variants.upper.MRS_1956 :
    atTop.limsup MinOverlapQuotient ≤ 2 / 5 := by
  sorry

theorem minimum_overlap.variants.upper.erdos_1955 :
    atTop.limsup MinOverlapQuotient ≤ 1 / 2 := by
  sorry

theorem erdos_36 : atTop.Tendsto MinOverlapQuotient (𝓝 erdos_36.answer) := by
  sorry

theorem erdos_36_answer_le_upper :
    erdos_36.answer ≤ 18284347037 / 48000000000 := by
  sorry

theorem erdos_36.variants.exists :
    ∃ c, atTop.Tendsto MinOverlapQuotient (𝓝 c) ∧ c < 0.385694 := by
  sorry

end Erdos36
