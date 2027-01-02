module

public import Mathlib

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos36

/-!
# Erdős Problem #36: Minimum Overlap Problem — Clean-Room Upper Bound

This file proves the open upper-bound research target `erdos_36.variants.upper`
from `FormalConjectures/ErdosProblems/36.lean`, establishing
`atTop.limsup MinOverlapQuotient ≤ 18284347037 / 48000000000 < 0.380926853433087`
(and in fact `< 0.380924`), together with the implied classical bounds
`haugland_2022`, `haugland_1996`, `MRS_1956`, and `erdos_1955`.

## Architecture
1. **Finite Bernoulli product weights** over `Fin L → Bool` (no measure theory).
2. **Coordinate-disjoint pair factorization** and an elementary exponential-moment
   Chernoff/Hoeffding inequality (`exp x ≤ 1 + x + x^2` on `[-1, 1]`).
3. **Odd/even layer decomposition** of `Overlap A B k` for every `k ≠ 0`, making
   the indicator variables within each layer pairwise coordinate-disjoint.
4. **Exact grid-shift convex combination** showing `E[Overlap A B k] ≤ U * N` for
   `N = m * q` whenever a step function `h : Fin m → ℝ` has max discrete
   cross-correlation `≤ U`.
5. **Deterministic rebalancing & padding** (`M (n + r) ≤ M n + 2 * r`), yielding
   the general Step-Function Reduction Theorem `limsup MinOverlapQuotient ≤ U`.
6. **Kernel-verified 240-cell integer witness** (`m = 240`, `D = 20000`,
   max integer correlation `18284347037`), checked via pure kernel `decide`.
-/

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

section BasicOverlap

lemma overlap_eq_zero_of_disjoint (A B : Finset ℤ) (hAB : Disjoint A B) :
    Overlap A B 0 = 0 := by
  unfold Overlap
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  simp only [Finset.product_eq_sprod, Finset.mem_product] at hp
  intro hsub
  have heq : p.1 = p.2 := sub_eq_zero.mp hsub
  exact Finset.disjoint_left.mp hAB hp.1 (heq ▸ hp.2)

lemma overlap_le_card_left (A B : Finset ℤ) (k : ℤ) : Overlap A B k ≤ A.card := by
  unfold Overlap
  have hsub : (A.product B).filter (fun p => p.1 - p.2 = k) ⊆
      A.image (fun a => (a, a - k)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_image] at hp ⊢
    refine ⟨p.1, hp.1.1, ?_⟩
    ext
    · rfl
    · dsimp; linarith [hp.2]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma overlap_le_card_right (A B : Finset ℤ) (k : ℤ) : Overlap A B k ≤ B.card := by
  unfold Overlap
  have hsub : (A.product B).filter (fun p => p.1 - p.2 = k) ⊆
      B.image (fun b => (b + k, b)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_image] at hp ⊢
    refine ⟨p.2, hp.1.2, ?_⟩
    ext
    · dsimp; linarith [hp.2]
    · rfl
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma maxOverlap_le_of_forall (A B : Finset ℤ) (C : ℕ) (h : ∀ k, Overlap A B k ≤ C) :
    MaxOverlap A B ≤ C := by
  unfold MaxOverlap
  exact ciSup_le h

lemma M_le_of_partition {n : ℕ} (A B : Finset ℤ)
    (hdisj : Disjoint A B)
    (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (hcard : A.card = B.card) :
    M n ≤ MaxOverlap A B := by
  unfold M
  exact Nat.sInf_le ⟨A, B, hdisj, hunion, hcard, rfl⟩

lemma overlap_union_le (A₁ A₂ B₁ B₂ : Finset ℤ) (k : ℤ) :
    Overlap (A₁ ∪ A₂) (B₁ ∪ B₂) k ≤ Overlap A₁ B₁ k + A₂.card + B₂.card := by
  have hsub :
      ((A₁ ∪ A₂).product (B₁ ∪ B₂)).filter (fun p => p.1 - p.2 = k) ⊆
      ((A₁.product B₁).filter (fun p => p.1 - p.2 = k)) ∪
      (A₂.image (fun a => (a, a - k))) ∪
      (B₂.image (fun b => (b + k, b))) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_union, Finset.mem_image] at hp ⊢
    rcases hp.1.1 with ha1 | ha2
    · rcases hp.1.2 with hb1 | hb2
      · left; left; exact ⟨⟨ha1, hb1⟩, hp.2⟩
      · right; exact ⟨p.2, hb2, Prod.ext (by linarith [hp.2]) rfl⟩
    · left; right; exact ⟨p.1, ha2, Prod.ext rfl (by linarith [hp.2])⟩
  have hc := Finset.card_le_card hsub
  calc
    Overlap (A₁ ∪ A₂) (B₁ ∪ B₂) k
      ≤ (((A₁.product B₁).filter (fun p => p.1 - p.2 = k)) ∪
          (A₂.image (fun a => (a, a - k))) ∪
          (B₂.image (fun b => (b + k, b)))).card := hc
    _ ≤ (((A₁.product B₁).filter (fun p => p.1 - p.2 = k)) ∪
          (A₂.image (fun a => (a, a - k)))).card +
          (B₂.image (fun b => (b + k, b))).card := Finset.card_union_le _ _
    _ ≤ Overlap A₁ B₁ k + (A₂.image (fun a => (a, a - k))).card +
          (B₂.image (fun b => (b + k, b))).card := by
        gcongr; exact Finset.card_union_le _ _
    _ ≤ Overlap A₁ B₁ k + A₂.card + B₂.card := by
        gcongr
        · exact Finset.card_image_le
        · exact Finset.card_image_le

lemma exists_balanced_partition (n : ℕ) :
    ∃ A B : Finset ℤ, Disjoint A B ∧ A ∪ B = Finset.Icc (1 : ℤ) (2 * n) ∧ A.card = B.card := by
  refine ⟨Finset.Icc (1 : ℤ) n, Finset.Icc ((n : ℤ) + 1) (2 * n), ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  · ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  · simp only [Int.card_Icc]
    omega

lemma M_le_self (n : ℕ) : M n ≤ n := by
  let A : Finset ℤ := Finset.Icc (1 : ℤ) n
  let B : Finset ℤ := Finset.Icc ((n : ℤ) + 1) (2 * n)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [A, B, Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * n) := by
    ext x; simp only [A, B, Finset.mem_union, Finset.mem_Icc]; omega
  have hcard : A.card = B.card := by
    simp only [A, B, Int.card_Icc]; omega
  have hA : A.card = n := by simp only [A, Int.card_Icc]; omega
  calc M n ≤ MaxOverlap A B := M_le_of_partition A B hdisj hunion hcard
    _ ≤ n := maxOverlap_le_of_forall A B n (fun k => (overlap_le_card_left A B k).trans_eq hA)

lemma M_add_le (n r : ℕ) : M (n + r) ≤ M n + 2 * r := by
  have hne : {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
      (_disjoint : Disjoint A B)
      (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
      (_same_card : A.card = B.card)}.Nonempty := by
    rcases exists_balanced_partition n with ⟨A, B, h1, h2, h3⟩
    exact ⟨MaxOverlap A B, A, B, h1, h2, h3, rfl⟩
  have hmem := Nat.sInf_mem hne
  rcases hmem with ⟨A, B, hdisj, hunion, hcard, hMn⟩
  let A₂ : Finset ℤ := Finset.Icc (2 * (n : ℤ) + 1) (2 * (n : ℤ) + r)
  let B₂ : Finset ℤ := Finset.Icc (2 * (n : ℤ) + r + 1) (2 * ((n + r : ℕ) : ℤ))
  have hdisj' : Disjoint (A ∪ A₂) (B ∪ B₂) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have hAB_sub : ∀ y ∈ A, y ≤ 2 * (n : ℤ) := by
      intro y hy
      have : y ∈ A ∪ B := Finset.mem_union_left _ hy
      rw [hunion, Finset.mem_Icc] at this; exact this.2
    have hB_sub : ∀ y ∈ B, y ≤ 2 * (n : ℤ) := by
      intro y hy
      have : y ∈ A ∪ B := Finset.mem_union_right _ hy
      rw [hunion, Finset.mem_Icc] at this; exact this.2
    simp only [Finset.mem_union] at hxA hxB
    rcases hxA with hA | hA2 <;> rcases hxB with hB | hB2
    · exact Finset.disjoint_left.mp hdisj hA hB
    · have := hAB_sub x hA; simp only [B₂, Finset.mem_Icc] at hB2; omega
    · have := hB_sub x hB; simp only [A₂, Finset.mem_Icc] at hA2; omega
    · simp only [A₂, B₂, Finset.mem_Icc] at hA2 hB2; omega
  have hunion' : (A ∪ A₂) ∪ (B ∪ B₂) = Finset.Icc (1 : ℤ) (2 * ((n + r : ℕ) : ℤ)) := by
    have h1 : (A ∪ A₂) ∪ (B ∪ B₂) = (A ∪ B) ∪ (A₂ ∪ B₂) := by
      ext x; simp only [Finset.mem_union]; tauto
    rw [h1, hunion]
    ext x
    simp only [A₂, B₂, Finset.mem_union, Finset.mem_Icc]
    push_cast
    omega
  have hA_disj_A2 : Disjoint A A₂ := by
    rw [Finset.disjoint_left]
    intro x hxA hxA2
    have : x ∈ A ∪ B := Finset.mem_union_left _ hxA
    rw [hunion, Finset.mem_Icc] at this
    simp only [A₂, Finset.mem_Icc] at hxA2
    omega
  have hB_disj_B2 : Disjoint B B₂ := by
    rw [Finset.disjoint_left]
    intro x hxB hxB2
    have : x ∈ A ∪ B := Finset.mem_union_right _ hxB
    rw [hunion, Finset.mem_Icc] at this
    simp only [B₂, Finset.mem_Icc] at hxB2
    omega
  have hA2_card : A₂.card = r := by simp only [A₂, Int.card_Icc]; omega
  have hB2_card : B₂.card = r := by simp only [B₂, Int.card_Icc]; push_cast; omega
  have hcard' : (A ∪ A₂).card = (B ∪ B₂).card := by
    rw [Finset.card_union_of_disjoint hA_disj_A2, Finset.card_union_of_disjoint hB_disj_B2,
      hcard, hA2_card, hB2_card]
  have hstep : MaxOverlap (A ∪ A₂) (B ∪ B₂) ≤ MaxOverlap A B + 2 * r := by
    apply maxOverlap_le_of_forall
    intro k
    have hle := overlap_union_le A A₂ B B₂ k
    rw [hA2_card, hB2_card] at hle
    have hbdd : BddAbove (Set.range (Overlap A B)) := by
      refine ⟨A.card, ?_⟩
      rintro _ ⟨k', rfl⟩
      exact overlap_le_card_left A B k'
    have hle_sup : Overlap A B k ≤ MaxOverlap A B := le_ciSup hbdd k
    omega
  calc M (n + r) ≤ MaxOverlap (A ∪ A₂) (B ∪ B₂) := M_le_of_partition _ _ hdisj' hunion' hcard'
    _ ≤ MaxOverlap A B + 2 * r := hstep
    _ = M n + 2 * r := by unfold M; rw [hMn]

/-- Rebalancing: moving `|A.card - n|` elements between `A` and `B` produces a balanced
partition whose overlaps increase by at most `|A.card - n|`. -/
lemma rebalance_partition {n t : ℕ} (A B : Finset ℤ)
    (hdisj : Disjoint A B)
    (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (hdiff : A.card ≤ n + t ∧ n ≤ A.card + t) :
    ∃ A' B' : Finset ℤ, Disjoint A' B' ∧ A' ∪ B' = Finset.Icc (1 : ℤ) (2 * n) ∧
      A'.card = B'.card ∧ ∀ k, Overlap A' B' k ≤ Overlap A B k + t := by
  have htotal : A.card + B.card = 2 * n := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Int.card_Icc] at h1
    omega
  by_cases hle : A.card ≤ n
  · -- Move `d = n - A.card ≤ t` elements from `B` to `A`.
    set d := n - A.card
    have hd_le_B : d ≤ B.card := by omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hd_le_B
    refine ⟨A ∪ S, B \ S, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx1 hx2
      rcases hx1 with hA | hS
      · exact Finset.disjoint_left.mp hdisj hA hx2.1
      · exact hx2.2 hS
    · ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      rw [← hunion, Finset.mem_union]
      constructor
      · rintro ((hA | hS) | ⟨hB, _⟩)
        · exact Or.inl hA
        · exact Or.inr (hS_sub hS)
        · exact Or.inr hB
      · rintro (hA | hB)
        · exact Or.inl (Or.inl hA)
        · by_cases hS : x ∈ S
          · exact Or.inl (Or.inr hS)
          · exact Or.inr ⟨hB, hS⟩
    · have hdisjAS : Disjoint A S := Finset.disjoint_of_subset_right hS_sub hdisj
      rw [Finset.card_union_of_disjoint hdisjAS, Finset.card_sdiff_of_subset hS_sub, hS_card]
      omega
    · intro k
      have h1 : Overlap (A ∪ S) (B \ S) k ≤ Overlap (A ∪ S) B k := by
        unfold Overlap
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_sdiff] at hp ⊢
        exact ⟨⟨hp.1.1, hp.1.2.1⟩, hp.2⟩
      have h2 : Overlap (A ∪ S) B k ≤ Overlap A B k + S.card := by
        have := overlap_union_le A S B ∅ k
        simpa using this
      omega
  · -- Move `d = A.card - n ≤ t` elements from `A` to `B`.
    set d := A.card - n
    have hd_le_A : d ≤ A.card := by omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hd_le_A
    refine ⟨A \ S, B ∪ S, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_sdiff, Finset.mem_union] at hx1 hx2
      rcases hx2 with hB | hS
      · exact Finset.disjoint_left.mp hdisj hx1.1 hB
      · exact hx1.2 hS
    · ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      rw [← hunion, Finset.mem_union]
      constructor
      · rintro (⟨hA, _⟩ | (hB | hS))
        · exact Or.inl hA
        · exact Or.inr hB
        · exact Or.inl (hS_sub hS)
      · rintro (hA | hB)
        · by_cases hS : x ∈ S
          · exact Or.inr (Or.inr hS)
          · exact Or.inl ⟨hA, hS⟩
        · exact Or.inr (Or.inl hB)
    · have hdisjBS : Disjoint B S := Finset.disjoint_of_subset_right hS_sub hdisj.symm
      rw [Finset.card_sdiff_of_subset hS_sub, Finset.card_union_of_disjoint hdisjBS, hS_card]
      omega
    · intro k
      have h1 : Overlap (A \ S) (B ∪ S) k ≤ Overlap A (B ∪ S) k := by
        unfold Overlap
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_sdiff] at hp ⊢
        exact ⟨⟨hp.1.1.1, hp.1.2⟩, hp.2⟩
      have h2 : Overlap A (B ∪ S) k ≤ Overlap A B k + S.card := by
        have := overlap_union_le A ∅ B S k
        simpa using this
      omega

end BasicOverlap

section FiniteBernoulli

variable {L : ℕ}

/-- Product Bernoulli weight of an assignment `ω : Fin L → Bool`. -/
def bernWeight (p : Fin L → ℝ) (ω : Fin L → Bool) : ℝ :=
  ∏ i : Fin L, if ω i then p i else 1 - p i

lemma bernWeight_nonneg {p : Fin L → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (ω : Fin L → Bool) :
    0 ≤ bernWeight p ω := by
  unfold bernWeight
  apply Finset.prod_nonneg
  intro i _
  cases ω i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [hp i]

lemma sum_bernWeight_mul_prod (p : Fin L → ℝ) (f : Fin L → Bool → ℝ) :
    ∑ ω : Fin L → Bool, bernWeight p ω * ∏ i : Fin L, f i (ω i) =
    ∏ i : Fin L, (p i * f i true + (1 - p i) * f i false) := by
  let g : Fin L → Bool → ℝ := fun i b => (if b then p i else 1 - p i) * f i b
  have h1 : ∀ ω : Fin L → Bool,
      bernWeight p ω * ∏ i : Fin L, f i (ω i) = ∏ i : Fin L, g i (ω i) := by
    intro ω
    unfold bernWeight g
    rw [← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum g]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp [g]

lemma sum_bernWeight (p : Fin L → ℝ) :
    ∑ ω : Fin L → Bool, bernWeight p ω = 1 := by
  have h := sum_bernWeight_mul_prod p (fun _ _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one] at h
  rw [h]
  apply Finset.prod_eq_one
  intro i _
  ring

/-- Splitting a finite Bernoulli expectation along a single coordinate `u` when `F` does not
depend on `u`. -/
lemma sum_bernWeight_mul_single (p : Fin L → ℝ) (u : Fin L)
    (F : (Fin L → Bool) → ℝ)
    (hF : ∀ ω b, F (Function.update ω u b) = F ω)
    (g : Bool → ℝ) :
    ∑ ω : Fin L → Bool, bernWeight p ω * (F ω * g (ω u)) =
    (∑ ω : Fin L → Bool, bernWeight p ω * F ω) * (p u * g true + (1 - p u) * g false) := by
  let restW (ω : Fin L → Bool) : ℝ :=
    ∏ i ∈ Finset.univ.erase u, if ω i then p i else 1 - p i
  have hsplit : ∀ ω : Fin L → Bool,
      bernWeight p ω = (if ω u then p u else 1 - p u) * restW ω := by
    intro ω
    unfold bernWeight restW
    exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)).symm
  have hrest_upd : ∀ ω b, restW (Function.update ω u b) = restW ω := by
    intro ω b
    unfold restW
    apply Finset.prod_congr rfl
    intro i hi
    have hne : i ≠ u := (Finset.mem_erase.mp hi).1
    simp [Function.update_of_ne hne]
  let Strue : Finset (Fin L → Bool) := Finset.univ.filter (fun ω => ω u = true)
  let Sfalse : Finset (Fin L → Bool) := Finset.univ.filter (fun ω => ω u = false)
  have hpart : ∀ H : (Fin L → Bool) → ℝ,
      ∑ ω : Fin L → Bool, H ω = (∑ ω ∈ Strue, H ω) + (∑ ω ∈ Sfalse, H ω) := by
    intro H
    have hdisj : Disjoint Strue Sfalse := by
      rw [Finset.disjoint_left]
      intro ω h1 h2
      simp only [Strue, Sfalse, Finset.mem_filter] at h1 h2
      rw [h1.2] at h2; cases h2.2
    have hunion : Strue ∪ Sfalse = Finset.univ := by
      ext ω
      simp only [Strue, Sfalse, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases ω u <;> simp
    rw [← Finset.sum_union hdisj, hunion]
  have hbij : ∑ ω ∈ Strue, restW ω * F ω = ∑ ω ∈ Sfalse, restW ω * F ω := by
    refine Finset.sum_bij (fun ω _ => Function.update ω u false) ?_ ?_ ?_ ?_
    · intro ω _; simp [Sfalse]
    · intro ω₁ h₁ ω₂ h₂ heq
      ext i
      by_cases hi : i = u
      · subst hi
        simp only [Strue, Finset.mem_filter] at h₁ h₂
        rw [h₁.2, h₂.2]
      · have := congr_fun heq i
        simpa [Function.update_of_ne hi] using this
    · intro ω hω
      refine ⟨Function.update ω u true, by simp [Strue], ?_⟩
      ext i
      by_cases hi : i = u
      · subst hi
        simp only [Sfalse, Finset.mem_filter] at hω
        simp [hω.2]
      · simp [Function.update_of_ne hi]
    · intro ω _
      rw [hrest_upd, hF]
  have hLHS : ∑ ω : Fin L → Bool, bernWeight p ω * (F ω * g (ω u)) =
      (p u * g true + (1 - p u) * g false) * (∑ ω ∈ Strue, restW ω * F ω) := by
    rw [hpart]
    have hT : ∑ ω ∈ Strue, bernWeight p ω * (F ω * g (ω u)) =
        (p u * g true) * ∑ ω ∈ Strue, restW ω * F ω := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω hω
      simp only [Strue, Finset.mem_filter] at hω
      rw [hsplit ω, hω.2]; simp; ring
    have hFa : ∑ ω ∈ Sfalse, bernWeight p ω * (F ω * g (ω u)) =
        ((1 - p u) * g false) * ∑ ω ∈ Sfalse, restW ω * F ω := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω hω
      simp only [Sfalse, Finset.mem_filter] at hω
      rw [hsplit ω, hω.2]; simp; ring
    rw [hT, hFa, ← hbij]; ring
  have hBase : ∑ ω : Fin L → Bool, bernWeight p ω * F ω =
      ∑ ω ∈ Strue, restW ω * F ω := by
    have h1 := hpart (fun ω => bernWeight p ω * F ω)
    have hT : ∑ ω ∈ Strue, bernWeight p ω * F ω = p u * ∑ ω ∈ Strue, restW ω * F ω := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω hω
      simp only [Strue, Finset.mem_filter] at hω
      rw [hsplit ω, hω.2]; simp; ring
    have hFa : ∑ ω ∈ Sfalse, bernWeight p ω * F ω = (1 - p u) * ∑ ω ∈ Sfalse, restW ω * F ω := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω hω
      simp only [Sfalse, Finset.mem_filter] at hω
      rw [hsplit ω, hω.2]; simp; ring
    rw [h1, hT, hFa, ← hbij]; ring
  rw [hLHS, hBase]; ring

/-- Factorization for a pair of distinct coordinates `(a, b)` when `F` is independent of
both `a` and `b`, for indicator `Y(ω) = [ω a = true ∧ ω b = false]`. -/
lemma sum_bernWeight_mul_pair (p : Fin L → ℝ) (a b : Fin L) (hab : a ≠ b)
    (F : (Fin L → Bool) → ℝ)
    (hFa : ∀ ω x, F (Function.update ω a x) = F ω)
    (hFb : ∀ ω x, F (Function.update ω b x) = F ω)
    (c1 c0 : ℝ) :
    ∑ ω : Fin L → Bool, bernWeight p ω * (F ω * (if ω a = true ∧ ω b = false then c1 else c0)) =
    (∑ ω : Fin L → Bool, bernWeight p ω * F ω) *
      (p a * (1 - p b) * c1 + (1 - p a * (1 - p b)) * c0) := by
  have h1 : ∀ ω : Fin L → Bool,
      F ω * (if ω a = true ∧ ω b = false then c1 else c0) =
      (F ω * (if ω b = false then 1 else 0)) * (if ω a = true then c1 else c0) +
      (F ω * (if ω b = false then 0 else 1)) * c0 := by
    intro ω
    cases ω a <;> cases ω b <;> simp
  simp_rw [h1, mul_add, Finset.sum_add_distrib]
  have hA1 : ∑ ω : Fin L → Bool, bernWeight p ω *
      ((F ω * if ω b = false then (1 : ℝ) else 0) * (if ω a = true then c1 else c0)) =
      (∑ ω : Fin L → Bool, bernWeight p ω * (F ω * if ω b = false then (1 : ℝ) else 0)) *
      (p a * c1 + (1 - p a) * c0) := by
    have := sum_bernWeight_mul_single p a
      (fun ω => F ω * if ω b = false then (1 : ℝ) else 0)
      (fun ω x => by simp [hFa, Function.update_of_ne hab.symm])
      (fun x => if x = true then c1 else c0)
    simpa using this
  have hB1 : ∑ ω : Fin L → Bool, bernWeight p ω * (F ω * if ω b = false then (1 : ℝ) else 0) =
      (∑ ω : Fin L → Bool, bernWeight p ω * F ω) * (1 - p b) := by
    have := sum_bernWeight_mul_single p b F hFb (fun x => if x = false then (1 : ℝ) else 0)
    simpa using this
  have hB2 : ∑ ω : Fin L → Bool, bernWeight p ω * ((F ω * if ω b = false then (0 : ℝ) else 1) * c0) =
      (∑ ω : Fin L → Bool, bernWeight p ω * F ω) * (p b * c0) := by
    have hrew : ∀ ω : Fin L → Bool,
        ((F ω * if ω b = false then (0 : ℝ) else 1) * c0) =
        F ω * (if ω b = false then (0 : ℝ) else c0) := by
      intro ω; cases ω b <;> simp
    simp_rw [hrew]
    have := sum_bernWeight_mul_single p b F hFb (fun x => if x = false then (0 : ℝ) else c0)
    simpa using this
  rw [hA1, hB1, hB2]
  ring

/-- Pairwise coordinate-disjoint set of pairs in `Fin L × Fin L`. -/
def PairDisjoint (S : Finset (Fin L × Fin L)) : Prop :=
  (∀ e ∈ S, e.1 ≠ e.2) ∧
  (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ →
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)

/-- Product factorization of `∏_{e ∈ S} exp(t * (Y_e - q_e))` over a coordinate-disjoint
pair set `S`. -/
lemma sum_bernWeight_mul_exp_pairs (p : Fin L → ℝ) (S : Finset (Fin L × Fin L))
    (hS : PairDisjoint S) (t : ℝ) :
    ∑ ω : Fin L → Bool, bernWeight p ω *
      ∏ e ∈ S, Real.exp (t * ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) -
        p e.1 * (1 - p e.2))) =
    ∏ e ∈ S, (p e.1 * (1 - p e.2) * Real.exp (t * (1 - p e.1 * (1 - p e.2))) +
      (1 - p e.1 * (1 - p e.2)) * Real.exp (-t * (p e.1 * (1 - p e.2)))) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [sum_bernWeight]
  | @insert e S' he ih =>
    have hS' : PairDisjoint S' := by
      refine ⟨fun x hx => hS.1 x (Finset.mem_insert_of_mem hx), ?_⟩
      intro x hx y hy hxy
      exact hS.2 x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
    have hne : e.1 ≠ e.2 := hS.1 e (Finset.mem_insert_self _ _)
    let F : (Fin L → Bool) → ℝ := fun ω =>
      ∏ x ∈ S', Real.exp (t * ((if ω x.1 = true ∧ ω x.2 = false then (1 : ℝ) else 0) -
        p x.1 * (1 - p x.2)))
    have hF1 : ∀ ω b, F (Function.update ω e.1 b) = F ω := by
      intro ω b
      apply Finset.prod_congr rfl
      intro x hx
      have hxe : e ≠ x := fun h => he (h ▸ hx)
      have hdis := hS.2 e (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hx) hxe
      simp [Function.update_of_ne hdis.1.symm, Function.update_of_ne hdis.2.1.symm]
    have hF2 : ∀ ω b, F (Function.update ω e.2 b) = F ω := by
      intro ω b
      apply Finset.prod_congr rfl
      intro x hx
      have hxe : e ≠ x := fun h => he (h ▸ hx)
      have hdis := hS.2 e (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hx) hxe
      simp [Function.update_of_ne hdis.2.2.1.symm, Function.update_of_ne hdis.2.2.2.symm]
    have hrew : ∀ ω : Fin L → Bool,
        (∏ x ∈ insert e S', Real.exp (t * ((if ω x.1 = true ∧ ω x.2 = false then (1 : ℝ) else 0) -
          p x.1 * (1 - p x.2)))) =
        F ω * (if ω e.1 = true ∧ ω e.2 = false then
          Real.exp (t * (1 - p e.1 * (1 - p e.2))) else
          Real.exp (-t * (p e.1 * (1 - p e.2)))) := by
      intro ω
      rw [Finset.prod_insert he, mul_comm]
      congr 1
      by_cases hcond : ω e.1 = true ∧ ω e.2 = false
      · simp [hcond]
      · simp [hcond]
    simp_rw [hrew]
    rw [sum_bernWeight_mul_pair p e.1 e.2 hne F hF1 hF2, ih hS', Finset.prod_insert he, mul_comm]

/-- Elementary bound `exp x ≤ 1 + x + x^2` for `|x| ≤ 1`. -/
lemma exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound hx (n := 2) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 2, x ^ m / (m.factorial : ℝ) = 1 + x := by
    simp [Finset.sum_range_succ]
  rw [hsum] at hb
  have hle := (abs_le.mp hb).2
  have hrem : |x| ^ 2 * ((2 : ℕ).succ / ((2 : ℕ).factorial * (2 : ℕ) : ℝ)) = (3 / 4 : ℝ) * x ^ 2 := by
    rw [sq_abs]
    norm_num
    ring
  rw [hrem] at hle
  nlinarith [sq_nonneg x]

/-- Elementary Bernoulli exponential-moment bound: for `q ∈ [0, 1]` and `|t| ≤ 1`,
`q * exp(t(1 - q)) + (1 - q) * exp(-t q) ≤ exp(t^2 / 2)`. -/
private lemma prod_le_prod_of_nonneg {α : Type*} [DecidableEq α] {s : Finset α}
    {f g : α → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self _ _)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self _ _)
    have hfs' : ∀ i ∈ s', 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgs' : ∀ i ∈ s', f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ s', f i := Finset.prod_nonneg hfs'
    exact mul_le_mul hga (ih hfs' hfgs') hprod_nn (hfa.trans hga)

lemma bernoulli_mgf_le {q t : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : |t| ≤ 1) :
    q * Real.exp (t * (1 - q)) + (1 - q) * Real.exp (-t * q) ≤ Real.exp (t ^ 2 / 2) := by
  have h1 : |t * (1 - q)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hq1)]
    nlinarith [abs_nonneg t]
  have h2 : |-t * q| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hq0]
    nlinarith [abs_nonneg t]
  have he1 := exp_le_one_add_add_sq h1
  have he2 := exp_le_one_add_add_sq h2
  have hcomb :
      q * Real.exp (t * (1 - q)) + (1 - q) * Real.exp (-t * q) ≤
      1 + t ^ 2 * (q * (1 - q)) := by
    have hmul1 : q * Real.exp (t * (1 - q)) ≤ q * (1 + t * (1 - q) + (t * (1 - q)) ^ 2) :=
      mul_le_mul_of_nonneg_left he1 hq0
    have hmul2 : (1 - q) * Real.exp (-t * q) ≤ (1 - q) * (1 + (-t * q) + (-t * q) ^ 2) :=
      mul_le_mul_of_nonneg_left he2 (by linarith)
    linarith [show q * (1 + t * (1 - q) + (t * (1 - q)) ^ 2) +
        (1 - q) * (1 + (-t * q) + (-t * q) ^ 2) = 1 + t ^ 2 * (q * (1 - q)) by ring]
  have hq_quad : q * (1 - q) ≤ 1 / 2 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hlin : 1 + t ^ 2 * (q * (1 - q)) ≤ 1 + t ^ 2 / 2 := by
    nlinarith [sq_nonneg t]
  exact hcomb.trans (hlin.trans (by linarith [Real.add_one_le_exp (t ^ 2 / 2)]))

/-- Chernoff upper-tail bound for a coordinate-disjoint pair sum. -/
lemma tail_pair_sum_le {p : Fin L → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (S : Finset (Fin L × Fin L)) (hS : PairDisjoint S)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hSL : (S.card : ℝ) ≤ L) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin L → Bool =>
      ε * L < ∑ e ∈ S, ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) -
        p e.1 * (1 - p e.2))), bernWeight p ω ≤
    Real.exp (-(ε ^ 2 / 2) * L) := by
  let t : ℝ := ε
  have ht0 : 0 < t := hε0
  have ht_abs : |t| ≤ 1 := by rw [abs_of_pos ht0]; exact hε1
  let Z (ω : Fin L → Bool) : ℝ :=
    ∑ e ∈ S, ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) - p e.1 * (1 - p e.2))
  let Bad := Finset.univ.filter (fun ω : Fin L → Bool => ε * L < Z ω)
  have hmarkov : Real.exp (t * (ε * L)) * ∑ ω ∈ Bad, bernWeight p ω ≤
      ∑ ω : Fin L → Bool, bernWeight p ω * Real.exp (t * Z ω) := by
    rw [Finset.mul_sum]
    calc
      ∑ ω ∈ Bad, Real.exp (t * (ε * L)) * bernWeight p ω
        ≤ ∑ ω ∈ Bad, bernWeight p ω * Real.exp (t * Z ω) := by
          apply Finset.sum_le_sum
          intro ω hω
          have hgt : ε * L < Z ω := (Finset.mem_filter.mp hω).2
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgt.le ht0.le))
            (bernWeight_nonneg hp ω)
      _ ≤ ∑ ω : Fin L → Bool, bernWeight p ω * Real.exp (t * Z ω) := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro ω
          exact mul_nonneg (bernWeight_nonneg hp ω) (Real.exp_pos _).le
  have hmgf : ∑ ω : Fin L → Bool, bernWeight p ω * Real.exp (t * Z ω) ≤
      Real.exp ((t ^ 2 / 2) * S.card) := by
    have hprod : ∀ ω : Fin L → Bool,
        Real.exp (t * Z ω) =
        ∏ e ∈ S, Real.exp (t * ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) -
          p e.1 * (1 - p e.2))) := by
      intro ω
      unfold Z
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod]
    rw [sum_bernWeight_mul_exp_pairs p S hS t]
    calc
      ∏ e ∈ S, (p e.1 * (1 - p e.2) * Real.exp (t * (1 - p e.1 * (1 - p e.2))) +
          (1 - p e.1 * (1 - p e.2)) * Real.exp (-t * (p e.1 * (1 - p e.2))))
        ≤ ∏ _e ∈ S, Real.exp (t ^ 2 / 2) := by
          apply prod_le_prod_of_nonneg
          · intro e _
            have hq0 : 0 ≤ p e.1 * (1 - p e.2) :=
              mul_nonneg (hp e.1).1 (by linarith [(hp e.2).2])
            have hq1 : p e.1 * (1 - p e.2) ≤ 1 := by
              nlinarith [(hp e.1).1, (hp e.1).2, (hp e.2).1, (hp e.2).2]
            positivity
          · intro e _
            have hq0 : 0 ≤ p e.1 * (1 - p e.2) :=
              mul_nonneg (hp e.1).1 (by linarith [(hp e.2).2])
            have hq1 : p e.1 * (1 - p e.2) ≤ 1 := by
              nlinarith [(hp e.1).1, (hp e.1).2, (hp e.2).1, (hp e.2).2]
            exact bernoulli_mgf_le hq0 hq1 ht_abs
      _ = Real.exp ((t ^ 2 / 2) * S.card) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]
          congr 1; ring
  have hcomb : Real.exp (t * (ε * L)) * ∑ ω ∈ Bad, bernWeight p ω ≤
      Real.exp ((t ^ 2 / 2) * L) := by
    refine hmarkov.trans (hmgf.trans ?_)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hSL (by positivity)
  have hpos := Real.exp_pos (t * (ε * L))
  rw [← le_div_iff₀' hpos, ← Real.exp_sub] at hcomb
  refine hcomb.trans (Real.exp_le_exp.mpr ?_)
  dsimp [t]
  ring_nf
  rfl

/-- Chernoff two-sided tail bound for `∑_i (ω_i - p_i)` (singletons). -/
lemma tail_singleton_sum_le {p : Fin L → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (sgn : ℝ) (hsgn : |sgn| = 1) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin L → Bool =>
      ε * L < sgn * ∑ i : Fin L, ((if ω i then (1 : ℝ) else 0) - p i)), bernWeight p ω ≤
    Real.exp (-(ε ^ 2 / 2) * L) := by
  let t : ℝ := ε * sgn
  have ht_abs : |t| ≤ 1 := by
    rw [abs_mul, abs_of_pos hε0, hsgn, mul_one]; exact hε1
  let Z (ω : Fin L → Bool) : ℝ := ∑ i : Fin L, ((if ω i then (1 : ℝ) else 0) - p i)
  let Bad := Finset.univ.filter (fun ω : Fin L → Bool => ε * L < sgn * Z ω)
  have hmarkov : Real.exp (ε * (ε * L)) * ∑ ω ∈ Bad, bernWeight p ω ≤
      ∑ ω : Fin L → Bool, bernWeight p ω * Real.exp (t * Z ω) := by
    rw [Finset.mul_sum]
    calc
      ∑ ω ∈ Bad, Real.exp (ε * (ε * L)) * bernWeight p ω
        ≤ ∑ ω ∈ Bad, bernWeight p ω * Real.exp (t * Z ω) := by
          apply Finset.sum_le_sum
          intro ω hω
          have hgt : ε * L < sgn * Z ω := (Finset.mem_filter.mp hω).2
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (bernWeight_nonneg hp ω)
          apply Real.exp_le_exp.mpr
          have : t * Z ω = ε * (sgn * Z ω) := by dsimp [t]; ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hgt.le hε0.le
      _ ≤ ∑ ω : Fin L → Bool, bernWeight p ω * Real.exp (t * Z ω) := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro ω
          exact mul_nonneg (bernWeight_nonneg hp ω) (Real.exp_pos _).le
  have hmgf : ∑ ω : Fin L → Bool, bernWeight p ω * Real.exp (t * Z ω) ≤
      Real.exp ((t ^ 2 / 2) * L) := by
    have hprod : ∀ ω : Fin L → Bool,
        Real.exp (t * Z ω) =
        ∏ i : Fin L, Real.exp (t * ((if ω i then (1 : ℝ) else 0) - p i)) := by
      intro ω
      unfold Z
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod]
    rw [sum_bernWeight_mul_prod p (fun i b => Real.exp (t * ((if b then (1 : ℝ) else 0) - p i)))]
    calc
      ∏ i : Fin L, (p i * Real.exp (t * (1 - p i)) + (1 - p i) * Real.exp (t * (0 - p i)))
        ≤ ∏ _i : Fin L, Real.exp (t ^ 2 / 2) := by
          apply prod_le_prod_of_nonneg
          · intro i _
            have hp0 := (hp i).1
            have hp1 : 0 ≤ 1 - p i := sub_nonneg.mpr (hp i).2
            positivity
          · intro i _
            have h1 : t * (0 - p i) = -t * p i := by ring
            rw [h1]
            exact bernoulli_mgf_le (hp i).1 (hp i).2 ht_abs
      _ = Real.exp ((t ^ 2 / 2) * L) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          congr 1; ring
  have ht2 : t ^ 2 = ε ^ 2 := by
    dsimp [t]
    have hs2 : sgn ^ 2 = 1 := by
      rw [← sq_abs, hsgn]; norm_num
    calc (ε * sgn) ^ 2 = ε ^ 2 * sgn ^ 2 := by ring
      _ = ε ^ 2 := by rw [hs2, mul_one]
  rw [ht2] at hmgf
  have hcomb := hmarkov.trans hmgf
  have hpos := Real.exp_pos (ε * (ε * L))
  rw [← le_div_iff₀' hpos, ← Real.exp_sub] at hcomb
  refine hcomb.trans (Real.exp_le_exp.mpr ?_)
  ring_nf
  rfl

end FiniteBernoulli

section StepReduction

/-- Discrete cross-correlation of a step vector `h : Fin m → ℝ` at integer shift `d`. -/
def stepCorr {m : ℕ} (h : Fin m → ℝ) (d : ℤ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m,
    if (i.val : ℤ) - (j.val : ℤ) = d then h i * (1 - h j) else 0

lemma stepCorr_zero_of_large {m : ℕ} (h : Fin m → ℝ) (d : ℤ) (hd : (m : ℤ) ≤ |d|) :
    stepCorr h d = 0 := by
  unfold stepCorr
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro j _
  split_ifs with hij
  · exfalso
    have hi : (i.val : ℤ) < m := by exact_mod_cast i.isLt
    have hj : (j.val : ℤ) < m := by exact_mod_cast j.isLt
    have hhi : 0 ≤ (i.val : ℤ) := Nat.cast_nonneg _
    have hhj : 0 ≤ (j.val : ℤ) := Nat.cast_nonneg _
    rw [← hij] at hd
    rcases le_abs.mp hd with h1 | h1 <;> omega
  · rfl

/-- Exact grid-shift convex combination: for `2N = m * (2q)` and block-constant `p`,
the expected overlap at shift `k` is a convex combination of `stepCorr h d` and
`stepCorr h (d + 1)`, hence at most `U * N`. -/
lemma block_expected_overlap_le {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (h : Fin m → ℝ) (U : ℝ) (hU0 : 0 ≤ U)
    (hU : ∀ d : ℤ, -(m : ℤ) < d → d < m → (2 / (m : ℝ)) * stepCorr h d ≤ U)
    (k : ℤ) :
    let L := m * (2 * q)
    let p : Fin L → ℝ := fun idx =>
      h ⟨idx.val / (2 * q), Nat.div_lt_of_lt_mul (by have hi := idx.isLt; dsimp [L] at hi; linarith)⟩
    ∑ i : Fin L, ∑ j : Fin L,
      (if (i.val : ℤ) - (j.val : ℤ) = k then p i * (1 - p j) else 0) ≤
    U * (m * q : ℝ) := by
  intro L p
  have h2q_pos : 0 < 2 * q := by omega
  have h2qZ_pos : (0 : ℤ) < 2 * (q : ℤ) := by omega
  set d : ℤ := k / (2 * (q : ℤ))
  set rZ : ℤ := k % (2 * (q : ℤ))
  have hrZ_nonneg : 0 ≤ rZ := Int.emod_nonneg k (by omega)
  have hrZ_lt : rZ < 2 * (q : ℤ) := Int.emod_lt_of_pos k h2qZ_pos
  set r : ℕ := rZ.toNat
  have hr_eq : (r : ℤ) = rZ := Int.toNat_of_nonneg hrZ_nonneg
  have hr_lt : r < 2 * q := by omega
  have hk_eq : k = d * (2 * (q : ℤ)) + r := by
    have := Int.emod_add_mul_ediv k (2 * (q : ℤ))
    linarith [hr_eq]
  -- Reindex `Fin L` via `(Fin m × Fin (2 * q))` using `div` and `mod`.
  let eL : Fin m × Fin (2 * q) ≃ Fin L :=
    { toFun := fun ⟨bi, si⟩ => ⟨bi.val * (2 * q) + si.val, by
        have h1 : bi.val + 1 ≤ m := bi.isLt
        have h2 : si.val < 2 * q := si.isLt
        dsimp [L]
        nlinarith⟩
      invFun := fun idx =>
        (⟨idx.val / (2 * q), Nat.div_lt_of_lt_mul (by have hi := idx.isLt; dsimp [L] at hi; linarith)⟩,
         ⟨idx.val % (2 * q), Nat.mod_lt _ h2q_pos⟩)
      left_inv := fun ⟨bi, si⟩ => by
        ext
        · dsimp
          rw [mul_comm, Nat.mul_add_div h2q_pos, Nat.div_eq_of_lt si.isLt, add_zero]
        · dsimp
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt si.isLt]
      right_inv := fun idx => by
        ext; dsimp
        have := Nat.div_add_mod idx.val (2 * q)
        linarith }
  have hp_eL : ∀ bi si, p (eL (bi, si)) = h bi := by
    intro bi si
    dsimp [p, eL]
    congr 1
    ext
    dsimp
    rw [mul_comm, Nat.mul_add_div h2q_pos, Nat.div_eq_of_lt si.isLt, add_zero]
  have hsum_eq :
      ∑ i : Fin L, ∑ j : Fin L,
        (if (i.val : ℤ) - (j.val : ℤ) = k then p i * (1 - p j) else 0) =
      ∑ a : Fin m × Fin (2 * q), ∑ b : Fin m × Fin (2 * q),
        (if ((eL a).val : ℤ) - ((eL b).val : ℤ) = k then h a.1 * (1 - h b.1) else 0) := by
    rw [← Equiv.sum_comp eL]
    apply Finset.sum_congr rfl; intro a _
    rw [← Equiv.sum_comp eL]
    apply Finset.sum_congr rfl; intro b _
    rw [hp_eL, hp_eL]
  rw [hsum_eq]
  -- Split the sum over `a.2 : Fin (2 * q)` into `a.2 ≥ r` and `a.2 < r`.
  have hcond : ∀ (bi bj : Fin m) (si sj : Fin (2 * q)),
      (((eL (bi, si)).val : ℤ) - ((eL (bj, sj)).val : ℤ) = k) ↔
      ((r ≤ si.val ∧ (bi.val : ℤ) - (bj.val : ℤ) = d ∧ sj.val + r = si.val) ∨
       (si.val < r ∧ (bi.val : ℤ) - (bj.val : ℤ) = d + 1 ∧ sj.val + r = si.val + 2 * q)) := by
    intro bi bj si sj
    dsimp [eL]
    have hsi : si.val < 2 * q := si.isLt
    have hsj : sj.val < 2 * q := sj.isLt
    constructor
    · intro hEq
      have hZ : ((bi.val : ℤ) - (bj.val : ℤ) - d) * (2 * (q : ℤ)) =
          (r : ℤ) + (sj.val : ℤ) - (si.val : ℤ) := by
        linarith
      by_cases hge : r ≤ si.val
      · left
        have hdiv : (bi.val : ℤ) - (bj.val : ℤ) - d = 0 := by nlinarith
        refine ⟨hge, by linarith, ?_⟩
        have : (r : ℤ) + (sj.val : ℤ) - (si.val : ℤ) = 0 := by rw [← hZ, hdiv]; ring
        omega
      · right
        have hlt : si.val < r := by omega
        have hdiv : (bi.val : ℤ) - (bj.val : ℤ) - d = 1 := by nlinarith
        refine ⟨hlt, by linarith, ?_⟩
        have : (r : ℤ) + (sj.val : ℤ) - (si.val : ℤ) = 2 * (q : ℤ) := by rw [← hZ, hdiv]; ring
        omega
    · rintro (⟨hge, hbd, hs⟩ | ⟨hlt, hbd, hs⟩)
      · nlinarith [show (sj.val : ℤ) + r = si.val by exact_mod_cast hs]
      · nlinarith [show (sj.val : ℤ) + r = si.val + 2 * q by exact_mod_cast hs]
  have hinner : ∀ (bi bj : Fin m),
      ∑ si : Fin (2 * q), ∑ sj : Fin (2 * q),
        (if ((eL (bi, si)).val : ℤ) - ((eL (bj, sj)).val : ℤ) = k then h bi * (1 - h bj) else 0) =
      ((2 * q - r : ℕ) : ℝ) * (if (bi.val : ℤ) - (bj.val : ℤ) = d then h bi * (1 - h bj) else 0) +
      (r : ℝ) * (if (bi.val : ℤ) - (bj.val : ℤ) = d + 1 then h bi * (1 - h bj) else 0) := by
    intro bi bj
    have hsi_eval : ∀ si : Fin (2 * q),
        ∑ sj : Fin (2 * q),
          (if ((eL (bi, si)).val : ℤ) - ((eL (bj, sj)).val : ℤ) = k then h bi * (1 - h bj) else 0) =
        if r ≤ si.val then
          (if (bi.val : ℤ) - (bj.val : ℤ) = d then h bi * (1 - h bj) else 0)
        else
          (if (bi.val : ℤ) - (bj.val : ℤ) = d + 1 then h bi * (1 - h bj) else 0) := by
      intro si
      by_cases hge : r ≤ si.val
      · simp only [hge, ↓reduceIte]
        let sj0 : Fin (2 * q) := ⟨si.val - r, by omega⟩
        rw [Finset.sum_eq_single sj0]
        · have hiff := hcond bi bj si sj0
          have h1 : (((eL (bi, si)).val : ℤ) - ((eL (bj, sj0)).val : ℤ) = k) ↔
              (bi.val : ℤ) - (bj.val : ℤ) = d := by
            rw [hiff]
            constructor
            · rintro (⟨_, hbd, _⟩ | ⟨hlt, _, _⟩)
              · exact hbd
              · omega
            · intro hbd; left; exact ⟨hge, hbd, by dsimp [sj0]; omega⟩
          simp [h1]
        · intro sj _ hne
          split_ifs with hc
          · exfalso
            rw [hcond] at hc
            rcases hc with ⟨_, _, hs⟩ | ⟨hlt, _, _⟩
            · apply hne; ext; dsimp [sj0]; omega
            · omega
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hge, ↓reduceIte]
        have hlt : si.val < r := by omega
        let sj0 : Fin (2 * q) := ⟨si.val + 2 * q - r, by omega⟩
        rw [Finset.sum_eq_single sj0]
        · have hiff := hcond bi bj si sj0
          have h1 : (((eL (bi, si)).val : ℤ) - ((eL (bj, sj0)).val : ℤ) = k) ↔
              (bi.val : ℤ) - (bj.val : ℤ) = d + 1 := by
            rw [hiff]
            constructor
            · rintro (⟨hge', _, _⟩ | ⟨_, hbd, _⟩)
              · omega
              · exact hbd
            · intro hbd; right; exact ⟨hlt, hbd, by dsimp [sj0]; omega⟩
          simp [h1]
        · intro sj _ hne
          split_ifs with hc
          · exfalso
            rw [hcond] at hc
            rcases hc with ⟨hge', _, _⟩ | ⟨_, _, hs⟩
            · omega
            · apply hne; ext; dsimp [sj0]; omega
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsi_eval]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc1 : (Finset.univ.filter (fun si : Fin (2 * q) => r ≤ si.val)).card = 2 * q - r := by
      have hbij : (Finset.univ.filter (fun si : Fin (2 * q) => r ≤ si.val)).card =
          (Finset.Ico r (2 * q)).card := by
        refine Finset.card_bij (fun si _ => si.val) ?_ ?_ ?_
        · intro si hsi; simp only [Finset.mem_filter, Finset.mem_Ico] at hsi ⊢; exact ⟨hsi.2, si.isLt⟩
        · intro a _ b _ h; exact Fin.ext h
        · intro x hx; simp only [Finset.mem_Ico] at hx
          exact ⟨⟨x, hx.2⟩, by simp [hx.1], rfl⟩
      rw [hbij, Nat.card_Ico]
    have hc2 : (Finset.univ.filter (fun si : Fin (2 * q) => ¬ r ≤ si.val)).card = r := by
      have hbij : (Finset.univ.filter (fun si : Fin (2 * q) => ¬ r ≤ si.val)).card =
          (Finset.range r).card := by
        refine Finset.card_bij (fun si _ => si.val) ?_ ?_ ?_
        · intro si hsi; simp only [Finset.mem_filter, Finset.mem_range] at hsi ⊢; omega
        · intro a _ b _ h; exact Fin.ext h
        · intro x hx; simp only [Finset.mem_range] at hx
          exact ⟨⟨x, by omega⟩, by simp; omega, rfl⟩
      rw [hbij, Finset.card_range]
    rw [hc1, hc2]
  -- Swap sums from `(bi, si), (bj, sj)` to `bi, bj, si, sj`.
  have hswap :
      ∑ a : Fin m × Fin (2 * q), ∑ b : Fin m × Fin (2 * q),
        (if ((eL a).val : ℤ) - ((eL b).val : ℤ) = k then h a.1 * (1 - h b.1) else 0) =
      ∑ bi : Fin m, ∑ bj : Fin m, ∑ si : Fin (2 * q), ∑ sj : Fin (2 * q),
        (if ((eL (bi, si)).val : ℤ) - ((eL (bj, sj)).val : ℤ) = k then h bi * (1 - h bj) else 0) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro bi _
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [hswap]
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  change ((2 * q - r : ℕ) : ℝ) * stepCorr h d + (r : ℝ) * stepCorr h (d + 1) ≤ U * (m * q : ℝ)
  have hbound : ∀ d' : ℤ, stepCorr h d' ≤ (m : ℝ) / 2 * U := by
    intro d'
    by_cases hsmall : -(m : ℤ) < d' ∧ d' < m
    · have h1 := hU d' hsmall.1 hsmall.2
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have h2 : stepCorr h d' = ((m : ℝ) / 2) * ((2 / (m : ℝ)) * stepCorr h d') := by
        field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    · have hbig : (m : ℤ) ≤ |d'| := by
        rcases le_or_gt (m : ℤ) d' with h1 | h1
        · exact h1.trans (le_abs_self d')
        · have h2 : d' ≤ -(m : ℤ) := by omega
          have : (m : ℤ) ≤ -d' := by omega
          exact this.trans (neg_le_abs d')
      rw [stepCorr_zero_of_large h d' hbig]
      positivity
  have hb1 := hbound d
  have hb2 := hbound (d + 1)
  have hsum_coeff : ((2 * q - r : ℕ) : ℝ) + (r : ℝ) = 2 * (q : ℝ) := by
    have : (2 * q - r) + r = 2 * q := Nat.sub_add_cancel hr_lt.le
    exact_mod_cast this
  calc ((2 * q - r : ℕ) : ℝ) * stepCorr h d + (r : ℝ) * stepCorr h (d + 1)
      ≤ ((2 * q - r : ℕ) : ℝ) * ((m : ℝ) / 2 * U) + (r : ℝ) * ((m : ℝ) / 2 * U) := by gcongr
    _ = (((2 * q - r : ℕ) : ℝ) + (r : ℝ)) * ((m : ℝ) / 2 * U) := by ring
    _ = (2 * (q : ℝ)) * ((m : ℝ) / 2 * U) := by rw [hsum_coeff]
    _ = U * (m * q : ℝ) := by ring

/-- For any `k ≠ 0` with `|k| < L`, the index pairs `(i, j)` with `i - j = k` split into
two pairwise coordinate-disjoint layers `P_even` and `P_odd`. -/
lemma overlap_layer_decomp {L : ℕ} (k : ℤ) (hk : k ≠ 0) :
    let P : Finset (Fin L × Fin L) :=
      Finset.univ.filter (fun e : Fin L × Fin L => (e.1.val : ℤ) - (e.2.val : ℤ) = k)
    let r : ℕ := k.natAbs
    let Pe : Finset (Fin L × Fin L) := P.filter (fun e => (min e.1.val e.2.val / r) % 2 = 0)
    let Po : Finset (Fin L × Fin L) := P.filter (fun e => (min e.1.val e.2.val / r) % 2 = 1)
    Disjoint Pe Po ∧ Pe ∪ Po = P ∧ PairDisjoint Pe ∧ PairDisjoint Po := by
  intro P r Pe Po
  have hr_pos : 0 < r := Int.natAbs_pos.mpr hk
  have hpair_disj : ∀ b : ℕ, PairDisjoint (P.filter (fun e => (min e.1.val e.2.val / r) % 2 = b)) := by
    intro b
    refine ⟨?_, ?_⟩
    · intro e he
      have hP := (Finset.mem_filter.mp he).1
      have hsub := (Finset.mem_filter.mp hP).2
      intro heq; rw [heq, sub_self] at hsub; exact hk hsub.symm
    · intro e₁ he₁ e₂ he₂ hne
      have hP1 := (Finset.mem_filter.mp he₁).1
      have hP2 := (Finset.mem_filter.mp he₂).1
      have hsub1 := (Finset.mem_filter.mp hP1).2
      have hsub2 := (Finset.mem_filter.mp hP2).2
      have hb1 := (Finset.mem_filter.mp he₁).2
      have hb2 := (Finset.mem_filter.mp he₂).2
      have h11 : e₁.1 ≠ e₂.1 := by
        intro h
        apply hne
        ext
        · exact congrArg Fin.val h
        · have hv := congrArg Fin.val h; omega
      have h22 : e₁.2 ≠ e₂.2 := by
        intro h
        apply hne
        ext
        · have hv := congrArg Fin.val h; omega
        · exact congrArg Fin.val h
      have h12 : e₁.1 ≠ e₂.2 := by
        intro h
        have hv := congrArg Fin.val h
        by_cases hkpos : 0 < k
        · have hkr : k = (r : ℤ) := by omega
          have hm1 : min e₁.1.val e₁.2.val = e₁.2.val := by omega
          have hm2 : min e₂.1.val e₂.2.val = e₂.2.val := by omega
          rw [hm1] at hb1; rw [hm2] at hb2
          have hstep : e₂.2.val = e₁.2.val + r := by omega
          rw [hstep, Nat.add_div_right _ hr_pos] at hb2
          omega
        · have hkr : k = -(r : ℤ) := by omega
          have hm1 : min e₁.1.val e₁.2.val = e₁.1.val := by omega
          have hm2 : min e₂.1.val e₂.2.val = e₂.1.val := by omega
          rw [hm1] at hb1; rw [hm2] at hb2
          have hstep : e₁.1.val = e₂.1.val + r := by omega
          rw [hstep, Nat.add_div_right _ hr_pos] at hb1
          omega
      have h21 : e₁.2 ≠ e₂.1 := by
        intro h
        have hv := congrArg Fin.val h
        by_cases hkpos : 0 < k
        · have hkr : k = (r : ℤ) := by omega
          have hm1 : min e₁.1.val e₁.2.val = e₁.2.val := by omega
          have hm2 : min e₂.1.val e₂.2.val = e₂.2.val := by omega
          rw [hm1] at hb1; rw [hm2] at hb2
          have hstep : e₁.2.val = e₂.2.val + r := by omega
          rw [hstep, Nat.add_div_right _ hr_pos] at hb1
          omega
        · have hkr : k = -(r : ℤ) := by omega
          have hm1 : min e₁.1.val e₁.2.val = e₁.1.val := by omega
          have hm2 : min e₂.1.val e₂.2.val = e₂.1.val := by omega
          rw [hm1] at hb1; rw [hm2] at hb2
          have hstep : e₂.1.val = e₁.1.val + r := by omega
          rw [hstep, Nat.add_div_right _ hr_pos] at hb2
          omega
      exact ⟨h11, h12, h21, h22⟩
  refine ⟨?_, ?_, hpair_disj 0, hpair_disj 1⟩
  · rw [Finset.disjoint_left]
    intro e h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    omega
  · ext e
    simp only [Pe, Po, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have := Nat.mod_two_eq_zero_or_one (min e.1.val e.2.val / r)
      rcases this with h0 | h1
      · exact Or.inl ⟨h, h0⟩
      · exact Or.inr ⟨h, h1⟩

/-- Main probabilistic existence theorem for multiples `N = m * q`:
for any `ε ∈ (0, 1]`, once `(8 * N + 2) * exp(-ε^2 * N) < 1`, we have
`M N ≤ (U + 6 * ε) * N`. -/
private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α}
    {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg hf).trans (add_le_add le_rfl ih)

lemma M_mul_le_of_step {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (h : Fin m → ℝ) (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1)
    (hsum : ∑ i : Fin m, h i = (m : ℝ) / 2)
    (U : ℝ) (hU0 : 0 ≤ U)
    (hU : ∀ d : ℤ, -(m : ℤ) < d → d < m → (2 / (m : ℝ)) * stepCorr h d ≤ U)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsmall : (8 * (m * q : ℝ) + 2) * Real.exp (-(ε ^ 2) * (m * q : ℝ)) < 1) :
    (M (m * q) : ℝ) ≤ (U + 6 * ε) * (m * q : ℝ) := by
  set N := m * q
  set L := m * (2 * q)
  have hL_eq : L = 2 * N := by dsimp [L, N]; ring
  have h2q_pos : 0 < 2 * q := by omega
  let p : Fin L → ℝ := fun idx =>
    h ⟨idx.val / (2 * q), Nat.div_lt_of_lt_mul (by have hi := idx.isLt; dsimp [L] at hi; linarith)⟩
  have hp : ∀ idx, 0 ≤ p idx ∧ p idx ≤ 1 := fun idx => hh _
  -- Exact sum of `p` is `N`.
  have hp_sum : ∑ idx : Fin L, p idx = (N : ℝ) := by
    let eL : Fin m × Fin (2 * q) ≃ Fin L :=
      { toFun := fun ⟨bi, si⟩ => ⟨bi.val * (2 * q) + si.val, by
          have h1 : bi.val + 1 ≤ m := bi.isLt
          have h2 : si.val < 2 * q := si.isLt
          dsimp [L]
          nlinarith⟩
        invFun := fun idx =>
          (⟨idx.val / (2 * q), Nat.div_lt_of_lt_mul (by have hi := idx.isLt; dsimp [L] at hi; linarith)⟩,
           ⟨idx.val % (2 * q), Nat.mod_lt _ h2q_pos⟩)
        left_inv := fun ⟨bi, si⟩ => by
          ext
          · dsimp; rw [mul_comm, Nat.mul_add_div h2q_pos, Nat.div_eq_of_lt si.isLt, add_zero]
          · dsimp; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt si.isLt]
        right_inv := fun idx => by
          ext; dsimp; linarith [Nat.div_add_mod idx.val (2 * q)] }
    rw [← Equiv.sum_comp eL, Fintype.sum_prod_type]
    have h1 : ∀ bi : Fin m, ∑ si : Fin (2 * q), p (eL (bi, si)) = (2 * q : ℝ) * h bi := by
      intro bi
      have hconst : ∀ si : Fin (2 * q), p (eL (bi, si)) = h bi := by
        intro si; dsimp [p, eL]; congr 1; ext; dsimp
        rw [mul_comm, Nat.mul_add_div h2q_pos, Nat.div_eq_of_lt si.isLt, add_zero]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    simp_rw [h1, ← Finset.mul_sum, hsum]
    dsimp [N]; push_cast; ring
  -- Define bad events.
  let BadCardHi : Finset (Fin L → Bool) :=
    Finset.univ.filter (fun ω => ε * L < (1 : ℝ) * ∑ i : Fin L, ((if ω i then (1 : ℝ) else 0) - p i))
  let BadCardLo : Finset (Fin L → Bool) :=
    Finset.univ.filter (fun ω => ε * L < (-1 : ℝ) * ∑ i : Fin L, ((if ω i then (1 : ℝ) else 0) - p i))
  let Kset : Finset ℤ := (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).erase 0
  let Pset (k : ℤ) : Finset (Fin L × Fin L) :=
    Finset.univ.filter (fun e : Fin L × Fin L => (e.1.val : ℤ) - (e.2.val : ℤ) = k)
  let Pe (k : ℤ) : Finset (Fin L × Fin L) :=
    (Pset k).filter (fun e => (min e.1.val e.2.val / k.natAbs) % 2 = 0)
  let Po (k : ℤ) : Finset (Fin L × Fin L) :=
    (Pset k).filter (fun e => (min e.1.val e.2.val / k.natAbs) % 2 = 1)
  let BadE (k : ℤ) : Finset (Fin L → Bool) :=
    Finset.univ.filter (fun ω => ε * L < ∑ e ∈ Pe k,
      ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) - p e.1 * (1 - p e.2)))
  let BadO (k : ℤ) : Finset (Fin L → Bool) :=
    Finset.univ.filter (fun ω => ε * L < ∑ e ∈ Po k,
      ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) - p e.1 * (1 - p e.2)))
  let BadAll : Finset (Fin L → Bool) :=
    BadCardHi ∪ BadCardLo ∪ Kset.biUnion (fun k => BadE k ∪ BadO k)
  have hP_card_le : ∀ k : ℤ, ((Pset k).card : ℝ) ≤ L := by
    intro k
    have hnat : (Pset k).card ≤ L := by
      have hinj : (Pset k).card ≤ (Finset.univ : Finset (Fin L)).card := by
        refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) ?_
        intro a ha b hb hfst
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        ext
        · exact congrArg Fin.val hfst
        · have hv := congrArg Fin.val hfst; omega
      simpa using hinj
    exact_mod_cast hnat
  have hexp_eq : Real.exp (-(ε ^ 2 / 2) * L) = Real.exp (-(ε ^ 2) * (N : ℝ)) := by
    congr 1; rw [hL_eq]; push_cast; ring
  have hBadAll_lt : ∑ ω ∈ BadAll, bernWeight p ω < 1 := by
    have h1 : ∑ ω ∈ BadAll, bernWeight p ω ≤
        (∑ ω ∈ BadCardHi, bernWeight p ω) + (∑ ω ∈ BadCardLo, bernWeight p ω) +
        ∑ k ∈ Kset, ((∑ ω ∈ BadE k, bernWeight p ω) + (∑ ω ∈ BadO k, bernWeight p ω)) := by
      have hnn : ∀ ω, 0 ≤ bernWeight p ω := bernWeight_nonneg hp
      calc
        ∑ ω ∈ BadAll, bernWeight p ω
          ≤ (∑ ω ∈ BadCardHi ∪ BadCardLo, bernWeight p ω) +
            ∑ ω ∈ Kset.biUnion (fun k => BadE k ∪ BadO k), bernWeight p ω :=
            sum_union_le_of_nonneg hnn
        _ ≤ (∑ ω ∈ BadCardHi, bernWeight p ω) + (∑ ω ∈ BadCardLo, bernWeight p ω) +
            ∑ k ∈ Kset, ∑ ω ∈ BadE k ∪ BadO k, bernWeight p ω := by
            gcongr
            · exact sum_union_le_of_nonneg hnn
            · exact sum_biUnion_le_of_nonneg hnn
        _ ≤ _ := by
            gcongr with k _
            exact sum_union_le_of_nonneg hnn
    have hHi : ∑ ω ∈ BadCardHi, bernWeight p ω ≤ Real.exp (-(ε ^ 2) * (N : ℝ)) := by
      rw [← hexp_eq]
      exact tail_singleton_sum_le hp hε0 hε1 1 (by norm_num)
    have hLo : ∑ ω ∈ BadCardLo, bernWeight p ω ≤ Real.exp (-(ε ^ 2) * (N : ℝ)) := by
      rw [← hexp_eq]
      exact tail_singleton_sum_le hp hε0 hε1 (-1) (by norm_num)
    have hK_each : ∀ k ∈ Kset,
        (∑ ω ∈ BadE k, bernWeight p ω) + (∑ ω ∈ BadO k, bernWeight p ω) ≤
        2 * Real.exp (-(ε ^ 2) * (N : ℝ)) := by
      intro k hk
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      have hdec := overlap_layer_decomp (L := L) k hk0
      have hPe_le : ((Pe k).card : ℝ) ≤ L :=
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans (hP_card_le k)
      have hPo_le : ((Po k).card : ℝ) ≤ L :=
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans (hP_card_le k)
      have hE := tail_pair_sum_le hp (Pe k) hdec.2.2.1 hε0 hε1 hPe_le
      have hO := tail_pair_sum_le hp (Po k) hdec.2.2.2 hε0 hε1 hPo_le
      rw [hexp_eq] at hE hO
      linarith
    have hK_card : (Kset.card : ℝ) ≤ 4 * (N : ℝ) := by
      have hnat : Kset.card ≤ 4 * N := by
        calc Kset.card ≤ (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).card := Finset.card_erase_le
          _ ≤ 4 * N := by rw [Int.card_Icc, hL_eq]; omega
      exact_mod_cast hnat
    have hK_sum : ∑ k ∈ Kset, ((∑ ω ∈ BadE k, bernWeight p ω) + (∑ ω ∈ BadO k, bernWeight p ω)) ≤
        8 * (N : ℝ) * Real.exp (-(ε ^ 2) * (N : ℝ)) := by
      calc
        ∑ k ∈ Kset, ((∑ ω ∈ BadE k, bernWeight p ω) + (∑ ω ∈ BadO k, bernWeight p ω))
          ≤ ∑ _k ∈ Kset, (2 * Real.exp (-(ε ^ 2) * (N : ℝ))) := Finset.sum_le_sum hK_each
        _ = (Kset.card : ℝ) * (2 * Real.exp (-(ε ^ 2) * (N : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * (N : ℝ)) * (2 * Real.exp (-(ε ^ 2) * (N : ℝ))) := by
            gcongr
        _ = 8 * (N : ℝ) * Real.exp (-(ε ^ 2) * (N : ℝ)) := by ring
    have htot : ∑ ω ∈ BadAll, bernWeight p ω ≤
        (8 * (N : ℝ) + 2) * Real.exp (-(ε ^ 2) * (N : ℝ)) := by linarith
    exact htot.trans_lt (by simpa [N] using hsmall)
  -- Therefore there exists a good assignment `ω ∉ BadAll`.
  have hexists : ∃ ω : Fin L → Bool, ω ∉ BadAll := by
    by_contra hall
    push Not at hall
    have hBad_univ : BadAll = Finset.univ := by
      ext ω; simp [hall ω]
    rw [hBad_univ, sum_bernWeight] at hBadAll_lt
    linarith
  rcases hexists with ⟨ω, hω⟩
  -- Build partition `A0, B0` of `Icc 1 (2N)` from `ω`.
  let A0 : Finset ℤ := (Finset.univ.filter (fun i : Fin L => ω i = true)).image (fun i => (i.val : ℤ) + 1)
  let B0 : Finset ℤ := (Finset.univ.filter (fun i : Fin L => ω i = false)).image (fun i => (i.val : ℤ) + 1)
  have hdisj0 : Disjoint A0 B0 := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A0, B0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    rcases hxA with ⟨i, hi, rfl⟩
    rcases hxB with ⟨j, hj, hji⟩
    have heq : i = j := Fin.ext (by omega)
    rw [heq] at hi; rw [hi] at hj; cases hj
  have hunion0 : A0 ∪ B0 = Finset.Icc (1 : ℤ) (2 * N) := by
    ext x
    simp only [A0, B0, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_Icc]
    constructor
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> (have hi : i.val < 2 * N := hL_eq ▸ i.isLt; omega)
    · intro hx
      let idx : Fin L := ⟨(x - 1).toNat, by rw [hL_eq]; omega⟩
      have hval : (idx.val : ℤ) + 1 = x := by dsimp [idx]; omega
      cases hωi : ω idx
      · right; exact ⟨idx, hωi, hval⟩
      · left; exact ⟨idx, hωi, hval⟩
  have hA0_card : (A0.card : ℝ) = ∑ i : Fin L, (if ω i then (1 : ℝ) else 0) := by
    have hinj : Set.InjOn (fun i : Fin L => (i.val : ℤ) + 1)
        (Finset.univ.filter (fun i : Fin L => ω i = true)) := by
      intro i _ j _ h; dsimp at h; exact Fin.ext (by omega)
    rw [Finset.card_image_of_injOn hinj]
    simp [Finset.sum_boole]
  -- Extract cardinality deviation bound from `ω ∉ BadCardHi ∪ BadCardLo`.
  have hnotHi : ω ∉ BadCardHi := fun h => hω (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hnotLo : ω ∉ BadCardLo := fun h => hω (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  simp only [BadCardHi, BadCardLo, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotHi hnotLo
  rw [Finset.sum_sub_distrib, ← hA0_card, hp_sum] at hnotHi hnotLo
  set t : ℕ := Nat.floor (ε * L)
  have ht_le : (t : ℝ) ≤ ε * L := Nat.floor_le (by positivity)
  have hdiff_nat : A0.card ≤ N + t ∧ N ≤ A0.card + t := by
    have h1 : (A0.card : ℝ) - N ≤ ε * L := by linarith
    have h2 : (N : ℝ) - A0.card ≤ ε * L := by linarith
    constructor
    · by_cases hle : A0.card ≤ N
      · omega
      · have : ((A0.card - N : ℕ) : ℝ) ≤ ε * L := by
          rw [Nat.cast_sub (by omega)]; exact h1
        have hfl : A0.card - N ≤ t := Nat.le_floor this
        omega
    · by_cases hle : N ≤ A0.card
      · omega
      · have : ((N - A0.card : ℕ) : ℝ) ≤ ε * L := by
          rw [Nat.cast_sub (by omega)]; exact h2
        have hfl : N - A0.card ≤ t := Nat.le_floor this
        omega
  -- Rebalance `A0, B0` to `A', B'`.
  obtain ⟨A', B', hdisj', hunion', hcard', hover'⟩ :=
    rebalance_partition A0 B0 hdisj0 hunion0 hdiff_nat
  -- Bound `Overlap A0 B0 k` for every `k : ℤ`.
  have hover0 : ∀ k : ℤ, (Overlap A0 B0 k : ℝ) ≤ U * (N : ℝ) + 4 * ε * (N : ℝ) := by
    intro k
    by_cases hk0 : k = 0
    · rw [hk0, overlap_eq_zero_of_disjoint A0 B0 hdisj0]
      simp; positivity
    · by_cases hkK : k ∈ Kset
      · -- Express `Overlap A0 B0 k` as the sum of indicators over `Pset k`.
        have hO_eq : (Overlap A0 B0 k : ℝ) =
            ∑ e ∈ Pset k, (if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) := by
          have hcard_eq : Overlap A0 B0 k =
              ((Pset k).filter (fun e => ω e.1 = true ∧ ω e.2 = false)).card := by
            unfold Overlap
            refine (Finset.card_bij
              (fun (e : Fin L × Fin L) _ => ((e.1.val : ℤ) + 1, (e.2.val : ℤ) + 1))
              ?_ ?_ ?_).symm
            · intro e he
              simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and] at he
              rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
              refine ⟨⟨?_, ?_⟩, by dsimp; omega⟩
              · simp only [A0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨e.1, he.2.1, rfl⟩
              · simp only [B0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨e.2, he.2.2, rfl⟩
            · intro e₁ _ e₂ _ hEq
              simp only [Prod.mk.injEq] at hEq
              exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
            · intro q hq
              rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hq
              rcases hq with ⟨⟨hqA, hqB⟩, hqsub⟩
              simp only [A0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hqA
              simp only [B0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hqB
              rcases hqA with ⟨i, hi, hq1⟩
              rcases hqB with ⟨j, hj, hq2⟩
              refine ⟨(i, j), ?_, ?_⟩
              · simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨by omega, hi, hj⟩
              · exact Prod.ext hq1 hq2
          rw [hcard_eq]
          simp [Finset.sum_boole]
        -- Combine the even and odd layers using `ω ∉ BadE k` and `ω ∉ BadO k`.
        have hnotE : ω ∉ BadE k := fun h =>
          hω (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hkK, Finset.mem_union_left _ h⟩))
        have hnotO : ω ∉ BadO k := fun h =>
          hω (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hkK, Finset.mem_union_right _ h⟩))
        simp only [BadE, BadO, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotE hnotO
        have hdec := overlap_layer_decomp (L := L) k hk0
        dsimp only at hdec
        have hP_dev : ∑ e ∈ Pset k,
            ((if ω e.1 = true ∧ ω e.2 = false then (1 : ℝ) else 0) - p e.1 * (1 - p e.2)) ≤
            2 * ε * L := by
          have hunionP : Pe k ∪ Po k = Pset k := hdec.2.1
          have hdisjP : Disjoint (Pe k) (Po k) := hdec.1
          rw [← hunionP, Finset.sum_union hdisjP]
          linarith
        rw [Finset.sum_sub_distrib, ← hO_eq] at hP_dev
        -- Relate `∑ e ∈ Pset k, p e.1 * (1 - p e.2)` to `block_expected_overlap_le`.
        have hExp_eq : ∑ e ∈ Pset k, p e.1 * (1 - p e.2) =
            ∑ i : Fin L, ∑ j : Fin L,
              if (i.val : ℤ) - (j.val : ℤ) = k then p i * (1 - p j) else 0 := by
          rw [← Fintype.sum_prod_type']
          simp only [Pset, Finset.sum_filter]
        have hExp_le : ∑ e ∈ Pset k, p e.1 * (1 - p e.2) ≤ U * (N : ℝ) := by
          rw [hExp_eq]
          simpa [N, L, p] using block_expected_overlap_le hm hq h U hU0 hU k
        have h2eps : 2 * ε * (L : ℝ) = 4 * ε * (N : ℝ) := by
          rw [hL_eq]; push_cast; ring
        linarith
      · -- `|k| ≥ L`, so `Overlap A0 B0 k = 0`.
        have hzero : Overlap A0 B0 k = 0 := by
          unfold Overlap
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro q hq hsub
          rw [Finset.product_eq_sprod, Finset.mem_product] at hq
          rcases hq with ⟨hq1, hq2⟩
          have h1 : q.1 ∈ Finset.Icc (1 : ℤ) (2 * N) := by
            rw [← hunion0]; exact Finset.mem_union_left _ hq1
          have h2 : q.2 ∈ Finset.Icc (1 : ℤ) (2 * N) := by
            rw [← hunion0]; exact Finset.mem_union_right _ hq2
          simp only [Finset.mem_Icc] at h1 h2
          simp only [Kset, Finset.mem_erase, Finset.mem_Icc] at hkK
          rw [hL_eq] at hkK
          omega
        rw [hzero]; simp; positivity
  -- Combine with rebalancing bound.
  have hMax : (MaxOverlap A' B' : ℝ) ≤ (U + 6 * ε) * (N : ℝ) := by
    have hnat : MaxOverlap A' B' ≤ Nat.floor ((U + 6 * ε) * (N : ℝ)) := by
      apply maxOverlap_le_of_forall
      intro k
      apply Nat.le_floor
      have h1 : (Overlap A' B' k : ℝ) ≤ (Overlap A0 B0 k : ℝ) + t := by
        exact_mod_cast hover' k
      have h2 := hover0 k
      have h3 : (t : ℝ) ≤ 2 * ε * (N : ℝ) := by
        calc (t : ℝ) ≤ ε * L := ht_le
          _ = 2 * ε * (N : ℝ) := by rw [hL_eq]; push_cast; ring
      linarith
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))
  simpa [N] using (Nat.cast_le.mpr (M_le_of_partition A' B' hdisj' hunion' hcard')).trans hMax

/-- General Step-Function Reduction Theorem: any balanced step function `h : Fin m → [0, 1]`
whose normalized discrete cross-correlation is at most `U` on all shifts `|d| < m` yields
`atTop.limsup MinOverlapQuotient ≤ U`. -/
theorem minOverlap_limsup_le_of_step {m : ℕ} (hm : 0 < m)
    (h : Fin m → ℝ) (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1)
    (hsum : ∑ i : Fin m, h i = (m : ℝ) / 2)
    (U : ℝ) (hU0 : 0 ≤ U)
    (hU : ∀ d : ℤ, -(m : ℤ) < d → d < m → (2 / (m : ℝ)) * stepCorr h d ≤ U) :
    atTop.limsup MinOverlapQuotient ≤ U := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop MinOverlapQuotient := by
    refine Filter.isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) (fun n => ?_)
    unfold MinOverlapQuotient
    positivity
  apply Filter.limsup_le_of_le hcob
  let ε : ℝ := min 1 (δ / 12)
  have hε0 : 0 < ε := lt_min one_pos (by linarith)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have h6ε : 6 * ε ≤ δ / 2 := by
    have : ε ≤ δ / 12 := min_le_right _ _
    linarith
  -- Choose `N0` large enough for both the Chernoff union bound and the padding error.
  let B1 : ℕ := Nat.ceil (4 * (m : ℝ) / δ) + 1
  let B2 : ℕ := Nat.ceil (44 / ε ^ 4) + m + 1
  let N0 : ℕ := max B1 (max B2 (2 * m))
  rw [Filter.eventually_atTop]
  refine ⟨N0, fun n hn => ?_⟩
  have hn_pos : 0 < n := by
    have : 2 * m ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    omega
  set q : ℕ := n / m
  set r : ℕ := n % m
  have hnr : n = m * q + r := (Nat.div_add_mod n m).symm
  have hr_lt : r < m := Nat.mod_lt n hm
  have hq_pos : 0 < q := by
    have h2m : 2 * m ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have : m ≤ n := by omega
    exact Nat.div_pos this hm
  have hmq_ge : (44 : ℝ) / ε ^ 4 < (m * q : ℝ) := by
    have hB2 : B2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hmq_nat : Nat.ceil (44 / ε ^ 4) + 1 ≤ m * q := by omega
    have hceil : 44 / ε ^ 4 ≤ (Nat.ceil (44 / ε ^ 4) : ℝ) := Nat.le_ceil _
    have hcast : ((Nat.ceil (44 / ε ^ 4) : ℝ) + 1) ≤ (m * q : ℝ) := by exact_mod_cast hmq_nat
    linarith
  have hmq_ge1 : (1 : ℝ) ≤ (m * q : ℝ) := by
    have : 1 ≤ m * q := Nat.mul_pos hm hq_pos
    exact_mod_cast this
  -- Verify the elementary Chernoff condition `(8 * mq + 2) * exp(-ε^2 * mq) < 1`.
  have hsmall : (8 * (m * q : ℝ) + 2) * Real.exp (-(ε ^ 2) * (m * q : ℝ)) < 1 := by
    set x : ℝ := ε ^ 2 * (m * q : ℝ)
    have hx_pos : 0 < x := by positivity
    have hexp_half : x / 2 ≤ Real.exp (x / 2) := by
      have := Real.add_one_le_exp (x / 2)
      linarith
    have hexp_sq : x ^ 2 / 4 ≤ Real.exp x := by
      have h1 : (x / 2) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 := by
        nlinarith [hx_pos, hexp_half]
      have h2 : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
        rw [sq, ← Real.exp_add]
        congr 1; ring
      linarith
    have hnum_lt : 8 * (m * q : ℝ) + 2 < x ^ 2 / 4 := by
      have hε4_pos : 0 < ε ^ 4 := by positivity
      have h44 : 44 < ε ^ 4 * (m * q : ℝ) := by
        have := (div_lt_iff₀ hε4_pos).mp hmq_ge
        linarith
      have hmq2 : 44 * (m * q : ℝ) < ε ^ 4 * (m * q : ℝ) ^ 2 := by
        nlinarith [hmq_ge1, h44]
      have hx2 : x ^ 2 / 4 = ε ^ 4 * (m * q : ℝ) ^ 2 / 4 := by dsimp [x]; ring
      nlinarith [hmq_ge1, hmq2, hx2]
    have hlt_exp : 8 * (m * q : ℝ) + 2 < Real.exp x := lt_of_lt_of_le hnum_lt hexp_sq
    have hneg : -(ε ^ 2) * (m * q : ℝ) = -x := by dsimp [x]; ring
    rw [hneg, Real.exp_neg]
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    calc (8 * (m * q : ℝ) + 2) * (Real.exp x)⁻¹
        < Real.exp x * (Real.exp x)⁻¹ :=
          mul_lt_mul_of_pos_right hlt_exp (inv_pos.mpr hexp_pos)
      _ = 1 := mul_inv_cancel₀ hexp_pos.ne'
  have hMmq := M_mul_le_of_step hm hq_pos h hh hsum U hU0 hU hε0 hε1 hsmall
  have hMadd : (M n : ℝ) ≤ (M (m * q) : ℝ) + 2 * (m : ℝ) := by
    have h1 : M n ≤ M (m * q) + 2 * r := by rw [hnr]; exact M_add_le (m * q) r
    have h2 : M n ≤ M (m * q) + 2 * m := by omega
    exact_mod_cast h2
  have hmq_le_n : (m * q : ℝ) ≤ (n : ℝ) := by
    have : m * q ≤ n := by omega
    exact_mod_cast this
  have hpad : 2 * (m : ℝ) / (n : ℝ) ≤ δ / 2 := by
    have hB1 : B1 ≤ n := le_trans (le_max_left _ _) hn
    have hceil : 4 * (m : ℝ) / δ ≤ (Nat.ceil (4 * (m : ℝ) / δ) : ℝ) := Nat.le_ceil _
    have hn_ge : 4 * (m : ℝ) / δ ≤ (n : ℝ) := by
      have hcast : (Nat.ceil (4 * (m : ℝ) / δ) : ℝ) ≤ (n : ℝ) := by
        have : Nat.ceil (4 * (m : ℝ) / δ) ≤ n := by omega
        exact_mod_cast this
      linarith
    have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    rw [div_le_iff₀ hnR_pos]
    have := (div_le_iff₀ hδ).mp hn_ge
    linarith
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  unfold MinOverlapQuotient
  have hU6_nn : 0 ≤ U + 6 * ε := by positivity
  have hnum : (M n : ℝ) ≤ (U + 6 * ε) * (n : ℝ) + 2 * (m : ℝ) := by
    have h1 : (U + 6 * ε) * (m * q : ℝ) ≤ (U + 6 * ε) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hmq_le_n hU6_nn
    linarith
  calc (M n : ℝ) / (n : ℝ)
      ≤ ((U + 6 * ε) * (n : ℝ) + 2 * (m : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right hnum hnR_pos.le
    _ = U + 6 * ε + 2 * (m : ℝ) / (n : ℝ) := by
        rw [add_div, mul_div_cancel_right₀ _ hnR_pos.ne']
    _ ≤ U + δ := by linarith

end StepReduction

section WitnessVerification

/-!
## Kernel-Verified 240-Cell Integer Witness

An original 240-cell step function quantized at denominator `D = 20000` with exact
half-mass `∑ a_i = 2,400,000 = 240 * 20000 / 2`. Across all 479 shifts `|d| < 240`,
the maximum integer cross-correlation is `18284347037` (attained at `d = -91`),
giving the exact rational upper bound:
`2 * 18284347037 / (240 * 20000^2) = 18284347037 / 48000000000 = 0.38092389660416665...`
which strictly beats both Haugland (2016/2022) (`0.380926853433087`) and
AlphaEvolve (2025) (`0.380924`).
-/

def witnessM : ℕ := 240
def witnessD : ℕ := 20000
def witnessMaxNum : ℕ := 18284347037

def witnessA : List ℕ :=
  [20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000,
   20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 18607, 18254,
   19241, 20000, 18107, 15178, 10831, 7070, 5634, 10094, 13559, 10955, 9812, 12885,
   18084, 17986, 16578, 12266, 5509, 1652, 83, 0, 0, 0, 0, 0,
   2230, 10957, 15862, 15549, 18419, 20000, 20000, 20000, 20000, 13708, 8695, 15431,
   18036, 16356, 12819, 7295, 8287, 8588, 4617, 271, 1880, 4344, 2820, 3021,
   2944, 2335, 5733, 8883, 8873, 7951, 7320, 8142, 9099, 10125, 13079, 11875,
   8526, 6373, 6459, 5573, 5228, 6147, 9051, 9056, 7517, 6383, 8093, 7705,
   6463, 5828, 4685, 3591, 2019, 0, 0, 1227, 483, 0, 0, 0,
   954, 803, 0, 403, 451, 421, 4701, 2893, 8035, 11892, 226, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 1328, 7274, 7818, 7424, 3098, 0, 1072, 2370, 6463,
   7705, 8093, 6383, 7517, 9056, 9051, 6147, 4648, 6153, 6459, 6373, 8088,
   12312, 13079, 10125, 9099, 8142, 7320, 7951, 8873, 8883, 5733, 2335, 2944,
   3021, 2820, 4344, 1880, 271, 4617, 8588, 8287, 7295, 12819, 16356, 18036,
   15431, 8695, 13708, 20000, 20000, 20000, 20000, 18419, 15549, 15862, 10957, 2230,
   0, 0, 0, 0, 0, 83, 1652, 5509, 12266, 16578, 17986, 18084,
   12885, 9812, 10955, 13559, 10094, 5634, 7070, 10830, 15178, 18107, 20000, 19241,
   18254, 18607, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000,
   20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000]

def witnessB : List ℕ := witnessA.map (fun x => witnessD - x)

/-- Tail-recursive list dot product. -/
def dotListAcc : List ℕ → List ℕ → ℕ → ℕ
  | x :: xs, y :: ys, acc => dotListAcc xs ys (acc + x * y)
  | _, _, acc => acc

/-- Check `dotListAcc (xs.drop k) ys 0 ≤ bound` for all `k` in one linear pass of tails. -/
def checkPosShifts : List ℕ → List ℕ → ℕ → Bool
  | [], _, _ => true
  | xs@(_ :: xs'), ys, bound =>
    decide (dotListAcc xs ys 0 ≤ bound) && checkPosShifts xs' ys bound

lemma dotListAcc_eq (xs ys : List ℕ) (acc : ℕ) :
    dotListAcc xs ys acc = acc + ∑ i ∈ Finset.range (min xs.length ys.length),
      xs.getD i 0 * ys.getD i 0 := by
  induction xs generalizing ys acc with
  | nil => simp [dotListAcc]
  | cons x xs ih =>
    cases ys with
    | nil => simp [dotListAcc]
    | cons y ys =>
      simp only [dotListAcc, List.length_cons, Nat.succ_min_succ, Finset.sum_range_succ']
      rw [ih ys (acc + x * y)]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      ring

lemma dotListAcc_comm (xs ys : List ℕ) :
    dotListAcc xs ys 0 = dotListAcc ys xs 0 := by
  rw [dotListAcc_eq, dotListAcc_eq, Nat.min_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact Nat.mul_comm _ _

lemma checkPosShifts_sound (xs ys : List ℕ) (bound : ℕ)
    (h : checkPosShifts xs ys bound = true) :
    ∀ k : ℕ, dotListAcc (xs.drop k) ys 0 ≤ bound := by
  induction xs with
  | nil => intro k; simp [dotListAcc]
  | cons x xs' ih =>
    intro k
    simp only [checkPosShifts, Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero => exact h.1
    | succ k' => exact ih h.2 k'

set_option maxRecDepth 8192 in
lemma witnessA_length : witnessA.length = witnessM := by decide
set_option maxRecDepth 8192 in
lemma witnessB_length : witnessB.length = witnessM := by decide
set_option maxRecDepth 8192 in
lemma witnessA_sum : witnessA.sum = 2400000 := by decide
set_option maxRecDepth 8192 in
lemma witnessA_le_D : witnessA.all (fun x => decide (x ≤ witnessD)) = true := by decide
set_option maxRecDepth 8192 in
lemma witness_pos_shifts_ok : checkPosShifts witnessA witnessB witnessMaxNum = true := by decide
set_option maxRecDepth 8192 in
lemma witness_neg_shifts_ok : checkPosShifts witnessB witnessA witnessMaxNum = true := by decide

/-- Normalized step function `h : Fin 240 → ℝ` from `witnessA`. -/
noncomputable def witnessH (i : Fin witnessM) : ℝ :=
  (witnessA.getD i.val 0 : ℝ) / (witnessD : ℝ)

lemma witnessH_bounds (i : Fin witnessM) : 0 ≤ witnessH i ∧ witnessH i ≤ 1 := by
  have hmem : witnessA.getD i.val 0 ∈ witnessA := by
    have hi : i.val < witnessA.length := by rw [witnessA_length]; exact i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hle : witnessA.getD i.val 0 ≤ witnessD := by
    have hall := List.all_eq_true.mp witnessA_le_D _ hmem
    exact of_decide_eq_true hall
  constructor
  · unfold witnessH; positivity
  · unfold witnessH
    have hD : (0 : ℝ) < witnessD := by norm_num [witnessD]
    rw [div_le_one hD]
    exact_mod_cast hle

lemma witnessH_sum : ∑ i : Fin witnessM, witnessH i = (witnessM : ℝ) / 2 := by
  unfold witnessH
  rw [← Finset.sum_div]
  have hnat : ∑ i : Fin witnessM, witnessA.getD i.val 0 = witnessA.sum := by
    have h1 : ∑ i : Fin witnessM, witnessA.getD i.val 0 =
        ∑ i ∈ Finset.range witnessA.length, witnessA.getD i 0 := by
      rw [witnessA_length, Fin.sum_univ_eq_sum_range (fun n => witnessA.getD n 0)]
    rw [h1]
    clear h1
    induction witnessA with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
        List.getD_cons_succ, List.sum_cons]
      omega
  have hcast : ∑ i : Fin witnessM, (witnessA.getD i.val 0 : ℝ) = (witnessA.sum : ℝ) := by
    exact_mod_cast hnat
  rw [hcast, witnessA_sum]
  norm_num [witnessM, witnessD]

lemma witness_stepCorr_le (d : ℤ) (hd1 : -(witnessM : ℤ) < d) (hd2 : d < witnessM) :
    (2 / (witnessM : ℝ)) * stepCorr witnessH d ≤ (18284347037 : ℝ) / 48000000000 := by
  have hD_pos : (0 : ℝ) < witnessD := by norm_num [witnessD]
  have hB_getD : ∀ j : Fin witnessM,
      1 - witnessH j = (witnessB.getD j.val 0 : ℝ) / (witnessD : ℝ) := by
    intro j
    have hj : j.val < witnessA.length := by rw [witnessA_length]; exact j.isLt
    have hle : witnessA.getD j.val 0 ≤ witnessD := by
      have hmem : witnessA.getD j.val 0 ∈ witnessA := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      exact of_decide_eq_true (List.all_eq_true.mp witnessA_le_D _ hmem)
    have hBval : witnessB.getD j.val 0 = witnessD - witnessA.getD j.val 0 := by
      have hjB : j.val < witnessB.length := by rw [witnessB_length]; exact j.isLt
      rw [List.getD_eq_getElem _ _ hjB, List.getD_eq_getElem _ _ hj]
      simp [witnessB]
    rw [hBval, Nat.cast_sub hle]
    unfold witnessH
    field_simp
  -- Relate `stepCorr witnessH d` to a natural-number sum bounded by `witnessMaxNum`.
  have hcorr_nat :
      stepCorr witnessH d =
      ((∑ i : Fin witnessM, ∑ j : Fin witnessM,
          if (i.val : ℤ) - (j.val : ℤ) = d then
            witnessA.getD i.val 0 * witnessB.getD j.val 0
          else 0 : ℕ) : ℝ) / ((witnessD : ℝ) ^ 2) := by
    unfold stepCorr
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro j _
    split_ifs
    · rw [hB_getD j]
      unfold witnessH
      ring
    · simp
  have hnat_le :
      (∑ i : Fin witnessM, ∑ j : Fin witnessM,
          if (i.val : ℤ) - (j.val : ℤ) = d then
            witnessA.getD i.val 0 * witnessB.getD j.val 0
          else 0) ≤ witnessMaxNum := by
    by_cases hd0 : 0 ≤ d
    · set k : ℕ := d.toNat
      have hk_eq : (k : ℤ) = d := Int.toNat_of_nonneg hd0
      have hk_lt : k < witnessM := by omega
      have hsum_eq :
          (∑ i : Fin witnessM, ∑ j : Fin witnessM,
              if (i.val : ℤ) - (j.val : ℤ) = d then
                witnessA.getD i.val 0 * witnessB.getD j.val 0
              else 0) = dotListAcc (witnessA.drop k) witnessB 0 := by
        rw [dotListAcc_eq, zero_add]
        have hlen : min (witnessA.drop k).length witnessB.length = witnessM - k := by
          rw [List.length_drop, witnessA_length, witnessB_length]
          exact Nat.min_eq_left (Nat.sub_le _ _)
        rw [hlen]
        -- Swap sums to outer `j`, inner `i`.
        rw [Finset.sum_comm]
        have hinner : ∀ j : Fin witnessM,
            (∑ i : Fin witnessM,
              if (i.val : ℤ) - (j.val : ℤ) = d then
                witnessA.getD i.val 0 * witnessB.getD j.val 0
              else 0) =
            if j.val < witnessM - k then
              witnessA.getD (j.val + k) 0 * witnessB.getD j.val 0
            else 0 := by
          intro j
          by_cases hj : j.val < witnessM - k
          · simp only [hj, ↓reduceIte]
            let i0 : Fin witnessM := ⟨j.val + k, by omega⟩
            rw [Finset.sum_eq_single i0]
            · simp [i0, ← hk_eq]
            · intro i _ hne
              split_ifs with hc
              · exfalso; apply hne; ext; dsimp [i0]; omega
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hj, ↓reduceIte]
            apply Finset.sum_eq_zero; intro i _
            split_ifs with hc
            · exfalso; have := i.isLt; omega
            · rfl
        simp_rw [hinner]
        rw [Fin.sum_univ_eq_sum_range (fun j => if j < witnessM - k then
            witnessA.getD (j + k) 0 * witnessB.getD j 0 else 0)]
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range witnessM).filter (fun j => j < witnessM - k) =
            Finset.range (witnessM - k) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j < witnessM - k := Finset.mem_range.mp hj
        have hdrop : (witnessA.drop k).getD j 0 = witnessA.getD (j + k) 0 := by
          have h1 : j < (witnessA.drop k).length := by
            rw [List.length_drop, witnessA_length]; omega
          have h2 : k + j < witnessA.length := by rw [witnessA_length]; omega
          rw [List.getD_eq_getElem _ _ h1, List.getElem_drop,
            List.getD_eq_getElem _ _ (by omega)]
          simp only [Nat.add_comm k j]
        rw [hdrop]
      rw [hsum_eq]
      exact checkPosShifts_sound witnessA witnessB witnessMaxNum witness_pos_shifts_ok k
    · set k : ℕ := (-d).toNat
      have hk_eq : (k : ℤ) = -d := Int.toNat_of_nonneg (by omega)
      have hk_lt : k < witnessM := by omega
      have hsum_eq :
          (∑ i : Fin witnessM, ∑ j : Fin witnessM,
              if (i.val : ℤ) - (j.val : ℤ) = d then
                witnessA.getD i.val 0 * witnessB.getD j.val 0
              else 0) = dotListAcc (witnessB.drop k) witnessA 0 := by
        rw [dotListAcc_comm, dotListAcc_eq, zero_add]
        have hlen : min witnessA.length (witnessB.drop k).length = witnessM - k := by
          rw [List.length_drop, witnessA_length, witnessB_length]
          exact Nat.min_eq_right (Nat.sub_le _ _)
        rw [hlen]
        have hinner : ∀ i : Fin witnessM,
            (∑ j : Fin witnessM,
              if (i.val : ℤ) - (j.val : ℤ) = d then
                witnessA.getD i.val 0 * witnessB.getD j.val 0
              else 0) =
            if i.val < witnessM - k then
              witnessA.getD i.val 0 * witnessB.getD (i.val + k) 0
            else 0 := by
          intro i
          by_cases hi : i.val < witnessM - k
          · simp only [hi, ↓reduceIte]
            let j0 : Fin witnessM := ⟨i.val + k, by omega⟩
            rw [Finset.sum_eq_single j0]
            · simp [j0]; omega
            · intro j _ hne
              split_ifs with hc
              · exfalso; apply hne; ext; dsimp [j0]; omega
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hi, ↓reduceIte]
            apply Finset.sum_eq_zero; intro j _
            split_ifs with hc
            · exfalso; have := j.isLt; omega
            · rfl
        simp_rw [hinner]
        rw [Fin.sum_univ_eq_sum_range (fun i => if i < witnessM - k then
            witnessA.getD i 0 * witnessB.getD (i + k) 0 else 0)]
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range witnessM).filter (fun i => i < witnessM - k) =
            Finset.range (witnessM - k) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i < witnessM - k := Finset.mem_range.mp hi
        have hdrop : (witnessB.drop k).getD i 0 = witnessB.getD (i + k) 0 := by
          have h1 : i < (witnessB.drop k).length := by
            rw [List.length_drop, witnessB_length]; omega
          have h2 : k + i < witnessB.length := by rw [witnessB_length]; omega
          rw [List.getD_eq_getElem _ _ h1, List.getElem_drop,
            List.getD_eq_getElem _ _ (by omega)]
          simp only [Nat.add_comm k i]
        rw [hdrop]
      rw [hsum_eq]
      exact checkPosShifts_sound witnessB witnessA witnessMaxNum witness_neg_shifts_ok k
  rw [hcorr_nat]
  have hnat_R :
      ((∑ i : Fin witnessM, ∑ j : Fin witnessM,
          if (i.val : ℤ) - (j.val : ℤ) = d then
            witnessA.getD i.val 0 * witnessB.getD j.val 0
          else 0 : ℕ) : ℝ) ≤ (witnessMaxNum : ℝ) := by
    exact_mod_cast hnat_le
  calc
    (2 / (witnessM : ℝ)) *
      (((∑ i : Fin witnessM, ∑ j : Fin witnessM,
          if (i.val : ℤ) - (j.val : ℤ) = d then
            witnessA.getD i.val 0 * witnessB.getD j.val 0
          else 0 : ℕ) : ℝ) / ((witnessD : ℝ) ^ 2))
      ≤ (2 / (witnessM : ℝ)) * ((witnessMaxNum : ℝ) / ((witnessD : ℝ) ^ 2)) := by
        gcongr
    _ = (18284347037 : ℝ) / 48000000000 := by
        norm_num [witnessM, witnessD, witnessMaxNum]

end WitnessVerification

/-- Exact rational constant certified by our 240-cell step function:
`18284347037 / 48000000000 = 0.38092389660416665...`. -/
noncomputable def erdos_36.variants.upper.answer : ℝ := 18284347037 / 48000000000

/-- Exact certified upper bound on the minimum overlap constant:
`limsup_{N → ∞} M(N) / N ≤ 18284347037 / 48000000000 < 0.380924`. -/
theorem erdos_36_upper_exact :
    atTop.limsup MinOverlapQuotient ≤ 18284347037 / 48000000000 :=
  minOverlap_limsup_le_of_step
    (by decide : 0 < witnessM)
    witnessH
    witnessH_bounds
    witnessH_sum
    (18284347037 / 48000000000)
    (by norm_num)
    witness_stepCorr_le

/-- Verbatim open research target `erdos_36.variants.upper` from
`FormalConjectures/ErdosProblems/36.lean`: improves upon Haugland (2016/2022)
`0.380926853433087` (and AlphaEvolve 2025 `0.380924`). -/
theorem erdos_36.variants.upper :
    ∃ c < (0.380926853433087 : ℝ),
      atTop.limsup MinOverlapQuotient ≤ c ∧ c = erdos_36.variants.upper.answer := by
  refine ⟨erdos_36.variants.upper.answer, ?_, erdos_36_upper_exact, rfl⟩
  unfold erdos_36.variants.upper.answer
  norm_num

theorem minimum_overlap.variants.upper.haugland_2022 :
    atTop.limsup MinOverlapQuotient ≤ 0.380926853433087 :=
  erdos_36_upper_exact.trans (by norm_num)

theorem minimum_overlap.variants.upper.haugland_1996 :
    atTop.limsup MinOverlapQuotient ≤ 0.38200298812318988 :=
  erdos_36_upper_exact.trans (by norm_num)

theorem minimum_overlap.variants.upper.MRS_1956 :
    atTop.limsup MinOverlapQuotient ≤ 2 / 5 :=
  erdos_36_upper_exact.trans (by norm_num)

theorem minimum_overlap.variants.upper.erdos_1955 :
    atTop.limsup MinOverlapQuotient ≤ 1 / 2 :=
  erdos_36_upper_exact.trans (by norm_num)


/-!
## Stage-2: Unconditional Exact Limit `Erdos36.erdos_36`

Following the dyadic integer series of Adam Henriksson (`Erdos-36-minimum-overlap.pdf`,
PR #5732, Theorem 1 equation (1)), we define the finite combinatorial minima `H (m)` on
balanced integer grid profiles `A_m = {a ∈ {0, ..., m}^{2m} : ∑ a_i = m^2}`, define
`erdos_36.answer := 1 - ∑' r, (8 * H (2^r) - H (2^(r+1))) / 8^(r+1)`, and prove
`Erdos36.erdos_36 : atTop.Tendsto MinOverlapQuotient (𝓝 erdos_36.answer)` unconditionally.

The upper bound `limsup MinOverlapQuotient ≤ erdos_36.answer` applies Stage-1's
`minOverlap_limsup_le_of_step` to each minimizing grid profile `a ∈ A_{2^r}`.
The lower bound `erdos_36.answer ≤ M(n) / n` for every `n ≥ 1` uses a completely
elementary integer blow-up (`q = 2^k / n`) and exact binary padding (`rem = 2^k % n`)
into `A_{2^k}`, avoiding Fourier analysis and measure theory altogether.
-/

section ExactLimit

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

lemma gridCorr_zero_of_outside (m : ℕ) (a : Fin (2 * m) → ℕ) {d : ℤ}
    (hd : ¬ (-(2 * (m : ℤ)) ≤ d ∧ d ≤ 2 * (m : ℤ))) :
    gridCorr m a d = 0 := by
  unfold gridCorr
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro j _
  split_ifs with h
  · exfalso
    have hi : (i.val : ℤ) < 2 * (m : ℤ) := by exact_mod_cast i.isLt
    have hj : (j.val : ℤ) < 2 * (m : ℤ) := by exact_mod_cast j.isLt
    omega
  · rfl

lemma gridCorr_le_maxGridCorr (m : ℕ) (a : Fin (2 * m) → ℕ) (d : ℤ) :
    gridCorr m a d ≤ maxGridCorr m a := by
  by_cases hd : -(2 * (m : ℤ)) ≤ d ∧ d ≤ 2 * (m : ℤ)
  · exact Finset.le_sup (f := gridCorr m a) (Finset.mem_Icc.mpr hd)
  · rw [gridCorr_zero_of_outside m a hd]
    exact Nat.zero_le _

lemma maxGridCorr_le_of_forall (m : ℕ) (a : Fin (2 * m) → ℕ) (C : ℕ)
    (h : ∀ d : ℤ, gridCorr m a d ≤ C) :
    maxGridCorr m a ≤ C :=
  Finset.sup_le fun d _ => h d

lemma exists_balancedGrid (m : ℕ) : ∃ a : Fin (2 * m) → ℕ, IsBalancedGrid m a := by
  refine ⟨fun i => if i.val < m then m else 0, ?_, ?_⟩
  · intro i; dsimp only; split_ifs <;> omega
  · have hsum : (∑ i : Fin (2 * m), if i.val < m then m else 0) =
        ∑ i ∈ Finset.range (2 * m), if i < m then m else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then m else 0)]
    rw [hsum, show 2 * m = m + m by omega, Finset.sum_range_add]
    have h1 : (∑ i ∈ Finset.range m, if i < m then m else 0) = m * m := by
      calc
        (∑ i ∈ Finset.range m, if i < m then m else 0)
            = ∑ _i ∈ Finset.range m, m := by
              refine Finset.sum_congr rfl fun i hi => ?_
              simp only [Finset.mem_range.mp hi, ↓reduceIte]
        _ = m * m := by simp
    have h2 : (∑ i ∈ Finset.range m, if m + i < m then m else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      have : ¬ (m + i < m) := by omega
      simp only [this, ↓reduceIte]
    rw [h1, h2, add_zero]

lemma exists_H_attained (m : ℕ) :
    ∃ a : Fin (2 * m) → ℕ, IsBalancedGrid m a ∧ maxGridCorr m a = H m := by
  obtain ⟨a0, ha0⟩ := exists_balancedGrid m
  exact Nat.sInf_mem (s := {k : ℕ | ∃ (a : Fin (2 * m) → ℕ), IsBalancedGrid m a ∧ maxGridCorr m a = k})
    ⟨maxGridCorr m a0, a0, ha0, rfl⟩

lemma H_le_of_balancedGrid {m : ℕ} {a : Fin (2 * m) → ℕ} (ha : IsBalancedGrid m a) :
    H m ≤ maxGridCorr m a :=
  Nat.sInf_le ⟨a, ha, rfl⟩

lemma H_one : H 1 = 1 := by
  apply le_antisymm
  · let a0 : Fin (2 * 1) → ℕ := fun i => if i.val = 0 then 1 else 0
    have ha0 : IsBalancedGrid 1 a0 := by
      constructor
      · intro i; fin_cases i <;> decide
      · decide
    have hmax : maxGridCorr 1 a0 = 1 := by decide
    exact (H_le_of_balancedGrid ha0).trans_eq hmax
  · obtain ⟨a, ⟨hle, hsum⟩, hmax⟩ := exists_H_attained 1
    rw [← hmax]
    have hsum2 : a 0 + a 1 = 1 := by
      simpa [Fin.sum_univ_two] using hsum
    have h0le : a 0 ≤ 1 := hle 0
    have h1le : a 1 ≤ 1 := hle 1
    by_cases h0 : a 0 = 1
    · have h1 : a 1 = 0 := by omega
      have hcorr : gridCorr 1 a (-1) = 1 := by
        unfold gridCorr
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [h0, h1]
      exact hcorr.symm.trans_le (gridCorr_le_maxGridCorr 1 a (-1))
    · have h0' : a 0 = 0 := by omega
      have h1 : a 1 = 1 := by omega
      have hcorr : gridCorr 1 a 1 = 1 := by
        unfold gridCorr
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [h0', h1]
      exact hcorr.symm.trans_le (gridCorr_le_maxGridCorr 1 a 1)

/-- Reindexing a sum over `Fin (2 * k)` into pairs `(2 * u, 2 * u + 1)`. -/
lemma sum_fin_two_mul {k : ℕ} (f : Fin (2 * k) → ℕ) :
    ∑ i : Fin (2 * k), f i =
      ∑ u : Fin k, (f ⟨2 * u.val, by omega⟩ + f ⟨2 * u.val + 1, by omega⟩) := by
  have heq : ∑ i : Fin (2 * k), f i =
      (Finset.univ.filter (fun i : Fin (2 * k) => i.val % 2 = 0)).sum f +
      (Finset.univ.filter (fun i : Fin (2 * k) => i.val % 2 ≠ 0)).sum f := by
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * k) => i.val % 2 = 0) f).symm
  rw [heq, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_bij (fun i _ => ⟨i.val / 2, by omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h => by
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hv : i₁.val / 2 = i₂.val / 2 := congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun u _ => ⟨⟨2 * u.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩)
      (fun i hi => by
        have h1 := (Finset.mem_filter.mp hi).2
        congr 1; exact Fin.ext (by dsimp only; omega))
  · refine Finset.sum_bij (fun i _ => ⟨i.val / 2, by omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h => by
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hv : i₁.val / 2 = i₂.val / 2 := congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun u _ => ⟨⟨2 * u.val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩)
      (fun i hi => by
        have h1 := (Finset.mem_filter.mp hi).2
        congr 1; exact Fin.ext (by dsimp only; omega))

/-- Dyadic refinement inequality: `H (2 * m) ≤ 8 * H m`. -/
lemma H_two_mul_le (m : ℕ) : H (2 * m) ≤ 8 * H m := by
  obtain ⟨a, ⟨hle, hsum⟩, hmax⟩ := exists_H_attained m
  let a' : Fin (2 * (2 * m)) → ℕ := fun i => 2 * a ⟨i.val / 2, by omega⟩
  have ha' : IsBalancedGrid (2 * m) a' := by
    constructor
    · intro i
      have := hle ⟨i.val / 2, by omega⟩
      simp only [a']; omega
    · rw [sum_fin_two_mul]
      have hterm : ∀ u : Fin (2 * m),
          a' ⟨2 * u.val, by omega⟩ + a' ⟨2 * u.val + 1, by omega⟩ = 4 * a u := by
        intro u
        have h1 : (2 * u.val) / 2 = u.val := by omega
        have h2 : (2 * u.val + 1) / 2 = u.val := by omega
        simp only [a']
        have e1 : (⟨(2 * u.val) / 2, by omega⟩ : Fin (2 * m)) = u := Fin.ext h1
        have e2 : (⟨(2 * u.val + 1) / 2, by omega⟩ : Fin (2 * m)) = u := Fin.ext h2
        rw [e1, e2]; omega
      simp_rw [hterm, ← Finset.mul_sum, hsum]
      ring
  refine (H_le_of_balancedGrid ha').trans ?_
  refine maxGridCorr_le_of_forall (2 * m) a' (8 * H m) fun d => ?_
  unfold gridCorr
  rw [sum_fin_two_mul]
  have hinner : ∀ u : Fin (2 * m),
      (∑ j : Fin (2 * (2 * m)),
          if ((2 * u.val : ℕ) : ℤ) - (j.val : ℤ) = d then
            a' ⟨2 * u.val, by omega⟩ * (2 * m - a' j) else 0) +
      (∑ j : Fin (2 * (2 * m)),
          if ((2 * u.val + 1 : ℕ) : ℤ) - (j.val : ℤ) = d then
            a' ⟨2 * u.val + 1, by omega⟩ * (2 * m - a' j) else 0) =
      ∑ v : Fin (2 * m),
        ((if 2 * ((u.val : ℤ) - (v.val : ℤ)) = d then 4 * (a u * (m - a v)) else 0) +
         (if 2 * ((u.val : ℤ) - (v.val : ℤ)) - 1 = d then 4 * (a u * (m - a v)) else 0) +
         (if 2 * ((u.val : ℤ) - (v.val : ℤ)) + 1 = d then 4 * (a u * (m - a v)) else 0) +
         (if 2 * ((u.val : ℤ) - (v.val : ℤ)) = d then 4 * (a u * (m - a v)) else 0)) := by
    intro u
    rw [sum_fin_two_mul (k := 2 * m), sum_fin_two_mul (k := 2 * m), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have eu0 : (⟨(2 * u.val) / 2, by omega⟩ : Fin (2 * m)) = u := Fin.ext (by dsimp only; omega)
    have eu1 : (⟨(2 * u.val + 1) / 2, by omega⟩ : Fin (2 * m)) = u := Fin.ext (by dsimp only; omega)
    have ev0 : (⟨(2 * v.val) / 2, by omega⟩ : Fin (2 * m)) = v := Fin.ext (by dsimp only; omega)
    have ev1 : (⟨(2 * v.val + 1) / 2, by omega⟩ : Fin (2 * m)) = v := Fin.ext (by dsimp only; omega)
    have hmul : 2 * a u * (2 * m - 2 * a v) = 4 * (a u * (m - a v)) := by
      have hv := hle v
      have : 2 * m - 2 * a v = 2 * (m - a v) := by omega
      rw [this]; ring
    simp only [a', eu0, eu1, ev0, ev1, hmul]
    have c1 : (((2 * u.val : ℕ) : ℤ) - ((2 * v.val : ℕ) : ℤ) = d) ↔
        (2 * ((u.val : ℤ) - (v.val : ℤ)) = d) := by push_cast; constructor <;> intro h <;> omega
    have c2 : (((2 * u.val : ℕ) : ℤ) - ((2 * v.val + 1 : ℕ) : ℤ) = d) ↔
        (2 * ((u.val : ℤ) - (v.val : ℤ)) - 1 = d) := by push_cast; constructor <;> intro h <;> omega
    have c3 : (((2 * u.val + 1 : ℕ) : ℤ) - ((2 * v.val : ℕ) : ℤ) = d) ↔
        (2 * ((u.val : ℤ) - (v.val : ℤ)) + 1 = d) := by push_cast; constructor <;> intro h <;> omega
    have c4 : (((2 * u.val + 1 : ℕ) : ℤ) - ((2 * v.val + 1 : ℕ) : ℤ) = d) ↔
        (2 * ((u.val : ℤ) - (v.val : ℤ)) = d) := by push_cast; constructor <;> intro h <;> omega
    simp only [c1, c2, c3, c4]
    omega
  simp_rw [hinner]
  rcases Int.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- Even case `d = k + k = 2 * k`
    have hstep : ∀ u v : Fin (2 * m),
        (if 2 * ((u.val : ℤ) - (v.val : ℤ)) = d then 4 * (a u * (m - a v)) else 0) +
        (if 2 * ((u.val : ℤ) - (v.val : ℤ)) - 1 = d then 4 * (a u * (m - a v)) else 0) +
        (if 2 * ((u.val : ℤ) - (v.val : ℤ)) + 1 = d then 4 * (a u * (m - a v)) else 0) +
        (if 2 * ((u.val : ℤ) - (v.val : ℤ)) = d then 4 * (a u * (m - a v)) else 0) =
        8 * (if (u.val : ℤ) - (v.val : ℤ) = k then a u * (m - a v) else 0) := by
      intro u v
      have hne1 : ¬ (2 * ((u.val : ℤ) - (v.val : ℤ)) - 1 = d) := by omega
      have hne2 : ¬ (2 * ((u.val : ℤ) - (v.val : ℤ)) + 1 = d) := by omega
      have heq : (2 * ((u.val : ℤ) - (v.val : ℤ)) = d) ↔ ((u.val : ℤ) - (v.val : ℤ) = k) := by
        constructor <;> intro h <;> omega
      simp only [hne1, hne2, heq, ↓reduceIte]
      split_ifs <;> omega
    simp_rw [hstep, ← Finset.mul_sum]
    have hle_k : gridCorr m a k ≤ H m := hmax ▸ gridCorr_le_maxGridCorr m a k
    exact Nat.mul_le_mul_left 8 hle_k
  · -- Odd case `d = 2 * k + 1`
    have hstep : ∀ u v : Fin (2 * m),
        (if 2 * ((u.val : ℤ) - (v.val : ℤ)) = d then 4 * (a u * (m - a v)) else 0) +
        (if 2 * ((u.val : ℤ) - (v.val : ℤ)) - 1 = d then 4 * (a u * (m - a v)) else 0) +
        (if 2 * ((u.val : ℤ) - (v.val : ℤ)) + 1 = d then 4 * (a u * (m - a v)) else 0) +
        (if 2 * ((u.val : ℤ) - (v.val : ℤ)) = d then 4 * (a u * (m - a v)) else 0) =
        4 * (if (u.val : ℤ) - (v.val : ℤ) = k + 1 then a u * (m - a v) else 0) +
        4 * (if (u.val : ℤ) - (v.val : ℤ) = k then a u * (m - a v) else 0) := by
      intro u v
      have hne0 : ¬ (2 * ((u.val : ℤ) - (v.val : ℤ)) = d) := by omega
      have heq1 : (2 * ((u.val : ℤ) - (v.val : ℤ)) - 1 = d) ↔ ((u.val : ℤ) - (v.val : ℤ) = k + 1) := by
        constructor <;> intro h <;> omega
      have heq2 : (2 * ((u.val : ℤ) - (v.val : ℤ)) + 1 = d) ↔ ((u.val : ℤ) - (v.val : ℤ) = k) := by
        constructor <;> intro h <;> omega
      simp only [hne0, ↓reduceIte]
      simp only [heq1, heq2]
      split_ifs <;> omega
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hle1 : gridCorr m a (k + 1) ≤ H m := hmax ▸ gridCorr_le_maxGridCorr m a (k + 1)
    have hle2 : gridCorr m a k ≤ H m := hmax ▸ gridCorr_le_maxGridCorr m a k
    unfold gridCorr at hle1 hle2
    omega

/-- Normalized dyadic sequence `H(2^r) / 8^r`. -/
noncomputable def Hdyadic (r : ℕ) : ℝ :=
  (H (2 ^ r) : ℝ) / (8 : ℝ) ^ r

lemma Hdyadic_zero : Hdyadic 0 = 1 := by
  simp [Hdyadic, H_one]

lemma Hdyadic_nonneg (r : ℕ) : 0 ≤ Hdyadic r := by
  unfold Hdyadic
  positivity

lemma H_dyadic_step (r : ℕ) : H (2 ^ (r + 1)) ≤ 8 * H (2 ^ r) := by
  rw [pow_succ']
  exact H_two_mul_le (2 ^ r)

lemma Hdyadic_antitone : Antitone Hdyadic := by
  refine antitone_nat_of_succ_le fun r => ?_
  unfold Hdyadic
  have hle : (H (2 ^ (r + 1)) : ℝ) ≤ 8 * (H (2 ^ r) : ℝ) := by exact_mod_cast H_dyadic_step r
  have h8 : (0 : ℝ) < (8 : ℝ) ^ r := by positivity
  rw [pow_succ' (8 : ℝ) r, div_le_div_iff₀ (by positivity) h8]
  nlinarith

/-- The exact dyadic integer-coefficient series for the Erdős minimum overlap constant
(Adam Henriksson, `Erdos-36-minimum-overlap.pdf`, Theorem 1, eq. (1)):
`c = 1 - ∑_{r=1}^∞ (8 H(2^{r-1}) - H(2^r)) / 8^r`. -/
noncomputable def erdos_36.answer : ℝ :=
  1 - ∑' r : ℕ, ((8 * H (2 ^ r) - H (2 ^ (r + 1)) : ℕ) : ℝ) / ((8 : ℕ) : ℝ) ^ (r + 1)

lemma erdos_36_answer_eq_iInf : erdos_36.answer = ⨅ r : ℕ, Hdyadic r := by
  set c := ⨅ r : ℕ, Hdyadic r
  have hbdd : BddBelow (Set.range Hdyadic) := ⟨0, Set.forall_mem_range.mpr Hdyadic_nonneg⟩
  have htend : atTop.Tendsto Hdyadic (𝓝 c) := tendsto_atTop_ciInf Hdyadic_antitone hbdd
  let f : ℕ → ℝ := fun r => ((8 * H (2 ^ r) - H (2 ^ (r + 1)) : ℕ) : ℝ) / (8 : ℝ) ^ (r + 1)
  have hf_eq : ∀ r : ℕ, f r = Hdyadic r - Hdyadic (r + 1) := by
    intro r
    have hsub : ((8 * H (2 ^ r) - H (2 ^ (r + 1)) : ℕ) : ℝ) =
        8 * (H (2 ^ r) : ℝ) - (H (2 ^ (r + 1)) : ℝ) := by
      rw [Nat.cast_sub (H_dyadic_step r)]
      push_cast
      rfl
    simp only [f, Hdyadic, hsub]
    rw [pow_succ' (8 : ℝ) r]
    field_simp
  have hpart : ∀ N : ℕ, ∑ r ∈ Finset.range N, f r = 1 - Hdyadic N := by
    intro N
    induction N with
    | zero => simp [Hdyadic_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hf_eq N]
      ring
  have hf_nonneg : ∀ r : ℕ, 0 ≤ f r := fun r => by
    simp only [f]
    positivity
  have hlim : atTop.Tendsto (fun N => ∑ r ∈ Finset.range N, f r) (𝓝 (1 - c)) := by
    simp_rw [hpart]
    exact tendsto_const_nhds.sub htend
  have hhasSum : HasSum f (1 - c) := (hasSum_iff_tendsto_nat_of_nonneg hf_nonneg (1 - c)).mpr hlim
  have htsum : ∑' r : ℕ, f r = 1 - c := hhasSum.tsum_eq
  unfold erdos_36.answer
  change 1 - ∑' r : ℕ, f r = c
  rw [htsum]
  ring

lemma tendsto_Hdyadic : atTop.Tendsto Hdyadic (𝓝 erdos_36.answer) := by
  rw [erdos_36_answer_eq_iInf]
  exact tendsto_atTop_ciInf Hdyadic_antitone ⟨0, Set.forall_mem_range.mpr Hdyadic_nonneg⟩

/-- Upper bound: `limsup MinOverlapQuotient ≤ erdos_36.answer`. -/
lemma limsup_MinOverlapQuotient_le_answer :
    atTop.limsup MinOverlapQuotient ≤ erdos_36.answer := by
  rw [erdos_36_answer_eq_iInf]
  refine le_ciInf fun r => ?_
  obtain ⟨a, ⟨hle, hsum⟩, hmax⟩ := exists_H_attained (2 ^ r)
  let m : ℕ := 2 * 2 ^ r
  have hm : 0 < m := by positivity
  let h : Fin m → ℝ := fun i => (a i : ℝ) / ((2 ^ r : ℕ) : ℝ)
  have hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1 := fun i => by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      exact_mod_cast hle i
  have hsum_h : ∑ i : Fin m, h i = (m : ℝ) / 2 := by
    simp only [h, ← Finset.sum_div]
    have hsumR : (∑ i : Fin m, (a i : ℝ)) = ((2 ^ r : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) := by
      exact_mod_cast hsum
    rw [hsumR]
    have hmR : (m : ℝ) = 2 * ((2 ^ r : ℕ) : ℝ) := by simp [m]
    rw [hmR]
    field_simp
  refine minOverlap_limsup_le_of_step hm h hh hsum_h (Hdyadic r) (Hdyadic_nonneg r) ?_
  intro d _ _
  have hstep : (2 / (m : ℝ)) * stepCorr h d = (gridCorr (2 ^ r) a d : ℝ) / (8 : ℝ) ^ r := by
    have hpow : ((2 ^ r : ℕ) : ℝ) ^ 3 = (8 : ℝ) ^ r := by
      have : (2 ^ r) ^ 3 = 8 ^ r := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      exact_mod_cast this
    have h2r_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
    have hcorr_eq : stepCorr h d =
        (gridCorr (2 ^ r) a d : ℝ) / (((2 ^ r : ℕ) : ℝ) ^ 2) := by
      unfold stepCorr gridCorr
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · simp only [h]
        have hj : ((2 ^ r - a j : ℕ) : ℝ) = ((2 ^ r : ℕ) : ℝ) - (a j : ℝ) := by
          rw [Nat.cast_sub (hle j)]
        rw [hj]
        field_simp
        push_cast
        ring
      · simp
    rw [hcorr_eq]
    have hmR : (m : ℝ) = 2 * ((2 ^ r : ℕ) : ℝ) := by simp [m]
    rw [hmR, ← hpow]
    field_simp
  rw [hstep]
  unfold Hdyadic
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hle_d : gridCorr (2 ^ r) a d ≤ H (2 ^ r) := hmax ▸ gridCorr_le_maxGridCorr (2 ^ r) a d
  exact_mod_cast hle_d

/-- Elementary blow-up + binary padding bound: for any balanced partition `(A, B)` of
`{1, ..., 2n}` (`n ≥ 1`) and any `m ≥ n`, `H m ≤ m^2 * ((m / n) * MaxOverlap A B + 4 * (m % n))`. -/
lemma H_le_of_partition {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {A B : Finset ℤ} (hdisj : Disjoint A B)
    (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * n)) (hcard : A.card = B.card) :
    H m ≤ m * m * ((m / n) * MaxOverlap A B + 4 * (m % n)) := by
  classical
  set q := m / n
  set rem := m % n
  have hq_pos : 0 < q := Nat.div_pos hnm hn
  have hqm : q * n + rem = m := by
    dsimp only [q, rem]
    rw [mul_comm]
    exact Nat.div_add_mod m n
  have h2qn : 2 * q * n + 2 * rem = 2 * m := by
    have : 2 * q * n = 2 * (q * n) := by ring
    omega
  have hAcard : A.card = n := by
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Int.card_Icc] at hsum
    omega
  have hBmem : ∀ z : ℤ, 1 ≤ z → z ≤ 2 * (n : ℤ) → z ∉ A → z ∈ B := by
    intro z hz1 hz2 hnotA
    have hz : z ∈ A ∪ B := hunion ▸ Finset.mem_Icc.mpr ⟨hz1, hz2⟩
    exact (Finset.mem_union.mp hz).resolve_left hnotA
  let a : Fin (2 * m) → ℕ := fun i =>
    if i.val < 2 * q * n then
      if (((i.val / q : ℕ) + 1 : ℤ) ∈ A) then m else 0
    else if i.val < 2 * q * n + rem then m else 0
  have ha_le : ∀ i, a i ≤ m := fun i => by
    simp only [a]; split_ifs <;> omega
  have ha_sum : ∑ i : Fin (2 * m), a i = m * m := by
    have hsplit : (∑ i : Fin (2 * m), a i) =
        ∑ i ∈ Finset.range (2 * m),
          if i < 2 * q * n then
            if (((i / q : ℕ) + 1 : ℤ) ∈ A) then m else 0
          else if i < 2 * q * n + rem then m else 0 := by
      simp only [a]
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        if i < 2 * q * n then
          if (((i / q : ℕ) + 1 : ℤ) ∈ A) then m else 0
        else if i < 2 * q * n + rem then m else 0)]
    rw [hsplit, show 2 * m = 2 * q * n + (rem + rem) by omega, Finset.sum_range_add,
      Finset.sum_range_add]
    have hpart1 : (∑ i ∈ Finset.range (2 * q * n),
        if i < 2 * q * n then
          if (((i / q : ℕ) + 1 : ℤ) ∈ A) then m else 0
        else if i < 2 * q * n + rem then m else 0) = q * n * m := by
      have h1 : (∑ i ∈ Finset.range (2 * q * n),
          if i < 2 * q * n then
            if (((i / q : ℕ) + 1 : ℤ) ∈ A) then m else 0
          else if i < 2 * q * n + rem then m else 0) =
          ∑ i ∈ Finset.range (2 * q * n), if (((i / q : ℕ) + 1 : ℤ) ∈ A) then m else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_range.mp hi, ↓reduceIte]
      rw [h1]
      have hgroup : (∑ i ∈ Finset.range (2 * q * n),
          if (((i / q : ℕ) + 1 : ℤ) ∈ A) then m else 0) =
          ∑ u ∈ Finset.range (2 * n), ∑ _r ∈ Finset.range q,
            if (((u : ℤ) + 1) ∈ A) then m else 0 := by
        rw [show 2 * q * n = (2 * n) * q by ring]
        clear h1 hsplit
        induction (2 * n) with
        | zero => simp
        | succ k ih =>
          rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
          congr 1
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr' : r < q := Finset.mem_range.mp hr
          have hdiv : (k * q + r) / q = k := by
            rw [Nat.add_div_of_dvd_right (dvd_mul_left q k), Nat.mul_div_cancel _ hq_pos,
              Nat.div_eq_of_lt hr', add_zero]
          rw [hdiv]
      rw [hgroup]
      have hinner : ∀ u ∈ Finset.range (2 * n),
          (∑ _r ∈ Finset.range q, if (((u : ℤ) + 1) ∈ A) then m else 0) =
          if (((u : ℤ) + 1) ∈ A) then q * m else 0 := by
        intro u _; split_ifs <;> simp
      rw [Finset.sum_congr rfl hinner]
      have hcard_filter : ((Finset.range (2 * n)).filter (fun u : ℕ => (((u : ℤ) + 1) ∈ A))).card = A.card := by
        refine Finset.card_bij (fun (u : ℕ) _ => ((u : ℤ) + 1))
          (fun u hu => (Finset.mem_filter.mp hu).2)
          (fun u₁ _ u₂ _ h => by omega)
          (fun z hz => ?_)
        have hzI : z ∈ Finset.Icc (1 : ℤ) (2 * n) := hunion ▸ Finset.mem_union_left B hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_Icc.mp hzI
        refine ⟨(z - 1).toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
        have : (((z - 1).toNat : ℤ) + 1) = z := by omega
        rw [this]; exact hz
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        hcard_filter, hAcard]
      ring
    have hpart2 : (∑ i ∈ Finset.range rem,
        if 2 * q * n + i < 2 * q * n then
          if ((((2 * q * n + i) / q : ℕ) + 1 : ℤ) ∈ A) then m else 0
        else if 2 * q * n + i < 2 * q * n + rem then m else 0) = rem * m := by
      calc
        (∑ i ∈ Finset.range rem,
            if 2 * q * n + i < 2 * q * n then
              if ((((2 * q * n + i) / q : ℕ) + 1 : ℤ) ∈ A) then m else 0
            else if 2 * q * n + i < 2 * q * n + rem then m else 0)
            = ∑ _i ∈ Finset.range rem, m := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi' := Finset.mem_range.mp hi
              have h1 : ¬ (2 * q * n + i < 2 * q * n) := by omega
              have h2 : 2 * q * n + i < 2 * q * n + rem := by omega
              simp only [h1, h2, ↓reduceIte]
        _ = rem * m := by simp
    have hpart3 : (∑ i ∈ Finset.range rem,
        if 2 * q * n + (rem + i) < 2 * q * n then
          if ((((2 * q * n + (rem + i)) / q : ℕ) + 1 : ℤ) ∈ A) then m else 0
        else if 2 * q * n + (rem + i) < 2 * q * n + rem then m else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      have h1 : ¬ (2 * q * n + (rem + i) < 2 * q * n) := by omega
      have h2 : ¬ (2 * q * n + (rem + i) < 2 * q * n + rem) := by omega
      simp only [h1, h2, ↓reduceIte]
    rw [hpart1, hpart2, hpart3, add_zero]
    calc
      q * n * m + rem * m = (q * n + rem) * m := by ring
      _ = m * m := by rw [hqm]
  have ha_bal : IsBalancedGrid m a := ⟨ha_le, ha_sum⟩
  refine (H_le_of_balancedGrid ha_bal).trans ?_
  refine maxGridCorr_le_of_forall m a _ fun d => ?_
  unfold gridCorr
  -- Bound each summand by splitting into core (`i, j < 2*q*n`) and border (`i ≥ 2*q*n ∨ j ≥ 2*q*n`)
  let S_core : Finset (Fin (2 * m) × Fin (2 * m)) :=
    Finset.univ.filter (fun p => p.1.val < 2 * q * n ∧ p.2.val < 2 * q * n ∧
      (p.1.val : ℤ) - (p.2.val : ℤ) = d ∧
      (((p.1.val / q : ℕ) + 1 : ℤ) ∈ A) ∧ (((p.2.val / q : ℕ) + 1 : ℤ) ∉ A))
  let S_bi : Finset (Fin (2 * m) × Fin (2 * m)) :=
    Finset.univ.filter (fun p => 2 * q * n ≤ p.1.val ∧ (p.1.val : ℤ) - (p.2.val : ℤ) = d)
  let S_bj : Finset (Fin (2 * m) × Fin (2 * m)) :=
    Finset.univ.filter (fun p => 2 * q * n ≤ p.2.val ∧ (p.1.val : ℤ) - (p.2.val : ℤ) = d)
  have hsum_le :
      (∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        if (i.val : ℤ) - (j.val : ℤ) = d then a i * (m - a j) else 0) ≤
      (S_core.card + S_bi.card + S_bj.card) * (m * m) := by
    rw [← Fintype.sum_prod_type']
    have hpt : ∀ p : Fin (2 * m) × Fin (2 * m),
        (if (p.1.val : ℤ) - (p.2.val : ℤ) = d then a p.1 * (m - a p.2) else 0) ≤
        (if p ∈ S_core then m * m else 0) + (if p ∈ S_bi then m * m else 0) +
        (if p ∈ S_bj then m * m else 0) := by
      intro ⟨i, j⟩
      dsimp only
      by_cases hdij : (i.val : ℤ) - (j.val : ℤ) = d
      · simp only [hdij, ↓reduceIte]
        have hterm_le : a i * (m - a j) ≤ m * m :=
          Nat.mul_le_mul (ha_le i) (Nat.sub_le m (a j))
        by_cases hi : i.val < 2 * q * n
        · by_cases hj : j.val < 2 * q * n
          · by_cases hAi : (((i.val / q : ℕ) + 1 : ℤ) ∈ A)
            · by_cases hAj : (((j.val / q : ℕ) + 1 : ℤ) ∈ A)
              · have haj : a j = m := by simp only [a, hj, hAj, ↓reduceIte]
                rw [haj, Nat.sub_self, mul_zero]; exact Nat.zero_le _
              · have hmem : (i, j) ∈ S_core :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hj, hdij, hAi, hAj⟩
                simp only [hmem, ↓reduceIte]; omega
            · have hai : a i = 0 := by simp only [a, hi, hAi, ↓reduceIte]
              rw [hai, zero_mul]; exact Nat.zero_le _
          · have hmem : (i, j) ∈ S_bj :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, hdij⟩
            simp only [hmem, ↓reduceIte]; omega
        · have hmem : (i, j) ∈ S_bi :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, hdij⟩
          simp only [hmem, ↓reduceIte]; omega
      · simp only [hdij, ↓reduceIte]; exact Nat.zero_le _
    calc
      (∑ p : Fin (2 * m) × Fin (2 * m),
          if (p.1.val : ℤ) - (p.2.val : ℤ) = d then a p.1 * (m - a p.2) else 0)
          ≤ ∑ p : Fin (2 * m) × Fin (2 * m),
              ((if p ∈ S_core then m * m else 0) + (if p ∈ S_bi then m * m else 0) +
               (if p ∈ S_bj then m * m else 0)) := Finset.sum_le_sum fun p _ => hpt p
      _ = (S_core.card + S_bi.card + S_bj.card) * (m * m) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_const, smul_eq_mul]
          ring
  -- Bound `S_core.card ≤ q * MaxOverlap A B` by partitioning on `j.val % q`
  have hcore_card : S_core.card ≤ q * MaxOverlap A B := by
    have hpart : S_core.card =
        ∑ r ∈ Finset.range q, (S_core.filter (fun p => p.2.val % q = r)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hp; exact ⟨p.2.val % q, Nat.mod_lt _ hq_pos, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [hpart]
    calc
      ∑ r ∈ Finset.range q, (S_core.filter (fun p => p.2.val % q = r)).card
          ≤ ∑ _r ∈ Finset.range q, MaxOverlap A B := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr_lt : r < q := Finset.mem_range.mp hr
            let k : ℤ := ((r : ℤ) + d) / (q : ℤ)
            have hle_ov : (S_core.filter (fun p => p.2.val % q = r)).card ≤ Overlap A B k := by
              unfold Overlap
              refine Finset.card_le_card_of_injOn
                (fun p => (((p.1.val / q : ℕ) + 1 : ℤ), ((p.2.val / q : ℕ) + 1 : ℤ)))
                (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
              · obtain ⟨hp_core, hmod⟩ := Finset.mem_filter.mp hp
                obtain ⟨_, hi, hj, hdij, hAi, hAj⟩ := Finset.mem_filter.mp hp_core
                have hj_div_lt : p.2.val / q < 2 * n := by
                  have : p.2.val < q * (2 * n) := by linarith
                  exact (Nat.div_lt_iff_lt_mul hq_pos).mpr (by linarith)
                have hBj : (((p.2.val / q : ℕ) + 1 : ℤ) ∈ B) := by
                  have hz1 : (1 : ℤ) ≤ ((p.2.val / q : ℕ) : ℤ) + 1 := by
                    linarith [Nat.cast_nonneg (α := ℤ) (p.2.val / q)]
                  have hz2 : ((p.2.val / q : ℕ) : ℤ) + 1 ≤ 2 * (n : ℤ) := by
                    exact_mod_cast hj_div_lt
                  exact hBmem _ hz1 hz2 hAj
                have hdiff : (((p.1.val / q : ℕ) + 1 : ℤ) - ((p.2.val / q : ℕ) + 1 : ℤ)) = k := by
                  have hpi : (p.1.val : ℤ) = (q : ℤ) * (p.1.val / q : ℕ) + (p.1.val % q : ℕ) := by
                    exact_mod_cast (Nat.div_add_mod p.1.val q).symm
                  have hpj : (p.2.val : ℤ) = (q : ℤ) * (p.2.val / q : ℕ) + (r : ℤ) := by
                    rw [← hmod]
                    exact_mod_cast (Nat.div_add_mod p.2.val q).symm
                  have hmod1 : (p.1.val % q : ℕ) < q := Nat.mod_lt _ hq_pos
                  have hcomb : (r : ℤ) + d =
                      (q : ℤ) * ((p.1.val / q : ℕ) - (p.2.val / q : ℕ)) + (p.1.val % q : ℕ) := by
                    linarith
                  have hdiv_eq : ((r : ℤ) + d) / (q : ℤ) =
                      ((p.1.val / q : ℕ) : ℤ) - ((p.2.val / q : ℕ) : ℤ) := by
                    rw [hcomb, Int.mul_add_ediv_left _ _ (by omega : (q : ℤ) ≠ 0),
                      Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
                  simp only [k, hdiv_eq]
                  ring
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hAi, hBj⟩, hdiff⟩
              · obtain ⟨hp₁_core, hmod₁⟩ := Finset.mem_filter.mp hp₁
                obtain ⟨hp₂_core, hmod₂⟩ := Finset.mem_filter.mp hp₂
                obtain ⟨_, _, _, hd₁, _, _⟩ := Finset.mem_filter.mp hp₁_core
                obtain ⟨_, _, _, hd₂, _, _⟩ := Finset.mem_filter.mp hp₂_core
                have hj_div : p₁.2.val / q = p₂.2.val / q := by
                  have h2 : (((p₁.2.val / q : ℕ) : ℤ) + 1) = (((p₂.2.val / q : ℕ) : ℤ) + 1) :=
                    congrArg Prod.snd heq
                  exact_mod_cast add_right_cancel h2
                have hj_eq : p₁.2.val = p₂.2.val := by
                  rw [← Nat.div_add_mod p₁.2.val q, ← Nat.div_add_mod p₂.2.val q,
                    hj_div, hmod₁, hmod₂]
                have hi_eq : p₁.1.val = p₂.1.val := by omega
                exact Prod.ext (Fin.ext hi_eq) (Fin.ext hj_eq)
            exact hle_ov.trans (le_ciSup ⟨A.card, fun x ⟨k', hk'⟩ => hk' ▸ overlap_le_card_left A B k'⟩ k)
      _ = q * MaxOverlap A B := by simp
  -- Bound `S_bi.card ≤ 2 * rem` and `S_bj.card ≤ 2 * rem`
  have hbi_card : S_bi.card ≤ 2 * rem := by
    have hle_fin : S_bi.card ≤ (Finset.univ.filter (fun i : Fin (2 * m) => 2 * q * n ≤ i.val)).card := by
      refine Finset.card_le_card_of_injOn Prod.fst
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩)
        (fun p₁ hp₁ p₂ hp₂ h => by
          have hd1 := (Finset.mem_filter.mp hp₁).2.2
          have hd2 := (Finset.mem_filter.mp hp₂).2.2
          have hi : p₁.1.val = p₂.1.val := congrArg Fin.val h
          exact Prod.ext h (Fin.ext (by omega)))
    have hcard_tail : (Finset.univ.filter (fun i : Fin (2 * m) => 2 * q * n ≤ i.val)).card = 2 * rem := by
      trans (Finset.range (2 * rem)).card
      · refine Finset.card_bij (fun i _ => i.val - 2 * q * n)
          (fun i hi => Finset.mem_range.mpr (by
            have h1 := (Finset.mem_filter.mp hi).2
            have h2 := i.isLt
            omega))
          (fun i₁ hi₁ i₂ hi₂ h => by
            have h1 := (Finset.mem_filter.mp hi₁).2
            have h2 := (Finset.mem_filter.mp hi₂).2
            exact Fin.ext (by omega))
          (fun t ht => ⟨⟨2 * q * n + t, by have := Finset.mem_range.mp ht; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            by dsimp only; omega⟩)
      · exact Finset.card_range (2 * rem)
    omega
  have hbj_card : S_bj.card ≤ 2 * rem := by
    have hle_fin : S_bj.card ≤ (Finset.univ.filter (fun j : Fin (2 * m) => 2 * q * n ≤ j.val)).card := by
      refine Finset.card_le_card_of_injOn Prod.snd
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩)
        (fun p₁ hp₁ p₂ hp₂ h => by
          have hd1 := (Finset.mem_filter.mp hp₁).2.2
          have hd2 := (Finset.mem_filter.mp hp₂).2.2
          have hj : p₁.2.val = p₂.2.val := congrArg Fin.val h
          exact Prod.ext (Fin.ext (by omega)) h)
    have hcard_tail : (Finset.univ.filter (fun j : Fin (2 * m) => 2 * q * n ≤ j.val)).card = 2 * rem := by
      trans (Finset.range (2 * rem)).card
      · refine Finset.card_bij (fun j _ => j.val - 2 * q * n)
          (fun j hj => Finset.mem_range.mpr (by
            have h1 := (Finset.mem_filter.mp hj).2
            have h2 := j.isLt
            omega))
          (fun j₁ hj₁ j₂ hj₂ h => by
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            exact Fin.ext (by omega))
          (fun t ht => ⟨⟨2 * q * n + t, by have := Finset.mem_range.mp ht; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            by dsimp only; omega⟩)
      · exact Finset.card_range (2 * rem)
    omega
  calc
    (∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        if (i.val : ℤ) - (j.val : ℤ) = d then a i * (m - a j) else 0)
        ≤ (S_core.card + S_bi.card + S_bj.card) * (m * m) := hsum_le
    _ ≤ (q * MaxOverlap A B + 4 * rem) * (m * m) := by
        exact Nat.mul_le_mul_right _ (by omega)
    _ = m * m * (q * MaxOverlap A B + 4 * rem) := by ring

/-- Lower bound for every `n ≥ 1`: `erdos_36.answer ≤ MinOverlapQuotient n`. -/
lemma answer_le_MinOverlapQuotient {n : ℕ} (hn : 0 < n) :
    erdos_36.answer ≤ MinOverlapQuotient n := by
  obtain ⟨A0, B0, hd0, hu0, hc0⟩ := exists_balanced_partition n
  have hmem : M n ∈ {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
      (_disjoint : Disjoint A B)
      (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
      (_same_card : A.card = B.card)} :=
    Nat.sInf_mem ⟨MaxOverlap A0 B0, A0, B0, hd0, hu0, hc0, rfl⟩
  rcases hmem with ⟨A, B, hdisj, hunion, hcard, hMO⟩
  have hbound : ∀ᶠ k : ℕ in atTop,
      Hdyadic k ≤ MinOverlapQuotient n + 4 * (n : ℝ) / (2 : ℝ) ^ k := by
    rw [Filter.eventually_atTop]
    refine ⟨n, fun k hk => ?_⟩
    have hnm : n ≤ 2 ^ k := hk.trans (Nat.lt_two_pow_self.le)
    have hH := H_le_of_partition hn hnm hdisj hunion hcard
    rw [hMO] at hH
    have hm_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hH_real : (H (2 ^ k) : ℝ) ≤
        ((2 ^ k : ℕ) : ℝ) ^ 2 * (((2 ^ k / n : ℕ) : ℝ) * (M n : ℝ) + 4 * ((2 ^ k % n : ℕ) : ℝ)) := by
      have h' : (H (2 ^ k) : ℝ) ≤
          ((2 ^ k : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) *
            (((2 ^ k / n : ℕ) : ℝ) * (M n : ℝ) + 4 * ((2 ^ k % n : ℕ) : ℝ)) := by
        exact_mod_cast hH
      linarith [sq ((2 ^ k : ℕ) : ℝ)]
    have hq_le : ((2 ^ k / n : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      exact_mod_cast Nat.div_mul_le_self (2 ^ k) n
    have hrem_le : ((2 ^ k % n : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.mod_lt (2 ^ k) hn).le
    have h8 : (8 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) ^ 3 := by
      have : 8 ^ k = (2 ^ k) ^ 3 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      exact_mod_cast this
    unfold Hdyadic MinOverlapQuotient
    rw [h8]
    have hstep1 : (H (2 ^ k) : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ 3 ≤
        (((2 ^ k / n : ℕ) : ℝ) * (M n : ℝ) + 4 * ((2 ^ k % n : ℕ) : ℝ)) / ((2 ^ k : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hm_pos]
      nlinarith
    have hstep2 :
        (((2 ^ k / n : ℕ) : ℝ) * (M n : ℝ) + 4 * ((2 ^ k % n : ℕ) : ℝ)) / ((2 ^ k : ℕ) : ℝ) ≤
        (((2 ^ k : ℕ) : ℝ) / (n : ℝ) * (M n : ℝ) + 4 * (n : ℝ)) / ((2 ^ k : ℕ) : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hm_pos.le
      nlinarith [Nat.cast_nonneg (α := ℝ) (M n)]
    have hstep3 :
        (((2 ^ k : ℕ) : ℝ) / (n : ℝ) * (M n : ℝ) + 4 * (n : ℝ)) / ((2 ^ k : ℕ) : ℝ) =
        (M n : ℝ) / (n : ℝ) + 4 * (n : ℝ) / (2 : ℝ) ^ k := by
      have h2k : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_cast
      rw [h2k]
      field_simp
    linarith
  have htend_rhs : atTop.Tendsto (fun k : ℕ => MinOverlapQuotient n + 4 * (n : ℝ) / (2 : ℝ) ^ k)
      (𝓝 (MinOverlapQuotient n)) := by
    have h0 : atTop.Tendsto (fun k : ℕ => (4 * (n : ℝ)) * ((1 / 2 : ℝ) ^ k)) (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (4 * (n : ℝ))
    have h0' : atTop.Tendsto (fun k : ℕ => 4 * (n : ℝ) / (2 : ℝ) ^ k) (𝓝 0) := by
      refine h0.congr fun k => ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
    simpa using tendsto_const_nhds.add h0'
  exact le_of_tendsto_of_tendsto tendsto_Hdyadic htend_rhs hbound

lemma MinOverlapQuotient_le_one (n : ℕ) : MinOverlapQuotient n ≤ 1 := by
  unfold MinOverlapQuotient
  by_cases hn : n = 0
  · simp [hn]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
    exact_mod_cast M_le_self n

/-- Lower bound on liminf: `erdos_36.answer ≤ liminf MinOverlapQuotient`. -/
lemma answer_le_liminf_MinOverlapQuotient :
    erdos_36.answer ≤ atTop.liminf MinOverlapQuotient := by
  have hcob_ge : Filter.IsCoboundedUnder (· ≥ ·) atTop MinOverlapQuotient :=
    Filter.isCoboundedUnder_ge_of_le atTop (x := (1 : ℝ)) MinOverlapQuotient_le_one
  refine Filter.le_liminf_of_le hcob_ge ?_
  rw [Filter.eventually_atTop]
  exact ⟨1, fun n hn => answer_le_MinOverlapQuotient (by omega)⟩

/-- Verbatim `Erdos36.erdos_36`: the limit of `MinOverlapQuotient` exists and equals
`erdos_36.answer = 1 - ∑_{r=1}^∞ (8 H(2^{r-1}) - H(2^r)) / 8^r`. -/
theorem erdos_36 : atTop.Tendsto MinOverlapQuotient (𝓝 erdos_36.answer) := by
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) atTop MinOverlapQuotient := by
    refine ⟨1, ?_⟩
    rw [Filter.eventually_map]
    exact Filter.Eventually.of_forall MinOverlapQuotient_le_one
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) atTop MinOverlapQuotient := by
    refine ⟨0, ?_⟩
    rw [Filter.eventually_map]
    exact Filter.Eventually.of_forall fun n => by unfold MinOverlapQuotient; positivity
  exact tendsto_of_le_liminf_of_limsup_le
    answer_le_liminf_MinOverlapQuotient
    limsup_MinOverlapQuotient_le_answer
    hbdd_le hbdd_ge

/-- The exact constant satisfies the Stage-1 certified upper bound
`erdos_36.answer ≤ 18284347037 / 48000000000 < 0.380924`. -/
theorem erdos_36_answer_le_upper :
    erdos_36.answer ≤ 18284347037 / 48000000000 := by
  have hlim : atTop.limsup MinOverlapQuotient = erdos_36.answer := erdos_36.limsup_eq
  rw [← hlim]
  exact erdos_36_upper_exact

/-- Verbatim `Erdos36.erdos_36.variants.exists`: the limit exists and is strictly `< 0.385694`. -/
theorem erdos_36.variants.exists :
    ∃ c, atTop.Tendsto MinOverlapQuotient (𝓝 c) ∧ c < 0.385694 := by
  refine ⟨erdos_36.answer, erdos_36, ?_⟩
  exact erdos_36_answer_le_upper.trans_lt (by norm_num)

end ExactLimit



end Erdos36
