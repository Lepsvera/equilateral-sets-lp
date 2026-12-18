import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Three families of aperture sizes from a common mask

One unit of a digit has L pairs of slots. A slow aperture keeps either side
of the partition of these L pairs into (L-1)/2 and (L+1)/2. Switching the
first side changes this to all or none. Switching one slot of every pair
keeps exactly L slots, independently of the digit.
-/

noncomputable section

open scoped Classical symmDiff
open Finset

namespace Equilateral.Lower

variable {I : Type} {J L : ℕ} {U : Fin J → ℕ} {u : I → Fin J → ℕ}

/-- Slots indexing the ordinary binary pairs. -/
abbrev Slot {J : ℕ} (U : Fin J → ℕ) (L : ℕ) :=
  Σ j : Fin J, Fin (U j) × Fin L × Bool

theorem card_slot (U : Fin J → ℕ) (L : ℕ) :
    Fintype.card (Slot U L) = 2 * L * ∑ j, U j := by
  simp only [Slot, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, mul_sum]
  exact sum_congr rfl (fun _ _ ↦ by ring)

structure Masks {I : Type} {J : ℕ} (U : Fin J → ℕ) (u : I → Fin J → ℕ) (L : ℕ) where
  S : I → Finset (Slot U L)
  fast : Finset (Slot U L)
  sparse : Fin J → Finset (Slot U L)
  cSlow : ℕ
  cFast : ℕ
  cSparse : Fin J → ℕ
  slow_card : ∀ i, (S i).card + 2 * (∑ j, u i j) = cSlow
  fast_card : ∀ i, (S i ∆ fast).card + 2 * L * (∑ j, u i j) = cFast
  sparse_card : ∀ i j, (S i ∆ sparse j).card +
    2 * L * (∑ k ∈ univ.filter (j < ·), u i k) = cSparse j

namespace Masks

private theorem cut {n l : ℕ} (h : l ≤ n) : ∃ B : Finset (Fin n), B.card = l := by
  obtain ⟨B, -, hB⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := l) (by simpa)
  exact ⟨B, hB⟩

private theorem count_mem {α : Type} [Fintype α] [DecidableEq α]
    (B : Finset α) :
    (∑ b, if b ∈ B then 1 else 0) = B.card := by
  rw [← card_filter, filter_mem_eq_inter, univ_inter]

private theorem count_slow (B : Finset (Fin L)) (hB : 2 * B.card + 1 = L)
    (P : Prop) [Decidable P] :
    (∑ b : Fin L, ∑ _d : Bool, if (P ↔ b ∈ B) then 1 else 0) +
        2 * (if P then 1 else 0) = L + 1 := by
  by_cases h : P
  · simp only [h, true_iff, Fintype.sum_bool, ↓reduceIte]
    simp only [sum_add_distrib, count_mem]
    omega
  · have hnot : (∑ b, if b ∉ B then 1 else 0) = L - B.card := by
      rw [← card_filter, filter_notMem_eq_sdiff, card_sdiff_of_subset (subset_univ B),
        card_univ, Fintype.card_fin]
    simp only [h, false_iff, Fintype.sum_bool, sum_add_distrib, ↓reduceIte, hnot]
    omega

private theorem mask_count (S : Finset (Slot U L)) (w : Fin J → ℕ)
    (d : Fin J → ℕ) (A : ∀ j, Finset (Fin (U j)))
    (h : ∀ j a, (∑ b : Fin L, ∑ e : Bool,
      if (⟨j,a,b,e⟩ : Slot U L) ∈ S then 1 else 0) + w j * (if a ∈ A j then 1 else 0)
        = d j) :
    S.card + (∑ j, w j * (A j).card) = ∑ j, U j * d j := by
  rw [← count_mem S, Fintype.sum_sigma, ← sum_add_distrib]
  refine sum_congr rfl (fun j _ ↦ ?_)
  rw [Fintype.sum_prod_type, ← count_mem (A j), mul_sum, ← sum_add_distrib]
  simp_rw [Fintype.sum_prod_type, h]
  simp

/-- The same channels work for every assignment of integral digit contributions. -/
theorem exists_masks (hu : ∀ i j, u i j ≤ U j) (hL : Odd L) : Nonempty (Masks U u L) := by
  obtain ⟨l, hl⟩ := hL
  obtain ⟨B, hB⟩ := cut (n := L) (l := l) (by omega)
  choose A hA using fun i j ↦ cut (hu i j)
  have emB (x : Fin L) : x ∉ B ∨ x ∈ B := (Classical.em _).symm
  let S (i : I) := univ.filter (fun k : Slot U L ↦ k.2.1 ∈ A i k.1 ↔ k.2.2.1 ∈ B)
  let fast := univ.filter (fun k : Slot U L ↦ k.2.2.1 ∈ B)
  let sparse (v : Fin J) := univ.filter (fun k : Slot U L ↦
    if v < k.1 then k.2.2.1 ∈ B else k.2.2.2 = true)
  refine ⟨⟨S, fast, sparse, ∑ j, U j * (L+1), ∑ j, U j * (2*L),
    fun v ↦ ∑ j, U j * (if v < j then 2*L else L), ?_, ?_, ?_⟩⟩
  · intro i
    have h := mask_count (S i) (fun _ ↦ 2) (fun _ ↦ L + 1) (A i) (by
      intro j a
      simp only [S, mem_filter, mem_univ, true_and]
      exact count_slow B (by omega) (a ∈ A i j))
    simpa only [hA, mul_sum] using h
  · intro i
    have h := mask_count (S i ∆ fast) (fun _ ↦ 2*L) (fun _ ↦ 2*L) (A i) (by
      intro j a
      simp only [mem_symmDiff, S, fast, mem_filter, mem_univ, true_and]
      by_cases ha : a ∈ A i j <;> simp [ha, emB]
      ring)
    simpa only [hA, mul_sum] using h
  · intro i v
    have h := mask_count (S i ∆ sparse v) (fun j ↦ if v < j then 2*L else 0)
        (fun j ↦ if v < j then 2*L else L) (A i) (by
      intro j a
      simp only [mem_symmDiff, S, sparse, mem_filter, mem_univ, true_and]
      by_cases hj : v < j
      · by_cases ha : a ∈ A i j <;> simp [hj, ha, emB]
        ring
      · simp only [ite_eq_right hj, Fintype.sum_bool, zero_mul, add_zero]
        refine Eq.trans ?_ (show ∑ _ : Fin L, 1 = L by simp)
        apply sum_congr rfl
        intro b _
        by_cases ha : a ∈ A i j <;> by_cases hb : b ∈ B <;> simp [ha, hb])
    simpa only [hA, mul_sum, sum_filter, ite_mul, zero_mul, mul_ite, mul_zero] using h

end Masks

end Equilateral.Lower
