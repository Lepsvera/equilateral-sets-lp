import Equilateral.Field
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Encoding a conditional word using ordered bases

For a basis `u`, the middle word records the images of its vectors under
`x ↦ x² + b x`. Its span determines `b`: two different parameters with the
same range would force this range to be the whole field, yet every nonzero
parameter has a nontrivial kernel. This avoids a choice of trace coordinates.
A checksum then resolves the possible ambiguity in each column.
-/

noncomputable section

open Finset
open scoped Classical

namespace Equilateral

local notation "𝔽" => ZMod 2

private lemma prod_loss (q m : ℕ) (h : 2 ^ m ≤ q) :
    q ^ m * q ≤ q * (∏ i ∈ range m, (q - 2 ^ i)) + 2 ^ m * q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : 2 ^ m ≤ q := (Nat.pow_le_pow_right (by decide) (Nat.le_succ m)).trans h
    let P := ∏ i ∈ range m, (q - 2 ^ i)
    have hP : P ≤ q ^ m := by
      calc
        _ ≤ ∏ _i ∈ range m, q := Finset.prod_le_prod (fun _ _ ↦ Nat.sub_le _ _)
        _ = _ := by simp
    have hstep := Nat.mul_le_mul_right q (ih hm)
    rw [prod_range_succ]
    calc
      q ^ (m + 1) * q ≤ (q * P + 2 ^ m * q ^ m) * q := by
        rw [pow_succ]; exact hstep
      _ = q * (P * (q - 2 ^ m)) + 2 ^ m * (P * q) + 2 ^ m * q ^ (m+1) := by
        calc
          _ = q * (P * q) + 2 ^ m * q ^ (m+1) := by ring
          _ = q * (P * ((q - 2 ^ m) + 2 ^ m)) + 2 ^ m * q ^ (m+1) := by
            rw [Nat.sub_add_cancel hm]
          _ = _ := by ring
      _ ≤ q * (P * (q - 2 ^ m)) + 2 ^ m * (q ^ m * q) + 2 ^ m * q ^ (m+1) := by gcongr
      _ = q * (P * (q - 2 ^ m)) + 2 ^ (m+1) * q ^ (m+1) := by ring

/-- At least one quarter of all ordered binary lists of length `d` are bases. -/
theorem basis_product_lower (d : ℕ) :
    (2 ^ d : ℕ) ^ d ≤ 4 * ∏ i : Fin d, (2 ^ d - 2 ^ i.val : ℕ) := by
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ (2 ^ d - 2 ^ i : ℕ))]
  cases d with
  | zero => simp
  | succ m =>
    let q := 2 ^ (m+1)
    let P := ∏ i ∈ range m, (q - 2 ^ i)
    have hq : q = 2 ^ m + 2 ^ m := by unfold q; ring
    have hqm : 2 ^ m ≤ q := by rw [hq]; exact Nat.le_add_right _ _
    have hq0 : 0 < 2 ^ m := by positivity
    have h : q ^ m * q ≤ q * P + 2 ^ m * q ^ m := prod_loss q m hqm
    have h' : q ^ m ≤ 2 * P := by
      apply Nat.le_of_mul_le_mul_left _ hq0
      nlinarith only [h, congrArg (fun z ↦ z * P) hq, congrArg (fun z ↦ q ^ m * z) hq]
    rw [prod_range_succ]
    change q ^ (m+1) ≤ 4 * (P * (q - 2 ^ m))
    rw [show q - 2 ^ m = 2 ^ m by omega, pow_succ]
    exact (Nat.mul_le_mul_right q h').trans (by rw [hq]; exact le_of_eq (by ring))

section Words

variable (F : Type) [Field F] [Fintype F] [Algebra 𝔽 F]

/-- Ordered bases as independent lists of the correct length. -/
abbrev BasisWord := {u : Fin (Module.finrank 𝔽 F) → F // LinearIndependent 𝔽 u}

theorem basisWord_card :
    Fintype.card F ^ Module.finrank 𝔽 F ≤ 4 * Nat.card (BasisWord F) := by
  unfold BasisWord
  rw [card_linearIndependent (K := 𝔽) (V := F) le_rfl, Module.card_eq_pow_finrank (K := 𝔽),
    ZMod.card]
  exact basis_product_lower _

variable {F}

/-- The binary linear map used for the middle word. -/
def basisMap (b : F) : F →ₗ[𝔽] F :=
  (binarySquare F).toLinearMap + LinearMap.mul 𝔽 F b

@[simp] theorem basisMap_apply (b x : F) : basisMap b x = x ^ 2 + b * x := by
  simp [basisMap]

private theorem basisMap_span (b : F) (u : BasisWord F) :
    Submodule.span 𝔽 (Set.range (fun i ↦ basisMap b (u.val i))) = LinearMap.range (basisMap b) := by
  have ht := u.property.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)
  change Submodule.span 𝔽 (Set.range (basisMap b ∘ u.val)) = _
  rw [Set.range_comp, ← Submodule.map_span, ht, Submodule.map_top]

/-- The middle word of the field code. -/
def middle (b : F) (u : BasisWord F) (i : Fin (Module.finrank 𝔽 F)) := basisMap b (u.val i)

/-- Even without knowing either ordered basis, the middle word determines the test word. -/
theorem middle_decode {b b' : F} {u u' : BasisWord F} (h : middle b u = middle b' u') :
    b = b' := by
  by_contra he
  have hr : LinearMap.range (basisMap b) = LinearMap.range (basisMap b') := by
    rw [← basisMap_span b u, ← basisMap_span b' u']
    exact congrArg (fun f ↦ Submodule.span 𝔽 (Set.range f)) h
  have hall : Function.Surjective (basisMap b) := by
    intro x
    let y := x / (b - b')
    have hy : basisMap b y - basisMap b' y = x := by
      simp only [basisMap_apply, add_sub_add_left_eq_sub, ← sub_mul]
      exact mul_div_cancel₀ _ (sub_ne_zero.mpr he)
    have hm : basisMap b' y ∈ LinearMap.range (basisMap b) := by
      rw [hr]; exact LinearMap.mem_range_self _ _
    have hx := (LinearMap.range (basisMap b)).sub_mem (LinearMap.mem_range_self _ y) hm
    rw [hy] at hx
    exact hx
  have hall' : Function.Surjective (basisMap b') :=
    LinearMap.range_eq_top.mp (hr.symm.trans (LinearMap.range_eq_top.mpr hall))
  have hzero (a : F) (ha : Function.Surjective (basisMap a)) : a = 0 := by
    let : CharP F 2 := charP_of_injective_algebraMap' 𝔽 2
    apply (Finite.injective_iff_surjective.mpr ha)
    rw [map_zero, basisMap_apply, pow_two, CharTwo.add_self_eq_zero]
  exact he ((hzero _ hall).trans (hzero _ hall').symm)

theorem middle_zero_injective : Function.Injective (middle (0 : F)) := by
  intro u v h
  apply Subtype.ext
  funext i
  apply (binarySquare F).injective
  simpa [middle] using congrFun h i

/-- A single field word encodes the possible binary differences between two bases. -/
def checksum (u : BasisWord F) : F :=
  ∑ j, Module.finBasis 𝔽 F j * u.val j

/-- The checksum and the middle word together determine the basis. -/
theorem middle_checksum_injective {b : F} {u v : BasisWord F} (h : middle b u = middle b v)
    (hc : checksum u = checksum v) : u = v := by
  by_cases hb : b = 0
  · subst b; exact middle_zero_injective h
  let : CharP F 2 := charP_of_injective_algebraMap' 𝔽 2
  have hd (j) : ∃ t : 𝔽, u.val j - v.val j = t • b := by
    have he := congrFun h j
    simp only [middle, basisMap_apply] at he
    have hz : (u.val j - v.val j) * ((u.val j + v.val j) + b) = 0 := by
      linear_combination he
    rcases mul_eq_zero.mp hz with h₀ | h₁
    · exact ⟨0, by rw [h₀, zero_smul]⟩
    · refine ⟨1, ?_⟩
      rw [one_smul, CharTwo.sub_eq_add, eq_neg_of_add_eq_zero_left h₁, CharTwo.neg_eq]
  choose t ht using hd
  let e := Module.finBasis 𝔽 F
  have hsum : ∑ j, t j • e j = 0 := by
    apply mul_right_cancel₀ hb
    rw [zero_mul, Finset.sum_mul]
    calc
      _ = ∑ j, e j * (u.val j - v.val j) := by
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        rw [ht j, mul_smul_comm, smul_mul_assoc]
      _ = checksum u - checksum v := by simp only [checksum, e, mul_sub, Finset.sum_sub_distrib]
      _ = 0 := sub_eq_zero.mpr hc
  have ht0 := (linearIndependent_iff'.mp e.linearIndependent) Finset.univ t hsum
  apply Subtype.ext
  funext j
  exact sub_eq_zero.mp (by rw [ht j, ht0 j (Finset.mem_univ _), zero_smul])

end Words
end Equilateral
