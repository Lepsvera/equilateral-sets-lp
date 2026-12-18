import Equilateral.HigherPlane

/-!
# From plane sums to the regular row

All sums in this file are finite. A product of the three classes in each
plane gives one assignment of atom positions. Orthogonality on each marked
line gives exactly the product of the prescribed weights.
-/

noncomputable section
open Finset
open scoped Classical
namespace Equilateral.Higher

local notation "𝔽" => ZMod 2
variable {L : Type} [Field L] [Fintype L] [Algebra 𝔽 L]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev ProductSpace (ι L : Type) := ι → L × L

def productLabel (ι : Type) [Fintype ι] (L : Type)
    [Field L] [Fintype L] [Algebra 𝔽 L] :
    ProductSpace ι L ≃ₗ[𝔽] Label (ProductSpace ι L) :=
  (LinearEquiv.piCongrRight fun _ ↦ planeLabel L).trans (piLabel _)

omit [DecidableEq ι] in
lemma chi_productLabel (f y : ProductSpace ι L) :
    chi f (productLabel ι L y) = ∏ i, chi (f i) (planeLabel L (y i)) := by
  rw [productLabel, LinearEquiv.trans_apply, chi_piLabel]
  rfl

/-- Physical product of the scalar factors. -/
def primary (S : Finset L) (v : ι → ℝ) (u : Label (ProductSpace ι L)) : ℝ :=
  ∏ i, posn S.card (v i) (tag S ((productLabel ι L).symm u i))

omit [DecidableEq ι] in
lemma primary_pos {S : Finset L} (hJ : 2 ≤ (S.card : ℝ)) (v : ι → ℝ)
    (u : Label (ProductSpace ι L)) : 0 < primary S v u :=
  prod_pos (fun _ _ ↦ posn_pos hJ _ _)

lemma primary_sum {S : Finset L} (hs : 0 ∈ S) {f : ProductSpace ι L}
    (hf : f ∈ regular ι S) (g : (ι → Fin 3) → Atom) :
    (∑ y, chi f (productLabel ι L y) • g (fun i ↦ tag S (y i))) =
      ∑ a, (∏ i, weight S.card (a i)) • g a := by
  let h (i : ι) (u : L × L) (a : Fin 3) :=
    if tag S u = a then chi (f i) (planeLabel L u) else 0
  calc
    _ = ∑ y : ProductSpace ι L, ∑ a : ι → Fin 3, (∏ i, h i (y i) (a i)) • g a := by
      refine sum_congr rfl fun y _ ↦ ?_
      rw [sum_eq_single (fun i ↦ tag S (y i))]
      · simp [chi_productLabel,h]
      · intro a _ ha
        obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
        have he : h i (y i) (a i) = 0 := ite_eq_right (Ne.symm hi)
        rw [prod_eq_zero (mem_univ i) he, zero_smul]
      · simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [← sum_smul, ← Fintype.prod_sum (fun i y ↦ h i y (a i))]
      have hu : (∏ i, ∑ y, h i y (a i)) = ∏ i, weight S.card (a i) :=
        prod_congr rfl (fun i _ ↦ tag_character hs (mem_regular.mp hf i) (a i))
      rw [hu]

lemma primary_regular [Nonempty ι] {S : Finset L} (hJ : 2 ≤ (S.card : ℝ)) (hs : 0 ∈ S)
    {f : ProductSpace ι L} (hf : f ∈ regular ι S) (v : ι → ℝ) :
    row (primary S v) f = (Fintype.card (ProductSpace ι L) : ℝ)⁻¹ •
      (productPacket v hJ).atoms := by
  have hn : f ≠ 0 := fun he ↦ zero_not_regular hs (he ▸ hf)
  rw [row_unanchored _ hn, ← (productLabel ι L).toEquiv.sum_comp]
  simp only [primary, LinearEquiv.coe_toEquiv, LinearEquiv.symm_apply_apply]
  exact congrArg ((Fintype.card (ProductSpace ι L) : ℝ)⁻¹ • ·)
    (primary_sum hs hf (fun a ↦ dirac (∏ i, posn S.card (v i) (a i))))

omit [Algebra 𝔽 L] in
lemma plane_cost {S : Finset L} (hJ : 2 ≤ (S.card : ℝ)) {B p v : ℝ}
    (hp : 0 < p) (hv : 0 < v) (hq : (Fintype.card L : ℝ) = B * S.card) :
    ∑ y, posn S.card v (tag S y) ^ p ≤ 1 + (B * tail p v S.card) ^ 2 := by
  have h0 : tag S 0 = 0 := by simp [tag]
  have hJ' : 0 < (S.card:ℝ) := by linarith
  let x := (2/(S.card:ℝ)) ^ v⁻¹
  have hx : 0 < x := by unfold x; positivity
  have hoff (y : L × L) (hy : y ∈ Finset.univ.erase (0 : L × L)) :
      posn S.card v (tag S y) ^ p ≤ x ^ p := by
    have ht : tag S y ≠ 0 := by
      rw [tag, ite_eq_right (mem_erase.mp hy).1]
      split <;> decide
    exact Real.rpow_le_rpow (posn_pos hJ _ _).le (posn_off hJ hv ht) hp.le
  rw [← add_sum_erase _ _ (mem_univ (0 : L × L)), h0, posn_zero, Real.one_rpow]
  refine add_le_add le_rfl ((sum_le_sum hoff).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have hc : ((Finset.univ.erase (0 : L × L)).card : ℝ) ≤ (Fintype.card L : ℝ)^2 := by
    have h := card_le_univ (Finset.univ.erase (0 : L × L))
    rw [Fintype.card_prod, ← sq] at h
    exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx.le p)).trans_eq ?_
  rw [hq, tail, ← mul_assoc, mul_pow]
  have hu : x ^ p = (x ^ (p/2)) ^ 2 := by
    rw [sq, ← Real.rpow_add hx]; ring_nf
  rw [hu]
  unfold x; ring

lemma primary_cost {S : Finset L} (hJ : 2 ≤ (S.card : ℝ)) {B p : ℝ} (hp : 0 < p)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hq : (Fintype.card L : ℝ) = B * S.card) :
    ∑ u, |primary S v u| ^ p ≤ cap p B v S.card := by
  rw [← (productLabel ι L).toEquiv.sum_comp]
  have h (y : ProductSpace ι L) :
      |primary S v (productLabel ι L y)| ^ p =
      ∏ i, posn S.card (v i) (tag S (y i)) ^ p := by
    rw [abs_of_pos (primary_pos hJ v _), primary, LinearEquiv.symm_apply_apply]
    exact prod_rpow _ _ (fun i ↦ posn_pos hJ _ _) _
  simp only [LinearEquiv.coe_toEquiv,h]
  rw [← Fintype.prod_sum (fun i (y : L × L) ↦ posn S.card (v i) (tag S y) ^ p)]
  refine prod_le_prod₀ (fun i _ ↦ sum_nonneg (fun y _ ↦
    Real.rpow_nonneg (posn_pos hJ _ _).le _)) (fun i _ ↦ ?_)
  exact (plane_cost hJ hp (hv i) hq).trans
    (add_le_add (le_add_of_nonneg_right (mul_nonneg (by norm_num) (tail_nonneg _ _ hJ))) le_rfl)

end Equilateral.Higher
