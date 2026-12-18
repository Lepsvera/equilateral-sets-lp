import Equilateral.HigherTransform

/-!
# Merging scalar tables on disjoint physical patterns

A common dilation cancels the denominator of a chart in every bilinear
pairing. The merge takes place on disjoint physical label sets, so the
anchoring map commutes with it even though that map is nonlinear.
-/

noncomputable section
open Finset
open scoped Classical
namespace Equilateral.Higher.Selector
local notation "𝔽" => ZMod 2

variable {Y Z T : Type} [AddCommGroup Y] [Module 𝔽 Y] [Fintype Y]
  [AddCommGroup Z] [Module 𝔽 Z] [Fintype Z]
  {s u : ℕ} {p : ℝ}

lemma row_scaled (c : ℝ) (P : Label Y → ℝ) (γ : Y) :
    row (fun v ↦ c * P v) γ = dilate c (row P γ) := by
  simp [row,map_sum]

lemma row_nil (γ : Y) : row (fun _ ↦ 0) γ = 0 := by simp [row]

lemma row_product [Fintype T] (e : T ≃ Label Z) (P : T → Label Y → ℝ)
    (γ : Y) (ζ : Z) :
    row (fun w ↦ let v := (prodLabel Y Z).symm w; P (e.symm v.2) v.1) (γ,ζ) =
      (Fintype.card Z : ℝ)⁻¹ • ∑ z, chi ζ (e z) • row (P z) γ := by
  rw [row, ← (prodLabel Y Z).toEquiv.sum_comp, Fintype.sum_prod_type,
    sum_comm, ← e.sum_comp]
  simp only [LinearEquiv.coe_toEquiv,
    chi_prodLabel,LinearEquiv.symm_apply_apply,Equiv.symm_apply_apply]
  rw [Fintype.card_prod,Nat.cast_mul,mul_inv,mul_comm, mul_smul]
  congr 1
  rw [smul_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  simp only [row,smul_sum]
  exact sum_congr rfl fun x _ ↦ by module

/-- The normalization preserves Gram matrices at every pair of scales. -/
def adjust (p M : ℝ) : Atom →ₗ[ℝ] Atom :=
  M⁻¹ • dilate ((M^2)^p⁻¹)

lemma adjust_dilate (p M a : ℝ) (μ : Atom) :
    dilate a (adjust p M μ) = adjust p M (dilate a μ) := by
  simp only [adjust,LinearMap.smul_apply,map_smul,dilate_dilate,mul_comm]

lemma adjust_Q (hp : 0 < p) {M : ℝ} (hM : 0 < M) (μ ν : Atom) :
    Q p (adjust p M μ) (adjust p M ν) = Q p μ ν := by
  unfold adjust
  rw [LinearMap.smul_apply,LinearMap.smul_apply,Q_smul_left,map_smul,smul_eq_mul,
    Q_dilate_pos _ (by positivity), Real.rpow_inv_rpow (by positivity) hp.ne']
  field_simp

def chartSize (u : ℕ) (j : ChartIdx s) :=
  (Fintype.card (Words u s) : ℝ) / denominator u j

lemma chartSize_pos (u : ℕ) (j : ChartIdx s) : 0 < chartSize u j :=
  div_pos (by exact_mod_cast Fintype.card_pos) (denominator_pos u j)

def encode (p : ℝ) (j : ChartIdx s) (P : Keys u s → Label Y → ℝ)
    (w : Label (Y × Words u s)) : ℝ :=
  let v := (prodLabel Y (Words u s)).symm w
  ((chartSize u j ^ 2) ^ p⁻¹) * P ((piLabel (Axis u)).symm v.2) v.1

lemma row_encode (p : ℝ) (j : ChartIdx s) (P : Keys u s → Label Y → ℝ)
    (γ : Y) (ζ : Words u s) (μ : Atom)
    (h : (∑ z, chi ζ (piLabel (Axis u) z) • row (P z) γ) = denominator u j • μ) :
    row (encode p j P) (γ,ζ) = adjust p (chartSize u j) μ := by
  let e : Keys u s ≃ Label (Words u s) := (piLabel (Axis u)).toEquiv
  unfold encode
  rw [row_scaled]
  erw [row_product e P,show (∑ z, chi ζ (e z) • row (P z) γ) =
    denominator u j • μ from h,smul_smul,map_smul]
  rw [adjust,LinearMap.smul_apply,chartSize,inv_div,div_eq_mul_inv (denominator u j),mul_comm]

variable [Fintype T]

lemma D_single (A : T → Prop) [DecidablePred A] (h : ∀ t l, A t → A l → t = l)
    (f : T → ℝ) :
    D (∑ t, if A t then f t else 0) = ∑ t, if A t then D (f t) else 0 := by
  by_cases he : ∃ t, A t
  · obtain ⟨t,ht⟩ := he
    have hh : ∀ l, A l ↔ l = t := fun l ↦ ⟨fun hl ↦ h _ _ hl ht,fun he ↦ he.symm ▸ ht⟩
    simp [hh]
  · push Not at he
    simp [he]

def merge (j : ChartIdx s) (m : T → Finset (Slot s)) (F : T → Label Y → ℝ)
    (z : Keys u s) (v : Label Y) : ℝ :=
  ∑ t, if realizes j (m t) z then F t v else 0

lemma row_merge (j : ChartIdx s) (m : T → Finset (Slot s))
    (hm : ∀ t k, k ∈ m t → upper j k) (hinj : Function.Injective m)
    (F : T → Label Y → ℝ) (z : Keys u s) (γ : Y) :
    row (merge j m F z) γ = ∑ t, if realizes j (m t) z then row (F t) γ else 0 := by
  have hu : ∀ t l, realizes j (m t) z → realizes j (m l) z → t = l :=
    fun t l ht hl ↦ hinj (realizes_unique (hm t) (hm l) ht hl)
  unfold row merge
  simp_rw [D_single _ hu (fun t ↦ F t _),smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ ↦ ?_
  by_cases h : realizes j (m t) z <;> simp [h]

lemma row_encoded_merge (p : ℝ) (j : ChartIdx s) (m : T → Finset (Slot s))
    (hm : ∀ t k, k ∈ m t → upper j k) (hinj : Function.Injective m)
    (F : T → Label Y → ℝ) (γ : Y) (ζ : Words u s) :
    row (encode p j (merge j m F)) (γ,ζ) =
      adjust p (chartSize u j) (∑ t, impact j (m t) ζ • row (F t) γ) := by
  apply row_encode
  simp only [row_merge j m hm hinj, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [smul_smul, ← impact_sum,sum_smul]
  refine sum_congr rfl fun z _ ↦ ?_
  split <;> simp

end Equilateral.Higher.Selector
