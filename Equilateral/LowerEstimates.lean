import Equilateral.LowerMoments
import Equilateral.LowerWeight
import Equilateral.LowerScales
import Equilateral.LowerKernel

/-!
# Estimates used by the scalar equations

Only the signs on the two faces of the contact interval are needed.
At one end both large atoms are at unit distance from the origin, and
the other two atoms can be made arbitrarily small.
-/

noncomputable section
open Set
namespace Equilateral.Lower

variable {p : ℝ}

/-- Uniform analytic bounds for the scale and contact parameters. -/
structure Estimates (K : Constants p) : Prop where
  face : 1000 * K.ε ≤ Q p (contact K.δ 1 1) (D 1)
  far : ∀ r y : ℝ, 0 < |y| → 2*|r| ≤ |y| →
      |remainder p r (D y)| ≤ K.C * |r|^2 * |y|^(p-2)
  fastBound : ∀ g : ℝ, 16 ≤ g → ∀ r ∈ Icc (1 : ℝ) 4, ∀ r' ∈ Icc (1 : ℝ) 4,
      ∀ s ∈ Icc (1 : ℝ) 4, ∀ s' ∈ Icc (1 : ℝ) 4,
        |fast p g r s| ≤ K.C * g^(1-2/p) ∧
        |fast p g r s - fast p g r' s'| ≤ K.C * g^(1-2/p) * (|r-r'| + |s-s'|)

private theorem contact_endpoint (hp : 0 < p) (hq : p < 2) {δ : ℝ} (hd : 0 < δ) :
    4 - 2 ^ p - 4 * δ ^ (p/2) ≤ Q p (contact δ 1 1) (D 1) := by
  have h₁ := Weight.Q_atom_bound hp hq δ 1
  have h₂ := Weight.Q_atom_bound hp hq (-δ) 1
  simp only [abs_neg, abs_of_pos hd, abs_one, Real.one_rpow, mul_one] at h₁ h₂
  have ho : Q p (D (-1)) (D 1) = 2 - 2 ^ p := by
    rw [Q_D_D hp, abs_neg, abs_one, Real.one_rpow, show (-1:ℝ)-1 = -2 by norm_num,
      abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2), one_add_one_eq_two]
  simp only [contact, slide_one, slide_neg_one, one_mul, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply, Q_D_self hp, abs_one, Real.one_rpow, ho]
  linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).2]

theorem exists_constants (hp : 1 ≤ p) (hq : p < 2) : ∃ K : Constants p, Estimates K := by
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨Cf, hCf, hf⟩ := far_estimate hp hq
  obtain ⟨Cg, hCg, hg⟩ := fast_estimate hp hq
  let C := 1 + Cf + Cg
  have hCf' : Cf ≤ C := by unfold C; linarith
  have hCg' : Cg ≤ C := by unfold C; linarith
  let d := 4 - (2:ℝ)^p
  have hd : 0 < d := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hq
    rw [Real.rpow_two] at h
    unfold d
    linarith
  have hd' : d ≤ 4 := sub_le_self _ (by positivity)
  let δ := (d/8) ^ (2/p)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) (by positivity)
  have hδp : δ ^ (p/2) = d/8 := by
    unfold δ
    rw [← Real.rpow_mul (by positivity), show 2 / p * (p / 2) = 1 by field_simp,
      Real.rpow_one]
  let ε := d / 4000000
  have hspeed : 0 < 2 / p - 1 := sub_pos.mpr ((one_lt_div hp').mpr hq)
  obtain ⟨n, hn⟩ := exists_nat_gt (6 / (2 / p - 1))
  have hL : 6 ≤ ((2*n+1 : ℕ) : ℝ) * (2 / p - 1) := by
    rw [← div_le_iff₀ hspeed]
    push_cast
    linarith
  let K : Constants p := ⟨hp, hq, C, δ, ε, 2*n+1, by unfold C; linarith,
    hδ, hδ', by unfold ε; positivity, by unfold ε; linarith, ⟨n, rfl⟩, hL⟩
  refine ⟨K, ?_, ?_, ?_⟩
  · have h := contact_endpoint hp' hq hδ
    rw [hδp] at h
    change d - 4 * (d/8) ≤ _ at h
    change 1000 * ε ≤ Q p (contact δ 1 1) (D 1)
    unfold ε
    linarith
  · intro r y hy hry
    rw [remainder_D p r (abs_pos.mp hy)]
    exact (hf r y hy hry).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCf' (sq_nonneg _)) (by positivity))
  · intro g hg' r hr r' hr' s hs s' hs'
    obtain ⟨h₁,h₂⟩ := hg g hg' r hr r' hr' s hs s' hs'
    have hg0 : 0 < g := by linarith
    have hc := mul_le_mul_of_nonneg_right hCg' (Real.rpow_pos_of_pos hg0 (1-2/p)).le
    exact ⟨h₁.trans hc, h₂.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩

/-- A contact on either face has at most four unit coefficients. -/
theorem contact_weight (hp : 0 < p) {δ a x : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 0 < a)
    (hx : x ∈ Icc (-1:ℝ) 1) : Weight p a (contact δ a x) (4 * a ^ (p/2)) := by
  have hs (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : |a * slide δ t| ≤ a := by
    rw [abs_of_pos (mul_pos ha (hd.trans_le (slide_mem hd' ht).1))]
    exact mul_le_of_le_one_right ha.le (slide_mem hd' ht).2
  have hx' : -x ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hv := (Weight.atom_le hp.le (hs x hx)).sub (Weight.atom_le hp.le (hs _ hx'))
  have hw := (Weight.atom_le hp.le ((abs_neg _).trans_le (hs x hx))).sub
    (Weight.atom_le hp.le ((abs_neg _).trans_le (hs _ hx')))
  exact (hv.add hw).mono (by linarith)

end Equilateral.Lower
