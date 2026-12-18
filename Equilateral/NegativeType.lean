import Equilateral.Atoms
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Negative type of powers of the real metric

For `0 < p < 2` the quadratic form `Q p` on measures of mass zero is
positive semidefinite. The proof integrates the squared Fourier transform
of a finitely supported measure. We need only positivity of the normalizing
integral, so no computation of the Gamma function is necessary.
-/
noncomputable section

open MeasureTheory Set Filter Topology
namespace Equilateral

/-- Total signed mass of a finitely supported measure. -/
def mass : Atom →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (fun _ ↦ 1)

@[simp] theorem mass_dirac (x : ℝ) : mass (dirac x) = 1 := by simp [mass, dirac]
@[simp] theorem mass_D (x : ℝ) : mass (D x) = 0 := by simp [D]

private def integrand (p x t : ℝ) := (1 - Real.cos (x * t)) * t ^ (-1 - p)

private theorem integrand_nonneg (p x : ℝ) {t : ℝ} (ht : 0 < t) : 0 ≤ integrand p x t :=
  mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (Real.rpow_nonneg ht.le _)

private lemma cos_bound (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 := by
  have h : Real.cos x = Real.cos (x/2) ^ 2 - Real.sin (x/2) ^ 2 := by
    rw [← Real.cos_two_mul', mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have ha := sq_le_sq.mpr (Real.abs_sin_le_abs (x := x/2))
  nlinarith [Real.sin_sq_add_cos_sq (x/2), sq_nonneg x]

private theorem integrand_int {p : ℝ} (hp : 0 < p) (hq : p < 2) (x : ℝ) :
    IntegrableOn (integrand p x) (Ioi 0) := by
  have hm : Measurable (integrand p x) := by unfold integrand; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1), integrableOn_union]
  constructor
  · rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
      (by linarith : (-1:ℝ) < 1 - p)
    refine Integrable.mono' (hi.const_mul (x^2)) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integrand_nonneg _ _ ht.1)]
    refine (mul_le_mul_of_nonneg_right (cos_bound (x*t)) (Real.rpow_nonneg ht.1.le _)).trans ?_
    rw [mul_pow, mul_assoc, ← Real.rpow_natCast t, ← Real.rpow_add ht.1, Nat.cast_ofNat]
    exact le_of_eq (by ring_nf)
  · have hi := integrableOn_Ioi_rpow_of_lt (show -1 - p < -1 by linarith) zero_lt_one
    refine Integrable.mono' (hi.const_mul 2) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integrand_nonneg _ _ ht')]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos (x*t)] :
      1 - Real.cos (x*t) ≤ 2) (Real.rpow_nonneg ht'.le _)

private def normIntegral (p : ℝ) := ∫ t in Ioi (0:ℝ), integrand p 1 t

private theorem normIntegral_pos {p : ℝ} (hp : 0 < p) (hq : p < 2) : 0 < normIntegral p := by
  have h : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] integrand p 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using integrand_nonneg p 1 ht
  apply (setIntegral_pos_iff_support_of_nonneg_ae h (integrand_int hp hq 1)).2
  apply Measure.measure_pos_of_mem_nhds _ (x := Real.pi)
  refine inter_mem ?_ (Ioi_mem_nhds Real.pi_pos)
  have hc : ContinuousAt (integrand p 1) Real.pi := by
    unfold integrand
    simp only [one_mul]
    exact (continuousAt_const.sub Real.continuous_cos.continuousAt).mul
      ((continuousAt_id' _).rpow_const (Or.inl Real.pi_pos.ne'))
  refine hc.eventually_ne ?_
  unfold integrand
  rw [one_mul, Real.cos_pi]
  exact mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _).ne'

private theorem integrand_formula {p : ℝ} (hp : 0 < p) (x : ℝ) :
    (∫ t in Ioi (0:ℝ), integrand p x t) = |x|^p * normIntegral p := by
  by_cases hx : x = 0
  · simp [hx, integrand, Real.zero_rpow hp.ne']
  have hx' := abs_pos.mpr hx
  have hc := integral_comp_mul_left_Ioi' (integrand p 1) 0 hx'
  rw [mul_zero, smul_eq_mul] at hc
  unfold normIntegral
  rw [← hc, ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  simp only [integrand, one_mul, Real.mul_rpow hx'.le ht.le]
  have ha : Real.cos (|x| * t) = Real.cos (x*t) := by
    rw [← Real.cos_abs (x*t), abs_mul, abs_of_pos ht]
  rw [ha, Real.rpow_sub hx', Real.rpow_neg_one]
  field_simp

private theorem integrand_sum_nonpos (p : ℝ) (μ : Atom) (hμ : mass μ = 0)
    {t : ℝ} (ht : 0 < t) :
    (∑ x ∈ μ.support, ∑ y ∈ μ.support, μ x * (μ y * integrand p (x-y) t)) ≤ 0 := by
  have h : (∑ x ∈ μ.support, μ x) = 0 := by
    simpa [mass, Finsupp.linearCombination_apply, Finsupp.sum] using hμ
  let c := fun x ↦ μ x * Real.cos (x*t)
  let s := fun x ↦ μ x * Real.sin (x*t)
  calc
    _ = ((∑ x ∈ μ.support, μ x)^2 - (∑ x ∈ μ.support, c x)^2 -
        (∑ x ∈ μ.support, s x)^2) * t^(-1-p) := by
      simp only [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [integrand, sub_mul, Real.cos_sub, c, s]
      ring
    _ ≤ 0 := by
      rw [h, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonpos_of_nonpos_of_nonneg
        (by linarith [sq_nonneg (∑ x ∈ μ.support, c x), sq_nonneg (∑ x ∈ μ.support, s x)])
        (Real.rpow_nonneg ht.le _)

/-- Powers strictly between zero and two are of negative type on the real line. -/
theorem Q_nonneg {p : ℝ} (hp : 0 < p) (hq : p < 2) {μ : Atom} (hμ : mass μ = 0) :
    0 ≤ Q p μ μ := by
  let F (x y t : ℝ) := μ x * (μ y * integrand p (x-y) t)
  have hi (x y : ℝ) : IntegrableOn (F x y) (Ioi (0:ℝ)) :=
    ((integrand_int hp hq (x-y)).const_mul (μ y)).const_mul (μ x)
  have he : (∫ t in Ioi (0:ℝ), ∑ x ∈ μ.support, ∑ y ∈ μ.support, F x y t) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using
      integrand_sum_nonpos p μ hμ ht
  rw [integral_finsetSum _ (fun x _ ↦ integrable_finsetSum _ (fun y _ ↦ hi x y))] at he
  simp_rw [integral_finsetSum _ (fun y _ ↦ hi _ y)] at he
  apply nonneg_of_mul_nonneg_left _ (normIntegral_pos hp hq)
  have hh : Q p μ μ * normIntegral p =
      -(∑ x ∈ μ.support, ∑ y ∈ μ.support, ∫ t in Ioi (0:ℝ), F x y t) := by
    simp only [Q, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    unfold F
    rw [integral_const_mul, integral_const_mul, integrand_formula hp]
    ring
  rw [hh]
  exact neg_nonneg.mpr he

theorem Q_add_le {p : ℝ} (hp : 0 < p) (hq : p < 2) {μ ν : Atom}
    (hμ : mass μ = 0) (hν : mass ν = 0) :
    Q p (μ+ν) (μ+ν) ≤ 2 * Q p μ μ + 2 * Q p ν ν := by
  have h := Q_nonneg hp hq (μ := μ-ν) (by rw [map_sub, hμ, hν, sub_zero])
  simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply] at h ⊢
  linarith

theorem Q_sq_le {p : ℝ} (hp : 0 < p) (hq : p < 2) {μ ν : Atom}
    (hμ : mass μ = 0) (hν : mass ν = 0) :
    Q p μ ν ^ 2 ≤ Q p μ μ * Q p ν ν := by
  have h : discrim (Q p μ μ) (2 * Q p μ ν) (Q p ν ν) ≤ 0 := by
    apply discrim_le_zero
    intro x
    have hx := Q_nonneg hp hq (μ := x • μ + ν) (by simp [hμ, hν])
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, Q_comm p ν μ] at hx
    linarith
  unfold discrim at h
  linarith

end Equilateral
