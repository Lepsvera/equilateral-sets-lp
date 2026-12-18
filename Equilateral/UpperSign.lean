import Equilateral.UpperMoment
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Equilateral.NegativeType
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Generalized negative type on the real line

Integrating the kernel along pairs of oriented segments reverses the
sign of the quadratic form when the exponent increases by two. At
each step we require one further moment to vanish.
-/

/-!
## Averaging a positive quadratic form along a curve

We apply positivity only to finite sums of atomic measures. Integrating
the resulting inequality one variable at a time yields positivity of
the double integral, without any topology on the space of atoms.
-/

noncomputable section
open MeasureTheory
namespace Equilateral.Upper

/-- Integration with respect to the uniform probability measure on [0,1]. -/
def average (f : ℝ → ℝ) := ∫ t in (0:ℝ)..1, f t

def doubleAverage (f : ℝ → ℝ → ℝ) := average (fun s ↦ average (f s))

@[simp] lemma average_const (c : ℝ) : average (fun _ ↦ c) = c := by
  simp [average,intervalIntegral.integral_const]

lemma average_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    average (fun t ↦ f t + g t) = average f + average g :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

lemma average_mul (c : ℝ) (f : ℝ → ℝ) :
    average (fun t ↦ c * f t) = c * average f :=
  intervalIntegral.integral_const_mul _ _

lemma average_nonneg {f : ℝ → ℝ} (h : ∀ t, 0 ≤ f t) : 0 ≤ average f :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one h

lemma average_derivative {f f' : ℝ → ℝ} (h : ∀ t, HasDerivAt f (f' t) t)
    (hc : Continuous f') : average f' = f 1 - f 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ h t) (hc.intervalIntegrable _ _)

lemma continuous_average {f : ℝ → ℝ → ℝ} (hf : Continuous f.uncurry) :
    Continuous (fun s ↦ average (f s)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1

lemma doubleAverage_add {f g : ℝ → ℝ → ℝ} (hf : Continuous f.uncurry)
    (hg : Continuous g.uncurry) :
    doubleAverage (fun s t ↦ f s t + g s t) = doubleAverage f + doubleAverage g := by
  unfold doubleAverage
  simp_rw [average_add (hf.uncurry_left _) (hg.uncurry_left _)]
  exact average_add (continuous_average hf) (continuous_average hg)

lemma doubleAverage_mul (c : ℝ) (f : ℝ → ℝ → ℝ) :
    doubleAverage (fun s t ↦ c * f s t) = c * doubleAverage f := by
  simp only [doubleAverage,average_mul]

variable {m : ℕ} {p c : ℝ}

/-- A sign condition on measures annihilating the first m+1 monomials. -/
def HasSign (p c : ℝ) (m : ℕ) : Prop :=
  ∀ μ : Atom, Vanishes m μ → 0 ≤ c * Q p μ μ

private lemma limit_of_trials {D B : ℝ}
    (h : ∀ n : ℕ, 0 ≤ (n : ℝ)*D + (n:ℝ)*((n:ℝ)-1)*B) : 0 ≤ B := by
  by_contra! hn
  have hb : 0 < -B := neg_pos.mpr hn
  obtain ⟨n,hn⟩ := exists_nat_gt (D / -B)
  rw [div_lt_iff₀ hb] at hn
  have hbad : D + (n:ℝ)*B < 0 := by linarith
  have hpos : 0 < (n:ℝ)+1 := by positivity
  have hu := h (n+1)
  rw [Nat.cast_succ] at hu
  linarith [mul_neg_of_pos_of_neg hpos hbad]

/-- The mean off-diagonal energy has the prescribed sign. In the integrated
n-sample inequality the diagonal has order n and the mixed term order n². -/
theorem HasSign.doubleAverage_nonneg (h : HasSign p c m) (f : ℝ → Atom)
    (hf : ∀ t, Vanishes m (f t))
    (hc : Continuous (fun st : ℝ × ℝ ↦ Q p (f st.1) (f st.2))) :
    0 ≤ c * doubleAverage (fun s t ↦ Q p (f s) (f t)) := by
  let K (s t : ℝ) := c * Q p (f s) (f t)
  let L (v : Atom) := average fun t ↦ c * Q p v (f t)
  let D := average fun t ↦ K t t
  let B := doubleAverage K
  have hk : Continuous K.uncurry := continuous_const.mul hc
  have hdiag : Continuous (fun t ↦ K t t) :=
    hk.comp (continuous_id.prodMk continuous_id)
  have hrow : Continuous (fun s ↦ L (f s)) := continuous_average hk
  have trial (n : ℕ) (v : Atom) (hv : Vanishes m v)
      (hx : Continuous (fun t ↦ c * Q p v (f t))) :
      0 ≤ c * Q p v v + 2*(n:ℝ)*L v + n*D + (n:ℝ)*((n:ℝ)-1)*B := by
    induction n generalizing v with
    | zero => simpa using h v hv
    | succ n ih =>
      let a := c * Q p v v + 2*(n:ℝ)*L v + n*D + (n:ℝ)*((n:ℝ)-1)*B
      have ht (s : ℝ) :
          0 ≤ a + 2*(c * Q p v (f s)) + K s s + (2*(n:ℝ))*L (f s) := by
        have hs : Continuous (fun t ↦ K s t) := hk.uncurry_left s
        have he (t : ℝ) : c * Q p (v + f s) (f t) = c * Q p v (f t) + K s t := by
          rw [map_add (Q p),LinearMap.add_apply,mul_add]
        have hl : L (v + f s) = L v + L (f s) := by
          unfold L
          simp_rw [he]
          exact average_add hx hs
        have hu := ih (v + f s) (hv.add (hf s)) (by simp_rw [he]; exact hx.add hs)
        rw [hl,map_add (Q p),LinearMap.add_apply,map_add (Q p v),map_add (Q p (f s)),
          Q_comm p (f s) v] at hu
        unfold a K
        linarith only [hu]
      have hu := average_nonneg ht
      have h₁ : Continuous (fun s ↦ a + 2*(c * Q p v (f s))) :=
        continuous_const.add (continuous_const.mul hx)
      have h₂ : Continuous (fun s ↦ a + 2*(c * Q p v (f s)) + K s s) := h₁.add hdiag
      have h₃ : Continuous (fun s ↦ 2*(n:ℝ)*L (f s)) := continuous_const.mul hrow
      have h₄ : Continuous (fun s ↦ 2*(c * Q p v (f s))) := continuous_const.mul hx
      rw [average_add h₂ h₃,average_add h₁ hdiag,average_add continuous_const h₄,
        average_const,average_mul 2,average_mul (2*(n:ℝ))] at hu
      change 0 ≤ a + 2*L v + D + (2*(n:ℝ))*B at hu
      rw [Nat.cast_succ]
      unfold a at hu
      linarith only [hu]
  have hb : 0 ≤ B := by
    apply limit_of_trials (D := D)
    intro n
    have h₀ : L 0 = 0 := by simp [L]
    simpa [h₀] using trial n 0 (Vanishes.zero _) (by simp; exact continuous_const)
  rw [← doubleAverage_mul]
  exact hb

end Equilateral.Upper

end

/-!
## Two integrations of a distance power

The mixed derivative of |sx−ty|^(p+2) equals −(p+2)(p+1)xy|sx−ty|^p.
For 0 < p ≤ 1 the separate calculation at the origin is essential.
All derivative statements hold also when x or y vanishes.
-/

noncomputable section
open Filter
open scoped Topology
namespace Equilateral.Upper

variable {p : ℝ}

private def slopeKernel (p t : ℝ) := |t|^p * t

private lemma slope_zero (hp : 0 < p) :
    HasDerivAt (slopeKernel p) ((p+1) * |(0:ℝ)|^p) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have ht : Continuous (fun s : ℝ ↦ |s| ^ p) := by fun_prop (disch := exact Or.inr hp.le)
  have hl : Tendsto (fun s : ℝ ↦ |s| ^ p) (𝓝[≠] (0:ℝ)) (𝓝 (|(0:ℝ)|^p)) :=
    ht.continuousAt.continuousWithinAt
  rw [abs_zero,Real.zero_rpow hp.ne',mul_zero]
  rw [abs_zero,Real.zero_rpow hp.ne'] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  simp only [slopeKernel,smul_eq_mul,zero_add,mul_zero,sub_zero]
  field_simp

private lemma slope_deriv (hp : 0 < p) (x : ℝ) :
    HasDerivAt (slopeKernel p) ((p+1) * |x|^p) x := by
  by_cases hx : x = 0
  · exact hx.symm ▸ slope_zero hp
  obtain ⟨d,hd,he⟩ : ∃ d : ℝ, HasDerivAt (|·|) d x ∧ d*x = |x| := by
    rcases lt_or_gt_of_ne hx with h|h
    · exact ⟨-1,hasDerivAt_abs_neg h,by rw [neg_one_mul,abs_of_neg h]⟩
    · exact ⟨1,hasDerivAt_abs_pos h,by rw [one_mul,abs_of_pos h]⟩
  have h := (hd.rpow_const (p := p) (Or.inl (abs_ne_zero.mpr hx))).mul (hasDerivAt_id' x)
  have hpow : |x| ^ (p-1) * |x| = |x|^p := by
    rw [← Real.rpow_add_one (abs_ne_zero.mpr hx),sub_add_cancel]
  convert! h using 1
  change (p + 1) * |x| ^ p = d * p * |x|^(p-1) * x + |x|^p * 1
  rw [show d * p * |x|^(p-1) * x = p * (|x|^(p-1) * (d*x)) by ring, he,hpow]
  ring

private def partialX (p x y s t : ℝ) :=
  (p+2) * x * slopeKernel p (s*x - t*y)

private lemma partialX_deriv (hp : 0 < p) (x y s t : ℝ) :
    HasDerivAt (fun s ↦ |s*x-t*y|^(p+2)) (partialX p x y s t) s := by
  have h := (hasDerivAt_abs_rpow (s*x-t*y) (by linarith : 1 < p+2)).comp s
    (((hasDerivAt_id' s).mul_const x).sub_const (t*y))
  convert! h using 1
  unfold partialX slopeKernel
  rw [add_sub_cancel_right]
  ring

private lemma mixed_deriv (hp : 0 < p) (x y s t : ℝ) :
    HasDerivAt (partialX p x y s)
      ((p+2)*(p+1) * (x * (y * (-|s*x-t*y|^p)))) t := by
  have h := ((slope_deriv hp (s*x-t*y)).comp t
    (((hasDerivAt_id' t).mul_const y).const_sub (s*x))).const_mul ((p+2)*x)
  convert! h using 1
  ring

private lemma partialX_continuous (hp : 0 < p) (x y t : ℝ) :
    Continuous (fun s ↦ partialX p x y s t) := by
  unfold partialX slopeKernel
  fun_prop (disch := first | exact Or.inr hp.le | assumption)

/-- The integral against the two oriented segments gives the four corner
values, including both anchor terms. -/
theorem segment_integral (hp : 0 < p) (x y : ℝ) :
    (p+2)*(p+1) * doubleAverage (fun s t ↦ x * (y * (-|s*x-t*y|^p))) =
      -Q (p+2) (D x) (D y) := by
  have ht (s : ℝ) :
      average (fun t ↦ (p+2)*(p+1) * (x * (y * (-|s*x-t*y|^p)))) =
        partialX p x y s 1 - partialX p x y s 0 :=
    average_derivative (mixed_deriv hp x y s)
      (by fun_prop (disch := first | exact Or.inr hp.le | assumption))
  have hs (s : ℝ) :
      HasDerivAt (fun z : ℝ ↦ |z*x-1*y|^(p+2) - |z*x-0*y|^(p+2))
        (partialX p x y s 1 - partialX p x y s 0) s :=
    (partialX_deriv hp x y s 1).sub (partialX_deriv hp x y s 0)
  rw [← doubleAverage_mul,doubleAverage]
  simp_rw [ht]
  rw [average_derivative hs ((partialX_continuous hp x y 1).sub (partialX_continuous hp x y 0)),
    Q_D_D (by linarith : 0 < p+2)]
  simp only [one_mul,zero_mul,sub_zero,zero_sub,abs_neg,abs_zero,
    Real.zero_rpow (by linarith : p+2 ≠ 0)]
  ring

end Equilateral.Upper

end

/-!
## Alternating signs of the one-dimensional distance kernel

For 0 < p < 2 the Fourier integral proves positivity on mass-zero
measures. Each step by two powers reverses the sign at the cost of one
additional vanishing moment. The quadratic identity handles both closed
endpoints of the intervals where the upper bound is linear.
-/

noncomputable section
namespace Equilateral.Upper

variable {p c : ℝ} {m : ℕ} {μ : Atom}

/-- The point mass at x moves from zero to x with signed weight x. -/
def ray (t : ℝ) : Atom →ₗ[ℝ] Atom :=
  Finsupp.linearCombination ℝ (fun x : ℝ ↦ x • dirac (t*x))

@[simp] lemma ray_dirac (t x : ℝ) : ray t (dirac x) = x • dirac (t*x) := by
  simp [ray,dirac]

lemma moment_ray (r : ℕ) (t : ℝ) (μ : Atom) :
    moment r (ray t μ) = t^r * moment (r+1) μ := by
  have he : (moment r).comp (ray t) = t^r • moment (r+1) := by
    ext x
    change moment r (ray t (dirac x)) = t^r * moment (r+1) (dirac x)
    rw [ray_dirac,map_smul,smul_eq_mul,moment_dirac,moment_dirac,mul_pow,pow_succ]
    ring
  exact DFunLike.congr_fun he μ

lemma Vanishes.ray (h : Vanishes (m+1) μ) (t : ℝ) : Vanishes m (Upper.ray t μ) := by
  intro r hr
  rw [moment_ray,h (r+1) (by omega),mul_zero]

lemma ray_continuous (hp : 0 < p) (μ ν : Atom) :
    Continuous (fun st : ℝ × ℝ ↦ Q p (ray st.1 μ) (ray st.2 ν)) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp; exact continuous_const
  | add μ μ' h h' =>
    simp only [map_add,LinearMap.add_apply]
    exact h.add h'
  | single x a =>
    induction ν using Finsupp.induction_linear with
    | zero => simp; exact continuous_const
    | add ν ν' h h' =>
      simp only [map_add]
      exact h.add h'
    | single y b =>
      simp only [ray,Finsupp.linearCombination_single,map_smul,smul_eq_mul,
        LinearMap.smul_apply,Q_dirac_dirac]
      fun_prop (disch := first | exact Or.inr hp.le | assumption)

/-- Average the kernel along both segments. -/
def integrated (p : ℝ) (hp : 0 < p) : Atom →ₗ[ℝ] Atom →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ (fun μ ν ↦ doubleAverage
    (fun s t ↦ Q p (ray s μ) (ray t ν))) ?_ ?_ ?_ ?_
  · intro μ μ' ν
    simp only [map_add,LinearMap.add_apply]
    exact doubleAverage_add (f := fun s t ↦ Q p (ray s μ) (ray t ν))
      (g := fun s t ↦ Q p (ray s μ') (ray t ν))
      (ray_continuous hp μ ν) (ray_continuous hp μ' ν)
  · intro a μ ν
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,doubleAverage_mul]
  · intro μ ν ν'
    simp only [map_add]
    exact doubleAverage_add (f := fun s t ↦ Q p (ray s μ) (ray t ν))
      (g := fun s t ↦ Q p (ray s μ) (ray t ν'))
      (ray_continuous hp μ ν) (ray_continuous hp μ ν')
  · intro a μ ν
    simp only [map_smul,smul_eq_mul,doubleAverage_mul]

def center : Atom →ₗ[ℝ] Atom :=
  LinearMap.id - (moment 0).smulRight (dirac 0)

@[simp] lemma center_dirac (x : ℝ) : center (dirac x) = D x := by simp [center,D]

lemma Vanishes.center (h : Vanishes m μ) : Upper.center μ = μ := by
  simp [Upper.center,h 0 (Nat.zero_le _)]

/-- The segment integral identity extends bilinearly to all atomic rows. -/
theorem integral_identity (hp : 0 < p) (μ ν : Atom) :
    (p+2)*(p+1) * integrated p hp μ ν = -Q (p+2) (center μ) (center ν) := by
  have he : ((p+2)*(p+1)) • integrated p hp = -((Q (p+2)).compl₁₂ center center) := by
    ext x y
    change (p+2)*(p+1) * doubleAverage (fun s t ↦ Q p (ray s (dirac x)) (ray t (dirac y))) =
      -Q (p+2) (center (dirac x)) (center (dirac y))
    simp only [ray_dirac,Q_smul_left]
    simp only [map_smul,smul_eq_mul,Q_dirac_dirac,center_dirac]
    exact segment_integral hp x y
  exact DFunLike.congr_fun (DFunLike.congr_fun he μ) ν

theorem HasSign.raise (h : HasSign p c m) (hp : 0 < p) :
    HasSign (p+2) (-c) (m+1) := by
  intro μ hμ
  have hi : 0 ≤ c * integrated p hp μ μ :=
    h.doubleAverage_nonneg (fun t ↦ ray t μ) hμ.ray (ray_continuous hp μ μ)
  have hc : 0 < (p+2)*(p+1) := by positivity
  refine (mul_nonneg hi hc.le).trans_eq ?_
  rw [mul_assoc,mul_comm (integrated p hp μ μ),integral_identity,hμ.center]
  ring

theorem HasSign.raise_pairs (h : HasSign p c m) (hp : 0 < p) (k : ℕ) :
    HasSign (4*(k:ℝ)+p) c (2*k+m) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have hs := (ih.raise (by positivity)).raise (by positivity)
    rw [neg_neg,show 4*(k:ℝ)+p+2+2 = 4*((k+1:ℕ):ℝ)+p by push_cast; ring,
      show 2*k+m+1+1 = 2*(k+1)+m by omega] at hs
    exact hs

lemma quadratic_formula (μ ν : Atom) :
    Q 2 μ ν = 2 * moment 1 μ * moment 1 ν -
      moment 2 μ * moment 0 ν - moment 0 μ * moment 2 ν := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add μ μ' h h' =>
    rw [map_add (Q 2),LinearMap.add_apply,h,h']
    simp only [map_add]; ring
  | single x a =>
    induction ν using Finsupp.induction_linear with
    | zero => simp
    | add ν ν' h h' =>
      rw [map_add,h,h']
      simp only [map_add]; ring
    | single y b =>
      simp only [Q_single_single,moment,Finsupp.linearCombination_single,smul_eq_mul,
        Real.rpow_two,sq_abs,pow_one,pow_zero]
      ring

lemma positive_base (hp : 0 < p) (hq : p ≤ 2) : HasSign p 1 0 := by
  intro μ hμ
  have hzero := hμ 0 le_rfl
  rw [one_mul]
  rcases hq.eq_or_lt with rfl|h
  · rw [quadratic_formula,hzero,mul_zero,zero_mul,sub_zero,sub_zero,mul_assoc]
    exact mul_nonneg (by norm_num) (mul_self_nonneg _)
  · have he : moment 0 = mass := by ext x; simp [moment,mass]
    exact Q_nonneg hp h (he ▸ hzero)

lemma negative_base (hp : 2 ≤ p) (hq : p ≤ 4) : HasSign p (-1) 1 := by
  rcases hp.eq_or_lt with he|h
  · subst p
    intro μ hμ
    simp [quadratic_formula,hμ 0 (by decide),hμ 1 (by decide)]
  · have hp' : 0 < p-2 := by linarith
    have ht := (positive_base hp' (by linarith)).raise hp'
    rw [sub_add_cancel] at ht
    exact ht

/-- Sign in the exponent range of logarithmic improvements. -/
theorem log_sign {k : ℕ} {p : ℝ} (hp : 4*(k:ℝ) < p) (hq : p < 4*(k:ℝ)+2)
    {μ : Atom} (hμ : Vanishes (2*k) μ) : 0 ≤ Q p μ μ := by
  have ht : 0 < p-4*(k:ℝ) := by linarith
  have hs := (positive_base ht (by linarith)).raise_pairs ht k
  rw [show 4*(k:ℝ)+(p-4*(k:ℝ)) = p by ring,Nat.add_zero] at hs
  simpa only [one_mul] using hs μ hμ

/-- Sign in the full closed exponent range of linear bounds. -/
theorem linear_sign {k : ℕ} {p : ℝ} (hp : 4*(k:ℝ)+2 ≤ p) (hq : p ≤ 4*(k:ℝ)+4)
    {μ : Atom} (hμ : Vanishes (2*k+1) μ) : Q p μ μ ≤ 0 := by
  have ht : 2 ≤ p-4*(k:ℝ) := by linarith
  have hs := (negative_base ht (by linarith)).raise_pairs (by linarith) k
  rw [show 4*(k:ℝ)+(p-4*(k:ℝ)) = p by ring] at hs
  simpa only [neg_one_mul,neg_nonneg] using hs μ hμ

end Equilateral.Upper
