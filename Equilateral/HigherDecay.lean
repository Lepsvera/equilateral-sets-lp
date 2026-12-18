import Equilateral.HigherPackets
import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# Decay of the correlation of a moment packet

The only scalar function needed by the orthogonalization is the correlation
of the packet with its dilation by a positive real. For the logarithmic
derivative, write `t*y = x - (x-t*y)`. Both resulting terms then have the
same moment cancellation as the undifferentiated correlation.
-/

noncomputable section
open Finset Set Filter
open scoped Classical Topology
namespace Equilateral.Higher

/-- Correlation with a dilated copy of the same row. -/
def profile (p : ℝ) (τ : Atom) (t : ℝ) : ℝ := Q p τ (dilate t τ)

@[simp] lemma profile_one (p : ℝ) (τ : Atom) : profile p τ 1 = Q p τ τ := by
  simp [profile]

lemma profile_ratio (p : ℝ) (τ : Atom) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Q p (dilate a τ) (dilate b τ) = b ^ p * profile p τ (a/b) := by
  rw [profile, ← Q_dilate_pos p hb, dilate_dilate, mul_div_cancel₀ _ hb.ne', Q_comm]

lemma profile_symmetric (p : ℝ) (τ : Atom) {t : ℝ} (ht : 0 < t) :
    profile p τ t = t ^ p * profile p τ t⁻¹ := by
  simpa [profile] using profile_ratio p τ 1 ht

lemma profile_deriv_one {p : ℝ} {τ : Atom} (h : ContDiff ℝ 1 (profile p τ)) :
    deriv (profile p τ) 1 = p * Q p τ τ / 2 := by
  have hd := (h.differentiable one_ne_zero 1).hasDerivAt
  have hi := (hasDerivAt_id' (1 : ℝ)).inv one_ne_zero
  have hf := Real.hasDerivAt_rpow_const (p := p) (x := 1) (Or.inl one_ne_zero)
  have h1 := (h.differentiable one_ne_zero (1:ℝ)⁻¹).hasDerivAt.comp 1 hi
  have h2 := hf.mul h1
  have he : profile p τ =ᶠ[𝓝 1] (fun t : ℝ ↦ t ^ p * profile p τ t⁻¹) := by
    filter_upwards [lt_mem_nhds zero_lt_one] with t ht using profile_symmetric p τ ht
  have he' := hd.unique (h2.congr_of_eventuallyEq he)
  simp only [Function.comp_apply, inv_one, profile_one, Real.one_rpow, one_pow, div_one,
    mul_one, one_mul] at he'
  linarith

namespace Packet
variable {ι : Type} [Fintype ι] (P : Packet ι)

lemma profile_apply (p t : ℝ) :
    profile p P.atoms t =
      ∑ i, ∑ j, P.w i * P.w j * (-|P.x i - t * P.x j| ^ p) := by
  simpa only [profile, dilate_one, one_mul] using P.pair_formula p 1 t

lemma profile_hasDerivAt {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (profile p P.atoms)
      (∑ i, ∑ j, P.w i * P.w j * (p * |P.x i - t * P.x j| ^ (p-2) *
        (P.x i - t * P.x j) * P.x j)) t := by
  rw [show profile p P.atoms = _ from funext (P.profile_apply p)]
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
  have hx := ((hasDerivAt_id' t).mul_const (P.x j)).const_sub (P.x i)
  have hd := (hasDerivAt_abs_rpow (P.x i - t * P.x j) hp).comp t hx
  simpa only [Function.comp_def, Pi.neg_apply, one_mul, mul_neg, neg_neg] using
    hd.neg.const_mul (P.w i * P.w j)

lemma profile_smooth {p : ℝ} (hp : 2 ≤ p) : ContDiff ℝ 1 (profile p P.atoms) := by
  have hd := P.profile_hasDerivAt (p := p) (by linarith)
  refine contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hd t).differentiableAt, ?_⟩
  rw [show deriv (profile p P.atoms) = _ from funext (fun t ↦ (hd t).deriv)]
  have hn : 0 ≤ p-2 := by linarith
  fun_prop (disch := first | exact Or.inr hn | assumption)

variable [Nonempty ι]

/-- On a fixed interval to the right of zero, all pairs are separated. -/
private lemma separation : ∃ b : ℝ, 0 < b ∧
    ∀ t : ℝ, 0 < t → t ≤ b → ∀ i j, t * P.x j / P.x i ≤ 1/2 := by
  let f (a : ι × ι) := P.x a.1 / (2 * P.x a.2)
  obtain ⟨a, _, ha⟩ := exists_min_image univ f univ_nonempty
  refine ⟨f a, div_pos (P.pos _) (mul_pos (by norm_num) (P.pos _)), fun t _ ht i j ↦ ?_⟩
  have hij : t ≤ P.x i / (2 * P.x j) := ht.trans (ha (i,j) (mem_univ _))
  rw [le_div_iff₀ (mul_pos (by norm_num) (P.pos _))] at hij
  rw [div_le_iff₀ (P.pos _)]
  nlinarith

/-- Auxiliary sum for the profile and its logarithmic derivative. -/
def weighted (p s t : ℝ) : ℝ :=
  ∑ i, ∑ j, P.w i * P.w j * (P.x i ^ s * |P.x i - t * P.x j| ^ (p-s))

omit [Nonempty ι] in
private lemma weighted_bound {p : ℝ} {m : ℕ} (h : P.Cancels p m) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      (∀ i j, t * P.x j / P.x i ≤ 1/2) → |P.weighted p s t| ≤ C * t ^ (m+1) := by
  have hc : ContDiffOn ℝ (m + 1) (fun x : ℝ ↦ x ^ (p-s)) (Icc (1 - 1/2) 1) := by
    intro x hx
    exact (Real.contDiffAt_rpow_const_of_ne (by linarith [hx.1] : x ≠ 0)).contDiffWithinAt
  obtain ⟨A, hA, ht⟩ := trunc_rem (r := m) (by norm_num) (by norm_num) hc
  let B i j := |P.w i * P.w j| * (P.x i ^ s * (A * P.x i ^ (p-s) * (P.x j/P.x i) ^ (m+1)))
  have hB i j : 0 ≤ B i j := by
    have := P.pos i
    have := P.pos j
    unfold B
    positivity
  have hB' : 0 ≤ ∑ i, ∑ j, B i j := sum_nonneg (fun i _ ↦ sum_nonneg (fun j _ ↦ hB i j))
  refine ⟨(∑ i, ∑ j, B i j) + 1, by linarith, fun t ht' hsmall ↦ ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (pow_nonneg ht'.le (m+1)))
  rw [weighted, ← sub_zero (∑ i, ∑ j, _), ← P.cancel_trunc h s t]
  simp only [← sum_sub_distrib, ← mul_sub, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_))
  have hi := P.pos i
  have hj := P.pos j
  rw [abs_mul, abs_mul (P.x i ^ s), abs_of_pos (Real.rpow_pos_of_pos hi s)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ht _ _ hi (mul_pos ht' hj) (hsmall i j)) (by positivity)) (by positivity)).trans_eq ?_
  unfold B
  rw [mul_div_assoc, mul_pow]
  ring

omit [Nonempty ι] in
lemma log_derivative {p : ℝ} (hp : 1 < p) {t : ℝ} (hsmall : ∀ i j, t * P.x j / P.x i ≤ 1/2) :
    t * deriv (profile p P.atoms) t = p * (P.weighted p 1 t - P.weighted p 0 t) := by
  rw [(P.profile_hasDerivAt hp t).deriv, weighted, weighted]
  simp only [Real.rpow_one, Real.rpow_zero, one_mul, sub_zero, ← sum_sub_distrib, Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  have hx : 0 < P.x i - t * P.x j := by
    have := (div_le_iff₀ (P.pos i)).mp (hsmall i j)
    linarith [P.pos i]
  rw [abs_of_pos hx]
  generalize he : P.x i - t * P.x j = z at *
  rw [show z ^ (p-1) = z ^ (p-2) * z by
    rw [← Real.rpow_add_one hx.ne']; ring_nf,
    show z ^ p = z ^ (p-2) * z ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx]; push_cast; ring_nf]
  rw [← he]
  ring

/-- Uniform decay for the value and logarithmic derivative, including comparable scales. -/
theorem profile_control {p : ℝ} {m : ℕ} (hp : 2 ≤ p) (h : P.Cancels p m) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 4 →
      |profile p P.atoms t| + |t * deriv (profile p P.atoms) t| ≤ C * t ^ (m+1) := by
  obtain ⟨b,hb,hs⟩ := P.separation
  obtain ⟨C₀,h₀,hz⟩ := P.weighted_bound h 0
  obtain ⟨C₁,h₁,ho⟩ := P.weighted_bound h 1
  let f := profile p P.atoms
  let A := C₀ + p * (C₁ + C₀)
  have hp' : 0 < p := by linarith
  have hA : 0 < A := by unfold A; positivity
  have s := P.profile_smooth hp
  have hd : Continuous (deriv f) := (contDiff_one_iff_deriv.mp s).2
  have hf : Continuous f := s.continuous
  have hc : ContinuousOn (fun t ↦ (|f t| + |t * deriv f t|) / t ^ (m+1)) (Icc b 4) :=
    ((hf.abs.add (continuous_id.mul hd).abs).continuousOn).div
      ((continuous_id.pow _).continuousOn) (fun t ht ↦ pow_ne_zero _ (hb.trans_le ht.1).ne')
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max A B, lt_max_of_lt_left hA, fun t ht h4 ↦ ?_⟩
  rcases le_total t b with htb|hbt
  · have ht' := hs t ht htb
    have he : profile p P.atoms t = -P.weighted p 0 t := by
      simp only [P.profile_apply, weighted, Real.rpow_zero, one_mul, sub_zero, mul_neg, sum_neg_distrib]
    rw [he, abs_neg, P.log_derivative (by linarith : 1 < p) ht', abs_mul, abs_of_pos hp']
    refine (add_le_add (hz _ ht ht') (mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (ho _ ht ht') (hz _ ht ht'))) hp'.le)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left A B) (by positivity))
    unfold A
    exact le_of_eq (by ring)
  · have hu := hB t ⟨hbt, h4⟩
    rw [Real.norm_eq_abs] at hu
    exact (div_le_iff₀ (pow_pos ht (m + 1))).mp
      (((le_abs_self _).trans hu).trans (le_max_right A B))

end Packet
end Equilateral.Higher
