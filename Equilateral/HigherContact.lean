import Equilateral.HigherDecay
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The principal terms in the higher row equations

We include a variable for the scale of each leading packet. The diagonal
equation sets its energy, while a contact at an earlier scale determines
that cross pairing. Both equations change sign on the appropriate faces.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Equilateral.Higher

variable {p : ℝ} {τ : Atom}

def Small (p t : ℝ) : Prop :=
  |t| ≤ 1/2 ∧ 3/4 ≤ (1+t)^p ∧ (1+t)^p ≤ 5/4

lemma Small.pos {t : ℝ} (h : Small p t) : 0 < 1+t := by linarith [(abs_le.mp h.1).1]

lemma Small.zero (p : ℝ) : Small p 0 := by norm_num [Small]

def contact (p : ℝ) (τ : Atom) (x y : ℝ) : ℝ :=
  Q p (dilate (1+x) τ - τ) (dilate (1+y) τ)

def selfChange (p : ℝ) (τ : Atom) (x : ℝ) : ℝ :=
  ((1+x)^p - 1) * Q p τ τ

structure Margin (p : ℝ) (τ : Atom) (a d : ℝ) : Prop where
  radius : 0 < a
  size : 0 < d
  small : ∀ x, |x| ≤ a → Small p x
  selfL : selfChange p τ (-a) ≤ -d
  selfR : d ≤ selfChange p τ a
  lower : ∀ y, |y| ≤ a → contact p τ (-a) y ≤ -d
  upper : ∀ y, |y| ≤ a → d ≤ contact p τ a y

private lemma contact_eq {x y : ℝ} (hy : 0 < 1+y) :
    contact p τ x y = (1+y)^p *
      (profile p τ ((1+x)/(1+y)) - profile p τ (1/(1+y))) := by
  rw [contact, map_sub, LinearMap.sub_apply, profile_ratio p τ _ hy,
    mul_sub, ← profile_ratio p τ 1 hy, dilate_one]

private lemma contact_step (hc : ContDiff ℝ 1 (profile p τ)) {a d : ℝ}
    (ha : 0 < a) (y : ℝ) (hy : 0 < 1+y)
    (h : ∀ x : ℝ, |x| ≤ a →
      d ≤ (1+y)^p * (deriv (profile p τ) ((1+x)/(1+y)) * (1/(1+y)))) :
    contact p τ (-a) y ≤ -(d*a) ∧ d*a ≤ contact p τ a y := by
  let g := profile p τ
  let f (x : ℝ) := (1+y)^p * g ((1+x)/(1+y))
  have hd (x : ℝ) : HasDerivAt f
      ((1+y)^p * (deriv g ((1+x)/(1+y)) * (1/(1+y)))) x := by
    have hu := ((hasDerivAt_id' x).const_add (1:ℝ)).div_const (1+y)
    exact ((hc.differentiable one_ne_zero _).hasDerivAt.comp x hu).const_mul _
  have hdf : Differentiable ℝ f := fun x ↦ (hd x).differentiableAt
  have hb : ∀ x ∈ interior (Icc (-a) a), d ≤ deriv f x := by
    intro x hx
    rw [(hd x).deriv]
    exact h _ (abs_le.mpr (interior_subset hx))
  have hs := (convex_Icc (-a) a).mul_sub_le_image_sub_of_le_deriv
    hdf.continuous.continuousOn hdf.differentiableOn hb
  have h0 : (0:ℝ) ∈ Icc (-a) a := ⟨by linarith, ha.le⟩
  have hl := hs _ (left_mem_Icc.mpr (by linarith)) 0 h0 (by linarith)
  have hr := hs 0 h0 _ (right_mem_Icc.mpr (by linarith)) ha.le
  have he (x : ℝ) : contact p τ x y = f x - f 0 := by
    rw [contact_eq hy, mul_sub]
    simp only [f,g,add_zero]
  rw [he,he]
  constructor <;> linarith

lemma margin_exists (hp : 0 < p) (he : 0 < Q p τ τ) (hc : ContDiff ℝ 1 (profile p τ)) :
    ∃ a d : ℝ, Margin p τ a d := by
  let g := profile p τ
  let d := p * Q p τ τ / 4
  have hd : 0 < d := by unfold d; positivity
  let F (u : ℝ × ℝ) := (1+u.2)^p * (deriv g ((1+u.1)/(1+u.2)) * (1/(1+u.2)))
  have hg : Continuous (deriv g) := (contDiff_one_iff_deriv.mp hc).2
  have hF : ContinuousAt F (0,0) := by
    unfold F
    fun_prop (disch := first | norm_num | exact Or.inr hp.le)
  have h0 : d < F (0,0) := by
    simp only [F,g,add_zero,div_one,profile_deriv_one hc,Real.one_rpow,one_mul,mul_one]
    unfold d
    linarith [mul_pos hp he]
  have hG : ContinuousAt (fun u : ℝ × ℝ ↦ (1 + u.1)^p) (0,0) := by
    fun_prop (disch := first | norm_num | exact Or.inr hp.le)
  have hr : ∀ᶠ u : ℝ × ℝ in 𝓝 (0,0), d < F u ∧
      (1+u.1)^p ∈ Ioo (3/4:ℝ) (5/4) := by
    exact (hF.eventually (lt_mem_nhds h0)).and
      (hG.eventually (Ioo_mem_nhds (by norm_num) (by norm_num)))
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp hr
  let a := min (ε/2) (1/2)
  have ha : 0 < a := by unfold a; positivity
  have hε' : a < ε := (min_le_left _ _).trans_lt (by linarith)
  have ha' : a ≤ 1/2 := min_le_right _ _
  have ball (x y : ℝ) (hx : |x| ≤ a) (hy : |y| ≤ a) :
      d < F (x,y) ∧ (1+x)^p ∈ Ioo (3/4:ℝ) (5/4) := by
    apply hb
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]
    exact max_lt (hx.trans_lt hε') (hy.trans_lt hε')
  have small (x : ℝ) (hx : |x| ≤ a) : Small p x := by
    have h := (ball x x hx hx).2
    exact ⟨hx.trans ha',h.1.le,h.2.le⟩
  have low : 0 < -selfChange p τ (-a) := by
    have hpow := Real.rpow_lt_one (by linarith : 0 ≤ 1 + -a) (by linarith) hp
    exact neg_pos.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hpow) he)
  have high : 0 < selfChange p τ a := by
    exact mul_pos (sub_pos.mpr (Real.one_lt_rpow (by linarith) hp)) he
  have hends (y : ℝ) (hy : |y| ≤ a) :
      contact p τ (-a) y ≤ -(d*a) ∧ d*a ≤ contact p τ a y :=
    contact_step hc ha y (small y hy).pos (fun x hx ↦ (ball x y hx hy).1.le)
  let b := min (-selfChange p τ (-a)) (selfChange p τ a)
  refine ⟨a,min b (d*a),ha,lt_min (lt_min low high) (mul_pos hd ha),small,?_,?_,?_,?_⟩
  · exact le_neg.mpr ((min_le_left _ _).trans (min_le_left _ _))
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact fun y hy ↦ (hends y hy).1.trans (neg_le_neg (min_le_right _ _))
  · exact fun y hy ↦ (min_le_right _ _).trans (hends y hy).2

end Equilateral.Higher
