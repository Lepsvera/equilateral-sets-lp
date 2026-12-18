import Equilateral.Atoms
import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Kernel estimates below the Euclidean exponent

Normalize the longer length to one before applying the mean value theorem.
All derivatives of powers in these estimates are taken on [1/2,4], even at
the endpoint p = 1. The scale dependence then comes entirely from homogeneity.
-/
noncomputable section

open Set
namespace Equilateral.Lower

/-- A convenient one-variable mean value estimate. -/
private lemma mvt {f f' : ℝ → ℝ} {a b C : ℝ} (s : Set ℝ) (hs : Convex ℝ s)
    (ha : a ∈ s) (hb : b ∈ s)
    (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) (hC : ∀ x ∈ s, |f' x| ≤ C) :
    |f b - f a| ≤ C * |b - a| := by
  simpa only [Real.norm_eq_abs] using
    hs.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := f') (fun x hx ↦ (hf x hx).hasDerivWithinAt)
      (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hC x hx) ha hb

private def regular (x : ℝ) : Prop := x ∈ Icc (1/2 : ℝ) 4

private lemma regular.pos {x : ℝ} (h : regular x) : 0 < x := lt_of_lt_of_le (by norm_num) h.1

private lemma pow_lipschitz (q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, regular x → regular y →
      |x ^ q - y ^ q| ≤ C * |x-y| := by
  have hc : ContinuousOn (fun x : ℝ ↦ q * x ^ (q-1)) (Icc (1/2 : ℝ) 4) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun _ hx ↦ Or.inl
      (regular.pos hx).ne'))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|C|+1, by positivity, fun x y hx hy ↦ ?_⟩
  apply mvt (f := fun t ↦ t ^ q) (f' := fun t ↦ q * t ^ (q-1)) _ (convex_Icc _ _) hy hx
  · exact fun t ht ↦ Real.hasDerivAt_rpow_const (.inl (regular.pos ht).ne')
  · intro t ht
    have h := hC t ht
    rw [Real.norm_eq_abs] at h
    exact h.trans (by linarith [le_abs_self C])

private lemma pow_remainder {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, |z| ≤ 1/2 →
      |1 - (1-z) ^ p - p*z| ≤ C * |z|^2 := by
  obtain ⟨C, hC, hL⟩ := pow_lipschitz (p-1)
  have hp' := zero_lt_one.trans_le hp
  refine ⟨p*C, by positivity, fun z hz ↦ ?_⟩
  let s := uIcc 1 (1-z)
  have h1 : regular 1 := ⟨by norm_num, by norm_num⟩
  have h2 : regular (1-z) := by
    obtain ⟨h, h'⟩ := abs_le.mp hz
    exact ⟨by linarith, by linarith⟩
  have hsub : s ⊆ Icc (1/2 : ℝ) 4 := uIcc_subset_Icc h1 h2
  let f (t : ℝ) := t ^ p - p*t
  let f' (t : ℝ) := p * t ^ (p-1) - p
  have hd (t : ℝ) (_ht : t ∈ s) : HasDerivAt f (f' t) t := by
    simpa only [f, f', mul_one, Pi.sub_def] using (Real.hasDerivAt_rpow_const (x := t) (Or.inr hp)).sub
      ((hasDerivAt_id' t).const_mul p)
  have hm (t : ℝ) (ht : t ∈ s) : |f' t| ≤ p * C * |z| := by
    have hdist : |t-1| ≤ |z| := by
      have := Real.dist_left_le_of_mem_uIcc ht
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm 1 t, sub_sub_cancel] at this
      exact this
    have h := hL t 1 (hsub ht) h1
    rw [Real.one_rpow] at h
    rw [show f' t = p * (t ^ (p-1) - 1) by unfold f'; ring, abs_mul, abs_of_pos hp', mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hdist hC.le)) hp'.le
  have h := mvt s (convex_uIcc _ _) right_mem_uIcc left_mem_uIcc hd hm
  rw [sub_sub_cancel, show f 1 - f (1-z) = 1 - (1-z) ^ p - p*z by
    unfold f; rw [Real.one_rpow]; ring] at h
  exact h.trans (by exact le_of_eq (by ring))

/-- The two terms killed by the reset in a separated pairing. -/
theorem far_estimate {p : ℝ} (hp : 1 ≤ p) (_hq : p < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ r y : ℝ, 0 < |y| → 2*|r| ≤ |y| →
      |Q p (D r) (D y) - |r|^p - p*r*(Real.sign y * |y|^(p-1))| ≤
        C * |r|^2 * |y|^(p-2) := by
  obtain ⟨C, hC, h⟩ := pow_remainder hp
  refine ⟨C, hC, fun r y hy hry ↦ ?_⟩
  have hy' := abs_pos.mp hy
  have hratio : |r/y| ≤ 1/2 := by rw [abs_div, div_le_iff₀ hy]; linarith
  have hsub : |r-y| = |y| * (1 - r/y) := by
    have hr := (abs_le.mp hratio).2
    rw [← abs_of_nonneg (by linarith : 0 ≤ 1 - r/y), ← abs_mul, mul_sub,
      mul_one, mul_div_cancel₀ _ hy', abs_sub_comm]
  have hs : Real.sign y / |y| = 1 / y := by
    rcases lt_or_gt_of_ne hy' with hneg | hpos
    · rw [Real.sign_of_neg hneg, abs_of_neg hneg, neg_div_neg_eq]
    · rw [Real.sign_of_pos hpos, abs_of_pos hpos]
  have hid : Q p (D r) (D y) - |r|^p - p*r*(Real.sign y * |y|^(p-1)) =
      |y|^p * (1 - (1-r/y)^p - p*(r/y)) := by
    rw [Q_D_D (zero_lt_one.trans_le hp), hsub, Real.mul_rpow hy.le
      (by linarith [(abs_le.mp hratio).2]), Real.rpow_sub_one hy.ne',
      show Real.sign y * (|y| ^ p / |y|) = (Real.sign y / |y|) * |y| ^ p by ring, hs]
    ring
  rw [hid, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy p)]
  refine (mul_le_mul_of_nonneg_left (h (r/y) hratio) (Real.rpow_nonneg hy.le p)).trans ?_
  rw [abs_div, div_pow, Real.rpow_sub hy, Real.rpow_two]
  exact le_of_eq (by ring)

/-- The gain-adjusted pairing in a channel with the faster scale ratio. -/
def fast (p g r s : ℝ) : ℝ := g⁻¹ * Q p (D r) (D (g^(2/p)*s))


private lemma regular_of_mem {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 4) : regular x :=
  ⟨by linarith [hx.1], hx.2⟩

private lemma shifted_regular {r s z : ℝ} (hr : r ∈ Icc (1 : ℝ) 4)
    (hs : s ∈ Icc (1 : ℝ) 4) (hz : 0 < z) (hz' : z ≤ 1/16) : regular (s-z*r) := by
  have hm := mul_le_mul hz' hr.2 (by linarith [hr.1]) (by norm_num)
  have hn : 0 ≤ z*r := mul_nonneg hz.le (by linarith [hr.1])
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- A bound uniform in the short increment. The factor `z` here will
compensate for multiplication by the large aperture gain. -/
private lemma increment_lipschitz {p B z r s s' : ℝ} (hp : 1 ≤ p) (hB : 0 < B)
    (hL : ∀ x y : ℝ, regular x → regular y → |x^(p-1) - y^(p-1)| ≤ B*|x-y|)
    (hz : 0 < z) (hz' : z ≤ 1/16) (hr : r ∈ Icc (1 : ℝ) 4)
    (hs : s ∈ Icc (1 : ℝ) 4) (hs' : s' ∈ Icc (1 : ℝ) 4) :
    |(s ^ p - (s-z*r)^p) - (s' ^ p - (s'-z*r)^p)| ≤ (4*p*B*z) * |s-s'| := by
  apply mvt (f := fun t ↦ t ^ p - (t-z*r)^p)
    (f' := fun t ↦ p * t ^ (p-1) - p * (t-z*r) ^ (p-1)) _ (convex_Icc _ _) hs' hs
  · intro t _
    have hd := ((hasDerivAt_id' t).sub_const (z*r)).rpow_const (Or.inr hp)
    simpa only [Pi.sub_def, one_mul] using
      (Real.hasDerivAt_rpow_const (x := t) (Or.inr hp)).sub hd
  · intro t ht
    have ht' := hL t (t-z*r) (regular_of_mem ht) (shifted_regular hr ht hz hz')
    have hrp : 0 < r := zero_lt_one.trans_le hr.1
    rw [sub_sub_cancel, abs_of_pos (mul_pos hz hrp)] at ht'
    rw [← mul_sub, abs_mul, abs_of_pos (zero_lt_one.trans_le hp)]
    calc
      _ ≤ p * (B * (z*r)) := mul_le_mul_of_nonneg_left ht' (zero_le_one.trans hp)
      _ ≤ p * (B * (z*4)) := by gcongr; exact hr.2
      _ = _ := by ring

private lemma fast_eq {p g r s : ℝ} (hp : 1 ≤ p) (hg : 0 < g)
    (hz' : (g ^ (2/p))⁻¹ ≤ 1/16)
    (hr : r ∈ Icc (1 : ℝ) 4) (hs : s ∈ Icc (1 : ℝ) 4) :
    fast p g r s = g⁻¹ * r ^ p + g * (s^p - (s - (g^(2/p))⁻¹*r)^p) := by
  have hp' := zero_lt_one.trans_le hp
  let a := g ^ (2/p)
  have ha : 0 < a := Real.rpow_pos_of_pos hg _
  have hpow : a ^ p = g ^ 2 := by
    unfold a
    rw [← Real.rpow_mul hg.le, div_mul_cancel₀ _ hp'.ne', Real.rpow_two]
  have ht : 0 < s - a⁻¹ * r := (shifted_regular hr hs (inv_pos.mpr ha) hz').pos
  have he : |r - a*s| = a * (s - a⁻¹*r) := by
    rw [abs_sub_comm, ← abs_of_pos (mul_pos ha ht), mul_sub, mul_inv_cancel_left₀ ha.ne']
  unfold fast
  rw [Q_D_D hp', abs_of_pos (zero_lt_one.trans_le hr.1),
    abs_of_pos (mul_pos ha (zero_lt_one.trans_le hs.1)), he,
    Real.mul_rpow ha.le (zero_le_one.trans hs.1), Real.mul_rpow ha.le ht.le, hpow]
  change g⁻¹ * (r^p + g^2 * s^p - g^2 * (s-a⁻¹*r)^p) =
    g⁻¹ * r^p + g * (s^p - (s-a⁻¹*r)^p)
  field_simp
  ring

/-- Uniform value and variation bounds on the normalized pair of dense radii. -/
theorem fast_estimate {p : ℝ} (hp : 1 ≤ p) (hq : p < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ, 16 ≤ g → ∀ r ∈ Icc (1 : ℝ) 4,
      ∀ r' ∈ Icc (1 : ℝ) 4, ∀ s ∈ Icc (1 : ℝ) 4, ∀ s' ∈ Icc (1 : ℝ) 4,
        |fast p g r s| ≤ C * g^(1-2/p) ∧
        |fast p g r s - fast p g r' s'| ≤ C * g^(1-2/p) * (|r-r'| + |s-s'|) := by
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨A, hA, hLp⟩ := pow_lipschitz p
  obtain ⟨B, hB, hLd⟩ := pow_lipschitz (p-1)
  let C := (4 : ℝ)^p + 4*A + 4*p*B
  have hCp : 0 < C := by unfold C; positivity
  refine ⟨C, hCp, fun g hgg r hr r' hr' s hs s' hs' ↦ ?_⟩
  have hg : 0 < g := by linarith
  have hg' : 1 ≤ g := by linarith
  let z := (g^(2/p))⁻¹
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ≤ 1/16 := by
    have ha : g ≤ g^(2/p) := by
      have hh := Real.rpow_le_rpow_of_exponent_le hg' ((one_le_div hp').mpr hq.le)
      simpa using hh
    rw [one_div]
    exact (inv_anti₀ (by norm_num) (hgg.trans ha))
  have he : g^(1-2/p) = g*z := by rw [Real.rpow_sub hg, Real.rpow_one, div_eq_mul_inv]
  have hgz : g⁻¹ ≤ g * z := by
    rw [← he, ← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hg'
    have hh : 2/p ≤ 2 := (div_le_iff₀ hp').mpr (by linarith)
    linarith
  have hvr := zero_lt_one.trans_le hr.1
  have hvr' := zero_lt_one.trans_le hr'.1
  rw [he, fast_eq hp hg hz' hr hs, fast_eq hp hg hz' hr' hs']
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hg), abs_of_pos hg,
      abs_of_pos (Real.rpow_pos_of_pos hvr p)]
    have h := hLp s (s-z*r) (regular_of_mem hs) (shifted_regular hr hs hz hz')
    rw [sub_sub_cancel, abs_of_pos (mul_pos hz hvr)] at h
    calc
      _ ≤ (g*z) * 4^p + g * (A * (z*4)) := by
        apply add_le_add
        · exact mul_le_mul hgz (Real.rpow_le_rpow hvr.le hr.2 hp'.le)
            (Real.rpow_nonneg hvr.le _) (by positivity)
        · exact mul_le_mul_of_nonneg_left (h.trans (by gcongr; exact hr.2)) hg.le
      _ = ((4:ℝ)^p + 4*A) * (g*z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (mul_pos hg hz).le
  · let H (x y : ℝ) := y ^ p - (y-z*x)^p
    have h₁ : |H r s - H r' s| ≤ A * (z * |r-r'|) := by
      have h := hLp (s-z*r') (s-z*r) (shifted_regular hr' hs hz hz')
        (shifted_regular hr hs hz hz')
      rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_pos hz] at h
      unfold H
      rw [sub_sub_sub_cancel_left]
      exact h
    have h₂ : |H r' s - H r' s'| ≤ (4*p*B*z) * |s-s'| :=
      increment_lipschitz hp hB hLd hz hz' hr' hs hs'
    have h₃ := (abs_sub_le (H r s) (H r' s) (H r' s')).trans (add_le_add h₁ h₂)
    change |g⁻¹ * r^p + g * H r s - (g⁻¹ * r'^p + g * H r' s')| ≤ _
    rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (inv_pos.mpr hg), abs_mul g, abs_of_pos hg]
    calc
      _ ≤ g*z * (A*|r-r'|) + g * (A*(z*|r-r'|) + 4*p*B*z*|s-s'|) :=
        add_le_add (mul_le_mul hgz (hLp _ _ (regular_of_mem hr) (regular_of_mem hr'))
          (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left h₃ hg.le)
      _ = (2*A * |r-r'| + 4*p*B * |s-s'|) * (g*z) := by ring
      _ ≤ (C * |r-r'| + C * |s-s'|) * (g*z) := by
        have hAC : 2*A ≤ C := by
          unfold C
          linarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 4) p,
            show 0 < 4*p*B by positivity]
        have hBC : 4*p*B ≤ C := le_add_of_nonneg_left (by positivity)
        gcongr
      _ = _ := by ring

end Equilateral.Lower
