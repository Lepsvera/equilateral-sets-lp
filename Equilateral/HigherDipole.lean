import Equilateral.Dilation
import Equilateral.WalshBasic
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr

/-!
# Energy bounds for sums of dipoles

We measure a signed sum of dipoles by the sum of absolute coefficients
times lengths. Its dual characterization below avoids fixing a presentation
of the atomic row. The energy estimate follows from the mean value theorem
on a ball of twice the larger radius.
-/

noncomputable section
open Finset
namespace Equilateral.Higher

variable {p L B C a b x y : ℝ} {μ ν : Atom}

def dipoleConstant (p L : ℝ) := 4 * (p * (2*L)^(p-2))

lemma dipoleConstant_pos (hp : 0 < p) (hL : 0 < L) : 0 < dipoleConstant p L := by
  unfold dipoleConstant; positivity

private lemma power_bound (hp : 2 ≤ p) (hy : |y| ≤ L)
    {v w : ℝ} (hv : |v| ≤ 2*|y|) (hw : |w| ≤ 2*|y|) :
    |(|v|^p - |w|^p)| ≤ p * (2*L)^(p-2) * (2*|y|) * |v-w| := by
  have hp' : 0 < p := by linarith
  have hs := convex_Icc (𝕜 := ℝ) (-(2*|y|)) (2*|y|)
  have h (t : ℝ) (ht : t ∈ Set.Icc (-(2*|y|)) (2*|y|)) :
      ‖p * |t|^(p-2) * t‖ ≤ p * (2*L)^(p-2) * (2*|y|) := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ p * |t|^(p-2))]
    have ht' := abs_le.mpr ht
    have hL := (abs_nonneg _).trans hy
    gcongr
    linarith
  simpa only [Real.norm_eq_abs] using
    hs.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hasDerivAt_abs_rpow t (by linarith : 1 < p)).hasDerivWithinAt)
      h (abs_le.mp hw) (abs_le.mp hv)

private lemma dipole_ordered (hp : 2 ≤ p) (hx : |x| ≤ |y|) (hy : |y| ≤ L) :
    |Q p (D x) (D y)| ≤ dipoleConstant p L * |x| * |y| := by
  have hp' : 0 < p := by linarith
  have hn := abs_nonneg y
  have hu := power_bound hp hy (v := x) (w := 0) (by linarith) (by simp)
  have hv := power_bound hp hy (v := y) (w := y-x) (by linarith)
    ((abs_sub _ _).trans (by linarith))
  rw [abs_zero,Real.zero_rpow hp'.ne',sub_zero,sub_zero] at hu
  rw [sub_sub_cancel,abs_sub_comm y x] at hv
  rw [Q_D_D hp',add_sub_assoc]
  exact (abs_add_le _ _).trans ((add_le_add hu hv).trans_eq (by unfold dipoleConstant; ring))

lemma dipole_bound (hp : 2 ≤ p) (hx : |x| ≤ L) (hy : |y| ≤ L) :
    |Q p (D x) (D y)| ≤ dipoleConstant p L * |x| * |y| := by
  rcases le_total |x| |y| with h|h
  · exact dipole_ordered hp h hy
  · rw [Q_comm,mul_right_comm]
    exact dipole_ordered hp h hx

/-- A bound for the weighted absolute mass of a row of radius at most L. -/
def Major (L B : ℝ) (μ : Atom) : Prop :=
  ∀ (F : Atom →ₗ[ℝ] ℝ) (A : ℝ), 0 ≤ A →
    (∀ x : ℝ, |x| ≤ L → |F (D x)| ≤ A * |x|) → |F μ| ≤ A * B

namespace Major

lemma zero (L : ℝ) : Major L 0 0 := by
  intro F A hA h; simp

lemma mono (h : Major L B μ) (hle : B ≤ C) : Major L C μ :=
  fun F A hA hf ↦ (h F A hA hf).trans (mul_le_mul_of_nonneg_left hle hA)

lemma single (hx : |x| ≤ L) : Major L |x| (D x) :=
  fun _ _ _ h ↦ h _ hx

lemma add (h : Major L B μ) (k : Major L C ν) : Major L (B+C) (μ+ν) := by
  intro F A hA hf
  rw [map_add,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (h F A hA hf) (k F A hA hf))

lemma smul (h : Major L B μ) (c : ℝ) : Major L (|c| * B) (c • μ) := by
  intro F A hA hf
  rw [map_smul,smul_eq_mul,abs_mul,mul_left_comm A]
  exact mul_le_mul_of_nonneg_left (h F A hA hf) (abs_nonneg _)

lemma sum {ι : Type} {S : Finset ι} {f : ι → Atom} {g : ι → ℝ}
    (h : ∀ i ∈ S, Major L (g i) (f i)) : Major L (∑ i ∈ S, g i) (∑ i ∈ S, f i) := by
  intro F A hA hf
  rw [map_sum,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ h i hi F A hA hf)

lemma scale (h : Major L B μ) {M : ℝ} (ha : |a| * L ≤ M) :
    Major M (|a| * B) (dilate a μ) := by
  intro F A hA hf
  rw [← mul_assoc]
  apply h (F.comp (dilate a)) (A*|a|) (by positivity)
  intro x hx
  rw [LinearMap.comp_apply,dilate_D,mul_assoc,← abs_mul]
  exact hf _ (by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans ha)

lemma table {Y : Type} [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y]
    {P : Label Y → ℝ} (h : ∀ v, |P v| ≤ L) (γ : Y) : Major L L (row P γ) := by
  have hn : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  have hu (v : Label Y) : Major L L (chi γ v • D (P v)) := by
    apply ((single (h v)).smul _).mono
    rcases chi_sign γ v with hv|hv <;> simpa [hv] using h v
  unfold row
  refine ((sum (g := fun _ ↦ L) (fun v _ ↦ hu v)).smul _).mono ?_
  rw [sum_const,card_univ,card_label,nsmul_eq_mul,abs_of_pos (by positivity)]
  exact le_of_eq (by field_simp)

lemma pair (hp : 2 ≤ p) (hL : 0 < L) (hB : 0 ≤ B)
    (h : Major L B μ) (k : Major L C ν) :
    |Q p μ ν| ≤ dipoleConstant p L * B * C := by
  have hD := dipoleConstant_pos (by linarith : 0 < p) hL
  apply k _ _ (by positivity)
  intro y hy
  rw [mul_right_comm]
  apply h ((Q p).flip (D y)) _ (by positivity)
  intro x hx
  rw [LinearMap.flip_apply,mul_right_comm]
  exact dipole_bound hp hx hy

lemma mixed (hp : 2 ≤ p) (hL : 0 < L) (hB : 0 ≤ B)
    (h : Major L B μ) (k : Major L C ν) (ha : 0 < a) (hab : a ≤ b) :
    |Q p (dilate a μ) (dilate b ν)| ≤ dipoleConstant p L * B * C * a * b^(p-1) := by
  have hb := ha.trans_le hab
  have hu : |a / b| * L ≤ L := by
    rw [abs_of_pos (by positivity)]
    exact mul_le_of_le_one_left hL.le ((div_le_one hb).mpr hab)
  have he : dilate a μ = dilate b (dilate (a/b) μ) := by
    rw [dilate_dilate,mul_div_cancel₀ _ hb.ne']
  rw [he,Q_dilate_pos _ hb,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hb _)]
  refine (mul_le_mul_of_nonneg_left (pair hp hL (mul_nonneg (abs_nonneg _) hB) (h.scale hu) k)
    (by positivity)).trans_eq ?_
  rw [Real.rpow_sub hb,Real.rpow_one,abs_of_pos (by positivity : 0 < a / b)]
  field_simp

end Major
end Equilateral.Higher
