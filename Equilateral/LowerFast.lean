import Equilateral.LowerLookup

/-!
# A single lookup pulse

A radius `r` at gain `g⁻¹` is realized at the physical position
`w^(1/p) g^(2/p) r`. Its self-pairing is independent of the gain.
The gain ratio in two different blocks makes their interaction small.
-/
noncomputable section
open Set
namespace Equilateral.Lower

@[simp] theorem fast_zero_left (p g s : ℝ) : fast p g 0 s = 0 := by simp [fast]
@[simp] theorem fast_zero_right (p g r : ℝ) : fast p g r 0 = 0 := by simp [fast]

theorem fast_one (p r s : ℝ) : fast p 1 r s = Q p (D r) (D s) := by simp [fast]

theorem fast_self {p : ℝ} (hp : 0 < p) (r : ℝ) : fast p 1 r r = 2 * |r| ^ p := by
  rw [fast_one, Q_D_self hp]

theorem continuous_fast {X : Type} [TopologicalSpace X] {p : ℝ} (hp : 0 < p)
    (g : ℝ) {r s : X → ℝ} (hr : Continuous r) (hs : Continuous s) :
    Continuous (fun x ↦ fast p g (r x) (s x)) := by
  simp only [fast, Q_D_D hp]
  fun_prop (disch := exact Or.inr hp.le)

/-- Scalar passed to the physical table. -/
def pulse (p w g r : ℝ) : ℝ := w^(1/p) * (g^(2/p) * r)

private theorem pulse_scale {p w g : ℝ} (hp : 0 < p) (hw : 0 ≤ w) (hg : 0 < g) :
    (w ^ (1/p) * g ^ (2/p)) ^ p = w * g^2 := by
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hw,
    ← Real.rpow_mul hg.le, div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne',
    Real.rpow_one, Real.rpow_two]

theorem pulse_pair {p w g h : ℝ} (hp : 0 < p) (hw : 0 ≤ w) (hg : 0 < g) (hh : 0 < h)
    (r s a b : ℝ) :
    Q p ((a * g⁻¹) • D (pulse p w g r)) ((b * h⁻¹) • D (pulse p w h s)) =
      w * (a*b) * fast p (g/h) s r := by
  let z := w^(1/p) * h^(2/p)
  have h₁ : D (pulse p w g r) = dilate z (D ((g/h)^(2/p)*r)) := by
    rw [dilate_D, Real.div_rpow hg.le hh.le]
    unfold pulse z
    congr 1
    have hh' := Real.rpow_pos_of_pos hh (2/p)
    field_simp
  have h₂ : D (pulse p w h s) = dilate z (D s) := by
    rw [dilate_D]
    unfold z pulse
    rw [mul_assoc]
  have h₃ : |z|^p = w * h^2 := by
    rw [abs_of_nonneg (by unfold z; positivity)]
    exact pulse_scale hp hw hh
  rw [h₁,h₂,Q_smul_left,map_smul,smul_eq_mul,Q_dilate,h₃, Q_comm p _ (D s)]
  unfold fast
  field_simp

namespace Plan
open Stage
variable {p : ℝ} {b M J : ℕ} (P : Plan p b M J)

theorem lookup_tol (j : Fin J) : P.tol j ≤ P.ε ^ 2 * frac b j ^ 10 := by
  unfold tol r
  push_cast
  exact P.B.tolerance j

theorem lookup_gap (j : Fin J) : P.C / P.sep j ≤ P.tol j := by
  have h := P.B.gap_small j
  change 128 * P.C * (2:ℝ) ^ P.B.a j * (2 ^ P.B.t j) ^ 4 / P.sep j ≤ _ at h
  unfold tol r
  push_cast
  refine le_trans (div_le_div_of_nonneg_right ?_ (P.sep_pos j).le) h
  have hc := P.Cpos
  calc
    P.C ≤ 128 * P.C := by linarith
    _ ≤ 128 * P.C * (2:ℝ) ^ P.B.a j :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ (by norm_num)))

variable [NeZero J] {i k : Stage J b}

theorem lookup_speed (hi : P.n k < P.n i) {y : ℝ} (hy : 0 < y)
    (hxy : P.H i / P.H k ≤ y^2) :
    16 ≤ y^P.L ∧
      P.C * (y^P.L)^(1-2/p) * (P.H i / P.H k) ≤ P.tol (level i k) := by
  let j := level i k
  let x := P.H i / P.H k
  have hx : P.sep j ≤ x := P.H_ratio hi
  have hx0 : 0 < x := (P.sep_pos j).trans_le hx
  have hz : (16:ℝ)^2 ≤ P.sep j := by
    unfold sep
    rw [mul_comm 2 (P.B.g j), pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (P.B.gain j) 2
  have hy16 : 16 ≤ y := by nlinarith only [hy,hz,hx,hxy]
  have hy1 : 1 ≤ y := by linarith only [hy16]
  have h₁ : (y^P.L)^(1-2/p) ≤ (y^4)⁻¹ := by
    rw [← Real.rpow_natCast_mul hy.le, ← Real.rpow_natCast y 4, ← Real.rpow_neg hy.le]
    apply Real.rpow_le_rpow_of_exponent_le hy1
    norm_num
    linarith only [P.speed]
  have h₂ : x * P.sep j ≤ y^4 := by
    rw [show (4:ℕ) = 2+2 by decide, pow_add]
    exact mul_le_mul hxy (hx.trans hxy) (P.sep_pos _).le (sq_nonneg _)
  have hc := P.Cpos
  refine ⟨hy16.trans (le_self_pow₀ hy1 P.Lpos.ne'), ?_⟩
  calc
    _ ≤ P.C * (y^4)⁻¹ * x := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ hc.le) hx0.le
    _ ≤ P.C * (x * P.sep j)⁻¹ * x := by
      have hs := P.sep_pos j
      gcongr
    _ = P.C / P.sep j := by have hs := P.sep_pos j; field_simp
    _ ≤ _ := P.lookup_gap j

theorem dense_speed (hi : P.n k < P.n i) :
    16 ≤ P.H i^P.L / P.H k^P.L ∧
    P.C * (P.H i^P.L / P.H k^P.L)^(1-2/p) * (P.H i / P.H k) ≤ P.tol (level i k) := by
  rw [← div_pow]
  apply P.lookup_speed hi (div_pos (P.Hpos _) (P.Hpos _))
  apply le_self_pow₀ _ (by decide)
  exact le_trans (by norm_num : (1:ℝ) ≤ 16) ((P.sep_lower _).trans (P.H_ratio hi))

theorem sparse_speed (hi : P.n k < P.n i) {v : Fin J} (hv : v < level i k) :
    16 ≤ P.Hhigh i v^P.L / P.Hhigh k v^P.L ∧
    P.C * (P.Hhigh i v^P.L / P.Hhigh k v^P.L)^(1-2/p) * (P.H i / P.H k) ≤
      P.tol (level i k) := by
  rw [← div_pow]
  exact P.lookup_speed hi (div_pos (P.Hhigh_pos _ _) (P.Hhigh_pos _ _)) (P.Hhigh_ratio hi hv)

end Plan
end Equilateral.Lower
