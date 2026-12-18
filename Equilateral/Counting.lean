import Equilateral.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Passing from geometric sequences of dimensions to all large dimensions

`h = b^r` counts the stages. For each stage count, doubling the auxiliary
field order multiplies the dimension budget by four. The two floors used
below choose the stage count and the last field order that fits the budget.
-/
namespace Equilateral

/-- The lower bound, with a constant allowed to depend on the exponent. -/
def LogLowerBound (p : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ m : ℕ, c * n * Real.log n ≤ m ∧ HasConfig p n m

/-- Data required at the discrete stage and field sizes. -/
def GeometricFamily (p : ℝ) (b A C r₀ : ℕ) : Prop :=
  ∀ r : ℕ, r₀ ≤ r → ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ (b ^ r * A) ∧
    ∀ j : ℕ, ∃ m : ℕ, (4 ^ j * N) * b ^ r ≤ C * m ∧ HasConfig p (4 ^ j * N) m

/-- The largest power of a base that fits after multiplication by `w`. -/
theorem bracket_pow {b w n r₀ : ℕ} (hb : 1 < b) (hw : 0 < w) (hn : b ^ r₀ * w ≤ n) :
    ∃ r : ℕ, r₀ ≤ r ∧ b ^ r * w ≤ n ∧ n < b ^ (r + 1) * w := by
  have h := (Nat.le_div_iff_mul_le hw).mpr hn
  have hn' : n / w ≠ 0 := (lt_of_lt_of_le (pow_pos (by omega : 0 < b) r₀) h).ne'
  refine ⟨Nat.log b (n / w), Nat.le_log_of_pow_le hb h,
    (Nat.le_div_iff_mul_le hw).mp (Nat.pow_log_le_self b hn'), ?_⟩
  exact lt_of_not_ge (fun he ↦
    (Nat.lt_pow_succ_log_self hb _).not_ge ((Nat.le_div_iff_mul_le hw).mpr he))

/-- The finite, integral form of the dimension argument. -/
theorem GeometricFamily.interpolate {p : ℝ} {b A C r₀ : ℕ}
    (fam : GeometricFamily p b A C r₀) (hp : p ≠ 0) (hb : 1 < b) (hA : 0 < A)
    (n : ℕ) (hn : 2 ^ (b ^ r₀ * A) ≤ n) :
    ∃ m : ℕ, n * (Nat.log 2 n + 1) ≤ (4 * b * A * C) * m ∧ HasConfig p n m := by
  have hn' := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  obtain ⟨r, hr, hr₁, hr₂⟩ := bracket_pow hb hA hn'
  obtain ⟨N, hN, hsize, hstage⟩ := fam r hr
  have hnp : n ≠ 0 := (lt_of_lt_of_le (by positivity) hn).ne'
  have hNn : 4 ^ (0 : ℕ) * N ≤ n := by
    rw [pow_zero, one_mul]
    exact hsize.trans ((Nat.pow_le_pow_right (by decide) hr₁).trans
      (Nat.pow_log_le_self 2 hnp))
  obtain ⟨j, -, hj₁, hj₂⟩ := bracket_pow (by decide : 1 < 4) hN hNn
  obtain ⟨m, hm, hx⟩ := hstage j
  refine ⟨m, ?_, hx.pad hp hj₁⟩
  calc
    n * (Nat.log 2 n + 1) ≤ (4 ^ (j+1) * N) * (b ^ (r+1) * A) :=
      Nat.mul_le_mul hj₂.le hr₂
    _ = 4 * b * A * ((4 ^ j * N) * b ^ r) := by ring
    _ ≤ 4 * b * A * (C * m) := Nat.mul_le_mul_left _ hm
    _ = (4 * b * A * C) * m := by ring

theorem log_le_log2_succ (n : ℕ) (hn : 0 < n) :
    Real.log n ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
  have hn' : (n : ℝ) ≤ 2 ^ (Nat.log 2 n + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  calc
    Real.log n ≤ Real.log (2 ^ (Nat.log 2 n + 1) : ℝ) :=
      Real.log_le_log (by positivity) hn'
    _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * 1 := by
      gcongr
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ = _ := mul_one _

/-- The constant `1 / (4 b A C)` works in all dimensions beyond the first budget. -/
theorem GeometricFamily.lowerBound {p : ℝ} {b A C r₀ : ℕ}
    (fam : GeometricFamily p b A C r₀) (hp : p ≠ 0) (hb : 1 < b) (hA : 0 < A)
    (hC : 0 < C) : LogLowerBound p := by
  let K := 4 * b * A * C
  have hb' : 0 < b := by omega
  have hK : 0 < (K : ℝ) := by unfold K; positivity
  refine ⟨(K : ℝ)⁻¹, by positivity, 2 ^ (b ^ r₀ * A), fun n hn ↦ ?_⟩
  obtain ⟨m, hm, hx⟩ := fam.interpolate hp hb hA n hn
  refine ⟨m, ?_, hx⟩
  rw [mul_assoc, inv_mul_le_iff₀ hK]
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  calc
    (n : ℝ) * Real.log n ≤ n * ((Nat.log 2 n + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (log_le_log2_succ n hn') (by positivity)
    _ ≤ (K : ℝ) * m := by exact_mod_cast hm

end Equilateral
