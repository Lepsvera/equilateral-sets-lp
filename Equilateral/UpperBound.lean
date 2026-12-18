import Equilateral.UpperEstimate
import Equilateral.UpperSign
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite upper bounds on the two kinds of intervals

In the open intervals we give bounds both in terms of an integer binary
logarithm and in terms of the natural logarithm. The closed intervals have
the explicit linear coefficient, including their two endpoints.
-/
namespace Equilateral.Upper

variable {k n m : ℕ} {p : ℝ}

theorem linear (hp : 4*(k:ℝ)+2 ≤ p) (hq : p ≤ 4*(k:ℝ)+4)
    (h : HasConfig p n m) : m ≤ (2*k+1)*n + 1 := by
  have hp' : 0 < p := by linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨x,hx⟩ := h.unitPower hp'.ne'
  simpa only [Fintype.card_fin] using
    linear_of_nonpos hp' (fun _ hv ↦ linear_sign hp hq hv) hx

theorem dyadic (h₁ : 1 ≤ p) (hp : 4*(k:ℝ) < p) (hq : p < 4*(k:ℝ)+2) :
    ∃ C : ℕ, 0 < C ∧ ∀ n m : ℕ, 0 < n → HasConfig p n m →
      m ≤ C * n * (Nat.log 2 n + 1) :=
  log_of_nonneg h₁ fun _ hv ↦ log_sign hp hq hv

private theorem depth_log (hn : 1 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (2 * n) := by
  have h : (2:ℝ) ^ Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have h₁ := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h₁
  rw [Real.log_mul (by norm_num) (by positivity)]
  push_cast
  linarith

/-- Lemma A.3. A common list of interpolation nodes, with arbitrary
positive tolerance and an explicit natural-logarithm bound on the length. -/
theorem logarithmic_mesh {ε : ℝ} (hp : 1 ≤ p) (d : ℕ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ (I : Type) (_ : Fintype I) (y : I → ℝ),
        (Fintype.card I : ℝ) ≤ C * Real.log (2 * n) ∧
        ∀ x : ℝ, |x| ≤ 1 → ∃ w : I → ℝ,
          let r := dirac x - ∑ i, w i • dirac (y i)
          Vanishes d r ∧ Q p r r ≤ ε * (2^p * |x|^p + (n:ℝ)⁻¹) := by
  obtain ⟨C,hC,h⟩ := mesh_for hp d hε
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * (C:ℝ) / Real.log 2, by positivity, fun n hn ↦ ?_⟩
  obtain ⟨I,inst,y,hI,hy⟩ := h n hn
  refine ⟨I,inst,y,?_,hy⟩
  have hsize : Fintype.card I ≤ 2 * C * depth n := by
    have hd : 1 ≤ depth n := Nat.succ_pos _
    calc
      _ ≤ (depth n + 1) * C := hI
      _ ≤ (depth n + depth n) * C := Nat.mul_le_mul_right C (Nat.add_le_add_left hd _)
      _ = _ := by ring
  calc
    (Fintype.card I : ℝ) ≤ 2 * (C:ℝ) * (depth n : ℝ) := by exact_mod_cast hsize
    _ ≤ 2 * (C:ℝ) * (Real.log (2 * n) / Real.log 2) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hlog).mpr (depth_log hn)) (by positivity)
    _ = _ := by ring

/-- The upper bound with log(2n), valid already in dimension one. -/
theorem logarithmic_all (h₁ : 1 ≤ p) (hp : 4*(k:ℝ) < p) (hq : p < 4*(k:ℝ)+2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 1 ≤ n → HasConfig p n m →
      (m:ℝ) ≤ C * n * Real.log (2 * n) := by
  obtain ⟨C,hC,h⟩ := dyadic h₁ hp hq
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(C:ℝ) / Real.log 2, by positivity, fun n m hn hc ↦ ?_⟩
  calc
    (m:ℝ) ≤ C * (n:ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
      exact_mod_cast h n m hn hc
    _ ≤ C * (n:ℝ) * (Real.log (2 * n) / Real.log 2) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hlog).mpr (depth_log hn)) (by positivity)
    _ = _ := by ring

theorem logarithmic (h₁ : 1 ≤ p) (hp : 4*(k:ℝ) < p) (hq : p < 4*(k:ℝ)+2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 2 ≤ n → HasConfig p n m →
      (m:ℝ) ≤ C * n * Real.log n := by
  obtain ⟨C,hC,h⟩ := logarithmic_all h₁ hp hq
  refine ⟨2 * C, by positivity, fun n m hn hc ↦ ?_⟩
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hn : (2:ℝ) ≤ n)
  calc
    (m:ℝ) ≤ C * n * Real.log (2 * n) := h n m (by omega) hc
    _ ≤ C * n * (2 * Real.log n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.log_mul (by norm_num) (by positivity)]
      linarith
    _ = _ := by ring

end Equilateral.Upper
