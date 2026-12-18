import Equilateral.LowerSparse

/-!
# Equalizing all diagonal energies

One dense lookup absorbs both the variation of the main energy and the
cost of the sparse corrections. On the box its radius stays in [1,4].
The inverse power needed to choose this radius is nonexpanding there.
-/
noncomputable section
open scoped Classical
open Set (Icc)
namespace Equilateral.Lower.Plan
open Stage

private theorem pow_sub {p u v : ℝ} (hp : 1 ≤ p) (hu : 1 ≤ u) (hv : u ≤ v) :
    v - u ≤ v ^ p - u ^ p := by
  have hu' := zero_lt_one.trans_le hu
  have hv' := hu'.trans_le hv
  have h : u ^ (p-1) ≤ v ^ (p-1) :=
    Real.rpow_le_rpow hu'.le hv (sub_nonneg.mpr hp)
  have hs (x : ℝ) (hx : 0 < x) : x ^ p = x * x^(p-1) := by
    rw [Real.rpow_sub_one hx.ne']
    field_simp
  calc
    _ ≤ (v-u) * u^(p-1) :=
      le_mul_of_one_le_right (sub_nonneg.mpr hv) (Real.one_le_rpow hu (sub_nonneg.mpr hp))
    _ = v * u^(p-1) - u * u^(p-1) := sub_mul _ _ _
    _ ≤ v * v^(p-1) - u * u^(p-1) :=
      sub_le_sub (mul_le_mul_of_nonneg_left h hv'.le) le_rfl
    _ = _ := by rw [← hs u hu', ← hs v hv']

private theorem pow_abs {p u v : ℝ} (hp : 1 ≤ p) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    |u-v| ≤ |u^p - v^p| := by
  rcases le_total u v with h|h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm (u^p)]
    exact (pow_sub hp hu h).trans (le_abs_self _)
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (pow_sub hp hv h).trans (le_abs_self _)

variable {p : ℝ} {b M J : ℕ} [NeZero J] (P : Plan p b M J) (A : P.Energy)

def denseRadius (x : P.Cube) (β : P.Word) (i : Stage J b) : ℝ :=
  ((6 - A.val x β i - P.sparse x β i i)/2)^(1/p)

theorem denseRadius_cont (β : P.Word) (i : Stage J b) :
    Continuous (fun x ↦ P.denseRadius A x β i) := by
  unfold denseRadius
  exact (((continuous_const.sub (A.continuous β i)).sub (P.sparse_cont β i i)).div_const _).rpow_const
    (fun _ ↦ .inr (div_nonneg zero_le_one P.ppos.le))

theorem denseBase_mem {x : P.Cube} (hx : x ∈ P.box) (β : P.Word) (i : Stage J b) :
    (6 - A.val x β i - P.sparse x β i i)/2 ∈ Icc (1:ℝ) 3 := by
  obtain ⟨ha,ha'⟩ := A.range x hx β i
  obtain ⟨hs,hs'⟩ := P.sparse_range hx β i
  constructor <;> linarith [P.εle]

theorem denseRadius_mem {x : P.Cube} (hx : x ∈ P.box) (β : P.Word) (i : Stage J b) :
    P.denseRadius A x β i ∈ Icc (1:ℝ) 4 := by
  obtain ⟨hl,hr⟩ := P.denseBase_mem A hx β i
  refine ⟨Real.one_le_rpow hl (div_nonneg zero_le_one P.ppos.le), ?_⟩
  refine (Real.rpow_le_rpow_of_exponent_le hl ((div_le_one P.ppos).mpr P.hp)).trans ?_
  rw [Real.rpow_one]
  linarith

theorem denseRadius_pow {x : P.Cube} (hx : x ∈ P.box) (β : P.Word) (i : Stage J b) :
    P.denseRadius A x β i ^ p = (6 - A.val x β i - P.sparse x β i i)/2 := by
  have h := zero_le_one.trans (P.denseBase_mem A hx β i).1
  rw [denseRadius, ← Real.rpow_mul h, div_mul_cancel₀ _ P.ppos.ne', Real.rpow_one]

theorem denseRadius_good {x : P.Cube} (hx : x ∈ P.box) (β : P.Word) (i : Stage J b) (v : Fin J)
    (hf : P.fail v β = none) :
    P.denseRadius A x (P.clip (v.val+1) β) i = P.denseRadius A x (P.clip v.val β) i := by
  have h := P.sparse_step x β i i v
  rw [ite_eq_left hf, sub_eq_zero] at h
  rw [denseRadius, denseRadius, A.good x hx β i v hf, h]

theorem denseRadius_change {x : P.Cube} (hx : x ∈ P.box) (β : P.Word) (i : Stage J b)
    (v : Fin J) :
    |P.denseRadius A x (P.clip (v.val+1) β) i - P.denseRadius A x (P.clip v.val β) i| ≤
      96 * P.allowance v := by
  refine (pow_abs P.hp (P.denseRadius_mem A hx _ _).1 (P.denseRadius_mem A hx _ _).1).trans ?_
  rw [P.denseRadius_pow A hx, P.denseRadius_pow A hx]
  have hf := frac_pos b v
  have he := P.εpos
  have h : P.ε^2 * frac b v^9 ≤ P.allowance v := by
    unfold allowance
    exact mul_le_mul (pow_le_of_le_one he.le P.εle_one (by decide))
      (pow_le_pow_of_le_one hf.le (frac_le _ _) (by decide)) (by positivity) he.le
  obtain ⟨h₁,h₂⟩ := abs_le.mp (A.change x hx β i v)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (P.sparse_change hx β i v)
  rw [abs_le]
  constructor <;> linarith

def dense (x : P.Cube) (β : P.Word) (i k : Stage J b) : ℝ :=
  fast p (P.H i^P.L / P.H k^P.L) (P.denseRadius A x β k) (P.denseRadius A x β i)

theorem dense_cont (β : P.Word) (i k : Stage J b) :
    Continuous (fun x ↦ P.dense A x β i k) :=
  continuous_fast P.ppos _ (P.denseRadius_cont A β k) (P.denseRadius_cont A β i)

theorem dense_diag {x : P.Cube} (hx : x ∈ P.box) (β : P.Word) (i : Stage J b) :
    A.val x β i + (P.dense A x β i i + P.sparse x β i i) = 6 := by
  have hi := P.Hpos i
  rw [dense, div_self (by positivity), fast_self P.ppos,
    abs_of_pos (zero_lt_one.trans_le (P.denseRadius_mem A hx β i).1),
    P.denseRadius_pow A hx]
  ring

theorem dense_good {x : P.Cube} (hx : x ∈ P.box) (β : P.Word) (i k : Stage J b) (v : Fin J)
    (hf : P.fail v β = none) :
    P.dense A x (P.clip (v.val+1) β) i k = P.dense A x (P.clip v.val β) i k := by
  rw [dense, dense, P.denseRadius_good A hx _ _ _ hf, P.denseRadius_good A hx _ _ _ hf]

variable (h : Estimates P.toConstants) {i k : Stage J b}

include h in
theorem dense_small {x : P.Cube} (hx : x ∈ P.box) (β : P.Word) (hi : P.n k < P.n i) :
    |P.dense A x β i k| * (P.H i / P.H k) ≤ P.ε := by
  obtain ⟨hg,hg'⟩ := P.dense_speed hi
  have hs := P.denseRadius_mem A hx β i
  have hr := P.denseRadius_mem A hx β k
  have he := (h.fastBound _ hg _ hr _ hr _ hs _ hs).1
  refine (mul_le_mul_of_nonneg_right he (div_pos (P.Hpos i) (P.Hpos k)).le).trans
    (hg'.trans ((P.lookup_tol _).trans ?_))
  exact (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (frac_pos _ _).le
    (frac_le _ _))).trans (pow_le_of_le_one P.εpos.le P.εle_one (by decide))

include h in
theorem dense_change {x : P.Cube} (hx : x ∈ P.box) (β : P.Word) (v : Fin J)
    (hi : P.n k < P.n i) :
    |P.dense A x (P.clip (v.val+1) β) i k - P.dense A x (P.clip v.val β) i k| ≤
      P.allowance v * frac b (level i k)^2 := by
  obtain ⟨hg,hg'⟩ := P.dense_speed hi
  have e := (h.fastBound _ hg
    _ (P.denseRadius_mem A hx (P.clip (v.val+1) β) k) _ (P.denseRadius_mem A hx (P.clip v.val β) k)
    _ (P.denseRadius_mem A hx (P.clip (v.val+1) β) i) _ (P.denseRadius_mem A hx (P.clip v.val β) i)).2
  let j := level i k
  let a := P.C * (P.H i^P.L / P.H k^P.L)^(1-2/p)
  have ha : 0 ≤ a := mul_nonneg P.Cpos.le (Real.rpow_nonneg (by linarith only [hg]) _)
  have hb' : 1 ≤ P.H i / P.H k :=
    le_trans (by norm_num : (1:ℝ) ≤ 16) ((P.sep_lower _).trans (P.H_ratio hi))
  have ha' : a ≤ P.ε^2 * frac b j^10 :=
    (le_mul_of_one_le_right ha hb').trans (hg'.trans (P.lookup_tol j))
  have hf := frac_pos b j
  have hε := P.εpos
  have hc : 192 * a ≤ frac b j ^ 2 := by
    calc
      _ ≤ 192 * (P.ε^2 * frac b j^10) := by gcongr
      _ = 192 * P.ε^2 * frac b j^10 := (mul_assoc _ _ _).symm
      _ ≤ 1 * frac b j^2 := by
        exact mul_le_mul (by nlinarith [P.εle]) (pow_le_pow_of_le_one hf.le
          (frac_le b j) (by decide)) (by positivity) zero_le_one
      _ = _ := one_mul _
  refine e.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (P.denseRadius_change A hx β k v) (P.denseRadius_change A hx β i v)) ha).trans ?_)
  change a * _ ≤ P.allowance v * frac b j^2
  calc
    _ = P.allowance v * (192*a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (P.allowance_pos _).le

end Equilateral.Lower.Plan
