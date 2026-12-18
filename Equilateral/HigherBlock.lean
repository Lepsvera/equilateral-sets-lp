import Equilateral.HigherGram

/-!
# Energy at failed tests

A nonzero micro word with a failed test has at most one surviving stage.
The energy of its block is the energy of this stage times a nonnegative
factor. At the zero micro word several stages can survive, but their
coefficients are exactly of the form controlled by the histogram estimate.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Higher.Charts
local notation "𝔽" => ZMod 2

variable {Y Z : Type} [Field Y] [Algebra 𝔽 Y] [Fintype Y]
    [AddCommGroup Z] [Module 𝔽 Z] [Fintype Z]
    {s C M : ℕ} {p E R : ℝ} {good : Finset Y}
    (A : Charts p E R C s good Z) (I : Isolator p R M good A.toSchedule)
    (j : ChartIdx s) (c : Yˣ) (x : I.X) (μ : Y × Z)

theorem block_vanish (h : ∀ t, row (A.block I j c t) (x,μ) = 0) :
    tableGram p (A.block I j c) (x,μ) (x,μ) = 0 := by
  simp [tableGram, gram, h]

theorem block_outside (h : μ.2 ∉ A.support j) :
    tableGram p (A.block I j c) (x,μ) (x,μ) = 0 := by
  refine A.block_vanish I j c x μ fun t => ?_
  by_contra ht
  exact h (A.block_supported I j c x μ ht)

theorem block_clean (hc : (x,μ) ∉ I.bad)
    (h : (localWord c μ).1 ∉ good ∨ ¬ A.toSchedule.ordinary j μ.2) :
    tableGram p (A.block I j c) (x,μ) (x,μ) = 0 := by
  refine A.block_vanish I j c x μ fun t => ?_
  by_contra ht
  have hs := A.block_supported I j c x μ ht
  obtain ⟨i,hi,_⟩ := A.block_active I j c x μ ht
  exact hi (I.clean j c x μ hc hs h i)

theorem block_success (hγ : (localWord c μ).1 ∈ good) (ho : A.toSchedule.ordinary j μ.2) :
    tableGram p (A.block I j c) (x,μ) (x,μ) = I.T * E := by
  rw [A.block_regular I j c x x μ 0 0 hγ ho rfl, ite_eq_left rfl]

/-- For a fixed failure class both the surviving stage and its squared
coefficient are independent of the multiplier. -/
theorem block_isolated (hR : 1 < R) (i : Stage s) (a : ℝ)
    (hw : I.w j c x μ i ^ 2 = a) (hz : ∀ l, l ≠ i → I.w j c x μ l = 0) :
    tableGram p (A.block I j c) (x,μ) (x,μ) =
      a * (R ^ p) ^ i.val * energy p (A.table j i) (localWord c μ).1 μ.2 := by
  have hR' := zero_lt_one.trans hR
  have hrow (t : Fin (A.width j)) :
      row (A.block I j c t) (x,μ) =
        I.w j c x μ i • dilate (R ^ i.val) (row (A.table j i t) (localWord c μ)) := by
    rw [A.block_expand, sum_eq_single i]
    · intro l _ hl
      rw [hz l hl,zero_smul]
    · simp
  unfold tableGram gram energy
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [hrow, Q_smul_left, map_smul, smul_eq_mul, ← mul_assoc, ← sq, hw,
    Q_dilate_pos p (pow_pos hR' _), ← Real.rpow_natCast_mul hR'.le, mul_comm _ p,
    Real.rpow_mul_natCast hR'.le, mul_assoc]
  rfl

theorem block_histogram :
    tableGram p (A.block I j c) (x,0) (x,0) ≤ 0 := by
  obtain ⟨a,y,hy,hw⟩ := I.histogram j c x
  have hzero : localWord c (0 : Y × Z) = 0 := by simp [localWord]
  let v (t : Fin (A.width j)) :=
    ∑ i, y i • dilate (R ^ i.val) (row (A.table j i t) 0)
  have hr (t : Fin (A.width j)) : row (A.block I j c t) (x,0) = a • v t := by
    rw [A.block_expand, hzero]
    simp only [hw, mul_smul, ← Finset.smul_sum, v]
  have he : tableGram p (A.block I j c) (x,0) (x,0) = a^2 * ∑ t, Q p (v t) (v t) := by
    unfold tableGram gram
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [hr, Q_smul_left, map_smul, smul_eq_mul, ← mul_assoc, sq]
  rw [he]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (A.histogram j y hy)

/-- Native core zero can only contribute a deficit. -/
theorem block_core_zero (hp : 0 < p) (hR : 1 < R) (hz : 0 ∉ good) (hβ : μ.1 = 0) :
    tableGram p (A.block I j c) (x,μ) (x,μ) ≤ 0 := by
  by_cases hμ : μ = 0
  · subst μ
    exact A.block_histogram I j c x
  by_cases hs : μ.2 ∈ A.support j
  · have hγ : (localWord c μ).1 = 0 := by simp [localWord, hβ]
    obtain ⟨i,a,ha,hw⟩ := I.isolate j x μ False hμ hs (.inl not_false)
    obtain ⟨hw',hz'⟩ := hw c (by simp [hγ,hz])
    rw [A.block_isolated I j c x μ hR i a hw' hz', hγ]
    have hpow : 1 ≤ R ^ p := Real.one_le_rpow hR.le hp.le
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg ha (pow_nonneg (zero_le_one.trans hpow) _)) (A.core_zero j i μ.2 hs)
  · exact (A.block_outside I j c x μ hs).le

end Equilateral.Higher.Charts
