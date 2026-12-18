import Equilateral.HigherAverage

/-!
# The higher-exponent diagonal

There is a unique ordinary chart at each selector word. Summing the
multiplier estimates over all charts yields a constant upper bound
outside the core-zero subspace and zero on that subspace. Away from
the explicitly recorded exceptional set these bounds are attained.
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

theorem sum_ordinary (μ : Y × Z) :
    (∑ j, if μ.1 = 0 then 0 else
      if A.toSchedule.ordinary j μ.2 then A.level I else 0) =
      if μ.1 = 0 then 0 else A.level I := by
  by_cases h : μ.1 = 0
  · simp [h]
  simp only [ite_eq_right h]
  obtain ⟨j,hj,hu⟩ := A.uniqueChart μ.2
  rw [sum_eq_single j]
  · exact ite_eq_left hj
  · exact fun k _ hk => ite_eq_right fun he => hk (hu k he)
  · simp

theorem diagonal_total (x : I.X) (μ : Y × Z) (hn : (x,μ) ≠ 0) :
    A.diagonal I (x,μ) = ∑ j, A.total I j x μ := by
  simp only [diagonal, total, tableDiagonal_ne_zero _ _ hn]

theorem diagonal_le (hp : 0 < p) (hR : 1 < R) (hz : 0 ∉ good) (f : I.X × (Y × Z)) :
    A.diagonal I f ≤ if f.2.1 = 0 then 0 else A.level I := by
  obtain ⟨x,μ⟩ := f
  by_cases hn : (x,μ) = 0
  · rw [hn]
    simp [diagonal]
  change A.diagonal I (x,μ) ≤ if μ.1 = 0 then 0 else A.level I
  rw [A.diagonal_total I x μ hn, ← A.sum_ordinary I μ]
  exact sum_le_sum fun j _ => A.total_le I j x μ hp hR hz

theorem diagonal_eq (hz : 0 ∉ good) (f : I.X × (Y × Z)) (hc : f ∉ I.bad) :
    A.diagonal I f = if f.2.1 = 0 then 0 else A.level I := by
  obtain ⟨x,μ⟩ := f
  by_cases hn : (x,μ) = 0
  · rw [hn]
    simp [diagonal]
  change A.diagonal I (x,μ) = if μ.1 = 0 then 0 else A.level I
  rw [A.diagonal_total I x μ hn, ← A.sum_ordinary I μ]
  exact sum_congr rfl fun j _ => A.total_clean I j x μ hz hc

/-- The orthogonality and diagonal bounds needed for the projected construction. -/
theorem spectrum_data (hp : 0 < p) (hE : 0 < E) (hR : 1 < R)
    (hn : good.Nonempty) (hz : 0 ∉ good) : A.SpectrumData I :=
  ⟨A.block_orthogonal I, A.level I, A.level_pos I hE hn,
    A.diagonal_le I hp hR hz, A.diagonal_eq I hz⟩

end Equilateral.Higher.Charts
