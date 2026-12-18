import Equilateral.HigherIsolateRows
import Equilateral.HigherIsolateSize

/-!
# Stage isolation at any prescribed growth threshold

Choose the number of digit pairs once, independently of the number of
stages. For each schedule the two fields are then chosen with dimensions
equal to the dimensions of their respective coordinate spaces.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Higher
local notation "𝔽" => ZMod 2

namespace Isolation.Room

variable {s n C : ℕ} {Y Z B L : Type} [Field Y] [Algebra 𝔽 Y] [AddCommGroup Z] [Module 𝔽 Z]
  [Field B] [Algebra 𝔽 B] [Field L] [Algebra 𝔽 L]
  [Fintype Y] [Fintype L] [Fintype Z] (A : Room s Y Z B L)
  (D : Schedule s Z) (good : Finset Y)

theorem clean (j : ChartIdx s) (c : Yˣ) (x : Macro s n Y L) (μ : Y × Z)
    (hc : (x,μ) ∉ A.bad n) (hs : μ.2 ∈ D.support j)
    (hf : (localWord c μ).1 ∉ good ∨ ¬ D.ordinary j μ.2) (i : Stage s) :
    A.weight D good j c x μ i = 0 := by
  by_contra hi
  obtain ⟨k,hk⟩ := fails_exists D j (regular := (localWord c μ).1 ∈ good) hs hf
  have he := (A.survives D good j c
    ((testWord_zero_iff D good j (c := c) Iff.rfl k).mpr hk) hi).1
  apply hc
  exact mem_biUnion.mpr ⟨k,mem_univ k,mem_filter.mpr ⟨mem_univ _,he⟩⟩

def realize [Fintype B] {p R : ℝ} (hg : 0 ∉ good) (hR : R ^ p = period Y n)
    (hz : Fintype.card Z ≤ 2^(C*(s+1)^2)) : Isolator p R (budget Y C n) good D where
  G := MarkerFreq s
  X := Macro s n Y L
  markers := markerFreq_card s
  size := A.size n hz
  align := A.align n
  table j c P := A.table D good j c n R P
  w j c x μ i := A.weight D good j c x μ i
  expand := fun j c P x μ => A.expand D good j c R P x μ
  T := energy s n Y L
  pos := energy_pos s n
  regular := by
    intro j c x x' μ g g' h ho ha
    simp only [hR]
    exact A.regular D good j c hg h ho ha
  isolate j x μ reg hμ hs hf := A.isolate D good j reg hμ hs hf x
  separate j c _ _ _ _ _ _ hβ ha hf h h' := A.separate D good j c hβ ha hf h h'
  histogram := by
    intro j c x
    simp only [hR]
    exact A.histogram D good j c x
  bad := A.bad n
  rare := A.rare C n
  clean := A.clean D good

end Isolation.Room

open Isolation

theorem isolation_available (Y : Type) [Field Y] [Algebra 𝔽 Y] [Fintype Y] :
    IsolationAvailable Y := by
  intro p R₀ hp hR₀ C good hg
  have hY : 1 < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := Y)
  have hY' : 1 < (Fintype.card Y : ℝ)^2 := by nlinarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (R₀ ^ p) hY'
  let R := period Y n ^ p⁻¹
  have hP : 0 < period Y n := by unfold period; positivity
  have hR : R ^ p = period Y n := Real.rpow_inv_rpow hP.le hp.ne'
  have hR₀' : 0 < R₀ := zero_lt_one.trans hR₀
  have hle : R₀ ≤ R := by
    have h := Real.rpow_le_rpow (Real.rpow_pos_of_pos hR₀' p).le hn.le (inv_nonneg.mpr hp.le)
    rw [Real.rpow_rpow_inv hR₀'.le hp.ne'] at h
    exact h
  refine ⟨R, budget Y C n, hle, by unfold budget; positivity, ?_⟩
  intro s Z _ _ _ D hz
  have hb : 0 < bits (Marker s × (Y × Z)) := Module.finrank_pos
  obtain ⟨B,_,_,_,hB⟩ := binary_field _ hb
  have hl : 0 < bits (B × MarkerFreq s) := Module.finrank_pos
  obtain ⟨L,_,_,_,hL⟩ := binary_field _ hl
  let A : Room s Y Z B L :=
    ⟨LinearEquiv.ofFinrankEq _ _ hB.symm, LinearEquiv.ofFinrankEq _ _ hL.symm⟩
  exact ⟨A.realize D good hg hR hz⟩

end Equilateral.Higher
