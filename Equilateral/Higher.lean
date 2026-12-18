import Equilateral.HigherCore
import Equilateral.HigherSolve
import Equilateral.HigherPackage

/-!
# Higher-exponent scalar charts

The fixed moment core, uniform orthogonalization and physical selectors
provide all scalar chart data for every exponent strictly between 4k and
4k+2, k positive.
-/

noncomputable section
open Filter
namespace Equilateral.Higher
open Selector StageRows

/-- Existence of the complete scalar input to the higher-exponent lift. -/
theorem available {k : ℕ} {p : ℝ} (hk : 1 ≤ k)
    (hp : 4 * (k:ℝ) < p) (hq : p < 4 * (k:ℝ) + 2) : Available p := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp' : 4 < p := by linarith
  have hl : 2 * ((2*k : ℕ):ℝ) < p := by push_cast; linarith
  have hu : p < 2 * ((2*k : ℕ):ℝ) + 2 := by push_cast; linarith
  obtain ⟨Y,_,_,_,⟨D⟩⟩ := exists_core (by omega) (even_two_mul k) hl hu
  obtain ⟨W⟩ := exists_charge D hp'
  obtain ⟨u,L,hc⟩ := exists_controls D W (by linarith)
  have hs := eventually_solvable (by linarith : 1 ≤ p) D.toSeed.energy_pos D.smooth D.decay
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp (hc.and hs)
  have h₀ := (hR₀ R₀ le_rfl).1.scale
  refine ⟨Y,inferInstance,inferInstance,inferInstance,D.good,value D,R₀,budget u,
    D.toSeed.good_nonempty,D.zero_not_mem,value_pos D,by linarith,budget_pos u,?_⟩
  intro s R hR
  obtain ⟨H,hsol⟩ := hR₀ R hR
  let S (j : ChartIdx s) := Classical.choice (hsol (2^s) (modulus j))
  exact ⟨Words u s,inferInstance,inferInstance,inferInstance,
    ⟨H.charts (fun j ↦ (S j).x) (fun j ↦ (S j).small) (fun j ↦ (S j).ortho)⟩⟩

end Equilateral.Higher
