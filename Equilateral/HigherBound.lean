import Equilateral.HigherCount
import Equilateral.HigherIsolate
import Equilateral.HigherDiagonal

/-!
# The logarithmic gain above four

The digit block has a linear bit cost in the number of stages. The
remaining polynomial in the logarithm of that number also fits into a
linear budget. Interpolation then gives a configuration at every large
dimension.
-/
noncomputable section
open scoped Classical
open Fintype
namespace Equilateral.Higher
local notation "𝔽" => ZMod 2

private theorem cost_bound {u y x z m c s : ℕ} (hx : x ≤ m*2^s) (hz : z ≤ c*(s+1)^2) :
    u + ((x+(y+z))*2+z) ≤ 2^s * (u + 2*m + 2*y + 24*c) := by
  have hz' : z ≤ c*(8*2^s) := hz.trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_right (by omega : 0 < s+1) (by decide : 2 ≤ 3)).trans (cube_le_two_pow s)))
  have hu := Nat.le_mul_of_pos_right u (by positivity : 0 < 2^s)
  have hy := Nat.le_mul_of_pos_right y (by positivity : 0 < 2^s)
  linarith only [hu,hy,hz',hx]

theorem Charts.budget {Y Z : Type} [Field Y] [Algebra 𝔽 Y] [Fintype Y]
    [AddCommGroup Z] [Module 𝔽 Z] [Fintype Z]
    {s C M : ℕ} {p E R : ℝ} {good : Finset Y}
    (A : Charts p E R C s good Z) (I : Isolator p R M good A.toSchedule) (u : ℕ) :
    u * ((2^A.minimumBits I)^2 * card Z) ≤
      2^(2^s * (u + 2*M + 2*bits Y + 24*C)) := by
  have hz := A.size
  rw [card_bits] at hz
  have hz' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hz
  calc
    _ ≤ 2^u * ((2^A.minimumBits I)^2 * card Z) :=
      Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ ≤ _ := by
      rw [minimumBits, bits_prod, card_bits Z, ← pow_mul, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (cost_bound I.size hz')

theorem Available.logLowerBound {p : ℝ} (hp : 0 < p) (H : Available p) : LogLowerBound p := by
  obtain ⟨Y,_,_,_,good,E,R₀,C,hn,hz,hE,hR,hC,hCharts⟩ := H
  obtain ⟨R,M,hR',hM,hI⟩ := isolation_available Y hp hR C good hz
  let u := Charts.overhead Y C M
  have hu : 0 < u := by unfold u Charts.overhead; positivity
  have fam : GeometricFamily p 2 (u + 2*M + 2*bits Y + 24*C) (8*u) 0 := by
    intro s _
    obtain ⟨Z,_,_,_,⟨A⟩⟩ := hCharts s R hR'
    obtain ⟨I⟩ := hI s Z _ _ _ A.toSchedule A.size
    have hd := A.spectrum_data I hp hE (hR.trans_le hR') hn hz
    exact ⟨_, by positivity, A.budget I u, A.sequence I hp hd⟩
  exact fam.lowerBound hp.ne' (by decide) (by positivity) (by positivity)

end Equilateral.Higher
