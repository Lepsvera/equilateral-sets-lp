import Equilateral.HigherIsolation
import Equilateral.WalshSpectrum

/-!
# Physical blocks for the higher-exponent construction
-/
noncomputable section
open scoped Classical
namespace Equilateral.Higher.Charts
local notation "𝔽" => ZMod 2

variable {Y Z : Type} [Field Y] [Algebra 𝔽 Y] [Fintype Y]
    [AddCommGroup Z] [Module 𝔽 Z] [Fintype Z]
    {s C M : ℕ} {p E R : ℝ} {good : Finset Y}
    (A : Charts p E R C s good Z) (I : Isolator p R M good A.toSchedule)

/-- Physical tables in chart `j` and multiplier copy `c`. -/
def block (j : ChartIdx s) (c : Yˣ) (t : Fin (A.width j)) :
    Label (I.X × (Y × Z)) → ℝ :=
  I.table j c (fun i ↦ A.table j i t)

/-- Aggregate diagonal, with the all-zero frequency suppressed. -/
def diagonal (f : I.X × (Y × Z)) : ℝ :=
  ∑ j : ChartIdx s, ∑ c : Yˣ, tableDiagonal p (A.block I j c) f

/-- The conclusions required to apply the projection and completion lemmas. -/
def SpectrumData : Prop :=
  (∀ (j : ChartIdx s) (c : Yˣ) (x x' : I.X) (μ : Y × Z) (g g' : I.G),
    g ≠ g' → I.align g x = I.align g' x' →
      tableGram p (A.block I j c) (x,μ) (x',μ) = 0) ∧
  ∃ T : ℝ, 0 < T ∧
    (∀ f, A.diagonal I f ≤ if f.2.1 = 0 then 0 else T) ∧
    ∀ f, f ∉ I.bad → A.diagonal I f = if f.2.1 = 0 then 0 else T

end Equilateral.Higher.Charts
