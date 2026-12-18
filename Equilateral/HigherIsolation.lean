import Equilateral.HigherProfile
import Equilateral.BinarySize
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-!
# The phase calculation for higher exponents

An isolator turns a list of scalar tables into one table. Its real
coefficients describe the Walsh transform after the change of variables
in the micro labels. All channels of a chart have the same coefficients.
The support and energy of the *micro* tables will be used separately.
-/
noncomputable section
open scoped Classical
namespace Equilateral.Higher
local notation "𝔽" => ZMod 2

variable {Y Z : Type} [Field Y] [Algebra 𝔽 Y] [Fintype Y]
    [AddCommGroup Z] [Module 𝔽 Z] [Fintype Z] {s : ℕ}

/-- `c` multiplies the native frequency, so its inverse acts on physical labels. -/
def localWord (c : Yˣ) (μ : Y × Z) : Y × Z := ((c:Y) * μ.1, μ.2)

/-- The common macro frequency space `X` includes the marker frequency, digits
and test pairs. The dimension constant `M` is fixed independently of `s`. -/
structure Isolator (p R : ℝ) (M : ℕ) (good : Finset Y) (D : Schedule s Z) where
  G : Type
  X : Type
  [addG : AddCommGroup G]
  [modG : Module 𝔽 G]
  [finG : Fintype G]
  [addX : AddCommGroup X]
  [modX : Module 𝔽 X]
  [finX : Fintype X]
  markers : Fintype.card G = 2 ^ s
  size : bits X ≤ M * 2 ^ s
  align : G → X ≃ᵃ[𝔽] X
  table : ChartIdx s → Yˣ → (Stage s → Label (Y × Z) → ℝ) → Label (X × (Y × Z)) → ℝ
  w : ChartIdx s → Yˣ → X → (Y × Z) → Stage s → ℝ
  expand : ∀ j c P x μ, row (table j c P) (x,μ) =
    ∑ i, w j c x μ i • dilate (R ^ i.val) (row (P i) (localWord c μ))
  T : ℝ
  pos : 0 < T
  regular : ∀ j c x x' μ g g',
    (localWord c μ).1 ∈ good → D.ordinary j μ.2 → align g x = align g' x' →
    (∑ i, w j c x μ i * w j c x' μ i * (R ^ p) ^ i.val) = if g = g' then T else 0
  /-- With nonzero micro word, a failed class is supported at a single stage.
  The squared coefficient is common to all multipliers in the class. -/
  isolate : ∀ j x μ (regularClass : Prop), μ ≠ 0 → μ.2 ∈ D.support j →
    (¬ regularClass ∨ ¬ D.ordinary j μ.2) →
    ∃ (i : Stage s) (a : ℝ), 0 ≤ a ∧ ∀ c : Yˣ, ((localWord c μ).1 ∈ good ↔ regularClass) →
      w j c x μ i ^ 2 = a ∧ ∀ l, l ≠ i → w j c x μ l = 0
  /-- A common failed slot recovers the word and marker from the aligned frequencies. -/
  separate : ∀ j c x x' μ μ' g g', μ.1 = μ'.1 → align g x = align g' x' →
    ((localWord c μ).1 ∉ good ∨
      ∃ k, upper j k ∧ D.test k μ.2 = 0 ∧ D.test k μ'.2 = 0) →
    (∃ i, w j c x μ i ≠ 0) → (∃ i, w j c x' μ' i ≠ 0) → g = g' ∧ μ = μ'
  /-- At zero micro word the only possible coefficients are cell densities,
  up to signs and an overall scalar. -/
  histogram : ∀ j c x, ∃ (a : ℝ) (y : Stage s → ℝ),
    (∀ i, y i = 0 ∨ |y i| = ((R ^ p) ^ i.val)⁻¹) ∧ ∀ i, w j c x 0 i = a * y i
  bad : Finset (X × (Y × Z))
  rare : Fintype.card G * bad.card ≤ M * Fintype.card (X × (Y × Z))
  clean : ∀ j c x μ, (x,μ) ∉ bad → μ.2 ∈ D.support j →
    ((localWord c μ).1 ∉ good ∨ ¬ D.ordinary j μ.2) → ∀ i, w j c x μ i = 0

attribute [instance] Isolator.addG Isolator.modG Isolator.finG Isolator.addX Isolator.modX
  Isolator.finX

/-- Uniform choice of the digit size, then macro tables for every schedule. -/
def IsolationAvailable (Y : Type) [Field Y] [Algebra 𝔽 Y] [Fintype Y] : Prop :=
  ∀ {p R₀ : ℝ} (_hp : 0 < p) (_hR : 1 < R₀) (C : ℕ) (good : Finset Y), 0 ∉ good →
    ∃ (R : ℝ) (M : ℕ), R₀ ≤ R ∧ 0 < M ∧
      ∀ (s : ℕ) (Z : Type) (_ : AddCommGroup Z) (_ : Module 𝔽 Z) (_ : Fintype Z)
        (D : Schedule s Z), Fintype.card Z ≤ 2 ^ (C * (s+1)^2) →
        Nonempty (Isolator p R M good D)

end Equilateral.Higher
