import Equilateral.Dilation
import Equilateral.WalshBasic

/-!
# The higher-exponent scalar construction and its interface with the field lift

A chart consists of a common set of channels, each carrying a scalar table per
stage. Channels with an auxiliary slot can be projected onto the core word,
because the indicated selector slot must fail wherever a regular row survives.
-/

noncomputable section
open scoped Classical
namespace Equilateral.Higher

local notation "𝔽" => ZMod 2

/-- Chart zero uses the full selector. Chart `j+1` drops selector slot `j`. -/
abbrev ChartIdx (s : ℕ) := Fin (s + 2)
/-- The `s+1` selector slots needed for `2^s` stages. -/
abbrev Slot (s : ℕ) := Fin (s + 1)
abbrev Stage (s : ℕ) := Fin (2 ^ s)

/-- Slots strictly above the dropped one, or all slots in chart zero. -/
def upper {s : ℕ} (j : ChartIdx s) (k : Slot s) : Prop := j.val ≤ k.val

variable {Y Z : Type} [AddCommGroup Y] [Module 𝔽 Y] [Fintype Y]
  [AddCommGroup Z] [Module 𝔽 Z] [Fintype Z] {s : ℕ}

/-- Nonzero core words which are not regular. -/
def irregular (good : Finset Y) : Finset Y := (Finset.univ.erase 0) \ good

/-- The chart support and tests are shared across all its scalar channels. -/
structure Schedule (s : ℕ) (Z : Type) [AddCommGroup Z] [Module 𝔽 Z] where
  test : Slot s → Z →ₗ[𝔽] Z
  support : ChartIdx s → Submodule 𝔽 Z

def Schedule.ordinary (D : Schedule s Z) (j : ChartIdx s) (ζ : Z) : Prop :=
  ζ ∈ D.support j ∧ ∀ k, upper j k → D.test k ζ ≠ 0

/-- Unscaled diagonal contribution at one stage. -/
def energy {T : Type} [Fintype T] (p : ℝ) (P : T → Label (Y × Z) → ℝ)
    (γ : Y) (ζ : Z) : ℝ :=
  ∑ t, Q p (row (P t) (γ,ζ)) (row (P t) (γ,ζ))

/-- All the relations needed from the scalar tables before stage isolation.
The variables `i` and `l` count stages from zero. -/
structure Charts (p E R : ℝ) (C s : ℕ) (good : Finset Y)
    (Z : Type) [AddCommGroup Z] [Module 𝔽 Z] [Fintype Z] extends Schedule s Z where
  width : ChartIdx s → ℕ
  aux : ∀ j, Fin (width j) → Option (Slot s)
  table : ∀ j, Stage s → Fin (width j) → Label (Y × Z) → ℝ
  size : Fintype.card Z ≤ 2 ^ (C * (s+1)^2)
  cost : (∑ j, ∑ t, if aux j t = none then Fintype.card (support j) else 1)
    ≤ C * Fintype.card Z
  uniqueChart : ∀ ζ, ∃! j, toSchedule.ordinary j ζ
  supported : ∀ j i t γ ζ, row (table j i t) (γ,ζ) ≠ 0 → ζ ∈ support j
  auxiliary : ∀ j t k, aux j t = some k → upper j k ∧
    ∀ i γ ζ, γ ∈ good → row (table j i t) (γ,ζ) ≠ 0 → test k ζ = 0
  orthogonal : ∀ j γ ζ, γ ∈ good → toSchedule.ordinary j ζ → ∀ i l,
    (∑ t, Q p (dilate (R ^ i.val) (row (table j i t) (γ,ζ)))
      (dilate (R ^ l.val) (row (table j l t) (γ,ζ)))) =
      if i = l then (R ^ p) ^ i.val * E else 0
  irregular_nonpos : ∀ j i ζ, ζ ∈ support j →
    ∑ γ ∈ irregular good, energy p (table j i) γ ζ ≤ 0
  failed_nonpos : ∀ j i ζ, ζ ∈ support j → ¬ toSchedule.ordinary j ζ →
    ∑ γ ∈ good, energy p (table j i) γ ζ ≤ 0
  core_zero : ∀ j i ζ, ζ ∈ support j → energy p (table j i) 0 ζ ≤ 0
  histogram : ∀ j (x : Stage s → ℝ),
    (∀ i, x i = 0 ∨ |x i| = ((R ^ p) ^ i.val)⁻¹) →
    (∑ t, let m := ∑ i, x i • dilate (R ^ i.val) (row (table j i t) 0)
          Q p m m) ≤ 0

/-- Parameters uniform in the height and stage ratio. -/
def Available (p : ℝ) : Prop :=
  ∃ (Y : Type) (_ : Field Y) (_ : Algebra 𝔽 Y) (_ : Fintype Y)
    (good : Finset Y) (E R₀ : ℝ) (C : ℕ),
    good.Nonempty ∧ 0 ∉ good ∧ 0 < E ∧ 1 < R₀ ∧ 0 < C ∧
    ∀ (s : ℕ) (R : ℝ), R₀ ≤ R →
      ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module 𝔽 Z) (_ : Fintype Z),
        Nonempty (Charts p E R C s good Z)

end Equilateral.Higher
