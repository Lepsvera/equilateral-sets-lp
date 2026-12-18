import Equilateral.LowerProfile

/-!
# Finite data supplied by the subquadratic scalar construction

The tag space has two mutually dual halves. Sparse channels carry their own
linear projection, which need only be injective on the support of the channel.
-/

noncomputable section
namespace Equilateral.Lower

/-- All scalar data at one stage count `h` with a common size bound `M`. -/
structure ScalarStage (p : ℝ) (h M : ℕ) where
  K : Type
  I : Type
  E : Type
  C : Type
  [finK : Fintype K]
  [decK : DecidableEq K]
  [addI : AddCommGroup I]
  [modI : Module (ZMod 2) I]
  [finI : Fintype I]
  [addE : AddCommGroup E]
  [modE : Module (ZMod 2) E]
  [finE : Fintype E]
  [finC : Fintype C]
  Z : C → Type
  [addZ : ∀ c, AddCommGroup (Z c)]
  [modZ : ∀ c, Module (ZMod 2) (Z c)]
  [finZ : ∀ c, Fintype (Z c)]
  R : Profile K I E C
  π : ∀ c, Tag E →ₗ[ZMod 2] Z c
  orthogonal : R.Orthogonal p 6
  support : ∀ c, Set.InjOn (π c) {β | R.Supported c β}
  stages : Fintype.card I = h
  slots : Fintype.card K ≤ M * h
  tags : Module.finrank (ZMod 2) E ^ 2 ≤ M * h
  cost : ∑ c, Fintype.card (Z c) ≤ M * Fintype.card (Tag E)

attribute [instance] ScalarStage.finK ScalarStage.decK ScalarStage.addI ScalarStage.modI
  ScalarStage.finI ScalarStage.addE ScalarStage.modE ScalarStage.finE ScalarStage.finC
  ScalarStage.addZ ScalarStage.modZ ScalarStage.finZ

/-- Supply the profile at each sufficiently large power of a fixed base. -/
def ScalarFamily (p : ℝ) : Prop :=
  ∃ B M J₀ : ℕ, 2 ≤ B ∧ 0 < M ∧ ∀ J ≥ J₀, Nonempty (ScalarStage p (B ^ J) M)

end Equilateral.Lower
