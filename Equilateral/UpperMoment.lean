import Equilateral.Atoms

/-!
# Vanishing moments of signed atomic measures

The moment of degree zero is total mass. Every descent by two in the
distance exponent consumes one further vanishing moment.
-/

noncomputable section
namespace Equilateral.Upper

def moment (k : ℕ) : Atom →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun x : ℝ ↦ x^k)

@[simp] theorem moment_dirac (k : ℕ) (x : ℝ) :
    moment k (dirac x) = x^k := by simp [moment,dirac]

def Vanishes (m : ℕ) (μ : Atom) : Prop :=
  ∀ r : ℕ, r ≤ m → moment r μ = 0

namespace Vanishes

variable {m n : ℕ} {μ ν : Atom}

theorem zero (m : ℕ) : Vanishes m 0 := fun _ _ ↦ map_zero _

theorem mono (h : Vanishes m μ) (hle : n ≤ m) : Vanishes n μ :=
  fun r hr ↦ h r (hr.trans hle)

theorem add (h : Vanishes m μ) (k : Vanishes m ν) : Vanishes m (μ + ν) := by
  intro r hr; rw [map_add,h r hr,k r hr,add_zero]

theorem smul (h : Vanishes m μ) (c : ℝ) : Vanishes m (c • μ) := by
  intro r hr; rw [map_smul,h r hr,smul_zero]

end Vanishes
end Equilateral.Upper
