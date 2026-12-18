import Equilateral.LowerScalar

/-!
# A band of scalar tags

The first field has order `q`, the second has order `r`. The first field
allocates private lines to slots, in bundles of one or `m` lines. The
second field sets the relative sign of the two payloads. A failed test is
named so that its table can be projected to fewer physical coordinates.
-/

noncomputable section
open scoped Classical

namespace Equilateral.Lower

abbrev Place (r : ℕ) := Bool × Fin (r ^ 3)

/-- A finite tag alphabet with a chirped character transform and a fixed
allocation of private slots. -/
structure Alphabet (q r m : ℕ) where
  S : Type
  [finS : Fintype S]
  [zeroS : Zero S]
  size : Fintype.card S = (q * r) ^ 2
  w : S → S → ℝ
  w_zero : ∀ β, w β 0 = 1
  w_unit : ∀ β t, |w β t| = 1
  orthogonal : ∀ β γ, (∑ t, w β t * w γ t) =
    if β = γ then (Fintype.card S : ℝ) else 0
  Name : Type
  [finName : Fintype Name]
  fail : S → Option Name
  good : S
  good_ok : fail good = none
  eval : (Place r → ℝ) → (Place r → ℝ) → S → ℝ
  eval_zero : ∀ x y, eval x y 0 = 0
  eval_fixed : ∀ t, (∀ x y, eval x y t = 0) ∨
      (∃ i, ∀ x y, eval x y t = x i) ∨ (∃ i, ∀ x y, eval x y t = y i)
  amp : S → Place r → ℝ
  rel : S → ℝ
  amp_bound : ∀ β i, |amp β i| ≤ 3 * (q : ℝ)
  rel_bound : ∀ β, |rel β| ≤ (r : ℝ)
  amp_good : ∀ β, fail β = none → ∀ i, amp β i = -(if i.1 then (m : ℝ) else 1)
  rel_good : ∀ β, fail β = none → rel β = -1
  transform : ∀ (β : S) (x y : Place r → ℝ),
    ∑ t, w β t • D (eval x y t) =
      ∑ i, amp β i • (D (x i) + rel β • D (y i))

attribute [instance] Alphabet.finS Alphabet.zeroS Alphabet.finName

/-- Independent bands, identified with a physical tag space. -/
structure Suite {J : ℕ} (q r m : Fin J → ℕ) where
  A : ∀ j, Alphabet (q j) (r j) (m j)
  E : Type
  [addE : AddCommGroup E]
  [modE : Module (ZMod 2) E]
  [finE : Fintype E]
  e : (∀ j, (A j).S) ≃ Tag E
  factor : ∀ β t, walshSign (chirp (e t) + polar (e β) (e t)) = ∏ j, (A j).w (β j) (t j)
  Z : ∀ j, (A j).Name → Type
  [addZ : ∀ j a, AddCommGroup (Z j a)]
  [modZ : ∀ j a, Module (ZMod 2) (Z j a)]
  [finZ : ∀ j a, Fintype (Z j a)]
  π : ∀ j a, Tag E →ₗ[ZMod 2] Z j a
  support : ∀ j a, Set.InjOn (π j a) {β | (A j).fail (e.symm β j) = some a}
  cost : ∀ j, r j * (∑ a, Fintype.card (Z j a)) ≤ 2 * Fintype.card (Tag E)

attribute [instance] Suite.addE Suite.modE Suite.finE Suite.addZ Suite.modZ Suite.finZ

/-- Numeric conditions on the two field exponents and the reset multiplicity. -/
def SuiteExists : Prop :=
  ∀ {J : ℕ} (a b m : Fin J → ℕ), (∀ j, 0 < b j) →
    (∀ j, (m j + 1) * (2 ^ b j) ^ 4 < 2 ^ a j) →
      Nonempty (Suite (fun j => 2 ^ a j) (fun j => 2 ^ b j) m)

end Equilateral.Lower
