import Equilateral.LowerJoint
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Existence of the field alphabets for arbitrary admissible exponents

Only one strict inequality is needed per band. It supplies both the
spare first-plane slope and the bound for the sum of projection sizes.
-/

noncomputable section
open scoped Classical

namespace Equilateral.Lower

namespace Plane

variable {J : ℕ} {q r m : Fin J → ℕ} (F G : Fin J → Type)
  [∀ j, Field (F j)] [∀ j, Field (G j)] [∀ j, Algebra Bit (F j)] [∀ j, Algebra Bit (G j)]
  [∀ j, Fintype (F j)] [∀ j, Fintype (G j)] [∀ j, CharP (F j) 2]

def suite (hf : ∀ j, Fintype.card (F j) = q j) (hg : ∀ j, Fintype.card (G j) = r j)
    (hs : ∀ j, (m j+1) * r j ^ 4 < q j) (s : ∀ j, Name (r j) (m j) ↪ F j) :
    Suite q r m where
  A j := alphabet (s j) (hf j) (hg j)
  E := Half F G
  e := (joint F G).toEquiv
  factor β t := joint_factor F G β t
  Z j a := (project F G j (s j) a).Z
  addZ j a := (project F G j (s j) a).addZ
  modZ j a := (project F G j (s j) a).modZ
  finZ j a := (project F G j (s j) a).finZ
  π j a := (project F G j (s j) a).π
  support j a := (project F G j (s j) a).support
  cost j := project_cost F G j (s j) (hg j) ((hs j).trans_eq (hf j).symm)

end Plane

theorem suite_exists : SuiteExists := by
  intro J a b m hb hs
  let F (j : Fin J) := GaloisField 2 (a j)
  let G (j : Fin J) := GaloisField 2 (b j)
  let : ∀ j, Fintype (F j) := fun j => Fintype.ofFinite _
  let : ∀ j, Fintype (G j) := fun j => Fintype.ofFinite _
  have ha (j : Fin J) : a j ≠ 0 := by
    intro he
    have h := hs j
    rw [he, pow_zero] at h
    exact Nat.not_lt.mpr (show 0 < (m j+1) * (2 ^ b j)^4 by positivity) h
  have hf (j : Fin J) : Fintype.card (F j) = 2 ^ a j := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 _ (ha j)
  have hg (j : Fin J) : Fintype.card (G j) = 2 ^ b j := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 _ (hb j).ne'
  have h (j : Fin J) : Nonempty (Plane.Name (2 ^ b j) (m j) ↪ F j) :=
    Function.Embedding.nonempty_of_card_le
      ((Plane.card_name_lt (by positivity) (hs j)).trans_eq (hf j).symm)
  exact ⟨Plane.suite F G hf hg hs (fun j => (h j).some)⟩

end Equilateral.Lower
