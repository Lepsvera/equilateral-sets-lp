import Equilateral.LowerCover
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Quadratic coordinates at any binary field size
-/

namespace Equilateral.Lower

/-- Take the subfield and the quadratic extension in compatible finite-field
coordinates, then choose any second basis vector. -/
theorem Frame.exists_for (h : ℕ) (hh : 0 < h) :
    ∃ (W D : Type) (_ : Field W) (_ : Field D)
      (_ : Algebra (ZMod 2) W) (_ : Algebra (ZMod 2) D) (_ : CharP W 2) (_ : CharP D 2)
      (_ : Fintype W) (_ : Fintype D),
      Fintype.card W = 2^h ∧ Fintype.card D = Fintype.card W ^ 2 ∧ Nonempty (Frame W D) := by
  let W := GaloisField 2 h
  let D := GaloisField 2 (h*2)
  let : Fintype W := Fintype.ofFinite W
  let : Fintype D := Fintype.ofFinite D
  have hh' : h*2 ≠ 0 := by omega
  have hw : Fintype.card W = 2 ^ h := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 h hh.ne'
  have hd : Fintype.card D = Fintype.card W ^ 2 := by
    rw [hw, Fintype.card_eq_nat_card, ← pow_mul]
    exact GaloisField.card 2 _ hh'
  have hdiv : Module.finrank (ZMod 2) W ∣ Module.finrank (ZMod 2) D := by
    rw [GaloisField.finrank 2 hh.ne', GaloisField.finrank 2 hh']
    exact dvd_mul_right h 2
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdiv
  exact ⟨W, D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hw, hd, Frame.exists_of_card φ.toRingHom hd⟩

end Equilateral.Lower
