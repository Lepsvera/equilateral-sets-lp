import Equilateral.BasisCode
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Putting affine records into common coordinates

The group index contains a message index, a freely chosen padding word and
a nonzero field multiplier. The quotient of the second field coordinate by
the first decodes the affine part, even if some literal bits have been omitted.
-/

noncomputable section

open scoped Classical
open Fintype

namespace Equilateral
local notation "𝔽" => ZMod 2

variable {X Z M R : Type} [AddCommGroup X] [Module 𝔽 X]
  [AddCommGroup Z] [Module 𝔽 Z] [AddCommGroup M] [Module 𝔽 M]
  [AddCommGroup R] [Module 𝔽 R]
  {K : Type} [Field K] [Algebra 𝔽 K] [Fintype K]
  {U G A : Type}

namespace Lift

variable (e : (M × Z × R) ≃ₗ[𝔽] K) (m : (X × Z) →ᵃ[𝔽] M)

/-- The linear part of the message and a literal copy of the appended word. -/
def address : (X × Z) →ₗ[𝔽] K :=
  e.toLinearMap.comp (m.linear.prod ((LinearMap.snd 𝔽 X Z).prod 0))

omit [Fintype K] in
theorem address_apply (x : X × Z) :
    address e m x = e (m.linear x, x.2, 0) := rfl

/-- The two field coordinates and the unmodified literal word. -/
def J (p : Z × R) (s : Kˣ) : (X × Z) →ₗ[𝔽] ((K × K) × Z) :=
  let a := address e m
  let c := e (m 0, p)
  let scale := LinearMap.mul 𝔽 K (s : K)
  ((scale.comp a).prod
    (scale.comp (((binarySquare K).toLinearMap + LinearMap.mul 𝔽 K c).comp a))).prod
      (LinearMap.snd 𝔽 X Z)

@[simp] theorem J_fst (p : Z × R) (s : Kˣ) (x : X × Z) :
    (J e m p s x).1.1 = (s : K) * address e m x := rfl

@[simp] theorem J_snd (p : Z × R) (s : Kˣ) (x : X × Z) :
    (J e m p s x).1.2 = (s : K) *
      ((address e m x) ^ 2 + e (m 0, p) * address e m x) := by
  rw [← binarySquare_apply]
  rfl

@[simp] theorem J_literal (p : Z × R) (s : Kˣ) (x : X × Z) :
    (J e m p s x).2 = x.2 := rfl

theorem first_injective (p : Z × R) (s : Kˣ)
    (hm : ∀ x y : X × Z, m x = m y → x.2 = y.2 → x = y) :
    Function.Injective (fun x ↦ (J e m p s x).1.1) := by
  intro x y h
  simp only [J_fst, address_apply, mul_right_inj' s.ne_zero, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq] at h
  refine hm x y ?_ h.2.1
  rw [m.decomp, Pi.add_apply, Pi.add_apply, h.1]

/-- Decoding does not use the last coordinate. -/
theorem ratio (p : Z × R) (s : Kˣ) (x : X × Z)
    (hx : (J e m p s x).1.1 ≠ 0) :
    (J e m p s x).1.2 / (J e m p s x).1.1 = e (m x, (x.2, (0 : R)) + p) := by
  have haddr : e (m x, (x.2, (0 : R)) + p) = address e m x + e (m 0, p) := by
    rw [address_apply, ← map_add]
    apply congrArg e
    exact Prod.ext (congrFun m.decomp x) rfl
  rw [haddr, div_eq_iff hx, J_fst, J_snd]
  ring

variable {e m}

/-- A collision of two nonzero field pairs determines the same message and padded word. -/
theorem decode {m' : (X × Z) →ᵃ[𝔽] M} {p p' : Z × R} {s s' : Kˣ} {x y : X × Z}
    (hx : (J e m p s x).1.1 ≠ 0) (h : (J e m p s x).1 = (J e m' p' s' y).1) :
    m x = m' y ∧ (x.2, (0 : R)) + p = (y.2, (0 : R)) + p' := by
  have hy : (J e m' p' s' y).1.1 ≠ 0 := by rw [← h]; exact hx
  have he := ratio e m p s x hx
  rw [h, ratio e m' p' s' y hy] at he
  exact Prod.mk.inj (e.injective he.symm)

/-- The field multiplier and padding are unique once the frequency and message index agree. -/
theorem recover_index {p p' : Z × R} {s s' : Kˣ} {x : X × Z}
    (hx : (J e m p s x).1.1 ≠ 0) (h : (J e m p s x).1 = (J e m p' s' x).1) :
    p = p' ∧ s = s' := by
  have hp := add_left_cancel (decode hx h).2
  have ha : address e m x ≠ 0 := by
    intro he; apply hx; rw [J_fst, he, mul_zero]
  exact ⟨hp, Units.ext (mul_right_cancel₀ ha (congrArg Prod.fst h))⟩

/-- A padding space of exactly the required dimension can always be chosen. -/
theorem paddingEquiv (M Z K : Type) [AddCommGroup M] [Module 𝔽 M] [Fintype M]
    [AddCommGroup Z] [Module 𝔽 Z] [Fintype Z] [Field K] [Algebra 𝔽 K] [Fintype K]
    (hd : Module.finrank 𝔽 M + Module.finrank 𝔽 Z ≤ Module.finrank 𝔽 K) :
    ∃ (R : Type) (_ : AddCommGroup R) (_ : Module 𝔽 R) (_ : Fintype R),
      Nonempty ((M × Z × R) ≃ₗ[𝔽] K) := by
  let r := Module.finrank 𝔽 K - (Module.finrank 𝔽 M + Module.finrank 𝔽 Z)
  refine ⟨Fin r → 𝔽, inferInstance, inferInstance, inferInstance, ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩⟩
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  unfold r
  omega

end Lift

/-- A field lift with its two counting inequalities. The condition `extra` specifies
what can be recovered on a distinguished subset of the aligned words. -/
structure FieldLift (X Z K G A : Type) [AddCommGroup X] [Module 𝔽 X] [Fintype X]
    [AddCommGroup Z] [Module 𝔽 Z] [Field K] [Algebra 𝔽 K] [Fintype K] [Fintype G]
    (align : G → X → A) (extra : A → G → G → Z → Z → Prop) where
  count : ℕ
  marker : Fin count → G
  J : Fin count → (X × Z) →ₗ[𝔽] ((K × K) × Z)
  literal : ∀ i f, (J i f).2 = f.2
  first_injective : ∀ i, Function.Injective fun f ↦ (J i f).1.1
  collision : ∀ i j f f', f ≠ 0 → (J i f).1 = (J j f').1 →
    align (marker i) f.1 = align (marker j) f'.1 ∧
    extra (align (marker i) f.1) (marker i) (marker j) f.2 f'.2 ∧
    (marker i = marker j → f.2 = f'.2 → i = j ∧ f = f')
  lower : card G * card K ^ 2 ≤ 8 * (count * card X)
  upper : count * card X ≤ card G * card K ^ 2

namespace FieldLift

variable [Fintype X] [Fintype G] {align : G → X → A} {extra : A → G → G → Z → Z → Prop}

/-- Every group remains injective after any projection preserving the first field word. -/
theorem injective (L : FieldLift X Z K G A align extra) (i : Fin L.count) :
    Function.Injective (L.J i) := fun _ _ he ↦
  L.first_injective i (congrArg (fun t ↦ t.1.1) he)

theorem marker_ne (L : FieldLift X Z K G A align extra) {i j : Fin L.count}
    {f f' : X × Z} (hij : i ≠ j) (hf : f ≠ 0) (he : L.J i f = L.J j f') :
    L.marker i ≠ L.marker j := by
  have hz : f.2 = f'.2 := by rw [← L.literal i f, ← L.literal j f', he]
  exact fun h ↦ hij (((L.collision i j f f' hf (congrArg Prod.fst he)).2.2 h hz).1)

end FieldLift
end Equilateral
