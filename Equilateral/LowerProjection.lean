import Equilateral.LowerDecode

/-!
# Deleting a coordinate determined on a subset

A split coordinate can be discarded as soon as its value is a function
of a retained coordinate on the support. The projection is linear even
when the relation defining that support is affine.
-/

noncomputable section
open scoped Classical

namespace Equilateral.Lower

structure Deletion (X F : Type) [AddCommGroup X] [Module Bit X]
    [AddCommGroup F] [Module Bit F] where
  drop : X →ₗ[Bit] F
  keep : X →ₗ[Bit] F
  ins : F →ₗ[Bit] X
  drop_ins : ∀ z, drop (ins z) = z
  keep_ins : ∀ z, keep (ins z) = 0

namespace Deletion

variable {X F : Type} [AddCommGroup X] [Module Bit X] [AddCommGroup F] [Module Bit F]
    (d : Deletion X F)

abbrev Z := LinearMap.ker d.drop

def π : X →ₗ[Bit] d.Z :=
  (LinearMap.id - d.ins.comp d.drop).codRestrict d.Z <| by
    intro x
    simp [Z, LinearMap.mem_ker, d.drop_ins]

theorem π_val (x : X) : (d.π x).val = x - d.ins (d.drop x) := rfl

theorem restore (x : X) : (d.π x).val + d.ins (d.drop x) = x := sub_add_cancel _ _

theorem injective_on {x y : X} (h : d.π x = d.π y)
    (hs : d.keep x = d.keep y → d.drop x = d.drop y) : x = y := by
  have hk : d.keep x = d.keep y := by
    simpa only [π_val, map_sub, d.keep_ins, sub_zero] using
      congrArg (fun z ↦ d.keep z.val) h
  calc
    x = (d.π x).val + d.ins (d.drop x) := (d.restore x).symm
    _ = (d.π y).val + d.ins (d.drop y) := by rw [h, hs hk]
    _ = y := d.restore y

def split : (d.Z × F) ≃ X where
  toFun z := z.1.val + d.ins z.2
  invFun x := (d.π x, d.drop x)
  left_inv z := by
    have hz : d.drop z.1.val = 0 := z.1.property
    have he : d.drop (z.1.val + d.ins z.2) = z.2 := by rw [map_add, hz, zero_add, d.drop_ins]
    exact Prod.ext (Subtype.ext (by dsimp; rw [π_val, he, add_sub_cancel_right])) he
  right_inv := d.restore

theorem card [Fintype X] [Fintype F] :
    Fintype.card F * Fintype.card d.Z = Fintype.card X := by
  rw [mul_comm, ← Fintype.card_prod, Fintype.card_congr d.split]

end Deletion

/-- A projection specified by the subset where injectivity is needed. -/
structure Projection (X : Type) [AddCommGroup X] [Module Bit X] (P : X → Prop) where
  Z : Type
  [addZ : AddCommGroup Z]
  [modZ : Module Bit Z]
  [finZ : Fintype Z]
  π : X →ₗ[Bit] Z
  support : Set.InjOn π {x | P x}

attribute [instance] Projection.addZ Projection.modZ Projection.finZ

namespace Deletion

variable {X T F : Type} [AddCommGroup X] [Module Bit X] [AddCommGroup F] [Module Bit F]
    [AddCommGroup T] [Module Bit T] [Fintype X] [Fintype F] [Fintype T]
    (d : Deletion X F) (e : T ≃ₗ[Bit] X)

def project {P : T → Prop}
    (h : ∀ x y, P x → P y → d.keep (e x) = d.keep (e y) → d.drop (e x) = d.drop (e y)) :
    Projection T P where
  Z := d.Z
  π := d.π.comp e.toLinearMap
  support := by
    intro x hx y hy he
    exact e.injective (d.injective_on he (h x y hx hy))

theorem project_card {P : T → Prop}
    (h : ∀ x y, P x → P y → d.keep (e x) = d.keep (e y) → d.drop (e x) = d.drop (e y)) :
    Fintype.card F * Fintype.card (d.project e h).Z = Fintype.card T := by
  exact d.card.trans (Fintype.card_congr e.toEquiv).symm

end Deletion

end Equilateral.Lower
