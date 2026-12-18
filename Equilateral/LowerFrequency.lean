import Equilateral.LowerBranch
import Equilateral.WalshTransform

/-!
# Separating the literal tag frequency

The dual of the first tag projection embeds in the decoder dual. Splitting
off this subspace gives the literal word used for sparse projections. We
keep the other raw words together, with their cardinality verified exactly.
-/

noncomputable section
open scoped Classical

namespace Equilateral.Lower

theorem row_reindex {F F' : Type} [AddCommGroup F] [Module Bit F] [Fintype F]
    [AddCommGroup F'] [Module Bit F'] [Fintype F'] (P : Label F → ℝ)
    (e : F' ≃ₗ[Bit] F) (f : F') :
    row (fun z : Label F' ↦ P (z.comp e.symm.toLinearMap)) f = row P (e f) := by
  simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] using
    row_pullback_at P (J := e.symm.toLinearMap) e.symm.injective (e f)

namespace Frame

variable {K I E W D : Type} [AddCommGroup I] [Module Bit I] [AddCommGroup E] [Module Bit E]
  [Field W] [Field D] [Module Bit W] [Module Bit D]
  (A : Frame W D) (e : W ≃ₗ[Bit] Pack K I E)

/-- Embed the literal tag frequency into the raw dual. -/
def embedTag : Tag E →ₗ[Bit] Label (Space D) :=
  binaryMap (A.tagLabel e) (by
    intro β γ
    apply LinearMap.ext
    intro y
    simp only [tagLabel, binaryMap_apply, polar_add, LinearMap.add_apply])

theorem embedTag_injective [Fintype E] : Function.Injective (A.embedTag e) := by
  intro β γ h
  apply (tagDual E).injective
  apply LinearMap.ext
  intro t
  let p : Pack K I E := (0,0,t,0)
  let y : Space D := ((0,0,A.e (e.symm p, 0)),0)
  have hy : (A.decode e y).2.2.1 = t := by simp [decode, y, p]
  have h' := DFunLike.congr_fun h y
  simpa only [embedTag, binaryMap_apply, tagLabel, hy, tagDual_apply] using h'

/-- A linear left inverse. Only its behavior on literal tag frequencies matters. -/
def projectTag : Label (Space D) →ₗ[Bit] Tag E := (A.embedTag e).leftInverse

@[simp] theorem project_embed [Fintype E] (ζ : Tag E) :
    A.projectTag e (A.tagLabel e ζ) = ζ :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (A.embedTag_injective e)) ζ

/-- Raw decoder frequencies with no literal tag component. -/
abbrev Kernel := LinearMap.ker (A.projectTag e)

variable [Fintype E]

def splitTag : (A.Kernel e × Tag E) ≃ₗ[Bit] Label (Space D) where
  toFun z := z.1.val + A.tagLabel e z.2
  invFun η :=
    (⟨η - A.tagLabel e (A.projectTag e η), by
      rw [LinearMap.mem_ker, map_sub, A.project_embed, sub_self]⟩, A.projectTag e η)
  left_inv z := by
    have h : A.projectTag e z.1.val = 0 := z.1.property
    have he : A.projectTag e (z.1.val + A.tagLabel e z.2) = z.2 := by
      rw [map_add, h, zero_add, A.project_embed]
    exact Prod.ext (Subtype.ext (by dsimp; rw [he, add_sub_cancel_right])) he
  right_inv η := sub_add_cancel _ _
  map_add' z w := by
    change z.1.val + w.1.val + A.embedTag e (z.2 + w.2) = _
    rw [map_add, add_add_add_comm]
    rfl
  map_smul' a z := by
    change a • z.1.val + A.embedTag e (a • z.2) = _
    rw [map_smul, ← smul_add]
    rfl

/-- All raw data except the marker and the literal tag word. -/
abbrev Rest := A.Kernel e × Space D × Label D × D

/-- The reindexed frequency space used by the field lift. -/
abbrev Split := ((W × W) × (A.Rest e × Label I)) × Tag E

def assembleRaw (r : A.Rest e) (σ : Label I) (ζ : Tag E) : Raw D I :=
  (r.1.val + A.tagLabel e ζ, σ, r.2)

def splitFreq : A.Split e ≃ₗ[Bit] Freq W D I where
  toFun f := (f.1.1, A.assembleRaw e f.1.2.1 f.1.2.2 f.2)
  invFun f :=
    let p := (A.splitTag e).symm f.2.1
    ((f.1, ((p.1, f.2.2.2), f.2.2.1)), p.2)
  left_inv := by
    rintro ⟨⟨u,⟨⟨η,l⟩,σ⟩⟩,ζ⟩
    change ((u, ((((A.splitTag e).symm (A.splitTag e (η,ζ))).1,l), σ)),
      ((A.splitTag e).symm (A.splitTag e (η,ζ))).2) = _
    rw [LinearEquiv.symm_apply_apply]
  right_inv := by
    rintro ⟨u,η,σ,l⟩
    change (u, A.splitTag e ((A.splitTag e).symm η), σ, l) = _
    rw [LinearEquiv.apply_symm_apply]
  map_add' x y := by
    have h := map_add (A.splitTag e) (x.1.2.1.1,x.2) (y.1.2.1.1,y.2)
    exact Prod.ext rfl (Prod.ext h rfl)
  map_smul' a x := by
    have h := map_smul (A.splitTag e) a (x.1.2.1.1,x.2)
    exact Prod.ext rfl (Prod.ext h rfl)

theorem splitFreq_apply (u : W × W) (r : A.Rest e) (σ : Label I) (ζ : Tag E) :
    A.splitFreq e ((u,(r,σ)),ζ) = (u,r.1.val + A.tagLabel e ζ,σ,r.2) := rfl

theorem card_rest [Fintype D] :
    Fintype.card (A.Rest e) * Fintype.card (Tag E) = Fintype.card D ^ 14 := by
  have h := Fintype.card_congr (A.splitTag e).toEquiv
  rw [Fintype.card_prod, card_label] at h
  unfold Rest
  rw [Fintype.card_prod, mul_right_comm, h]
  simp only [Space, Triple, Fintype.card_prod, card_label]
  ring

end Frame

end Equilateral.Lower
