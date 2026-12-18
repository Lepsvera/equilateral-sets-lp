import Equilateral.Records
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# A lift that protects the exceptional line

The marker translates one coordinate. On the exceptional line the second
macro word vanishes, so the basis record recovers both the marker and the
literal tag. Off that line the aligned words suffice for the local chart.
-/
noncomputable section
open scoped Classical
namespace Equilateral.Lower
local notation "𝔽" => ZMod 2
open Module

abbrev Main (W R G : Type) := (W × W) × (R × G)

variable {W R G Z : Type} [AddCommGroup W] [Module 𝔽 W]
    [AddCommGroup R] [Module 𝔽 R] [AddCommGroup G] [Module 𝔽 G]
    [AddCommGroup Z] [Module 𝔽 Z]

/-- Translate the marker coordinate. -/
def align (g : G) : Main W R G ≃ᵃ[𝔽] Main W R G :=
  AffineEquiv.vaddConst 𝔽 ((0,0),(0,g))

@[simp] theorem align_apply (g : G) (x : Main W R G) :
    align g x = (x.1,(x.2.1,x.2.2 + g)) := by
  change x + ((0,0),(0,g)) = _
  ext <;> simp

private def extract {U F : Type} [AddCommGroup U] [Module 𝔽 U]
    [AddCommGroup F] [Module 𝔽 F] (w : W ≃ₗ[𝔽] U × F) :
    Main W R G ≃ₗ[𝔽] ((W × U) × (R × G)) × F where
  toFun x := (((x.1.1,(w x.1.2).1), x.2), (w x.1.2).2)
  invFun y := ((y.1.1.1, w.symm (y.1.1.2, y.2)), y.1.2)
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by ext <;> simp
  map_smul' a x := by ext <;> simp

private def encode {F : Type} [AddCommGroup F] [Module 𝔽 F]
    (e : (G × Z) ≃ₗ[𝔽] F) (g : G) : Z →ᵃ[𝔽] F where
  toFun z := e (g,z)
  linear := e.toLinearMap.comp (LinearMap.inr 𝔽 G Z)
  map_vadd' z v := by
    change e (g,v + z) = e (0,v) + e (g,z)
    rw [← map_add]
    simp

variable [Fintype W] [Fintype R] [Fintype G] [Fintype Z]

abbrev Guard (W R G Z K : Type) [AddCommGroup W] [Module 𝔽 W] [Fintype W]
    [AddCommGroup R] [Module 𝔽 R] [Fintype R] [AddCommGroup G] [Module 𝔽 G] [Fintype G]
    [AddCommGroup Z] [Module 𝔽 Z] [Field K] [Algebra 𝔽 K] [Fintype K] :=
  FieldLift (Main W R G) Z K G (Main W R G) (fun g x ↦ align g x)
    (fun a g g' z z' ↦ a.1.2 = 0 → g = g' ∧ z = z')

theorem guard_exists (K : Type) [Field K] [Algebra 𝔽 K] [Fintype K]
    (hd : 0 < finrank 𝔽 (G × Z)) (hw : finrank 𝔽 (G × Z) ≤ finrank 𝔽 W)
    (hk : finrank 𝔽 (Main W R G) + finrank 𝔽 Z + (finrank 𝔽 (G × Z))^2 ≤
      finrank 𝔽 K) : Nonempty (Guard W R G Z K) := by
  let d := finrank 𝔽 (G × Z)
  let F := GaloisField 2 d
  let : Fintype F := Fintype.ofFinite _
  have hf : finrank 𝔽 F = d := GaloisField.finrank 2 hd.ne'
  let e : (G × Z) ≃ₗ[𝔽] F := LinearEquiv.ofFinrankEq _ _ hf.symm
  let U := Fin (finrank 𝔽 W - d) → 𝔽
  let w : W ≃ₗ[𝔽] U × F := LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_prod, hf]
    unfold U
    rw [finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.sub_add_cancel hw])
  let E := extract (R := R) (G := G) w
  let y (g : G) := (align g).trans E.toAffineEquiv
  obtain ⟨L⟩ := FieldLift.conditional K y (encode e) (by rw [hf]; exact hk)
  refine ⟨⟨L.count, L.marker, L.J, L.literal, L.first_injective, ?_, L.lower, L.upper⟩⟩
  intro i j f f' h he
  obtain ⟨hy, ht, hu⟩ := L.collision i j f f' h he
  refine ⟨E.injective hy, ?_, hu⟩
  intro hs
  have hz : (y (L.marker i) f.1).2 = 0 := by
    change (w (align (L.marker i) f.1).1.2).2 = 0
    rw [hs, map_zero]; rfl
  exact Prod.mk.inj (e.injective (ht hz))

end Equilateral.Lower
