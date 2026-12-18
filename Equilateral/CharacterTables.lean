import Equilateral.WalshEnergy
import Equilateral.WalshCompletion
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# A first example of shared frequencies

Separate channels for the nonzero characters let every group use all
nonzero frequencies. The single deficit at zero costs one more block.
This elementary construction illustrates both Walsh lemmas and explains
why the later constructions have to economize on channels.
-/

noncomputable section
open scoped Classical

namespace Equilateral.CharacterTables

variable {F : Type} [Field F] [Algebra (ZMod 2) F] [Fintype F] {p : ℝ}

def table (c : Fˣ) : Label F → ℝ := fun u ↦ 1 * chi (c : F) u

def position (a : Fˣ) : F →ₗ[ZMod 2] F := LinearMap.mul (ZMod 2) F (a : F)

theorem shared (a b : Fˣ) (f g : F) (hab : a ≠ b) (hf : f ≠ 0) (hg : g ≠ 0)
    (he : position a f = position b g) : tableGram p table f g = 0 := by
  have hfg : f ≠ g := by
    intro h
    subst g
    exact hab (Units.ext (mul_right_cancel₀ hf he))
  apply Finset.sum_eq_zero
  intro c _
  unfold gram table
  by_cases h : f = (c : F)
  · rw [row_character_off 1 hg (h ▸ Ne.symm hfg : g ≠ (c : F)), map_zero]
  · rw [row_character_off 1 hf h, map_zero, LinearMap.zero_apply]

theorem diagonal (hp : 0 < p) {f : F} (hf : f ≠ 0) :
    tableDiagonal p table f = 2 ^ p / 2 := by
  rw [tableDiagonal_ne_zero _ _ hf, tableGram, Finset.sum_eq_single (Units.mk0 f hf)]
  · change gram p (fun u ↦ 1 * chi f u) f f = _
    simpa using gram_character_at hp 1 hf
  · intro c _ h
    have ne : f ≠ (c : F) := fun e ↦ h (Units.ext e.symm)
    unfold gram table
    rw [row_character_off 1 hf ne, map_zero]
  · simp

/-- For a binary field of size q, the character tables give q(q-1)
points in q² coordinates, including the q coordinates for repair. -/
theorem example_configuration (F : Type) [Field F] [Algebra (ZMod 2) F] [Fintype F]
    (hp : 0 < p) :
    HasConfig p (Fintype.card F ^ 2) ((Fintype.card F - 1) * Fintype.card F) := by
  have hinj (a : Fˣ) : Function.Injective (position a) :=
    fun _ _ e ↦ mul_left_cancel₀ a.ne_zero e
  have hd := table_spectrum (F := F) (G := Fˣ) (V := F) (C := Fˣ) hp table position hinj shared
  have hT : 0 < (2:ℝ) ^ p / 2 := by positivity
  let markers : Fˣ ↪ F := ⟨fun a ↦ a.val, fun _ _ e ↦ Units.ext e⟩
  have h := hd.fill_with (e := fun _ ↦ (2:ℝ) ^ p / 2) hp markers {0}
    (fun f ↦ by
      by_cases hf : f = 0
      · subst f; rw [tableDiagonal_zero]; exact hT.le
      · exact (diagonal hp hf).le)
    (fun _ hf ↦ diagonal hp (by simpa using hf))
  have hq := Fintype.card_pos (α := F)
  have he : (Fintype.card F - 1) * Fintype.card F + Fintype.card F =
      Fintype.card F ^ 2 := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq, sq]
  simpa only [Fintype.card_units, Finset.card_singleton, one_mul, he] using h.flat hT

end Equilateral.CharacterTables
