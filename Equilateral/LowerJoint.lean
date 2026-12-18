import Equilateral.LowerPlanes
import Equilateral.LowerProjection

/-!
# Product of the alphabets and the sparse projections

Each failure fixes the second coordinate of one plane as an affine
function of the first. We delete this one coordinate and retain every
other symbol. All calculations take place on a single binary tag space.
-/

noncomputable section
open scoped Classical
open Finset

namespace Equilateral.Lower.Plane

section Band

variable (F G : Type) [Field F] [Algebra Bit F] [Fintype F]
    [Field G] [Algebra Bit G] [Fintype G]

def bandEquiv : Symbols F G ≃ₗ[Bit] Tag (F × G) :=
  ((tagEquiv F).prodCongr (tagEquiv G)).trans
    ((LinearEquiv.prodProdProdComm Bit F (Label F) G (Label G)).trans
      ((LinearEquiv.refl Bit _).prodCongr (prodLabel F G)))

variable {F G}

theorem band_factor (β t : Symbols F G) :
    walshSign (chirp (bandEquiv F G t) + polar (bandEquiv F G β) (bandEquiv F G t)) =
      wt β t := by
  rw [wt, weight, weight, ← walshSign_add, phase_tag, phase_tag]
  congr 1
  change ((tagEquiv F t.1).2 (tagEquiv F t.1).1 +
    (tagEquiv G t.2).2 (tagEquiv G t.2).1) +
    (((tagEquiv F β.1).2 (tagEquiv F t.1).1 + (tagEquiv G β.2).2 (tagEquiv G t.2).1) +
      ((tagEquiv F t.1).2 (tagEquiv F β.1).1 + (tagEquiv G t.2).2 (tagEquiv G β.2).1)) = _
  unfold chirp polar
  abel

end Band

variable {J : ℕ} (F G : Fin J → Type) [∀ j, Field (F j)] [∀ j, Field (G j)]
    [∀ j, Algebra Bit (F j)] [∀ j, Algebra Bit (G j)]

abbrev Word := ∀ j, Symbols (F j) (G j)
abbrev Half := ∀ j, F j × G j

def regroup (H : Fin J → Type) [∀ j, AddCommGroup (H j)] [∀ j, Module Bit (H j)] :
    (∀ j, Tag (H j)) ≃ₗ[Bit] Tag (∀ j, H j) where
  toFun t := (fun j => (t j).1, piLabel H fun j => (t j).2)
  invFun z j := (z.1 j, (piLabel H).symm z.2 j)
  left_inv t := by simp
  right_inv z := by simp
  map_add' t u := Prod.ext rfl (map_add (piLabel H) (fun j ↦ (t j).2) (fun j ↦ (u j).2))
  map_smul' a t := Prod.ext rfl (map_smul (piLabel H) a (fun j ↦ (t j).2))

theorem regroup_factor {H : Fin J → Type} [∀ j, AddCommGroup (H j)] [∀ j, Module Bit (H j)]
    (β t : ∀ j, Tag (H j)) :
    walshSign (chirp (regroup H t) + polar (regroup H β) (regroup H t)) =
      ∏ j, walshSign (chirp (t j) + polar (β j) (t j)) := by
  change walshSign (piLabel H (fun j ↦ (t j).2) (fun j ↦ (t j).1) +
    (piLabel H (fun j ↦ (β j).2) (fun j ↦ (t j).1) +
     piLabel H (fun j ↦ (t j).2) (fun j ↦ (β j).1))) = _
  simp only [piLabel_apply, ← sum_add_distrib, walshSign_sum]
  rfl

def delF (j : Fin J) : Deletion (Word F G) (F j) where
  drop := binaryMap (fun t => (t j).1.2) (by intros; rfl)
  keep := binaryMap (fun t => (t j).1.1) (by intros; rfl)
  ins := (LinearMap.single Bit (fun j ↦ Symbols (F j) (G j)) j).comp
    (binaryMap (fun x => ((0,x),0)) (by intros; simp))
  drop_ins := by simp
  keep_ins := by simp

def delG (j : Fin J) : Deletion (Word F G) (G j) where
  drop := binaryMap (fun t => (t j).2.2) (by intros; rfl)
  keep := binaryMap (fun t => (t j).2.1) (by intros; rfl)
  ins := (LinearMap.single Bit (fun j ↦ Symbols (F j) (G j)) j).comp
    (binaryMap (fun x => (0,(0,x))) (by intros; simp))
  drop_ins := by simp
  keep_ins := by simp

variable [∀ j, Fintype (F j)] [∀ j, Fintype (G j)]

def joint : Word F G ≃ₗ[Bit] Tag (Half F G) :=
  (LinearEquiv.piCongrRight fun j ↦ bandEquiv (F j) (G j)).trans (regroup fun j ↦ F j × G j)

theorem joint_factor (β t : Word F G) :
    walshSign (chirp (joint F G t) + polar (joint F G β) (joint F G t)) =
    ∏ j, wt (β j) (t j) := by
  simp only [joint, LinearEquiv.trans_apply, regroup_factor, LinearEquiv.piCongrRight_apply,
    band_factor]

theorem recover {L : Type} [Field L] [Algebra Bit L] [Fintype L]
    {β γ : L × L} {z : L} (hβ : hit β z) (hγ : hit γ z) (h : β.1 = γ.1) : β.2 = γ.2 := by
  unfold hit at hβ hγ
  rw [h] at hβ
  exact add_right_cancel (add_right_cancel (hβ.trans hγ.symm))

variable (j : Fin J) {r m : ℕ} (s : Name r m ↪ F j)

def failed (a : Name r m) (β : Tag (Half F G)) : Prop :=
  fail s ((joint F G).symm β j) = some a

def project (a : Name r m) : Projection (Tag (Half F G)) (failed F G j s a) := by
  cases a with
  | none =>
    apply (delG F G j).project (joint F G).symm
    intro x y hx hy h
    exact recover (z := 0) (β := ((joint F G).symm x j).2) (γ := ((joint F G).symm y j).2)
      (test_of_fail s hx) (test_of_fail s hy) h
  | some a =>
    apply (delF F G j).project (joint F G).symm
    intro x y hx hy h
    exact recover (z := s (some a)) (β := ((joint F G).symm x j).1)
      (γ := ((joint F G).symm y j).1) (test_of_fail s hx) (test_of_fail s hy) h

theorem project_F (a : Stem r m) :
    Fintype.card (F j) * Fintype.card (project F G j s (some a)).Z =
      Fintype.card (Tag (Half F G)) := by
  exact (delF F G j).card.trans (Fintype.card_congr (joint F G).toEquiv)

theorem project_G :
    Fintype.card (G j) * Fintype.card (project F G j s none).Z =
      Fintype.card (Tag (Half F G)) := by
  exact (delG F G j).card.trans (Fintype.card_congr (joint F G).toEquiv)

theorem project_cost (hr : Fintype.card (G j) = r) (hs : (m+1) * r^4 < Fintype.card (F j)) :
    r * (∑ a, Fintype.card (project F G j s a).Z) ≤ 2 * Fintype.card (Tag (Half F G)) := by
  have hg := project_G F G j s
  rw [hr] at hg
  rw [Fintype.sum_option, mul_add, hg, two_mul]
  apply Nat.add_le_add_left
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := F j))
  rw [mul_left_comm, mul_sum]
  simp_rw [project_F]
  rw [sum_const, Finset.card_univ, smul_eq_mul, card_stem, ← mul_assoc]
  apply Nat.mul_le_mul_right
  exact le_trans (by ring_nf; exact le_rfl) hs.le

end Equilateral.Lower.Plane
