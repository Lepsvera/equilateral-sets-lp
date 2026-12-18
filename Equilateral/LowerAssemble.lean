import Equilateral.LowerCover
import Equilateral.WalshCompletion
import Mathlib.LinearAlgebra.Prod

/-!
# Physical realization of the two graph families

Each copy of a local spectrum lives on the graph of a linear map. We extend its
diagonal by zero and realize the extension by restricting translations. Averaging
three copies at each retained slope gives the diagonal bounded in `LowerCover`.
-/

noncomputable section
open scoped Classical

namespace Equilateral.Lower.Frame

variable {W D Z G : Type} [Field W] [Field D] [CharP D 2]
    [Module (ZMod 2) W] [Module (ZMod 2) D] [AddCommGroup Z] [Module (ZMod 2) Z]
    [Fintype W] [Fintype D] [Fintype Z] {p T : ℝ} {n : ℕ}

variable (A : Frame W D) (d : Z → LocalDiagonal W T)

/-- Insert the local plane by a graph and leave all other frequencies unchanged. -/
def chartMap (Y : Bool) (u : D) (j : Fin 3) :
    (W × W) × Z →ₗ[ZMod 2] (D × D) × Z :=
  (A.chart Y u j).prodMap LinearMap.id

omit [Fintype W] [Fintype D] [Fintype Z] in
theorem chartMap_injective (Y : Bool) {u : D} (hu : u ≠ 0) (j : Fin 3) :
    Function.Injective (A.chartMap (Z := Z) Y u j) := by
  intro a b h
  have hh := congrArg Prod.snd h
  exact Prod.ext (A.chart_injective Y hu j (congrArg Prod.fst h)) hh

omit [Fintype D] in
theorem chartMap_push (Y : Bool) {u : D} (hu : u ≠ 0) (j : Fin 3) (x y : D) (z : Z) :
    pushSpectrum (A.chartMap Y u j) (fun t => (d t.2).d t.1) ((x, y), z) =
      if graph Y u x = y then (d z).d (A.localBin Y u j x) else 0 := by
  by_cases he : graph Y u x = y
  · subst y
    rw [ite_eq_left rfl]
    have h := pushSpectrum_apply (fun t => (d t.2).d t.1)
      (A.chartMap_injective (Z := Z) Y hu j) (A.localBin Y u j x, z)
    simpa only [chartMap, LinearMap.prodMap_apply, A.chart_localBin Y hu, LinearMap.id_apply] using h
  · rw [ite_eq_right he]
    apply pushSpectrum_of_notMem
    rintro ⟨⟨t, z'⟩, h⟩
    have h₁ : A.scale Y u j * A.e t = x := congrArg (fun t => t.1.1) h
    have h₂ : graph Y u (A.scale Y u j * A.e t) = y := congrArg (fun t => t.1.2) h
    exact he (by rw [← h₁]; exact h₂)

theorem average_spectrum (hp : 0 < p)
    (hd : HasSpectrum p G n (fun f : (W × W) × Z => (d f.2).d f.1))
    (Y : Bool) (u : D) :
    HasSpectrum p G (3 * n) (fun f : (D × D) × Z =>
      if A.Good u then
        if graph Y u f.1.1 = f.1.2 then A.average (d f.2) Y u f.1.1 else 0
      else 0) := by
  have hs := HasSpectrum.sum (fun j : Fin 3 => hd.push (A.chartMap Y u j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  by_cases hu : A.Good u
  · have h := hs.smul hp (w := 1/3) (by norm_num)
    convert h using 1
    funext f
    rcases f with ⟨⟨x,y⟩,z⟩
    simp only [ite_eq_left hu, A.chartMap_push d Y (A.good_ne_zero hu)]
    by_cases he : graph Y u x = y
    · simp only [ite_eq_left he, average]
      ring
    · simp [he]
  · simpa [hu] using hs.smul hp (w := 0) le_rfl

theorem contribution_spectrum (hp : 0 < p)
    (hd : HasSpectrum p G n (fun f : (W × W) × Z => (d f.2).d f.1))
    (Y : Bool) :
    HasSpectrum p G (Fintype.card D * (3 * n)) (fun f : (D × D) × Z =>
      A.contribution (d f.2) Y f.1.1 f.1.2) := by
  simpa only [contribution, Finset.sum_filter, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    using HasSpectrum.sum (A.average_spectrum d hp hd Y)

theorem total_spectrum (hp : 0 < p)
    (hd : HasSpectrum p G n (fun f : (W × W) × Z => (d f.2).d f.1)) :
    HasSpectrum p G (6 * Fintype.card D * n) (fun f : (D × D) × Z =>
      A.total (d f.2) f.1.1 f.1.2) := by
  have hs := (A.contribution_spectrum d hp hd false).add (A.contribution_spectrum d hp hd true)
  rw [show Fintype.card D * (3 * n) + Fintype.card D * (3 * n) =
    6 * Fintype.card D * n by ring] at hs
  exact hs

variable [Fintype G] [Nonempty G]
include A

/-- From one local chart to equilateral points, charging all potential deficits. -/
theorem assemble (hp : 0 < p) (hT : 0 < T) (d : Z → LocalDiagonal W T)
    (hd : HasSpectrum p G n (fun f : (W × W) × Z => (d f.2).d f.1)) :
    HasConfig p (6 * Fintype.card D * n +
      2 * Fintype.card G * (Fintype.card D * (1 + 6 * Fintype.card W) * Fintype.card Z))
      (Fintype.card G * (Fintype.card D * Fintype.card D * Fintype.card Z)) := by
  obtain ⟨b, hb, hlo, heq⟩ := A.cover hT.le d
  have h := (A.total_spectrum d hp hd).complete hp (mul_pos (by norm_num : (0 : ℝ) < 2) hT)
    b (fun f => hlo f.1.1 f.1.2 f.2) (fun f => heq f.1.1 f.1.2 f.2)
  rw [Fintype.card_prod, Fintype.card_prod] at h
  exact h.pad hp.ne' (Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _)

/-- If the group density is bounded by the field order, the repair cost is a
constant times the ambient coordinate count. -/
theorem assemble_le (hp : 0 < p) (hT : 0 < T) (d : Z → LocalDiagonal W T)
    (hd : HasSpectrum p G n (fun f : (W × W) × Z => (d f.2).d f.1))
    {V : ℕ} (h : Fintype.card G * Fintype.card W * Fintype.card Z ≤ V) :
    HasConfig p (Fintype.card D * (6 * n + 14 * V))
      (Fintype.card G * (Fintype.card D * Fintype.card D * Fintype.card Z)) := by
  apply (A.assemble hp hT d hd).pad hp.ne'
  have hw : 1 + 6 * Fintype.card W ≤ 7 * Fintype.card W := by
    have := Fintype.card_pos (α := W)
    omega
  calc
    _ ≤ 6 * Fintype.card D * n +
        2 * Fintype.card G * (Fintype.card D * (7 * Fintype.card W) * Fintype.card Z) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ hw))) _
    _ = Fintype.card D *
        (6 * n + 14 * (Fintype.card G * Fintype.card W * Fintype.card Z)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)

end Equilateral.Lower.Frame
