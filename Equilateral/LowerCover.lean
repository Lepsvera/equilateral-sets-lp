import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Covering the exceptional line

A quadratic extension gives two families of graphs in four dimensions over the
ground field. In each family we omit the slopes on three explicit lines. A
remaining graph carries three copies of the local construction. A copy can be
exceptional only when its graph in the other family is missing.

The local diagonal can be any function with the indicated regular value and
exceptional upper bound. The result counts *all* possible deficits, including
the origin, by a direct finite union bound.
-/

noncomputable section

namespace Equilateral.Lower

open Finset

variable {W D : Type*} [Field W] [Field D]

/-- Coordinates in a quadratic extension, with the first basis vector equal to one. -/
structure Frame (W D : Type*) [Field W] [Field D] where
  φ : W →+* D
  θ : D
  e : W × W ≃ D
  expansion : ∀ a b, e (a, b) = φ a + θ * φ b

namespace Frame

/-- Every embedding into a field of the square cardinality admits such coordinates. -/
theorem exists_of_card [Fintype W] [Fintype D] (φ : W →+* D)
    (hc : Fintype.card D = Fintype.card W ^ 2) : Nonempty (Frame W D) := by
  have hlt : Fintype.card W < Fintype.card D := by
    rw [hc, pow_two]
    have h := Fintype.one_lt_card (α := W)
    exact lt_mul_self h
  have hn : ¬Function.Surjective φ := fun hs ↦
    hlt.not_ge (Fintype.card_le_of_surjective _ hs)
  obtain ⟨θ, hθ⟩ := not_forall.mp hn
  let f : W × W → D := fun z ↦ φ z.1 + θ * φ z.2
  have hi : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨c, d⟩ (h : φ a + θ * φ b = φ c + θ * φ d)
    by_cases hbd : b = d
    · subst d
      exact Prod.ext (φ.injective (add_right_cancel h)) rfl
    · exfalso
      apply hθ
      refine ⟨(c - a) / (b - d), ?_⟩
      rw [map_div₀, div_eq_iff ((map_ne_zero_iff φ φ.injective).mpr
        (sub_ne_zero.mpr hbd)), map_sub, map_sub]
      linear_combination -h
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi, by rw [Fintype.card_prod, hc, pow_two]⟩)
  exact ⟨⟨φ, θ, e, fun _ _ ↦ rfl⟩⟩

variable (A : Frame W D)

@[simp] theorem e_zero : A.e (0, 0) = 0 := by simp [A.expansion]

theorem e_add (u v : W × W) : A.e (u + v) = A.e u + A.e v := by
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  change A.e (a+c, b+d) = A.e (a,b) + A.e (c,d)
  simp only [A.expansion, map_add]
  ring

/-- The coordinate pairs spanning the three lines in the plane. -/
def axis (j : Fin 3) (a : W) : W × W :=
  if j = 0 then (a,0) else if j = 1 then (0,a) else (a,a)

/-- Nonzero representatives of the three lines are 1, θ and 1 + θ. -/
def c (j : Fin 3) : D := A.e (axis j 1)

theorem axis_mul (j : Fin 3) (a : W) : A.e (axis j a) = A.c j * A.φ a := by
  fin_cases j <;> simp [axis, c, A.expansion]
  ring

theorem c_ne_zero (j : Fin 3) : A.c j ≠ 0 := by
  unfold c
  rw [← A.e_zero, Ne, A.e.injective.eq_iff]
  fin_cases j <;> simp [axis]

/-- A slope, including zero, belongs to a specified omitted line. -/
def OnLine (j : Fin 3) (u : D) : Prop := ∃ a : W, u = A.c j * A.φ a

theorem line_unique {u : D} (hu : u ≠ 0) {i j : Fin 3}
    (hi : A.OnLine i u) (hj : A.OnLine j u) : i = j := by
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  have h : axis i a = axis j b := by
    apply A.e.injective
    rw [A.axis_mul, A.axis_mul, ← ha, ← hb]
  have ha' : a ≠ 0 := by intro hz; apply hu; simp [ha, hz]
  have hb' : b ≠ 0 := by intro hz; apply hu; simp [hb, hz]
  fin_cases i <;> fin_cases j <;> simp [axis, ha', Ne.symm hb'] at h ⊢

/-- A retained slope lies off all three omitted lines. -/
def Good (u : D) : Prop := ∀ j, ¬A.OnLine j u

theorem good_ne_zero {u : D} (hu : A.Good u) : u ≠ 0 := by
  intro hz
  exact hu 0 ⟨0, by simp [hz]⟩

/-- The first family uses scale u/c, the second c/v. -/
def scale (Y : Bool) (u : D) (j : Fin 3) : D :=
  if Y then A.c j / u else u / A.c j

theorem scale_ne_zero (Y : Bool) {u : D} (hu : u ≠ 0) (j : Fin 3) :
    A.scale Y u j ≠ 0 := by
  cases Y <;> simp [scale, hu, A.c_ne_zero]

def localBin (Y : Bool) (u : D) (j : Fin 3) (x : D) : W × W :=
  A.e.symm (x / A.scale Y u j)

@[simp] theorem localBin_zero (Y : Bool) (u : D) (j : Fin 3) :
    A.localBin Y u j 0 = (0, 0) := by
  simp only [localBin, zero_div]
  exact A.e.symm_apply_eq.mpr A.e_zero.symm

theorem localBin_coord (Y : Bool) {u : D} (hu : u ≠ 0) (j : Fin 3) (x : D) :
    A.scale Y u j * A.e (A.localBin Y u j x) = x := by
  unfold localBin
  rw [Equiv.apply_symm_apply, mul_div_cancel₀ _ (A.scale_ne_zero Y hu j)]

/-- On X_u an exceptional bin forces the opposite slope u/x onto the j-th line. -/
theorem exceptional_X {u x : D} (hu : u ≠ 0) (hx : x ≠ 0) (j : Fin 3)
    (he : (A.localBin false u j x).2 = 0) : A.OnLine j (u / x) := by
  let a := (A.localBin false u j x).1
  have hcoord := A.localBin_coord false hu j x
  have hz : A.localBin false u j x = (a, 0) := Prod.ext rfl he
  rw [hz, A.expansion, map_zero, mul_zero, add_zero] at hcoord
  change u / A.c j * A.φ a = x at hcoord
  have ha : A.φ a ≠ 0 := by
    intro h
    exact hx (by rw [← hcoord, h, mul_zero])
  refine ⟨a⁻¹, ?_⟩
  rw [map_inv₀, ← hcoord]
  have hc := A.c_ne_zero j
  field_simp

/-- On Y_v an exceptional bin forces the opposite slope vx onto the j-th line. -/
theorem exceptional_Y {v x : D} (hv : v ≠ 0) (j : Fin 3)
    (he : (A.localBin true v j x).2 = 0) : A.OnLine j (v * x) := by
  let a := (A.localBin true v j x).1
  have hcoord := A.localBin_coord true hv j x
  have hz : A.localBin true v j x = (a, 0) := Prod.ext rfl he
  rw [hz, A.expansion, map_zero, mul_zero, add_zero] at hcoord
  change A.c j / v * A.φ a = x at hcoord
  refine ⟨a, ?_⟩
  rw [← hcoord]
  field_simp

/-- The two families are graphs of multiplication and of scaled Frobenius. -/
def graph (Y : Bool) (u x : D) : D := if Y then u * x ^ 2 else u * x

def slope (Y : Bool) (x y : D) : D := if Y then y / x ^ 2 else y / x

theorem graph_eq_iff (Y : Bool) {x : D} (hx : x ≠ 0) (u y : D) :
    graph Y u x = y ↔ u = slope Y x y := by
  cases Y <;> simp [graph, slope, eq_div_iff, hx]

theorem slopes_related {x : D} (hx : x ≠ 0) (y : D) :
    slope false x y / x = slope true x y ∧
    slope true x y * x = slope false x y := by
  simp only [slope, Bool.false_eq_true, ↓reduceIte]
  constructor <;> field_simp

section Maps

variable [CharP D 2] [Module (ZMod 2) W] [Module (ZMod 2) D]

/-- A local chart is a binary linear injection of the local plane into the global plane. -/
def chart (Y : Bool) (u : D) (j : Fin 3) : W × W →ₗ[ZMod 2] D × D :=
  AddMonoidHom.toZModLinearMap 2
    { toFun := fun z ↦ (A.scale Y u j * A.e z, graph Y u (A.scale Y u j * A.e z))
      map_zero' := by simp [show (0 : W × W) = (0, 0) from rfl, graph]
      map_add' := by
        intro a b
        cases Y <;> simp [A.e_add, graph, mul_add, CharTwo.add_sq] }

theorem chart_injective (Y : Bool) {u : D} (hu : u ≠ 0) (j : Fin 3) :
    Function.Injective (A.chart Y u j) := by
  intro a b h
  exact A.e.injective (mul_left_cancel₀ (A.scale_ne_zero Y hu j)
    (congrArg Prod.fst h))

theorem chart_localBin (Y : Bool) {u : D} (hu : u ≠ 0) (j : Fin 3) (x : D) :
    A.chart Y u j (A.localBin Y u j x) = (x, graph Y u x) := by
  change (A.scale Y u j * A.e (A.localBin Y u j x), graph Y u
      (A.scale Y u j * A.e (A.localBin Y u j x))) = _
  rw [A.localBin_coord Y hu]

end Maps

/-! ## Counting the exceptional macro frequencies -/

section Count

variable [Fintype W]

open scoped Classical in
def omitted : Finset D :=
  univ.image fun z : Fin 3 × W ↦ A.c z.1 * A.φ z.2

theorem omitted_card : A.omitted.card ≤ 3 * Fintype.card W := by
  classical
  exact card_image_le.trans (by simp)

theorem mem_omitted (u : D) : u ∈ A.omitted ↔ ¬A.Good u := by
  classical
  simp only [omitted, mem_image, mem_univ, true_and, Prod.exists, Good, not_forall,
    not_not, OnLine]
  simp [eq_comm]

variable [Fintype D]

open scoped Classical in
/-- This finite set includes both axes, since the zero slope is omitted. -/
def bad : Finset (D × D) :=
  (univ.image fun y : D ↦ (0, y)) ∪
  ((univ ×ˢ A.omitted).image fun z : D × D ↦ (z.1, graph false z.2 z.1)) ∪
  ((univ ×ˢ A.omitted).image fun z : D × D ↦ (z.1, graph true z.2 z.1))

theorem bad_card :
    A.bad.card ≤ Fintype.card D * (1 + 6 * Fintype.card W) := by
  classical
  have hx (Y : Bool) :
      ((univ ×ˢ A.omitted).image fun z : D × D ↦ (z.1, graph Y z.2 z.1)).card ≤
        Fintype.card D * (3 * Fintype.card W) :=
    card_image_le.trans (by rw [card_product, card_univ]; exact Nat.mul_le_mul_left _ A.omitted_card)
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (le_of_eq (card_univ (α := D)))) (hx false))) (hx true)).trans
  exact le_of_eq (by ring)

theorem off_bad {x y : D} (h : (x, y) ∉ A.bad) :
    x ≠ 0 ∧ A.Good (slope false x y) ∧ A.Good (slope true x y) := by
  classical
  have hx : x ≠ 0 := by
    intro h0
    exact h (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨y, mem_univ _, by simp [h0]⟩)))
  have aux (Y : Bool) (hY : ¬A.Good (slope Y x y)) :
      (x, y) ∈ (univ ×ˢ A.omitted).image (fun z : D × D ↦ (z.1, graph Y z.2 z.1)) :=
    mem_image.mpr ⟨(x, slope Y x y),
      mem_product.mpr ⟨mem_univ _, (A.mem_omitted _).mpr hY⟩,
      Prod.ext rfl ((graph_eq_iff Y hx _ _).mpr rfl)⟩
  exact ⟨hx, Classical.byContradiction fun hn ↦ h (mem_union_left _ (mem_union_right _ (aux false hn))),
    Classical.byContradiction fun hn ↦ h (mem_union_right _ (aux true hn))⟩

end Count

/-! ## Adding the chart diagonals -/

variable {T : ℝ}

/-- The local diagonal is evaluated at a fixed value of all the non-macro words. -/
structure LocalDiagonal (W : Type*) [Field W] (T : ℝ) where
  d : W × W → ℝ
  at_zero : d (0, 0) = 0
  regular : ∀ z, z.2 ≠ 0 → d z = T
  cap : ∀ z, d z ≤ 4 * T

def average (d : LocalDiagonal W T) (Y : Bool) (u x : D) : ℝ :=
  (∑ j : Fin 3, d.d (A.localBin Y u j x)) / 3

@[simp] theorem average_zero (d : LocalDiagonal W T) (Y : Bool) (u : D) :
    A.average d Y u 0 = 0 := by
  simp [average, d.at_zero]

/-- The implication needed at a graph intersection, with the opposite slope explicit. -/
theorem exception_opposite {x y : D} (hx : x ≠ 0) (Y : Bool)
    (hu : A.Good (slope Y x y)) (j : Fin 3)
    (hz : (A.localBin Y (slope Y x y) j x).2 = 0) :
    A.OnLine j (slope (!Y) x y) := by
  have h := slopes_related hx y
  cases Y
  · rw [Bool.not_false, ← h.1]
    exact A.exceptional_X (A.good_ne_zero hu) hx j hz
  · rw [Bool.not_true, ← h.2]
    exact A.exceptional_Y (A.good_ne_zero hu) j hz

theorem average_regular (d : LocalDiagonal W T) {x y : D} (hx : x ≠ 0) (Y : Bool)
    (hu : A.Good (slope Y x y)) (hv : A.Good (slope (!Y) x y)) :
    A.average d Y (slope Y x y) x = T := by
  have hr (j : Fin 3) : d.d (A.localBin Y (slope Y x y) j x) = T :=
    d.regular _ (fun h ↦ hv j (A.exception_opposite hx Y hu j h))
  simp [average, hr]

/-- At most one of the three copies can have value above the regular value. -/
theorem average_le (d : LocalDiagonal W T) (hT : 0 ≤ T) {x y : D} (hx : x ≠ 0)
    (Y : Bool) (hu : A.Good (slope Y x y)) :
    A.average d Y (slope Y x y) x ≤ 2 * T := by
  have hy : y ≠ 0 := by
    intro hz
    apply A.good_ne_zero hu
    cases Y <;> simp [slope, hz]
  have hv : slope (!Y) x y ≠ 0 := by
    cases Y <;> simp [slope, hx, hy]
  by_cases hh : A.Good (slope (!Y) x y)
  · rw [A.average_regular d hx Y hu hh]
    linarith
  unfold Good at hh
  push Not at hh
  obtain ⟨i, hi⟩ := hh
  have haux (j : Fin 3) : d.d (A.localBin Y (slope Y x y) j x) ≤
      T + (if j = i then 3 * T else 0) := by
    by_cases he : j = i
    · rw [ite_eq_left he]
      linarith [d.cap (A.localBin Y (slope Y x y) j x)]
    · have hj : (A.localBin Y (slope Y x y) j x).2 ≠ 0 :=
        fun hz ↦ he (A.line_unique hv (A.exception_opposite hx Y hu j hz) hi)
      rw [ite_eq_right he, add_zero, d.regular _ hj]
  have hs := sum_le_sum (s := univ) (fun j _ ↦ haux j)
  rw [sum_add_distrib] at hs
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, sum_ite_eq', mem_univ, ↓reduceIte] at hs
  unfold average
  linarith

section Assemble

variable [Fintype D]

open scoped Classical in
/-- Extend each local diagonal along its graph, paying zero outside that graph. -/
def contribution (d : LocalDiagonal W T) (Y : Bool) (x y : D) : ℝ :=
  ∑ u ∈ univ.filter A.Good, if graph Y u x = y then A.average d Y u x else 0

/-- Total diagonal in the two families of charts. -/
def total (d : LocalDiagonal W T) (x y : D) : ℝ :=
  A.contribution d false x y + A.contribution d true x y

theorem contribution_zero (d : LocalDiagonal W T) (Y : Bool) (y : D) :
    A.contribution d Y 0 y = 0 := by simp [contribution]

open scoped Classical in
theorem contribution_slope (d : LocalDiagonal W T) (Y : Bool) {x : D}
    (hx : x ≠ 0) (y : D) :
    A.contribution d Y x y =
      if A.Good (slope Y x y) then A.average d Y (slope Y x y) x else 0 := by
  simp [contribution, graph_eq_iff Y hx]

/-- The requested ceiling holds everywhere, even at the origin and on both axes. -/
theorem total_le (d : LocalDiagonal W T) (hT : 0 ≤ T) (x y : D) :
    A.total d x y ≤ 2 * T := by
  classical
  unfold total
  by_cases hz : x = 0
  · rw [hz, A.contribution_zero, A.contribution_zero, add_zero]
    linarith
  rw [A.contribution_slope d _ hz, A.contribution_slope d _ hz]
  by_cases hu : A.Good (slope false x y)
  · rw [ite_eq_left hu]
    by_cases hv : A.Good (slope true x y)
    · rw [ite_eq_left hv, A.average_regular d hz false hu hv,
        A.average_regular d hz true hv hu, two_mul]
    · rw [ite_eq_right hv, add_zero]
      exact A.average_le d hT hz false hu
  · rw [ite_eq_right hu, zero_add]
    by_cases hv : A.Good (slope true x y)
    · rw [ite_eq_left hv]
      exact A.average_le d hT hz true hv
    · rw [ite_eq_right hv]
      linarith

theorem total_off_bad [Fintype W] (d : LocalDiagonal W T) {x y : D} (h : (x,y) ∉ A.bad) :
    A.total d x y = 2 * T := by
  classical
  obtain ⟨hx, hu, hv⟩ := A.off_bad h
  rw [total, A.contribution_slope d _ hx, A.contribution_slope d _ hx,
    ite_eq_left hu, ite_eq_left hv, A.average_regular d hx false hu hv,
    A.average_regular d hx true hv hu, two_mul]

/-- Deficits are sparse uniformly in the remaining frequency words. -/
theorem cover [Fintype W] (hT : 0 ≤ T) {Z : Type*} [Fintype Z]
    (d : Z → LocalDiagonal W T) :
    ∃ b : Finset ((D × D) × Z),
      b.card ≤ Fintype.card D * (1 + 6 * Fintype.card W) * Fintype.card Z ∧
      (∀ x y z, A.total (d z) x y ≤ 2 * T) ∧
      ∀ x y z, ((x,y),z) ∉ b → A.total (d z) x y = 2 * T := by
  refine ⟨A.bad ×ˢ univ, ?_, fun x y z ↦ A.total_le (d z) hT x y, ?_⟩
  · rw [card_product, card_univ]
    exact Nat.mul_le_mul_right _ A.bad_card
  · intro x y z h
    exact A.total_off_bad (d z) (fun hx ↦ h (mem_product.mpr ⟨hx, mem_univ _⟩))

end Assemble

end Frame

end Equilateral.Lower
