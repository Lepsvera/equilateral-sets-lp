import Equilateral.LowerGauss

/-!
# Packing the visible quadratic phases

The word space has an ordinary part, a marker pair, and two copies of the tag
space. The two halves of the extension field implement either the direct or the
crossed pairing of the tags. All other terms in the phase are linear, with
coefficients independent of the selected pairing.
-/

noncomputable section
open scoped Classical symmDiff
open Finset

namespace Equilateral.Lower

variable {K I E : Type} [AddCommGroup I] [Module Bit I] [AddCommGroup E] [Module Bit E]

/-- Ordinary pairs, a marker and its dual, and two tag words. -/
abbrev Pack (K I E : Type) [AddCommGroup I] [Module Bit I] [AddCommGroup E] [Module Bit E] :=
  Aperture.Words K × Tag I × Tag E × Tag E

namespace Pack

variable [Fintype K]

/-- One triangular half of each quadratic form. -/
def pair (lookup : Bool) (p q : Pack K I E) : Bit :=
  (∑ j, (p.1 j).1 * (q.1 j).2) + p.2.1.2 q.2.1.1 +
    if lookup then p.2.2.1.2 q.2.2.2.1 + p.2.2.2.2 q.2.2.1.1
    else p.2.2.1.2 q.2.2.1.1 + p.2.2.2.2 q.2.2.2.1

def quad (lookup : Bool) (p : Pack K I E) : Bit :=
  Aperture.phase p.1 + chirp p.2.1 + tagPhase lookup p.2.2.1 p.2.2.2

theorem pair_self (lookup : Bool) (p : Pack K I E) :
    pair lookup p p = quad lookup p := by
  cases lookup <;> simp [pair, quad, Aperture.phase, tagPhase, polar, chirp]

theorem pair_add (lookup : Bool) (p q w : Pack K I E) :
    pair lookup (p+q) w = pair lookup p w + pair lookup q w := by
  cases lookup <;> simp [pair, add_mul, sum_add_distrib] <;> abel

theorem pair_add' (lookup : Bool) (p q w : Pack K I E) :
    pair lookup p (q+w) = pair lookup p q + pair lookup p w := by
  cases lookup <;> simp [pair, mul_add, sum_add_distrib] <;> abel

@[simp] theorem pair_zero (lookup : Bool) (p : Pack K I E) : pair lookup p 0 = 0 := by
  cases lookup <;> simp [pair]

/-- One of the two copies of the tag shift is absorbed by reindexing the
hidden word. The remaining shift is simultaneous. -/
def shift (e : Pack K I E) : Pack K I E :=
  (e.1, e.2.1, e.2.2.1, e.2.2.1)

def offset (e : Pack K I E) : Pack K I E :=
  (0, 0, 0, e.2.2.1 + e.2.2.2)

omit [Fintype K] in
theorem offset_shift (e : Pack K I E) : offset e + e = shift e := by
  ext <;> simp [offset, shift, binary_cancel]

theorem pair_shift (lookup : Bool) (e x : Pack K I E) :
    pair lookup (shift e) x = pair false (shift e) x := by
  cases lookup <;> simp [pair, shift, add_comm]

theorem pair_shift' (lookup : Bool) (e x : Pack K I E) :
    pair lookup x (shift e) = pair false x (shift e) := by
  cases lookup <;> simp [pair, shift]

/-- The derivative of either quadratic form in the shift direction. -/
def derivative (e : Pack K I E) : Label (Pack K I E) :=
  binaryMap (fun x ↦ pair false (shift e) x + pair false x (shift e)) (by
    intro x y
    rw [pair_add, pair_add', add_add_add_comm])

theorem quad_shift (lookup : Bool) (e x : Pack K I E) :
    quad lookup (x + shift e) = quad lookup x + derivative e x + quad lookup (shift e) := by
  rw [← pair_self, pair_add, pair_add', pair_add', pair_self, pair_self,
    pair_shift, pair_shift']
  simp only [derivative, binaryMap_apply]
  abel

/-- The unused half of the marker pair carries the channel's sign bit. -/
def sent (p : Pack K I E) (d : Label I) : Pack K I E :=
  (p.1, (p.2.1.1, d), p.2.2)

omit [Fintype K] in
theorem sent_add (p q : Pack K I E) (d d' : Label I) :
    sent (p+q) (d+d') = sent p d + sent q d' := rfl

theorem pair_sent (lookup : Bool) (p : Pack K I E) (d : Label I) :
    pair lookup p (sent p d) = quad lookup p := pair_self lookup p

/-- A field word can be chosen to contain all components with no padding. -/
theorem card [DecidableEq K] [Fintype I] [Fintype E] :
    Fintype.card (Pack K I E) = Fintype.card I ^ 2 * Fintype.card (Tag E)^2 *
      4^Fintype.card K := by
  simp only [Pack, Fintype.card_prod, Aperture.Words, Fintype.card_fun, Aperture.Pair, Bit,
    ZMod.card, show 2 * 2 = (4 : ℕ) from rfl, Tag, card_label]
  ring

end Pack

namespace Frame

variable {W D : Type} [Field W] [Field D] [Module Bit W] [Module Bit D]
    [Fintype K] (A : Frame W D) (e : W ≃ₗ[Bit] Pack K I E)

/-- Multiplication by one reads a signed sum, by θ a lookup. -/
def selector (lookup : Bool) : D := if lookup then A.θ else 1

omit [Module Bit W] [Module Bit D] in
theorem selector_ne_zero (lookup : Bool) : A.selector lookup ≠ 0 := by
  cases lookup
  · simp [selector]
  · simpa [c, axis, selector, A.expansion] using A.c_ne_zero 1

/-- Left input of the visible product, evaluated on an extension field word. -/
def left (p : Pack K I E) (i : I) : Label D :=
  binaryMap (fun z ↦
    (Pack.pair false p (e (A.e.symm z).1) + (e (A.e.symm z).1).2.1.2 i) +
    (Pack.pair true p (e (A.e.symm z).2) + (e (A.e.symm z).2).2.1.2 i)) (by
      intro x y
      simp [A.e_symm_add, Pack.pair_add']
      abel)

/-- Right input inserts one marker character into an otherwise common word. -/
def right (p : Pack K I E) (d : Label I) : D :=
  A.φ (e.symm (Pack.sent p d))

theorem left_add (p q : Pack K I E) (i j : I) :
    A.left e (p+q) (i+j) = A.left e p i + A.left e q j := by
  apply LinearMap.ext
  intro z
  simp only [left, binaryMap_apply, Pack.pair_add, map_add, LinearMap.add_apply]
  abel

omit [Module Bit D] [Fintype K] in
theorem right_add (p q : Pack K I E) (d d' : Label I) :
    A.right e (p+q) (d+d') = A.right e p d + A.right e q d' := by
  simp only [right, Pack.sent_add, map_add]

/-- At the chosen field multiplier the nonlinear term is exactly the
quadratic form and the prescribed channel sign. -/
theorem selected (lookup : Bool) (p : Pack K I E) (d : Label I) (i : I) :
    A.left e p i (A.selector lookup * A.right e p d) = Pack.quad lookup p + d i := by
  let w := e.symm (Pack.sent p d)
  cases lookup
  · have h : A.selector false * A.right e p d = A.e (w,0) := by
      simp [w, A.expansion, selector, right]
    rw [h]
    simp [left, w, Pack.sent]
    exact Pack.pair_self _ _
  · have h : A.selector true * A.right e p d = A.e (0,w) := by
      simp [w, A.expansion, selector, right]
    rw [h]
    simp [left, w, Pack.sent]
    exact Pack.pair_self _ _

/-- The same linear form on the visible word appears in every channel. -/
def errorWord (γ r : D) (t : Label D) : Label (Pack K I E) :=
  binaryMap (fun x ↦ A.left e x 0 (r/γ) + t (A.right e x 0 / γ)) (by
    intro x y
    have hl := A.left_add e x y 0 0
    have hr := A.right_add e x y 0 0
    rw [add_zero] at hl hr
    rw [hl, hr, LinearMap.add_apply, add_div, map_add, add_add_add_comm])

/-- The same linear form on the visible marker also appears in every channel. -/
def errorMarker (γ r : D) : Label I :=
  binaryMap (fun i ↦ A.left e 0 i (r/γ)) (by
    intro i j
    have h := A.left_add e 0 0 i j
    rw [add_zero] at h
    rw [h, LinearMap.add_apply])

theorem effective_split (γ r : D) (t : Label D) (lookup : Bool) (p : Pack K I E)
    (d : Label I) (i : I) :
    effective γ (A.selector lookup) (A.left e p i) (A.right e p d) r t =
    Pack.quad lookup p + d i +
      A.errorWord e γ r t p + A.errorMarker e γ r i +
      (t (A.right e 0 d / γ) + t (r / (A.selector lookup * γ^2))) := by
  have hl := A.left_add e p 0 0 i
  have hr := A.right_add e p 0 0 d
  rw [add_zero, zero_add] at hl hr
  rw [effective, A.selected, hl, hr, LinearMap.add_apply, add_div, map_add]
  simp only [errorWord, errorMarker, binaryMap_apply]
  abel

end Frame

end Equilateral.Lower
