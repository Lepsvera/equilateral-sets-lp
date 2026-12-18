import Equilateral.WalshDistance

/-!
# Adding and projecting coordinate blocks

A spectrum precisely specifies the distances within each group of translates
and the constant distance between groups. Its value at zero is allowed to be
nonzero: a block of signs can change only the between-group distances.
-/

noncomputable section
open scoped Classical

namespace Equilateral

variable {F G V C ι : Type} [AddCommGroup F] [Module (ZMod 2) F]
  [Fintype ι] {p : ℝ} {n m : ℕ} {d e : F → ℝ}

/-- The distance contribution of a single unit of energy at `f`. -/
def contrast (a b : G) (u v : Label F) (f : F) : ℝ :=
  1 - if a = b then chi f (u - v) else 0

@[simp] theorem contrast_same (a : G) (u v : Label F) (f : F) :
    contrast a a u v f = 1 - chi f (u - v) := by simp [contrast]

@[simp] theorem contrast_ne {a b : G} (h : a ≠ b) (u v : Label F) (f : F) :
    contrast a b u v f = 1 := by simp [contrast, h]

variable [Fintype F]

/-- The spectral distance identities for actual points in coordinates `ι`. -/
def Realizes (p : ℝ) (d : F → ℝ) (X : G × Label F → ι → ℝ) : Prop :=
  ∀ a b u v, powerDist p (X (a, u)) (X (b, v)) = ∑ f, d f * contrast a b u v f

/-- A spectrum realized with exactly `n` coordinates. -/
def HasSpectrum (p : ℝ) (G : Type) (n : ℕ) (d : F → ℝ) : Prop :=
  ∃ X : G × Label F → Fin n → ℝ, Realizes p d X

theorem Realizes.hasSpectrum {X : G × Label F → ι → ℝ} (h : Realizes p d X) :
    HasSpectrum p G (Fintype.card ι) d := by
  refine ⟨fun a => X a ∘ (Fintype.equivFin ι).symm, fun a b u v => ?_⟩
  rw [powerDist_reindex, h]

theorem HasSpectrum.add (hd : HasSpectrum p G n d) (he : HasSpectrum p G m e) :
    HasSpectrum p G (n + m) (fun f => d f + e f) := by
  obtain ⟨X, hX⟩ := hd
  obtain ⟨Y, hY⟩ := he
  have h : Realizes p (fun f => d f + e f) (fun a => Sum.elim (X a) (Y a)) := by
    intro a b u v
    rw [powerDist_sum]
    change powerDist p (X (a,u)) (X (b,v)) + powerDist p (Y (a,u)) (Y (b,v)) = _
    rw [hX, hY]
    simp only [add_mul, Finset.sum_add_distrib]
  simpa using h.hasSpectrum

theorem HasSpectrum.smul (hd : HasSpectrum p G n d) (hp : 0 < p) {w : ℝ} (hw : 0 ≤ w) :
    HasSpectrum p G n (fun f => w * d f) := by
  obtain ⟨X, hX⟩ := hd
  refine ⟨fun a i => w ^ p⁻¹ * X a i, fun a b u v => ?_⟩
  rw [powerDist_scale, abs_of_nonneg (Real.rpow_nonneg hw _), Real.rpow_inv_rpow hw hp.ne',
    hX, Finset.mul_sum]
  simp only [mul_assoc]

theorem HasSpectrum.sum [Fintype C] {N : C → ℕ} {D : C → F → ℝ}
    (h : ∀ c, HasSpectrum p G (N c) (D c)) :
    HasSpectrum p G (∑ c, N c) (fun f => ∑ c, D c f) := by
  choose X hX using h
  unfold Realizes at hX
  let Y : G × Label F → (Σ c, Fin (N c)) → ℝ := fun a i => X i.1 a i.2
  have hy : Realizes p (fun f => ∑ c, D c f) Y := by
    intro a b u v
    unfold powerDist
    rw [Fintype.sum_sigma]
    change ∑ c, powerDist p (X c (a,u)) (X c (b,v)) = _
    simp_rw [hX, Finset.sum_mul]
    rw [Finset.sum_comm]
  simpa using hy.hasSpectrum

section Push

omit [AddCommGroup F] [Module (ZMod 2) F]

/-- Extension by zero for an injective frequency map. In general sum the fibers. -/
def pushSpectrum (i : F → V) (d : F → ℝ) (z : V) : ℝ :=
  ∑ f, if i f = z then d f else 0

theorem pushSpectrum_apply (d : F → ℝ) {i : F → V} (hi : Function.Injective i) (f : F) :
    pushSpectrum i d (i f) = d f := by simp [pushSpectrum, hi.eq_iff]

theorem pushSpectrum_of_notMem (d : F → ℝ) {i : F → V} {v : V}
    (hv : v ∉ Set.range i) : pushSpectrum i d v = 0 := by
  have h : ∀ f, i f ≠ v := fun f he => hv ⟨f, he⟩
  simp [pushSpectrum, h]

end Push

variable [AddCommGroup V] [Module (ZMod 2) V]

section PushContrast

variable [Fintype V]

theorem pushSpectrum_contrast (d : F → ℝ) (i : F →ₗ[ZMod 2] V)
    (a b : G) (u v : Label V) :
    ∑ z, pushSpectrum i d z * contrast a b u v z =
      ∑ f, d f * contrast a b (u.comp i) (v.comp i) f := by
  simp only [pushSpectrum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp [ite_mul, contrast, chi_sub]

/-- Pulling translations back along a linear map places a local chart in a
larger frequency space. -/
theorem HasSpectrum.push (hd : HasSpectrum p G n d) (i : F →ₗ[ZMod 2] V) :
    HasSpectrum p G n (pushSpectrum i d) := by
  obtain ⟨X, hX⟩ := hd
  refine ⟨fun a => X (a.1, a.2.comp i), fun a b u v => ?_⟩
  change powerDist p (X (a, u.comp i)) (X (b, v.comp i)) = _
  rw [hX, pushSpectrum_contrast]

end PushContrast

variable [Fintype C]

/-- Aggregate pairing matrix of a collection of scalar tables. -/
def tableGram (p : ℝ) (P : C → Label F → ℝ) (f g : F) : ℝ :=
  ∑ c, gram p (P c) f g

/-- The diagonal spectrum has zero value at frequency zero. -/
def tableDiagonal (p : ℝ) (P : C → Label F → ℝ) (f : F) : ℝ :=
  if f = 0 then 0 else tableGram p P f f

@[simp] theorem tableDiagonal_zero (p : ℝ) (P : C → Label F → ℝ) :
    tableDiagonal p P 0 = 0 := ite_eq_left rfl

theorem tableDiagonal_ne_zero (p : ℝ) (P : C → Label F → ℝ) {f : F} (hf : f ≠ 0) :
    tableDiagonal p P f = tableGram p P f f := ite_eq_right hf

theorem table_spectrum_of_distance (P : C → Label F → ℝ)
    (J : G → F →ₗ[ZMod 2] V) (hJ : ∀ a, Function.Injective (J a))
    (horth : ∀ a b f g, a ≠ b → f ≠ 0 → g ≠ 0 → J a f = J b g → tableGram p P f g = 0)
    {X : G × Label F → ι → ℝ}
    (hdist : ∀ a b u v, powerDist p (X (a,u)) (X (b,v)) =
      (∑ f, tableGram p P f f) - collision (tableGram p P) (J a) (J b) u v) :
    Realizes p (tableDiagonal p P) X := by
  intro a b u v
  rw [hdist]
  by_cases hab : a = b
  · subst b
    rw [collision_same _ _ (hJ a), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : f = 0
    · simp [hf]
    · rw [contrast_same, tableDiagonal_ne_zero p P hf]
      ring
  · rw [collision_orthogonal _ _ _ (hJ a) (hJ b) (fun f g => horth a b f g hab)]
    simp only [contrast_ne hab, mul_one]
    have he : tableGram p P 0 0 = ∑ f : F, if f = 0 then tableGram p P f f else 0 := by
      simp
    rw [he, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : f = 0 <;> simp [tableDiagonal, hf]

section Project

variable {W : C → Type} [∀ c, AddCommGroup (W c)] [∀ c, Module (ZMod 2) (W c)]
  [∀ c, Fintype (W c)]

/-- Physical coordinates of a family of separately projected tables. -/
def projectedPoint (p : ℝ) (P : C → Label F → ℝ) (J : G → F →ₗ[ZMod 2] V)
    (π : ∀ c, V →ₗ[ZMod 2] W c) (a : G × Label F) (i : Σ c, Label (W c)) : ℝ :=
  tablePoint p (P i.1) (fun b => (π i.1).comp (J b)) a i.2

/-- Separately projecting the coordinate blocks preserves the sum formula
provided no collision is introduced between nonzero rows on the support. -/
theorem walsh_projected_distance (hp : 0 < p) (P : C → Label F → ℝ)
    (J : G → F →ₗ[ZMod 2] V) (π : ∀ c, V →ₗ[ZMod 2] W c)
    (hinj : ∀ c a, Function.Injective ((π c).comp (J a)))
    (hs : ∀ c a b f g, a ≠ b → f ≠ 0 → g ≠ 0 → row (P c) f ≠ 0 → row (P c) g ≠ 0 →
      π c (J a f) = π c (J b g) → J a f = J b g)
    (a b : G) (u v : Label F) :
    powerDist p (projectedPoint p P J π (a,u)) (projectedPoint p P J π (b,v)) =
      (∑ f, tableGram p P f f) - collision (tableGram p P) (J a) (J b) u v := by
  have hc (c : C) :
      collision (gram p (P c)) ((π c).comp (J a)) ((π c).comp (J b)) u v =
        collision (gram p (P c)) (J a) (J b) u v := by
    apply collision_project (gram p (P c)) (J a) (J b) (π c)
    intro f g hq hfg
    by_cases hab : a = b
    · subst b
      exact congrArg (J a) (hinj c a hfg)
    by_cases hf : f = 0
    · subst f
      have hg : g = 0 := hinj c b (by simpa using hfg.symm)
      simp [hg]
    by_cases hg : g = 0
    · subst g
      have hf' : f = 0 := hinj c a (by simpa using hfg)
      simp [hf']
    exact hs c a b f g hab hf hg (fun h => hq (by simp [gram, h]))
      (fun h => hq (by simp [gram, h])) hfg
  unfold powerDist
  rw [Fintype.sum_sigma]
  change (∑ c, powerDist p (tablePoint p (P c) (fun g => (π c).comp (J g)) (a,u))
      (tablePoint p (P c) (fun g => (π c).comp (J g)) (b,v))) = _
  simp_rw [walsh_distance hp _ _ (hinj _), hc]
  rw [Finset.sum_sub_distrib, Finset.sum_comm, collision_sum (fun c => gram p (P c))]
  rfl

/-- Realization from orthogonality at every nonzero shared frequency. -/
theorem projected_spectrum (hp : 0 < p) (P : C → Label F → ℝ)
    (J : G → F →ₗ[ZMod 2] V) (π : ∀ c, V →ₗ[ZMod 2] W c)
    (hJ : ∀ a, Function.Injective (J a))
    (hinj : ∀ c a, Function.Injective ((π c).comp (J a)))
    (hs : ∀ c a b f g, a ≠ b → f ≠ 0 → g ≠ 0 → row (P c) f ≠ 0 → row (P c) g ≠ 0 →
      π c (J a f) = π c (J b g) → J a f = J b g)
    (horth : ∀ a b f g, a ≠ b → f ≠ 0 → g ≠ 0 → J a f = J b g → tableGram p P f g = 0) :
    HasSpectrum p G (∑ c, Fintype.card (W c)) (tableDiagonal p P) := by
  have h := table_spectrum_of_distance P J hJ horth (walsh_projected_distance hp P J π hinj hs)
  simpa using h.hasSpectrum

end Project

/-- The unprojected version uses one full ambient space per table. -/
theorem table_spectrum [Fintype V] (hp : 0 < p) (P : C → Label F → ℝ)
    (J : G → F →ₗ[ZMod 2] V) (hJ : ∀ a, Function.Injective (J a))
    (horth : ∀ a b f g, a ≠ b → f ≠ 0 → g ≠ 0 → J a f = J b g → tableGram p P f g = 0) :
    HasSpectrum p G (Fintype.card C * Fintype.card V) (tableDiagonal p P) := by
  simpa using projected_spectrum (W := fun _ => V) hp P J (fun _ => LinearMap.id)
    hJ (fun _ => hJ) (fun _ _ _ _ _ _ _ _ _ _ he => he) horth

end Equilateral
