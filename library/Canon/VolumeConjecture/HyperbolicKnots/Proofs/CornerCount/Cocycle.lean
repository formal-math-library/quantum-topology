import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A cocycle at the corners of ideal tetrahedra

Let a group act on a set with a marked point `F`, and give the other points two coordinates `q` in a
commutative ring that the stabiliser of `F` translates.  The form `(q v - q u)₁ (q w - q v)₂` of
three points is a cocycle.  Moved to the translates of `F`, it gives every corner of a tetrahedron a
value, and the alternating sum over the corners is an invariant cocycle of four points.

## Main definitions and results

* `KashaevVolumeConjecture.CornerCount.cornerValue`: the value at a corner.
* `KashaevVolumeConjecture.CornerCount.cornerSum`: the alternating sum over the corners.
* `KashaevVolumeConjecture.CornerCount.cornerSum_smul_smul`: its value on a tetrahedron with two
  corners in the orbit of `F`.
* `KashaevVolumeConjecture.CornerCount.sum_cornerSum_eq_zero`: it is a cocycle.
-/

noncomputable section

namespace KashaevVolumeConjecture.CornerCount

variable (G : Type*) {P R : Type*} [Group G] [MulAction G P] [CommRing R]

/-- The form `(q v - q u)₁ (q w - q v)₂` of three points with coordinates. -/
def triangleForm (q : P → R × R) (u v w : P) : R :=
  ((q v).1 - (q u).1) * ((q w).2 - (q v).2)

open Classical in
/-- The value at the corner `C` of a tetrahedron with the other vertices `u`, `v`, `w`: the form of
these points moved by an element that takes `C` to `F`.  It is zero if `C` is not in the orbit of
`F` or equal to one of the other vertices. -/
def cornerValue (F : P) (q : P → R × R) (C u v w : P) : R :=
  if h : (∃ δ : G, δ • F = C) ∧ u ≠ C ∧ v ≠ C ∧ w ≠ C then
    triangleForm q (h.1.choose⁻¹ • u) (h.1.choose⁻¹ • v) (h.1.choose⁻¹ • w)
  else 0

/-- The alternating sum of the values at the four corners. -/
def cornerSum (F : P) (q : P → R × R) (x : Fin 4 → P) : R :=
  cornerValue G F q (x 0) (x 1) (x 2) (x 3) - cornerValue G F q (x 1) (x 0) (x 2) (x 3) +
    cornerValue G F q (x 2) (x 0) (x 1) (x 3) - cornerValue G F q (x 3) (x 0) (x 1) (x 2)

/-- The stabiliser of `F` translates the coordinates of the other points. -/
def IsTranslated (F : P) (q : P → R × R) : Prop :=
  ∀ σ : G, σ • F = F → ∃ p : R × R, ∀ y, y ≠ F → q (σ • y) = q y + p

variable {G} {F : P} {q : P → R × R}

/-- Outside the orbit the value is zero. -/
theorem cornerValue_of_forall_ne {C : P} (h : ∀ δ : G, δ • F ≠ C) (u v w : P) :
    cornerValue G F q C u v w = 0 :=
  dif_neg fun h' => h'.1.elim h

/-- The value at a translate of `F`. -/
theorem cornerValue_smul (hq : IsTranslated G F q) (δ : G) {u v w : P} (hu : u ≠ F) (hv : v ≠ F)
    (hw : w ≠ F) :
    cornerValue G F q (δ • F) (δ • u) (δ • v) (δ • w) = triangleForm q u v w := by
  have hne : ∀ {u}, u ≠ F → δ • u ≠ δ • F := fun h => (MulAction.injective δ).ne h
  have h : (∃ δ' : G, δ' • F = δ • F) ∧ δ • u ≠ δ • F ∧ δ • v ≠ δ • F ∧ δ • w ≠ δ • F :=
    ⟨⟨δ, rfl⟩, hne hu, hne hv, hne hw⟩
  rw [cornerValue, dif_pos h]
  obtain ⟨p, hp⟩ := hq (h.1.choose⁻¹ * δ) (by
    rw [mul_smul, inv_smul_eq_iff]
    exact h.1.choose_spec.symm)
  simp only [smul_smul]
  rw [triangleForm, hp u hu, hp v hv, hp w hw, triangleForm]
  simp only [Prod.fst_add, Prod.snd_add]
  ring

/-- The value at a translate of `F`, with the vertices moved back. -/
theorem cornerValue_smul_eq (hq : IsTranslated G F q) (δ : G) {u v w : P} (hu : δ⁻¹ • u ≠ F)
    (hv : δ⁻¹ • v ≠ F) (hw : δ⁻¹ • w ≠ F) :
    cornerValue G F q (δ • F) u v w = triangleForm q (δ⁻¹ • u) (δ⁻¹ • v) (δ⁻¹ • w) := by
  simpa only [smul_inv_smul] using cornerValue_smul hq δ hu hv hw

/-- The value at a corner does not change when the group moves the tetrahedron. -/
theorem cornerValue_smul_smul (hq : IsTranslated G F q) (γ : G) (C u v w : P) :
    cornerValue G F q (γ • C) (γ • u) (γ • v) (γ • w) = cornerValue G F q C u v w := by
  by_cases h : (∃ δ : G, δ • F = C) ∧ u ≠ C ∧ v ≠ C ∧ w ≠ C
  · obtain ⟨⟨δ, rfl⟩, hu, hv, hw⟩ := h
    have hne : ∀ {u}, u ≠ δ • F → δ⁻¹ • u ≠ F := fun h h' => h (inv_smul_eq_iff.1 h')
    rw [cornerValue_smul_eq hq δ (hne hu) (hne hv) (hne hw),
      ← cornerValue_smul hq (γ * δ) (hne hu) (hne hv) (hne hw)]
    simp only [mul_smul, smul_inv_smul]
  · rw [cornerValue, cornerValue, dif_neg h, dif_neg]
    rintro ⟨⟨δ, hδ⟩, hu, hv, hw⟩
    exact h ⟨⟨γ⁻¹ * δ, by rw [mul_smul, hδ, inv_smul_smul]⟩, fun h => hu (h ▸ rfl),
      fun h => hv (h ▸ rfl), fun h => hw (h ▸ rfl)⟩

/-- The alternating sum over four points other than the corner is zero. -/
theorem cornerValue_cocycle {C u v w z : P} (hu : u ≠ C) (hv : v ≠ C) (hw : w ≠ C) (hz : z ≠ C) :
    cornerValue G F q C v w z - cornerValue G F q C u w z + cornerValue G F q C u v z -
      cornerValue G F q C u v w = 0 := by
  by_cases h : ∃ δ : G, δ • F = C
  · have e : ∀ {u v w}, u ≠ C → v ≠ C → w ≠ C → cornerValue G F q C u v w =
        triangleForm q (h.choose⁻¹ • u) (h.choose⁻¹ • v) (h.choose⁻¹ • w) := fun hu hv hw =>
      dif_pos ⟨h, hu, hv, hw⟩
    rw [e hv hw hz, e hu hw hz, e hu hv hz, e hu hv hw]
    simp only [triangleForm]
    ring
  · have e : ∀ u v w, cornerValue G F q C u v w = 0 :=
      cornerValue_of_forall_ne fun δ hδ => h ⟨δ, hδ⟩
    simp only [e, sub_zero, add_zero]

/-- The sum over the corners is invariant. -/
theorem cornerSum_smul (hq : IsTranslated G F q) (γ : G) (x : Fin 4 → P) :
    cornerSum G F q (fun i => γ • x i) = cornerSum G F q x := by
  simp only [cornerSum, cornerValue_smul_smul hq]

/-- The sum over the corners vanishes on constant tetrahedra. -/
theorem cornerSum_const (x : P) : cornerSum G F q (fun _ => x) = 0 := by
  simp [cornerSum, cornerValue]

/-- The sum over the corners of a tetrahedron with two vertices in the orbit of `F`. -/
theorem cornerSum_smul_smul (hq : IsTranslated G F q) {x y : P} (hx : ∀ δ : G, δ • F ≠ x)
    (hy : ∀ δ : G, δ • F ≠ y) {α β : G} (h : α • F ≠ β • F) :
    cornerSum G F q ![x, y, α • F, β • F] =
      triangleForm q (α⁻¹ • x) (α⁻¹ • y) (α⁻¹ • β • F) -
        triangleForm q (β⁻¹ • x) (β⁻¹ • y) (β⁻¹ • α • F) := by
  have hne : ∀ {z}, (∀ δ : G, δ • F ≠ z) → ∀ δ : G, δ⁻¹ • z ≠ F := fun hz δ h =>
    hz δ (inv_smul_eq_iff.1 h).symm
  show cornerValue G F q x y (α • F) (β • F) - cornerValue G F q y x (α • F) (β • F) +
    cornerValue G F q (α • F) x y (β • F) - cornerValue G F q (β • F) x y (α • F) = _
  rw [cornerValue_of_forall_ne hx, cornerValue_of_forall_ne hy,
    cornerValue_smul_eq hq α (hne hx α) (hne hy α) fun e => h (inv_smul_eq_iff.1 e).symm,
    cornerValue_smul_eq hq β (hne hx β) (hne hy β) fun e => h (inv_smul_eq_iff.1 e), sub_zero,
    zero_add]

/-- The sum over the corners of a tetrahedron with two vertices in the orbit of `F`, read off the
tetrahedra moved back to `F`. -/
theorem cornerSum_eq_of_smul (hq : IsTranslated G F q) {x y C D : P} (hx : ∀ δ : G, δ • F ≠ x)
    (hy : ∀ δ : G, δ • F ≠ y) (hCD : C ≠ D) (α β : G) {x₁ y₁ D₁ x₂ y₂ C₂ : P} (hC : α • F = C)
    (hx₁ : α • x₁ = x) (hy₁ : α • y₁ = y) (hD₁ : α • D₁ = D) (hD : β • F = D) (hx₂ : β • x₂ = x)
    (hy₂ : β • y₂ = y) (hC₂ : β • C₂ = C) :
    cornerSum G F q ![x, y, C, D] = triangleForm q x₁ y₁ D₁ - triangleForm q x₂ y₂ C₂ := by
  subst hC hD
  rw [cornerSum_smul_smul hq hx hy hCD, ← hx₁, ← hy₁, ← hD₁, inv_smul_smul, inv_smul_smul,
    inv_smul_smul, hx₁, hy₁, ← hx₂, ← hy₂, ← hC₂, inv_smul_smul, inv_smul_smul, inv_smul_smul]

/-- A function of a corner and three points that vanishes when the corner is one of the points and
is a cocycle in the other points gives a cocycle of four points. -/
theorem sum_corner_eq_zero (φ : P → P → P → P → R) (h0 : ∀ C u v, φ C C u v = 0)
    (h1 : ∀ C u v, φ C u C v = 0) (h2 : ∀ C u v, φ C u v C = 0)
    (hc : ∀ C u v w z, u ≠ C → v ≠ C → w ≠ C → z ≠ C →
      φ C v w z - φ C u w z + φ C u v z - φ C u v w = 0) (a b c d e : P) :
    (φ b c d e - φ c b d e + φ d b c e - φ e b c d) -
      (φ a c d e - φ c a d e + φ d a c e - φ e a c d) +
      (φ a b d e - φ b a d e + φ d a b e - φ e a b d) -
      (φ a b c e - φ b a c e + φ c a b e - φ e a b c) +
      (φ a b c d - φ b a c d + φ c a b d - φ d a b c) = 0 := by
  classical
  have key : ∀ C u v w z, φ C v w z - φ C u w z + φ C u v z - φ C u v w =
      (if u = C then φ C v w z else 0) - (if v = C then φ C u w z else 0) +
        (if w = C then φ C u v z else 0) - if z = C then φ C u v w else 0 := fun C u v w z => by
    by_cases hu : u = C <;> by_cases hv : v = C <;> by_cases hw : w = C <;> by_cases hz : z = C <;>
      simp [*]
  have swap : ∀ x y u v w, (if x = y then φ y u v w else 0) = if y = x then φ x u v w else 0 :=
    fun x y u v w => by
      rcases eq_or_ne x y with rfl | h
      · rfl
      · rw [if_neg h, if_neg h.symm]
  linear_combination key b a c d e - key a b c d e - key c a b d e + key d a b c e - key e a b c d +
    swap a b c d e - swap a c b d e + swap a d b c e - swap a e b c d + swap b c a d e -
    swap b d a c e + swap b e a c d + swap c d a b e - swap c e a b d + swap d e a b c

/-- **The sum over the corners is a cocycle.** -/
theorem sum_cornerSum_eq_zero (x : Fin 5 → P) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • cornerSum G F q (x ∘ i.succAbove) = 0 := by
  have h := sum_corner_eq_zero (cornerValue G F q) (fun C u v => dif_neg fun h => h.2.1 rfl)
    (fun C u v => dif_neg fun h => h.2.2.1 rfl) (fun C u v => dif_neg fun h => h.2.2.2 rfl)
    (fun C u v w z => cornerValue_cocycle) (x 0) (x 1) (x 2) (x 3) (x 4)
  rw [Fin.sum_univ_five, ← h]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
    neg_one_sq, show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
    show (-1 : ℤ) ^ 3 = -1 by norm_num, show (-1 : ℤ) ^ 4 = 1 by norm_num, ← sub_eq_add_neg]
  rfl

end KashaevVolumeConjecture.CornerCount

end
