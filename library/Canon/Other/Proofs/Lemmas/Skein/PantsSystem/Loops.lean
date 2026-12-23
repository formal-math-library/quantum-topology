import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.Evaluation
import Mathlib.GroupTheory.Perm.Fin

/-!
# The values of the loops of the pants system

A closed curve over a plane arc takes the value of its two ends. For each kind of loop a choice of
values of the cuts and holes in the permutations of five letters separates the two smoothings of
the loop with its partner.

## Main results

* `Canon.StandardSurface.curveValue_upper`, `Canon.StandardSurface.curveValue_lower`: the values
  of pieces of curves on one sheet.
* `Canon.StandardSurface.isSeparated_bay` and its companions: the choices of values.
-/

noncomputable section

open Set TopologicalSpace Equiv
open scoped unitInterval Manifold
open Path.Homotopic.Quotient (mk)
open Path.Homotopic (Quotient)

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g p : ℕ} {G : Type*} [Group G] {U : Opens (Surface g)}
  {Φ : ∀ x y : U, Quotient x y → G}

/-- Over the plane slit upwards from the centres, or over a vertical line and the plane slit
downwards, a piece of a curve on the upper sheet has the value one. -/
theorem curveValue_upper {Q : ℕ → G} (f : C(ℝ, U)) {a b : ℝ}
    (hΦ : ∀ (x y : U) (γ : Path x y), (∀ t, 0 ≤ incl (γ t : Surface g) 2) →
        ((∀ t, ∀ i : Fin g, (plane (γ t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
            (plane (γ t : Surface g)).2 < 0) → Φ x y (mk γ) = 1) ∧
        ((∀ t, ∀ i : Fin g, (plane (γ t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
            0 < (plane (γ t : Surface g)).2) → Φ x y (mk γ) =
          Q (leftCount g (plane (y : Surface g)).1) *
            (Q (leftCount g (plane (x : Surface g)).1))⁻¹))
    (hdom : (∀ (t : ℝ) (i : Fin g), (plane (f t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
        (plane (f t : Surface g)).2 < 0) ∨
      (∀ (t : ℝ) (i : Fin g), (plane (f t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
        0 < (plane (f t : Surface g)).2) ∧
        ∀ t t', (plane (f t : Surface g)).1 = (plane (f t' : Surface g)).1)
    (hz : ∀ t ∈ uIcc a b, 0 ≤ incl (f t : Surface g) 2) : curveValue Φ f a b = 1 := by
  have hmem : ∀ t, (Path.segment a b) t ∈ uIcc a b := fun t => by
    rw [← segment_eq_uIcc, ← Path.range_segment]; exact mem_range_self t
  obtain ⟨hB, hA⟩ := hΦ _ _ ((Path.segment a b).map f.continuous) fun t => hz _ (hmem t)
  rcases hdom with h | ⟨h, hc⟩
  · exact hB fun t i => h _ i
  · exact (hA fun t i => h _ i).trans (by rw [hc b a, mul_inv_cancel])

/-- Over the plane slit upwards from the centres, or over a vertical line and the plane slit
downwards, a piece of a curve on the lower sheet has the quotient of the values of its ends. -/
theorem curveValue_lower {Q : ℕ → G} {K : U → G} (f : C(ℝ, U)) {a b : ℝ}
    (hΦ : ∀ (x y : U) (γ : Path x y), (∀ t, incl (γ t : Surface g) 2 ≤ 0) →
        ((∀ t, ∀ i : Fin g, (plane (γ t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
            (plane (γ t : Surface g)).2 < 0) → Φ x y (mk γ) = K y * (K x)⁻¹) ∧
        ((∀ t, ∀ i : Fin g, (plane (γ t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
            0 < (plane (γ t : Surface g)).2) → Φ x y (mk γ) =
          K y * (Q (leftCount g (plane (y : Surface g)).1) *
            (Q (leftCount g (plane (x : Surface g)).1))⁻¹) * (K x)⁻¹))
    (hdom : (∀ (t : ℝ) (i : Fin g), (plane (f t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
        (plane (f t : Surface g)).2 < 0) ∨
      (∀ (t : ℝ) (i : Fin g), (plane (f t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
        0 < (plane (f t : Surface g)).2) ∧
        ∀ t t', (plane (f t : Surface g)).1 = (plane (f t' : Surface g)).1)
    (hz : ∀ t ∈ uIcc a b, incl (f t : Surface g) 2 ≤ 0) :
    curveValue Φ f a b = K (f b) * (K (f a))⁻¹ := by
  have hmem : ∀ t, (Path.segment a b) t ∈ uIcc a b := fun t => by
    rw [← segment_eq_uIcc, ← Path.range_segment]; exact mem_range_self t
  obtain ⟨hB, hA⟩ := hΦ _ _ ((Path.segment a b).map f.continuous) fun t => hz _ (hmem t)
  rcases hdom with h | ⟨h, hc⟩
  · exact hB fun t i => h _ i
  · exact (hA fun t i => h _ i).trans (by rw [hc b a, mul_inv_cancel, mul_one])

section Gates

variable {Q : ℕ → G} {K : U → G} (hΦ : IsPathValue Φ)
  (hu : ∀ (x y : U) (γ : Path x y), (∀ t, 0 ≤ incl (γ t : Surface g) 2) →
    ((∀ t, ∀ i : Fin g, (plane (γ t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
        (plane (γ t : Surface g)).2 < 0) → Φ x y (mk γ) = 1) ∧
    ((∀ t, ∀ i : Fin g, (plane (γ t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
        0 < (plane (γ t : Surface g)).2) → Φ x y (mk γ) =
      Q (leftCount g (plane (y : Surface g)).1) *
        (Q (leftCount g (plane (x : Surface g)).1))⁻¹))
  (hd : ∀ (x y : U) (γ : Path x y), (∀ t, incl (γ t : Surface g) 2 ≤ 0) →
    ((∀ t, ∀ i : Fin g, (plane (γ t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
        (plane (γ t : Surface g)).2 < 0) → Φ x y (mk γ) = K y * (K x)⁻¹) ∧
    ((∀ t, ∀ i : Fin g, (plane (γ t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
        0 < (plane (γ t : Surface g)).2) → Φ x y (mk γ) =
      K y * (Q (leftCount g (plane (y : Surface g)).1) *
        (Q (leftCount g (plane (x : Surface g)).1))⁻¹) * (K x)⁻¹))

include hΦ hu hd

/-- The values of the two pieces of a curve over such a domain between a point of the lower
sheet and one of the upper are read off from the values at its two points of the equator. -/
theorem curveValue_pieces (f : C(ℝ, U)) {s₀ u s₁ u' : ℝ}
    (hdom : (∀ (t : ℝ) (i : Fin g), (plane (f t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
        (plane (f t : Surface g)).2 < 0) ∨
      (∀ (t : ℝ) (i : Fin g), (plane (f t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
        0 < (plane (f t : Surface g)).2) ∧
        ∀ t t', (plane (f t : Surface g)).1 = (plane (f t' : Surface g)).1)
    (h₀ : s₀ ≤ u) (h₁ : u ≤ s₁) (h₂ : s₁ ≤ u') (h₃ : u' ≤ s₀ + 1)
    (hup : ∀ t ∈ Icc s₀ u ∪ Icc u' (s₀ + 1), 0 ≤ incl (f t : Surface g) 2)
    (hdown : ∀ t ∈ Icc u u', incl (f t : Surface g) 2 ≤ 0) :
    curveValue Φ f s₀ s₁ = K (f s₁) * (K (f u))⁻¹ ∧
      curveValue Φ f s₁ (s₀ + 1) = K (f u') * (K (f s₁))⁻¹ :=
  curveValue_gates hΦ f h₀ h₁ h₂ h₃
    (fun h => curveValue_upper f hu hdom fun t ht => hup t (h ht))
    fun h => curveValue_lower f hd hdom fun t ht => hdown t (h ht)

/-- A curve over such a domain that meets the equator at ends with values `a` and `c` has pieces
`K · a⁻¹` and `c · K⁻¹`, in either order of the ends. -/
theorem exists_piece_values (f : C(ℝ, U)) {s₀ s₁ : ℝ} {e e' : ℝ × ℝ} {a c : G}
    (hdom : (∀ (t : ℝ) (i : Fin g), (plane (f t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
        (plane (f t : Surface g)).2 < 0) ∨
      (∀ (t : ℝ) (i : Fin g), (plane (f t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
        0 < (plane (f t : Surface g)).2) ∧
        ∀ t t', (plane (f t : Surface g)).1 = (plane (f t' : Surface g)).1)
    (hgate : ∃ u u', u ∈ Ioo s₀ s₁ ∧ u' ∈ Ioo s₁ (s₀ + 1) ∧
      (plane (f u : Surface g) = e ∧ plane (f u' : Surface g) = e' ∨
        plane (f u : Surface g) = e' ∧ plane (f u' : Surface g) = e) ∧
      (∀ t ∈ Icc s₀ u ∪ Icc u' (s₀ + 1), 0 ≤ incl (f t : Surface g) 2) ∧
      ∀ t ∈ Icc u u', incl (f t : Surface g) 2 ≤ 0)
    (ha : ∀ x : U, incl (x : Surface g) 2 = 0 → plane (x : Surface g) = e → K x = a)
    (hc : ∀ x : U, incl (x : Surface g) 2 = 0 → plane (x : Surface g) = e' → K x = c) :
    curveValue Φ f s₀ s₁ = K (f s₁) * a⁻¹ ∧ curveValue Φ f s₁ (s₀ + 1) = c * (K (f s₁))⁻¹ ∨
      curveValue Φ f s₀ s₁ = K (f s₁) * c⁻¹ ∧ curveValue Φ f s₁ (s₀ + 1) = a * (K (f s₁))⁻¹ := by
  obtain ⟨u, u', hu₀, hu₁, hends, hup, hdown⟩ := hgate
  have hz : ∀ t, t = u ∨ t = u' → incl (f t : Surface g) 2 = 0 := fun t ht => by
    rcases ht with rfl | rfl
    · exact le_antisymm (hdown _ ⟨le_rfl, (hu₀.2.trans hu₁.1).le⟩) (hup _ (.inl ⟨hu₀.1.le, le_rfl⟩))
    · exact le_antisymm (hdown _ ⟨(hu₀.2.trans hu₁.1).le, le_rfl⟩) (hup _ (.inr ⟨le_rfl, hu₁.2.le⟩))
  obtain ⟨h₁, h₂⟩ := curveValue_pieces hΦ hu hd f hdom hu₀.1.le hu₀.2.le hu₁.1.le hu₁.2.le hup hdown
  rcases hends with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · exact .inl ⟨by rw [h₁, ha _ (hz _ (.inl rfl)) e₁], by rw [h₂, hc _ (hz _ (.inr rfl)) e₂]⟩
  · exact .inr ⟨by rw [h₁, hc _ (hz _ (.inl rfl)) e₁], by rw [h₂, ha _ (hz _ (.inr rfl)) e₂]⟩

end Gates

/-- Pieces with separated end values, in either orders, give separated smoothings. -/
theorem IsSeparated.of_pieces {A₁ A₂ B₁ B₂ q a b c d : G} (h : IsSeparated a b c d)
    (hA : A₁ = q * a⁻¹ ∧ A₂ = c * q⁻¹ ∨ A₁ = q * c⁻¹ ∧ A₂ = a * q⁻¹)
    (hB : B₁ = q * b⁻¹ ∧ B₂ = d * q⁻¹ ∨ B₁ = q * d⁻¹ ∧ B₂ = b * q⁻¹) :
    B₂ * A₂⁻¹ * B₁⁻¹ * A₁ ≠ 1 ∧ B₁⁻¹ * A₂⁻¹ * B₂ * A₁ ≠ 1 ∧
      ¬IsConj (B₂ * A₂⁻¹ * B₁⁻¹ * A₁) (B₁⁻¹ * A₂⁻¹ * B₂ * A₁) ∧
      ¬IsConj (B₂ * A₂⁻¹ * B₁⁻¹ * A₁) (B₁⁻¹ * A₂⁻¹ * B₂ * A₁)⁻¹ := by
  rcases hA with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hB with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  exacts [h.smoothings h₁ h₂ h₃ h₄, h.swap_right.smoothings h₁ h₂ h₃ h₄,
    h.swap_left.smoothings h₁ h₂ h₃ h₄, h.swap_left.swap_right.smoothings h₁ h₂ h₃ h₄]

/-- Pieces with different end values give the period a nontrivial value. -/
theorem mul_ne_one_of_pieces {A₁ A₂ q a c : G} (h : a ≠ c)
    (hA : A₁ = q * a⁻¹ ∧ A₂ = c * q⁻¹ ∨ A₁ = q * c⁻¹ ∧ A₂ = a * q⁻¹) : A₂ * A₁ ≠ 1 := by
  rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro e <;> refine h ?_ <;>
    first
      | exact (mul_inv_eq_one.1 (by simpa [mul_assoc] using e)).symm
      | exact mul_inv_eq_one.1 (by simpa [mul_assoc] using e)

/-- The value that all choices give to the bottom of the rim. -/
def rimValue : Perm (Fin 5) := swap 2 3 * swap 3 4

/-- The values of the cuts on the two sides of a bay. -/
def bayValues : Perm (Fin 5) × Perm (Fin 5) := (swap 3 4, swap 1 2 * swap 3 4)

/-- The values of the cuts before, at and after a middle cut. -/
def cutValues : Perm (Fin 5) × Perm (Fin 5) × Perm (Fin 5) :=
  (swap 3 4, swap 1 2, swap 0 1 * swap 1 3 * swap 3 2)

/-- The values of an end cut, of the hole beyond it and of the next cut. -/
def endValues : Perm (Fin 5) × Perm (Fin 5) × Perm (Fin 5) :=
  (swap 3 4, swap 0 1 * swap 1 2, swap 1 2)

/-- The values of the only cut of two holes and of the second hole. -/
def pairValues : Perm (Fin 5) × Perm (Fin 5) := (swap 1 2 * swap 2 3, swap 0 4)

/-- A bay and the section below its hole are separated. -/
theorem isSeparated_bay :
    IsSeparated (bayValues.1 * rimValue * bayValues.1⁻¹) (swap (0 : Fin 5) 3)
      (bayValues.2 * rimValue * bayValues.2⁻¹) rimValue ∧
    Commute (swap (0 : Fin 5) 3) (bayValues.2 * bayValues.1⁻¹) :=
  ⟨IsSeparated.of_perm (by decide) (by decide) (by decide) (by decide) (by decide),
    show _ = _ by decide⟩

/-- A middle cut and its dual are separated. -/
theorem isSeparated_cut :
    IsSeparated (cutValues.2.1 * rimValue * cutValues.2.1⁻¹)
      (cutValues.1 * rimValue * cutValues.1⁻¹) rimValue
      (cutValues.2.2 * rimValue * cutValues.2.2⁻¹) :=
  IsSeparated.of_perm (by decide) (by decide) (by decide) (by decide) (by decide)

/-- An end cut and its dual are separated. -/
theorem isSeparated_end :
    IsSeparated (endValues.1 * rimValue * endValues.1⁻¹) endValues.2.1 rimValue
      (endValues.2.2 * rimValue * endValues.2.2⁻¹) ∧ Commute endValues.2.1 endValues.1 :=
  ⟨IsSeparated.of_perm (by decide) (by decide) (by decide) (by decide) (by decide),
    show _ = _ by decide⟩

/-- The cut between two holes and its dual are separated. -/
theorem isSeparated_pair :
    IsSeparated (pairValues.1 * rimValue * pairValues.1⁻¹) 1 rimValue pairValues.2 ∧
      Commute pairValues.2 pairValues.1 :=
  ⟨IsSeparated.of_perm (by decide) (by decide) (by decide) (by decide) (by decide),
    show _ = _ by decide⟩

end Canon.StandardSurface

end
