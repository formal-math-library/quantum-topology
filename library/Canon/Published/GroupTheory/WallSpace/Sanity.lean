import Canon.Published.GroupTheory.WallSpace
import Mathlib

/-!
# Tests for spaces with walls

* The sides of a wall are a half-space and its complement, both non-empty. Conversely, a family of
  such half-spaces, of which finitely many contain just one of two given points, gives a space with
  walls.
* The walls that separate two points: none for equal points, a symmetric relation, and the walls
  between `x` and `z` are those that lie either between `x` and `y` or between `y` and `z`, but not
  both.
* The integers with a wall between any two neighbours: `|x - y|` walls separate `x` and `y`. In the
  grid `ℤ × ℤ` the vertical walls count the distance of the first coordinates only.
* The cuts of the real line are not the walls of a space with walls.
-/

namespace Published.GroupTheory.WallSpaceSanity

open Set

universe u v

/-! ### The sides of a wall -/

section General

variable {X : Type u} (W : WallSpace.{u, v} X)

/-- A wall is given by a half-space: a set and its complement, both non-empty. -/
theorem exists_halfSpace (w : W.Wall) :
    ∃ A : Set X, A.Nonempty ∧ Aᶜ.Nonempty ∧ ∀ x y, W.sides w x y ↔ (x ∈ A ↔ y ∈ A) := by
  obtain ⟨a, b, hab, huniv⟩ := Nat.card_eq_two_iff.1 (W.card_sides w)
  obtain ⟨x₀, rfl⟩ := Quotient.exists_rep a
  obtain ⟨y₀, rfl⟩ := Quotient.exists_rep b
  have hne : ¬ W.sides w x₀ y₀ := fun h => hab (Quotient.sound h)
  have hor (z : X) : W.sides w z x₀ ∨ W.sides w z y₀ := by
    have : (Quotient.mk (W.sides w) z) ∈ ({⟦x₀⟧, ⟦y₀⟧} : Set (Quotient (W.sides w))) :=
      huniv ▸ mem_univ _
    rcases this with h | h
    · exact Or.inl (Quotient.exact h)
    · exact Or.inr (Quotient.exact h)
  refine ⟨{z | W.sides w z x₀}, ⟨x₀, (W.sides w).refl _⟩, ⟨y₀, fun h => hne ((W.sides w).symm h)⟩,
    fun x y => ⟨fun h => ⟨fun h' => (W.sides w).trans ((W.sides w).symm h) h',
      fun h' => (W.sides w).trans h h'⟩, fun h => ?_⟩⟩
  rcases hor x with hx | hx
  · exact (W.sides w).trans hx ((W.sides w).symm (h.1 hx))
  · rcases hor y with hy | hy
    · exact absurd ((W.sides w).trans ((W.sides w).symm (h.2 hy)) hx) hne
    · exact (W.sides w).trans hx ((W.sides w).symm hy)

/-- A point lies in just one half-space of a wall, the one on its own side. -/
theorem mem_halfSpace_iff {w : W.Wall} {s : Quotient (W.sides w)} {x : X} :
    x ∈ W.halfSpace w s ↔ s = Quotient.mk _ x :=
  eq_comm

/-- The half-spaces of a wall are non-empty. -/
theorem halfSpace_nonempty (w : W.Wall) (s : Quotient (W.sides w)) : (W.halfSpace w s).Nonempty :=
  s.exists_rep

/-- The two half-spaces of a wall are complements of each other. -/
theorem compl_halfSpace {w : W.Wall} {s t : Quotient (W.sides w)} (h : s ≠ t) :
    (W.halfSpace w s)ᶜ = W.halfSpace w t := by
  obtain ⟨a, b, -, huniv⟩ := Nat.card_eq_two_iff.1 (W.card_sides w)
  have hab (q : Quotient (W.sides w)) : q = a ∨ q = b := (huniv ▸ mem_univ q :)
  ext x
  change Quotient.mk _ x ≠ s ↔ Quotient.mk _ x = t
  rcases hab (Quotient.mk _ x) with hx | hx <;> rcases hab s with hs | hs <;>
    rcases hab t with ht | ht <;> simp_all [eq_comm]

/-- A wall separates two points exactly when they lie in different half-spaces. -/
theorem mem_separating_iff {w : W.Wall} {x y : X} :
    w ∈ W.separating x y ↔ ∃ s, x ∈ W.halfSpace w s ∧ y ∉ W.halfSpace w s :=
  ⟨fun h => ⟨_, rfl, fun h' => h ((W.sides w).symm (Quotient.exact h'))⟩,
    fun ⟨_, hx, hy⟩ h => hy ((Quotient.sound ((W.sides w).symm h)).trans hx)⟩

/-! ### The walls between two points -/

/-- Finitely many walls separate two points. -/
theorem finite_separating (x y : X) : (W.separating x y).Finite :=
  W.finite_separating x y

/-- No wall separates a point from itself. -/
theorem separating_self (x : X) : W.separating x x = ∅ :=
  eq_empty_of_forall_notMem fun w h => h ((W.sides w).refl x)

/-- Separation is symmetric. -/
theorem separating_comm (x y : X) : W.separating x y = W.separating y x :=
  ext fun w => not_congr ⟨(W.sides w).symm, (W.sides w).symm⟩

/-- Since a wall has just two sides, the walls between `x` and `z` are those that lie between `x`
and `y` or between `y` and `z` but not both. -/
theorem separating_eq_symmDiff (x y z : X) :
    W.separating x z = symmDiff (W.separating x y) (W.separating y z) := by
  ext w
  obtain ⟨A, -, -, hA⟩ := exists_halfSpace W w
  simp only [WallSpace.separating, mem_symmDiff, mem_ofPred_eq, hA]
  tauto

end General

/-! ### Examples -/

/-- The partition given by a condition that some points satisfy and others do not has two parts. -/
theorem card_quotient_ker {X : Type*} {p : X → Prop} {a b : X} (ha : p a) (hb : ¬ p b) :
    Nat.card (Quotient (Setoid.ker p)) = 2 := by
  refine Nat.card_eq_two_iff.2 ⟨Quotient.mk _ a, Quotient.mk _ b, fun h => hb ?_,
    eq_univ_of_forall fun q => ?_⟩
  · have h1 : p a = p b := Quotient.exact h
    exact h1 ▸ ha
  · induction q using Quotient.ind with | _ x =>
    by_cases hx : p x
    · exact Or.inl (Quotient.sound (show p x = p a by simp [hx, ha]))
    · exact Or.inr (Quotient.sound (show p x = p b by simp [hx, hb]))

/-- A family of half-spaces, non-empty with non-empty complements, of which only finitely many
contain just one of two given points, gives a space with walls. -/
theorem exists_of_halfSpaces {X : Type u} {Y : Type v} (H : Y → Set X) (h₁ : ∀ w, (H w).Nonempty)
    (h₂ : ∀ w, (H w)ᶜ.Nonempty) (h : ∀ x y, {w | ¬ (x ∈ H w ↔ y ∈ H w)}.Finite) :
    ∃ (W : WallSpace.{u, v} X) (e : W.Wall ≃ Y), ∀ w, ∃ s, W.halfSpace w s = H (e w) := by
  refine ⟨⟨Y, fun w => Setoid.ker (· ∈ H w), fun w => card_quotient_ker (h₁ w).some_mem
    (h₂ w).some_mem, fun x y => (h x y).subset fun w hw hxy => hw (propext hxy)⟩, Equiv.refl Y,
    fun w => ⟨Quotient.mk _ (h₁ w).some, Set.ext fun x => Quotient.eq.trans ?_⟩⟩
  exact (eq_iff_iff (a := x ∈ H w)).trans (iff_true_right (h₁ w).some_mem)

/-- The integers, with a wall between `k` and `k + 1` for every `k`. -/
def line : WallSpace ℤ where
  Wall := ℤ
  sides k := Setoid.ker (· ≤ k)
  card_sides k := card_quotient_ker (p := (· ≤ k)) le_rfl (not_le.2 (lt_add_one k))
  finite_separating x y := by
    refine (finite_Icc (min x y) (max x y)).subset fun k hk => ?_
    have hk' : ¬ (x ≤ k) = (y ≤ k) := hk
    rw [eq_iff_iff] at hk'
    rw [mem_Icc]
    omega

/-- On the line the number of walls between two points is their distance. -/
theorem ncard_separating_line (x y : ℤ) :
    (line.separating x y).ncard = (x - y).natAbs := by
  have h : line.separating x y = Ico (min x y) (max x y) := by
    refine ext fun (k : ℤ) => ?_
    have h1 : ¬ (x ≤ k) = (y ≤ k) ↔ min x y ≤ k ∧ k < max x y := by
      rw [eq_iff_iff]
      omega
    exact h1
  have h2 : (Ico (min x y) (max x y)).ncard = (max x y - min x y).toNat := by
    rw [← Finset.coe_Ico, ncard_coe_finset, Int.card_Ico]
  exact (congrArg ncard h).trans (h2.trans (by omega))

/-- The grid `ℤ × ℤ`, with the vertical walls `Sum.inl k` between the columns `k` and `k + 1` and
the horizontal walls `Sum.inr k` between the rows `k` and `k + 1`. -/
def grid : WallSpace (ℤ × ℤ) where
  Wall := ℤ ⊕ ℤ
  sides := Sum.elim (fun k => Setoid.ker (·.1 ≤ k)) fun k => Setoid.ker (·.2 ≤ k)
  card_sides w := by
    rcases w with k | k
    · exact card_quotient_ker (p := fun x : ℤ × ℤ => x.1 ≤ k) (a := (k, 0)) (b := (k + 1, 0)) le_rfl
        (not_le.2 (lt_add_one k))
    · exact card_quotient_ker (p := fun x : ℤ × ℤ => x.2 ≤ k) (a := (0, k)) (b := (0, k + 1)) le_rfl
        (not_le.2 (lt_add_one k))
  finite_separating x y := by
    refine (((line.finite_separating x.1 y.1).image Sum.inl).union
      ((line.finite_separating x.2 y.2).image Sum.inr)).subset ?_
    rintro (k | k) h
    · exact Or.inl ⟨k, h, rfl⟩
    · exact Or.inr ⟨k, h, rfl⟩

/-- In the grid the vertical walls that separate two points count the distance of the first
coordinates. -/
theorem ncard_separating_grid (x y : ℤ × ℤ) :
    (grid.separating x y ∩ range Sum.inl).ncard = (x.1 - y.1).natAbs := by
  have h : grid.separating x y ∩ range Sum.inl = Sum.inl '' line.separating x.1 y.1 := by
    ext w
    constructor
    · rintro ⟨h, k, rfl⟩
      exact ⟨k, h, rfl⟩
    · rintro ⟨k, h, rfl⟩
      exact ⟨h, k, rfl⟩
  exact (congrArg ncard h).trans ((ncard_image_of_injective _ Sum.inl_injective).trans
    (ncard_separating_line x.1 y.1))

/-- Non-example. The cuts of the real line are not the walls of a space with walls: infinitely many
of them separate `0` and `1`. -/
theorem not_exists_real_line :
    ¬ ∃ W : WallSpace.{0, v} ℝ, ∀ c : ℝ, ∃ w, W.sides w = Setoid.ker (· ≤ c) := by
  rintro ⟨W, hW⟩
  choose w hw using hW
  have hne {c d : ℝ} (h : c < d) : w c ≠ w d := fun e => by
    have h1 : Setoid.ker (fun x : ℝ => x ≤ c) = Setoid.ker (· ≤ d) := by rw [← hw, ← hw, e]
    have h2 : (c ≤ c) = (d ≤ c) :=
      (Setoid.ext_iff.1 h1 c d).2 (show (c ≤ d) = (d ≤ d) by simp [h.le])
    exact absurd (h2 ▸ le_rfl) (not_le.2 h)
  have hinj : Function.Injective w := fun c d e => by
    rcases lt_trichotomy c d with h | h | h
    · exact absurd e (hne h)
    · exact h
    · exact absurd e.symm (hne h)
  refine ((Ico_infinite (zero_lt_one' ℝ)).image hinj.injOn) ((W.finite_separating 0 1).subset ?_)
  rintro _ ⟨c, hc, rfl⟩ h
  rw [hw] at h
  have h' : ((0 : ℝ) ≤ c) = (1 ≤ c) := h
  exact absurd (h' ▸ hc.1) (not_le.2 hc.2)

end Published.GroupTheory.WallSpaceSanity
