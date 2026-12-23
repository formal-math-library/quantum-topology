/-
Tests for the components of sliced tangle diagrams.
-/
import Canon.Published3.Tangle.Components
import Canon.Published3.Tangle.SlicedTangleOperations
import Mathlib.Tactic.FinCases

/-!
# Tests for the components of sliced tangle diagrams

* A diagram of vertical strands has one component for each strand, and this component has the two
  end points of the strand.
* A cap and a cup have one component, with both end points on it.
* A crossing has two components, each of which joins a lower end point to the opposite upper one.
* Vertical strands beside a cap run from the bottom to the top.
* A cup with a cap on top of it is a circle: one component and no end point.
* Two crossings on top of each other: every strand comes back to its place.
* A coupon joins no strands: a coupon alone has as many components as end points.
* There are finitely many components.
-/

namespace Published3.SlicedTangle.ComponentsSanity

open Diagram.Layered

universe u v

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)} {s t : List (TangleEnd I)}

/-- To count components it is enough to number them: `f` gives the number of the component of a
point and `g` a point on each component. -/
theorem numComponents_eq {T : SlicedTangle bot top s t} {n : ℕ} (f : Point T → Fin n)
    (g : Fin n → Point T) (hf : ∀ x y, Joined bot top T.1 (x.1, x.2) (y.1, y.2) → f x = f y)
    (hg : ∀ i, f (g i) = i)
    (h : ∀ x, (Quot.mk _ x : T.Component) = Quot.mk _ (g (f x))) : numComponents T = n := by
  have e : T.Component ≃ Fin n :=
    { toFun := Quot.lift f hf
      invFun := fun i => Quot.mk _ (g i)
      left_inv := fun x => by
        induction x using Quot.ind with
        | mk x => exact (h x).symm
      right_inv := hg }
  exact (Nat.card_congr e).trans (Nat.card_fin n)

/-- A tangle has finitely many components. -/
theorem finite_component (T : SlicedTangle bot top s t) : Finite T.Component :=
  Finite.of_surjective (Quot.mk _) Quot.exists_rep

/-! ### The strands of a word of simple tangles -/

section Joined

variable {w : List (SimpleTangle I K)} {k : ℕ} {p q : List (TangleEnd I)}

/-- A vertical strand on the left of an elementary tangle joins its two ends. -/
theorem joined_left {g : ElementaryTangle I K} (h : w[k]? = some (p, g, q)) {i : ℕ}
    (hi : i < p.length) : Joined bot top w (k, i) (k + 1, i) :=
  ⟨k, p, q, g, h, Or.inl ⟨i, hi, rfl, rfl⟩⟩

/-- A vertical strand on the right of an elementary tangle joins its two ends. -/
theorem joined_right {g : ElementaryTangle I K} (h : w[k]? = some (p, g, q)) {i : ℕ}
    (hi : i < q.length) : Joined bot top w (k, p.length + (ElementaryTangle.bottom bot g).length + i)
      (k + 1, p.length + (ElementaryTangle.top top g).length + i) :=
  ⟨k, p, q, g, h, Or.inr (Or.inl ⟨i, hi, rfl, rfl⟩)⟩

/-- A cap joins the two points below it. -/
theorem joined_cap {a : TangleEnd I} (h : w[k]? = some (p, .cap a, q)) :
    Joined bot top w (k, p.length) (k, p.length + 1) :=
  ⟨k, p, q, _, h, Or.inr (Or.inr (Or.inl ⟨a, rfl, rfl, rfl⟩))⟩

/-- A cup joins the two points above it. -/
theorem joined_cup {a : TangleEnd I} (h : w[k]? = some (p, .cup a, q)) :
    Joined bot top w (k + 1, p.length) (k + 1, p.length + 1) :=
  ⟨k, p, q, _, h, Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl, rfl, rfl⟩)))⟩

/-- A crossing joins the lower left point to the upper right one. -/
theorem joined_cross_left {a b : TangleEnd I} {over : Bool}
    (h : w[k]? = some (p, .cross a b over, q)) :
    Joined bot top w (k, p.length) (k + 1, p.length + 1) :=
  ⟨k, p, q, _, h, Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, over, rfl, Or.inl ⟨rfl, rfl⟩⟩)))⟩

/-- A crossing joins the lower right point to the upper left one. -/
theorem joined_cross_right {a b : TangleEnd I} {over : Bool}
    (h : w[k]? = some (p, .cross a b over, q)) :
    Joined bot top w (k, p.length + 1) (k + 1, p.length) :=
  ⟨k, p, q, _, h, Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, over, rfl, Or.inr ⟨rfl, rfl⟩⟩)))⟩

end Joined

/-! ### Vertical strands -/

/-- A diagram without simple tangles joins no two of its points. -/
theorem not_joined_nil {x y : ℕ × ℕ} : ¬ Joined bot top [] x y := by
  rintro ⟨k, p, q, g, h, -⟩
  simp at h

/-- A diagram of vertical strands has as many components as strands. -/
theorem numComponents_id (s : List (TangleEnd I)) :
    numComponents (SlicedTangle.id s : SlicedTangle bot top s s) = s.length := by
  refine numComponents_eq (T := SlicedTangle.id s) (fun x => ⟨x.2.1, ?_⟩) (fun i => ⟨0, i⟩)
    (fun x y h => absurd h not_joined_nil) (fun i => rfl) ?_
  · obtain ⟨k, i⟩ := x
    obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) k 0
    exact i.2
  · rintro ⟨k, i⟩
    obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) k 0
    rfl

/-- The two end points of a vertical strand lie on one component. -/
theorem endComponent_id (i : Fin s.length) :
    endComponent (SlicedTangle.id s : SlicedTangle bot top s s) (.inl i) =
      endComponent (SlicedTangle.id s : SlicedTangle bot top s s) (.inr i) :=
  rfl

/-! ### A single elementary tangle -/

/-- The only letter of a word with one letter. -/
theorem singleton_getElem?_eq_some {α : Type*} {a l : α} {k : ℕ} (h : [a][k]? = some l) :
    k = 0 ∧ l = a := by
  rw [List.getElem?_singleton] at h
  split at h
  · exact ⟨‹_›, (Option.some.inj h).symm⟩
  · exact absurd h (by simp)

/-- The strands of the diagram of a single elementary tangle: a cap joins the two points below it, a
cup the two points above it, and a crossing opposite points; a coupon has no strand. -/
theorem joined_singleton_iff {g : ElementaryTangle I K} {x y : ℕ × ℕ} :
    Joined bot top [([], g, [])] x y ↔
      (∃ a, g = .cap a ∧ x = (0, 0) ∧ y = (0, 1)) ∨ (∃ a, g = .cup a ∧ x = (1, 0) ∧ y = (1, 1)) ∨
        ∃ a b over, g = .cross a b over ∧ (x = (0, 0) ∧ y = (1, 1) ∨ x = (0, 1) ∧ y = (1, 0)) := by
  constructor
  · rintro ⟨k, p, q, g', h, h'⟩
    obtain ⟨rfl, h⟩ := singleton_getElem?_eq_some h
    cases h
    rcases h' with ⟨i, hi, -⟩ | ⟨i, hi, -⟩ | h'
    · exact absurd hi (Nat.not_lt_zero i)
    · exact absurd hi (Nat.not_lt_zero i)
    · exact h'
  · exact fun h => ⟨0, [], [], g, rfl, Or.inr (Or.inr h)⟩

/-- The diagram of a cap. -/
def capDiagram (a : TangleEnd I) : SlicedTangle bot top [a.flip, a] [] := ofElementary (.cap a)

/-- The diagram of a cup. -/
def cupDiagram (a : TangleEnd I) : SlicedTangle bot top [] [a, a.flip] := ofElementary (.cup a)

/-- The diagram of a crossing. -/
def crossDiagram (a b : TangleEnd I) (over : Bool) : SlicedTangle bot top [a, b] [b, a] :=
  ofElementary (.cross a b over)

/-- Both end points of a cap lie on one component, and there is no other component. -/
theorem endComponent_capDiagram (a : TangleEnd I) :
    (capDiagram a : SlicedTangle bot top _ _).endComponent (.inl 0) =
        (capDiagram a : SlicedTangle bot top _ _).endComponent (.inl 1) ∧
      (capDiagram a : SlicedTangle bot top _ _).numComponents = 1 := by
  have h : (capDiagram a : SlicedTangle bot top _ _).endComponent (.inl 0) =
      (capDiagram a : SlicedTangle bot top _ _).endComponent (.inl 1) :=
    Quot.sound (joined_cap (p := []) (k := 0) rfl)
  refine ⟨h, numComponents_eq (fun _ => 0) (fun _ => ⟨0, (0 : Fin 2)⟩)
    (fun _ _ _ => rfl) (fun _ => Subsingleton.elim _ _) ?_⟩
  rintro ⟨k, i⟩
  fin_cases k
  · change Fin 2 at i
    fin_cases i
    · rfl
    · exact h.symm
  · exact Fin.elim0 i

/-- Both end points of a cup lie on one component, and there is no other component. -/
theorem endComponent_cupDiagram (a : TangleEnd I) :
    (cupDiagram a : SlicedTangle bot top _ _).endComponent (.inr 0) =
        (cupDiagram a : SlicedTangle bot top _ _).endComponent (.inr 1) ∧
      (cupDiagram a : SlicedTangle bot top _ _).numComponents = 1 := by
  have h : (cupDiagram a : SlicedTangle bot top _ _).endComponent (.inr 0) =
      (cupDiagram a : SlicedTangle bot top _ _).endComponent (.inr 1) :=
    Quot.sound (joined_cup (p := []) (k := 0) rfl)
  refine ⟨h, numComponents_eq (fun _ => 0) (fun _ => ⟨1, (0 : Fin 2)⟩)
    (fun _ _ _ => rfl) (fun _ => Subsingleton.elim _ _) ?_⟩
  rintro ⟨k, i⟩
  fin_cases k
  · exact Fin.elim0 i
  · change Fin 2 at i
    fin_cases i
    · rfl
    · exact h.symm

/-- A crossing joins each lower end point to the opposite upper one. -/
theorem endComponent_crossDiagram (a b : TangleEnd I) (over : Bool) :
    (crossDiagram a b over : SlicedTangle bot top _ _).endComponent (.inl 0) =
        (crossDiagram a b over : SlicedTangle bot top _ _).endComponent (.inr 1) ∧
      (crossDiagram a b over : SlicedTangle bot top _ _).endComponent (.inl 1) =
        (crossDiagram a b over : SlicedTangle bot top _ _).endComponent (.inr 0) :=
  ⟨Quot.sound (joined_cross_left (p := []) (k := 0) rfl), Quot.sound (joined_cross_right (p := []) (k := 0) rfl)⟩

/-- The number of the strand of a crossing on which a point lies: `0` for the strand from the lower
left to the upper right. -/
def crossNumber (a b : TangleEnd I) (over : Bool)
    (x : Point (crossDiagram a b over : SlicedTangle bot top _ _)) : Fin 2 :=
  if x.1.1 = x.2.1 then 0 else 1

/-- Points joined by a strand of a crossing have the same number. -/
theorem crossNumber_eq {a b : TangleEnd I} {over : Bool}
    {x y : Point (crossDiagram a b over : SlicedTangle bot top _ _)}
    (h : Joined bot top (crossDiagram a b over : SlicedTangle bot top _ _).1 (x.1, x.2)
      (y.1, y.2)) : crossNumber a b over x = crossNumber a b over y := by
  rcases joined_singleton_iff.1 h with ⟨c, hc, -⟩ | ⟨c, hc, -⟩ | ⟨_, _, _, -, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
  · exact nomatch hc
  · exact nomatch hc
  all_goals
    rw [Prod.mk.injEq] at hx hy
    simp [crossNumber, hx.1, hx.2, hy.1, hy.2]

/-- A crossing has two components, and its two lower end points lie on different ones. -/
theorem numComponents_crossDiagram (a b : TangleEnd I) (over : Bool) :
    (crossDiagram a b over : SlicedTangle bot top _ _).numComponents = 2 ∧
      (crossDiagram a b over : SlicedTangle bot top _ _).endComponent (.inl 0) ≠
        (crossDiagram a b over : SlicedTangle bot top _ _).endComponent (.inl 1) := by
  constructor
  · refine numComponents_eq (crossNumber a b over) (fun i => ⟨0, (i : Fin 2)⟩)
      (fun _ _ h => crossNumber_eq h) (fun i => by fin_cases i <;> rfl) ?_
    rintro ⟨k, i⟩
    fin_cases k
    · change Fin 2 at i
      fin_cases i <;> rfl
    · change Fin 2 at i
      fin_cases i
      · exact (endComponent_crossDiagram a b over).2.symm
      · exact (endComponent_crossDiagram a b over).1.symm
  · intro h
    have h1 := congrArg (Quot.lift (crossNumber a b over) fun _ _ h => crossNumber_eq h) h
    exact absurd h1 (show ¬ (0 : Fin 2) = 1 by decide)

/-! ### Several elementary tangles -/

/-- The circle: a cup and a cap on top of it. -/
def circleDiagram (a : TangleEnd I) : SlicedTangle bot top [] [] :=
  ⟨[([], .cup a, []), ([], .cap a.flip, [])], by
    simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cup, Piece.cap, TangleEnd.flip]⟩

/-- The circle has one component, although it has no end points. -/
theorem numComponents_circleDiagram (a : TangleEnd I) :
    (circleDiagram a : SlicedTangle bot top _ _).numComponents = 1 := by
  refine numComponents_eq (fun _ => 0) (fun _ => ⟨1, (0 : Fin 2)⟩)
    (fun _ _ _ => rfl) (fun _ => Subsingleton.elim _ _) ?_
  rintro ⟨k, i⟩
  fin_cases k
  · exact Fin.elim0 i
  · change Fin 2 at i
    fin_cases i
    · rfl
    · exact (Quot.sound (joined_cup (p := []) (k := 0) rfl) : (Quot.mk _ ⟨1, (0 : Fin 2)⟩ :
        (circleDiagram a : SlicedTangle bot top _ _).Component) = Quot.mk _ ⟨1, (1 : Fin 2)⟩).symm
  · exact Fin.elim0 i

/-- Vertical strands beside a cap: the strand on the left of the cap and the strand on its right run
from the bottom to the top. -/
theorem endComponent_beside (a b c : TangleEnd I) :
    let T : SlicedTangle bot top [a, b.flip, b, c] [a, c] := ⟨[([a], .cap b, [c])], rfl, rfl⟩
    T.endComponent (.inl 0) = T.endComponent (.inr 0) ∧
      T.endComponent (.inl 3) = T.endComponent (.inr 1) ∧
      T.endComponent (.inl 1) = T.endComponent (.inl 2) :=
  ⟨Quot.sound (joined_left (p := [a]) (k := 0) rfl Nat.zero_lt_one),
    Quot.sound (joined_right (p := [a]) (g := .cap b) (q := [c]) (k := 0) (i := 0) rfl
      Nat.zero_lt_one),
    Quot.sound (joined_cap (p := [a]) (k := 0) rfl)⟩

/-- Two crossings on top of each other: each strand comes back to its place. -/
theorem endComponent_comp_crossDiagram (a b : TangleEnd I) (over over' : Bool) :
    ((crossDiagram a b over : SlicedTangle bot top _ _).comp
        (crossDiagram b a over')).endComponent (.inl 0) =
      ((crossDiagram a b over : SlicedTangle bot top _ _).comp
        (crossDiagram b a over')).endComponent (.inr 0) :=
  (Quot.sound (b := ⟨1, (1 : Fin 2)⟩) (joined_cross_left (p := []) (k := 0) rfl)).trans
    (Quot.sound (joined_cross_right (p := []) (k := 1) rfl))

/-- The diagram of a coupon with one strand below it and one strand above it. -/
def couponDiagram (a b : TangleEnd I) :
    SlicedTangle (fun _ : Unit => [a]) (fun _ : Unit => [b]) [a] [b] :=
  ofElementary (.node ())

/-- A strand ends at a coupon: the strand below a coupon and the strand above it are two
components. -/
theorem numComponents_couponDiagram (a b : TangleEnd I) :
    (couponDiagram a b).numComponents = 2 := by
  refine numComponents_eq (fun x => x.1) (fun i => ⟨i, ?_⟩) ?_ (fun i => rfl) ?_
  · exact match i with
      | 0 => (0 : Fin 1)
      | 1 => (0 : Fin 1)
  · intro x y h
    rcases joined_singleton_iff.1 h with ⟨c, hc, -⟩ | ⟨c, hc, -⟩ | ⟨_, _, _, hc, -⟩ <;>
      exact nomatch hc
  · rintro ⟨k, i⟩
    fin_cases k
    all_goals
      change Fin 1 at i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rfl

end Published3.SlicedTangle.ComponentsSanity
