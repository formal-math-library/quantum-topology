/-
Tests for the reflection of a tangle diagram.
-/
import Canon.Published2.ConwayTangle.QuarterTurn
import Canon.Published2.ConwayTangle.Reflection

/-!
# Tests for the reflection of a tangle diagram

* The reflection exchanges the two tangles without crossings, and makes a row of two crossings
  into a column of two crossings of the same kind.
* Reflecting twice changes nothing, and neither does a quarter turn after and before a reflection.
-/

namespace Published2.ConwayTangle.ReflectionSanity

open Diagram TangleB TangleB.PD

/-- Two tangle diagrams with the same crossings are equal if their arcs, their strands in front and
the numbers of their free circles are. -/
theorem tangle_ext {n : ℕ}
    {e e' : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)}
    {h₁ h₁' h₂ h₂' o o' l l' p p'} (he : ∀ d, e d = e' d) (ho : ∀ c, o c = o' c) (hl : l = l') :
    (⟨n, e, h₁, h₂, o, l, p⟩ : PD 2 2) = ⟨n, e', h₁', h₂', o', l', p'⟩ := by
  obtain rfl := funext he
  obtain rfl := funext ho
  subst hl
  rfl

/-! ### Examples -/

/-- The reflection exchanges the two tangles without crossings. -/
theorem reflect_zeroTangle : reflect zeroTangle = inftyTangle ∧
    reflect inftyTangle = zeroTangle := by
  constructor <;> refine tangle_ext ?_ (fun c => c.elim0) rfl <;> rintro (⟨c, -⟩ | k | k) <;>
    first | exact c.elim0 | (fin_cases k <;> rfl)

/-- A crossing stays a crossing of the same kind. -/
theorem reflect_one :
    (∀ d : (Fin 1 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2),
      Sum.map (Prod.map Fin.val id) id ((reflect (rationalTangle [1])).edge
        (Sum.map (Prod.map (Fin.cast (by decide)) id) id d)) =
      Sum.map (Prod.map Fin.val id) id ((rationalTangle [1]).edge
        (Sum.map (Prod.map (Fin.cast (by decide)) id) id d))) ∧
    ∀ i : ZMod 4, (reflect (rationalTangle [1])).isOver (⟨0, by decide⟩, i) =
      (rationalTangle [1]).isOver (⟨0, by decide⟩, i) := by
  decide

/-- A row of two crossings becomes a column of two crossings of the same kind, which are numbered in
the opposite order. -/
theorem reflect_two :
    (∀ d : (Fin 2 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2),
      Sum.map (Prod.map Fin.val id) id ((reflect (rationalTangle [2])).edge
        (Sum.map (Prod.map (Fin.cast (by decide)) id) id d)) =
      Sum.map (Prod.map (1 - Fin.val ·) id) id ((rationalTangle [0, 2]).edge
        (Sum.map (Prod.map (Fin.cast (by decide) ∘ Fin.rev) id) id d))) ∧
    ∀ (c : Fin 2) (i : ZMod 4), (reflect (rationalTangle [2])).isOver (Fin.cast (by decide) c, i) =
      (rationalTangle [0, 2]).isOver (Fin.cast (by decide) c.rev, i) := by
  decide

/-! ### Symmetries of the square -/

/-- The exchange of the corners NE and SW, and the opposite order at each crossing. -/
def mirrorDart {n : ℕ} (d : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) :
    (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) :=
  Sum.map (Prod.map id Neg.neg) (Equiv.swap endNE endSW) d

theorem mirrorDart_mirrorDart {n : ℕ} (d : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) :
    mirrorDart (mirrorDart d) = d := by
  rcases d with ⟨c, i⟩ | p <;> simp [mirrorDart]

/-- The arcs of the reflected diagram. -/
theorem reflect_edge (T : PD 2 2) (d : T.Dart) :
    (reflect T).edge d = mirrorDart (T.edge (mirrorDart d)) := rfl

/-- Reflecting twice changes nothing. -/
theorem reflect_reflect (T : PD 2 2) : reflect (reflect T) = T := by
  refine tangle_ext (fun d => ?_) (fun _ => rfl) rfl
  exact (mirrorDart_mirrorDart (T.edge (mirrorDart (mirrorDart d)))).trans
    (congrArg T.edge (mirrorDart_mirrorDart d))

/-- The corner that follows a corner of the square counterclockwise. -/
def corner : Equiv.Perm (Fin 2 ⊕ Fin 2) where
  toFun := Sum.elim ![endSE, endNE] ![endSW, endNW]
  invFun := Sum.elim ![endNW, endSW] ![endNE, endSE]
  left_inv := by decide
  right_inv := by decide

/-- Quarter turns before and after a reflection cancel. -/
theorem quarterTurn_reflect_quarterTurn (T : PD 2 2) :
    quarterTurn (reflect (quarterTurn T)) = reflect T := by
  have h : ∀ p, corner (Equiv.swap endNE endSW (corner p)) = Equiv.swap endNE endSW p := by decide
  have h' : ∀ p, corner.symm (Equiv.swap endNE endSW (corner.symm p)) =
      Equiv.swap endNE endSW p := by decide
  have h1 : ∀ d : T.Dart, Sum.map id corner (mirrorDart (Sum.map id corner d)) = mirrorDart d := by
    rintro (x | p)
    · rfl
    · exact congrArg Sum.inr (h p)
  have h2 : ∀ d : T.Dart, Sum.map id corner.symm (mirrorDart (Sum.map id corner.symm d)) =
      mirrorDart d := by
    rintro (x | p)
    · rfl
    · exact congrArg Sum.inr (h' p)
  exact tangle_ext (fun d => (h1 _).trans (congrArg (fun x => mirrorDart (T.edge x)) (h2 d)))
    (fun _ => rfl) rfl

end Published2.ConwayTangle.ReflectionSanity
