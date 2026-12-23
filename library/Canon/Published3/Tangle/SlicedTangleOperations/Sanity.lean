/-
Tests for the operations on sliced diagrams of coloured tangles.
-/
import Canon.Diagram.RegularIsotopy.Sanity
import Canon.Published3.Tangle.SlicedTangleOperations
import Canon.Published3.Tangle.UnorientedFramedTangle

/-!
# Tests for the operations on sliced diagrams

* A braid, a curl and two cups side by side, put together from elementary tangles.
* Stacking is associative, and vertical strands are neutral for it.
* Strands beside a diagram respect stacking, and they are tensor products with vertical strands.
* The tensor product is associative.  Its convention, the second diagram above the first one, is
  harmless: the other order gives a diagram that differs by a planar isotopy.
* The elementary tangles generate all diagrams.  Two strands cross in exactly two elementary
  tangles.  One vertical strand is elementary; two vertical strands and a crossing beside a further
  strand are not.
* Without colours and directions the diagrams are those of unoriented tangles, stacked alike.
-/

namespace Published3.SlicedTangleOperationsSanity

open Diagram.Layered Diagram.Layered.RegularIsotopySanity

universe u v

/-- The braid of three strands in which the first strand passes over the two others. -/
theorem word_braid :
    (((SlicedTangle.ofElementary (bot := Empty.elim) (top := Empty.elim)
      (.cross (1, true) (2, true) true)).whiskerRight [(3, true)]).comp
        ((SlicedTangle.ofElementary (.cross (1, true) (3, true) true)).whiskerLeft [(2, true)])).1 =
      [([], .cross (1, true) (2, true) true, [(3, true)]),
        ([(2, true)], .cross (1, true) (3, true) true, [])] :=
  rfl

/-- A strand with a curl, put together from a cup, a crossing and a cap: the strand runs upwards,
crosses the left leg of the cup, and the cap closes the other leg. -/
theorem word_curl :
    (((SlicedTangle.ofElementary (bot := Empty.elim) (top := Empty.elim)
      (.cup ((), true))).whiskerLeft [((), true)]).comp
        (((SlicedTangle.ofElementary (.cross ((), true) ((), true) true)).whiskerRight
          [((), false)]).comp
            ((SlicedTangle.ofElementary (.cap ((), false))).whiskerLeft [((), true)]))).1 =
      [([((), true)], .cup ((), true), []), ([], .cross ((), true) ((), true) true, [((), false)]),
        ([((), true)], .cap ((), false), [])] :=
  rfl

/-- In the tensor product of two cups the second one stands on the right of the first one and above
it. -/
theorem word_tensor :
    ((SlicedTangle.ofElementary (bot := Empty.elim) (top := Empty.elim) (.cup (1, true))).tensor
      (SlicedTangle.ofElementary (.cup (2, true)))).1 =
        [([], .cup (1, true), []), ([(1, true), (1, false)], .cup (2, true), [])] :=
  rfl

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}
  {s t s' t' : List (TangleEnd I)}

/-- Vertical strands below a diagram do not change it. -/
theorem id_comp (T : SlicedTangle bot top s t) : (SlicedTangle.id s).comp T = T :=
  rfl

/-- Vertical strands above a diagram do not change it. -/
theorem comp_id (T : SlicedTangle bot top s t) : T.comp (SlicedTangle.id t) = T :=
  Subtype.ext (List.append_nil _)

/-- Stacking is associative. -/
theorem comp_assoc {a b c d : List (TangleEnd I)} (T : SlicedTangle bot top a b)
    (T' : SlicedTangle bot top b c) (T'' : SlicedTangle bot top c d) :
    (T.comp T').comp T'' = T.comp (T'.comp T'') :=
  Subtype.ext (List.append_assoc _ _ _)

/-- Strands on the left of a diagram respect stacking. -/
theorem whiskerLeft_comp {a b c : List (TangleEnd I)} (p : List (TangleEnd I))
    (T : SlicedTangle bot top a b) (T' : SlicedTangle bot top b c) :
    (T.comp T').whiskerLeft p = (T.whiskerLeft p).comp (T'.whiskerLeft p) :=
  Subtype.ext List.map_append

/-- Strands on the right of a diagram respect stacking. -/
theorem whiskerRight_comp {a b c : List (TangleEnd I)} (q : List (TangleEnd I))
    (T : SlicedTangle bot top a b) (T' : SlicedTangle bot top b c) :
    (T.comp T').whiskerRight q = (T.whiskerRight q).comp (T'.whiskerRight q) :=
  Subtype.ext List.map_append

/-- Strands on the left of a diagram are a tensor product with vertical strands. -/
theorem id_tensor (p : List (TangleEnd I)) (T : SlicedTangle bot top s t) :
    (SlicedTangle.id p).tensor T = T.whiskerLeft p :=
  rfl

/-- Strands on the right of a diagram are a tensor product with vertical strands. -/
theorem tensor_id (T : SlicedTangle bot top s t) (q : List (TangleEnd I)) :
    T.tensor (SlicedTangle.id q) = T.whiskerRight q :=
  Subtype.ext (List.append_nil _)

/-- **The elementary tangles generate all diagrams**: a property of diagrams holds for all of them
if vertical strands have it and if it is kept when an elementary tangle between vertical strands is
put below a diagram. -/
theorem generated (P : ∀ {s t : List (TangleEnd I)}, SlicedTangle bot top s t → Prop)
    (hid : ∀ s, P (SlicedTangle.id s))
    (hcomp : ∀ (p q : List (TangleEnd I)) (g : ElementaryTangle I K) (t : List (TangleEnd I))
      (T : SlicedTangle bot top (p ++ ElementaryTangle.top top g ++ q) t), P T →
        P ((((SlicedTangle.ofElementary g).whiskerLeft p).whiskerRight q).comp T))
    (T : SlicedTangle bot top s t) : P T := by
  obtain ⟨w, h⟩ := T
  induction w generalizing s with
  | nil => obtain rfl : s = t := h; exact hid s
  | cons l w ih =>
    obtain ⟨rfl, h⟩ := h
    have e : (((SlicedTangle.ofElementary l.2.1).whiskerLeft l.1).whiskerRight l.2.2).comp
        (⟨w, h⟩ : SlicedTangle bot top (l.top top) t) = ⟨l :: w, rfl, h⟩ :=
      Subtype.ext (by simp [SlicedTangle.comp, SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight,
        SlicedTangle.ofElementary, Layer.whisker])
    exact e ▸ hcomp l.1 l.2.2 l.2.1 t ⟨w, h⟩ (ih h)

/-- There are two elementary tangles in which two strands exchange their places. -/
theorem card_isElementary {I : Type} (a b : TangleEnd I) :
    Nat.card {T : SlicedTangle (K := Empty) Empty.elim Empty.elim [a, b] [b, a] //
      T.IsElementary} = 2 := by
  have hb : Function.Bijective fun over : Bool =>
      (⟨SlicedTangle.ofElementary (.cross a b over), .inr ⟨_, rfl⟩⟩ :
        {T : SlicedTangle (K := Empty) Empty.elim Empty.elim [a, b] [b, a] // T.IsElementary}) := by
    refine ⟨fun x y h => ?_, ?_⟩
    · simpa [SlicedTangle.ofElementary, Piece.cross] using
        congrArg (fun T => T.1.1.map fun l => l.2.1) h
    · rintro ⟨⟨w, h⟩, ⟨-, hw⟩ | ⟨g, hw⟩⟩
      · simp at hw
      obtain rfl : w = [([], g, [])] := hw
      obtain g | x | x | ⟨x, y, over⟩ := g
      · exact g.elim
      all_goals simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod] at h
      obtain ⟨⟨rfl, rfl⟩, -⟩ := h
      exact ⟨over, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_eq_fintype_card, Fintype.card_bool]

/-- One vertical strand is elementary, two are not, and neither is a crossing with a further strand
on its right. -/
theorem isElementary_id (a b c : TangleEnd I) :
    (SlicedTangle.id [a] : SlicedTangle bot top [a] [a]).IsElementary ∧
      ¬ (SlicedTangle.id [a, b] : SlicedTangle bot top [a, b] [a, b]).IsElementary ∧
      ¬ ((SlicedTangle.ofElementary (bot := bot) (top := top)
        (.cross a b true)).whiskerRight [c]).IsElementary := by
  refine ⟨.inl ⟨rfl, rfl⟩, ?_, ?_⟩ <;> rintro (⟨h, h'⟩ | ⟨g, h⟩) <;>
    simp_all [SlicedTangle.ofElementary, SlicedTangle.whiskerRight, SlicedTangle.id, Layer.whisker]

/-- The row of the simple tangle `l` without colours and directions. -/
def forgetRow (l : SimpleTangle I Empty) : List Diagram.Elementary :=
  Diagram.Sliced.pad l.1.length l.2.2.length [match l.2.1 with
    | .inl k => k.elim
    | .inr (.inl _) => .max
    | .inr (.inr (.inl _)) => .min
    | .inr (.inr (.inr (_, _, over))) => if over then .crossPos else .crossNeg]

/-- Without colours and directions, diagrams become sliced diagrams of unoriented tangles, and
stacking becomes their stacking. -/
theorem exists_forget : ∃ forget : ∀ s t : List (TangleEnd I),
      SlicedTangle (K := Empty) Empty.elim Empty.elim s t →
        UnorientedSlicedTangle s.length t.length,
    (∀ s t T, (forget s t T).1 = (T.1.map forgetRow).reverse) ∧
      ∀ r s t (T : SlicedTangle (K := Empty) Empty.elim Empty.elim r s) T',
        forget r t (T.comp T') = (forget r s T).comp (forget s t T') := by
  have h (w : List (SimpleTangle I Empty)) (s t : List (TangleEnd I))
      (hw : IsPath TangleEnd.flip Empty.elim Empty.elim s w t) :
      Diagram.IsSliced (w.map forgetRow).reverse s.length t.length := by
    induction w generalizing s with
    | nil => exact congrArg List.length hw
    | cons l w ih =>
      obtain ⟨rfl, hw⟩ := hw
      rw [List.map_cons, List.reverse_cons]
      refine Diagram.Sliced.isSliced_stack (ih _ hw) ?_
      obtain ⟨p, k | a | a | ⟨a, b, _ | _⟩, q⟩ := l
      · exact k.elim
      all_goals
        have he : ∀ b, Diagram.Elementary.id.ends b = 1 ∧ Diagram.Elementary.crossPos.ends b = 2 ∧
          Diagram.Elementary.crossNeg.ends b = 2 ∧ Diagram.Elementary.max.ends b = (!b).toNat * 2 ∧
            Diagram.Elementary.min.ends b = b.toNat * 2 := by decide
        simp [forgetRow, Diagram.IsSliced, Diagram.Sliced.pad, Diagram.simpleEnds, Layer.dom,
          Layer.cod, Piece.dom, Piece.cod, he]
        omega
  exact ⟨fun s t T => ⟨_, h T.1 s t T.2⟩, fun _ _ _ => rfl, fun r s t T T' => Subtype.ext (by
    simp [SlicedTangle.comp, UnorientedSlicedTangle.comp])⟩

/-- Changing `A` to `B` is a regular isotopy. -/
def Changes (bot top : K → List (TangleEnd I)) (u v : List (TangleEnd I))
    (A B : List (SimpleTangle I K)) : Prop :=
  ∀ h : IsPath TangleEnd.flip bot top u A v, ∃ h' : IsPath TangleEnd.flip bot top u B v,
    RegularIsotopic ⟨A, h⟩ ⟨B, h'⟩

/-- No change is a regular isotopy. -/
theorem Changes.refl (u v : List (TangleEnd I)) (A : List (SimpleTangle I K)) :
    Changes bot top u v A A :=
  fun h => ⟨h, .refl _⟩

/-- Two changes one after the other. -/
theorem Changes.trans {u v : List (TangleEnd I)} {A B C : List (SimpleTangle I K)}
    (h : Changes bot top u v A B) (h' : Changes bot top u v B C) : Changes bot top u v A C :=
  fun hA => by
    obtain ⟨hB, h1⟩ := h hA
    obtain ⟨hC, h2⟩ := h' hB
    exact ⟨hC, h1.trans _ _ _ h2⟩

/-- Two simple tangles side by side -/
theorem changes_layer (u v : List (TangleEnd I)) (l l' : SimpleTangle I K)
    (A B : List (SimpleTangle I K)) :
    Changes bot top u v
      (A ++ l.whisker [] (l'.bottom bot) :: l'.whisker (l.top top) [] :: B)
      (A ++ l'.whisker (l.bottom bot) [] :: l.whisker [] (l'.top top) :: B) := by
  obtain ⟨p, g, q⟩ := l
  obtain ⟨p', g', q'⟩ := l'
  have h := fun hA => exists_regularIsotopic_of_move TangleEnd.flip bot top
    (Or.inl ⟨g, g', q ++ p', rfl, rfl⟩) A B p q' (u := u) (v := v) hA
  change Changes _ _ _ _ _ _ at h
  simpa [Layer.whisker, SimpleTangle.bottom, SimpleTangle.top, ElementaryTangle.bottom,
    ElementaryTangle.top] using h

/-- A simple tangle passes a diagram on its right. -/
theorem changes_right (u v : List (TangleEnd I)) (l : SimpleTangle I K)
    {w' : List (SimpleTangle I K)} (h : IsPath TangleEnd.flip bot top s' w' t')
    (A B : List (SimpleTangle I K)) :
    Changes bot top u v (A ++ l.whisker [] s' :: (w'.map (Layer.whisker (l.top top) []) ++ B))
      (A ++ (w'.map (Layer.whisker (l.bottom bot) []) ++ l.whisker [] t' :: B)) := by
  induction w' generalizing s' A with
  | nil => obtain rfl : s' = t' := h; exact .refl _ _ _
  | cons l' w' ih =>
    obtain ⟨rfl, h⟩ := h
    refine (changes_layer u v l l' A (w'.map (Layer.whisker (l.top top) []) ++ B)).trans ?_
    simpa using ih (s' := l'.top top) h (A ++ [l'.whisker (l.bottom bot) []])

/-- Two diagrams side by side pass each other. -/
theorem changes_beside (u v : List (TangleEnd I)) {w w' : List (SimpleTangle I K)}
    (h : IsPath TangleEnd.flip bot top s w t) (h' : IsPath TangleEnd.flip bot top s' w' t')
    (A : List (SimpleTangle I K)) :
    Changes bot top u v (A ++ (w.map (Layer.whisker [] s') ++ w'.map (Layer.whisker t [])))
      (A ++ (w'.map (Layer.whisker s []) ++ w.map (Layer.whisker [] t'))) := by
  induction w generalizing s A with
  | nil => obtain rfl : s = t := h; simpa using .refl _ _ _
  | cons l w ih =>
    obtain ⟨rfl, h⟩ := h
    refine Changes.trans ?_ (changes_right u v l h' A (w.map (Layer.whisker [] t')))
    simpa using ih (s := l.top top) h (A ++ [l.whisker [] s'])

/-- **The order in a tensor product does not matter**: drawing the events of the second diagram
below those of the first one gives a diagram that differs by a planar isotopy. -/
theorem regularIsotopic_tensor (T : SlicedTangle bot top s t) (T' : SlicedTangle bot top s' t') :
    RegularIsotopic (T.tensor T') ((T'.whiskerLeft s).comp (T.whiskerRight t')) :=
  (changes_beside _ _ T.2 T'.2 [] (T.tensor T').2).2

end Published3.SlicedTangleOperationsSanity
