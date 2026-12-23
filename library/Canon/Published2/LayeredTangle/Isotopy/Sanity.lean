/-
Tests for isotopy of tangle diagrams in layered form.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Tangle
import Canon.Diagram.RegularIsotopy.Sanity
import Canon.Published2.LayeredTangle.Isotopy
import Canon.Published3.Tangle.SlicedIsotopy

/-!
# Tests for isotopy of layered tangle diagrams

* Isotopy is an equivalence relation, kept when diagrams are composed and put side by side.
* Curls can be taken away from either side of a strand and at a turning point, so diagrams of
  isotopic framed tangles are isotopic.
* With the two directions as labels, isotopy is `CautisKamnitzer.TangleDiagram.Isotopic`.
* The moves for directed strands hold: two strands in opposite directions that cross twice can be
  separated, and a crossing may be turned upside down over either side.
* Values: strands of different colours have a linking number, counted in crossings.  So a crossing
  is not isotopic to the opposite crossing and the Hopf link is not isotopic to two circles.
-/

namespace Published2.LayeredTangle.IsotopySanity

open Diagram.Layered Diagram.Layered.Piece Diagram.Layered.RegularIsotopySanity

universe u

variable {Λ : Type u} {τ : Λ → Λ} {u v : List Λ}

/-- Isotopy is an equivalence relation. -/
theorem equivalence_isIsotopic (τ : Λ → Λ) (u v : List Λ) :
    Equivalence (IsIsotopic (τ := τ) (u := u) (v := v)) :=
  Relation.EqvGen.is_equivalence _

/-- Regular isotopy is an isotopy. -/
theorem isIsotopic_of_regularIsotopic
    {D D' : {ls : List (Layer Λ PEmpty.{1}) // IsPath τ PEmpty.elim PEmpty.elim u ls v}}
    (h : RegularIsotopic D D') : IsIsotopic D D' :=
  Relation.EqvGen.mono (fun _ _ => Or.inl) _ _ h

/-- A move may be made beside further strands and between further layers. -/
theorem turaevMove_context {L L' : List (Layer Λ PEmpty.{1})} (h : TuraevMove τ L L')
    (B C : List (Layer Λ PEmpty.{1})) (p q : List Λ) :
    TuraevMove τ (B ++ L.map (Layer.whisker p q) ++ C) (B ++ L'.map (Layer.whisker p q) ++ C) := by
  have key : ∀ (B' C' M : List (Layer Λ PEmpty.{1})) (p' q' : List Λ),
      B ++ (B' ++ M.map (Layer.whisker p' q') ++ C').map (Layer.whisker p q) ++ C =
        (B ++ B'.map (Layer.whisker p q)) ++ M.map (Layer.whisker (p ++ p') (q' ++ q)) ++
          (C'.map (Layer.whisker p q) ++ C) := fun B' C' M p' q' => by
    simp [Layer.whisker, Function.comp_def]
  rcases h with ⟨B', C', M, M', p', q', hm, rfl, rfl⟩ | ⟨B', C', M, M', p', q', hm, rfl, rfl⟩
  · exact Or.inl ⟨_, _, M, M', _, _, hm, key .., key ..⟩
  · exact Or.inr ⟨_, _, M, M', _, _, hm, key .., key ..⟩

/-- `L` and `L'` are isotopic diagrams from `s` to `t`. -/
def Isotopic (τ : Λ → Λ) (s : List Λ) (L L' : List (Layer Λ PEmpty.{1})) (t : List Λ) : Prop :=
  ∃ (h : IsPath τ PEmpty.elim PEmpty.elim s L t) (h' : IsPath τ PEmpty.elim PEmpty.elim s L' t),
    IsIsotopic ⟨L, h⟩ ⟨L', h'⟩

theorem Isotopic.symm {L L' : List (Layer Λ PEmpty.{1})} (h : Isotopic τ u L L' v) :
    Isotopic τ u L' L v :=
  ⟨h.2.1, h.1, Relation.EqvGen.symm _ _ h.2.2⟩

theorem Isotopic.trans {L L' L'' : List (Layer Λ PEmpty.{1})} (h : Isotopic τ u L L' v)
    (h' : Isotopic τ u L' L'' v) : Isotopic τ u L L'' v :=
  ⟨h.1, h'.2.1, Relation.EqvGen.trans _ _ _ h.2.2 h'.2.2⟩

/-- **Composition and juxtaposition.**  Isotopic diagrams stay isotopic beside further strands and
between further layers. -/
theorem Isotopic.context {s t : List Λ} {L L' : List (Layer Λ PEmpty.{1})}
    (h : Isotopic τ s L L' t) {B C : List (Layer Λ PEmpty.{1})} {p q : List Λ}
    (hB : IsPath τ PEmpty.elim PEmpty.elim u B (p ++ s ++ q))
    (hC : IsPath τ PEmpty.elim PEmpty.elim (p ++ t ++ q) C v) :
    Isotopic τ u (B ++ L.map (Layer.whisker p q) ++ C)
      (B ++ L'.map (Layer.whisker p q) ++ C) v := by
  have hp : ∀ M : List (Layer Λ PEmpty.{1}), IsPath τ PEmpty.elim PEmpty.elim s M t →
      IsPath τ PEmpty.elim PEmpty.elim u (B ++ M.map (Layer.whisker p q) ++ C) v := fun M hM =>
    (isPath_append τ _ _).2 ⟨_, (isPath_append τ _ _).2
      ⟨_, hB, isPath_map_whisker τ _ _ p q hM⟩, hC⟩
  obtain ⟨h1, h2, r⟩ := h
  refine ⟨hp _ h1, hp _ h2, ?_⟩
  have key : ∀ {D D' : {ls : List (Layer Λ PEmpty.{1}) // IsPath τ PEmpty.elim PEmpty.elim s ls t}},
      IsIsotopic D D' →
        IsIsotopic (τ := τ) (u := u) (v := v) ⟨_, hp D.1 D.2⟩ ⟨_, hp D'.1 D'.2⟩ := by
    intro D D' r
    induction r with
    | rel D D' h => exact Relation.EqvGen.rel _ _ (turaevMove_context h B C p q)
    | refl D => exact Relation.EqvGen.refl _
    | symm D D' _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans D D' D'' _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
  exact key r

/-- A local move of regular isotopy. -/
theorem isotopic_of_move {M M' : List (Layer Λ PEmpty.{1})}
    (hm : Move τ PEmpty.elim PEmpty.elim M M') (h : IsPath τ PEmpty.elim PEmpty.elim u M v)
    (h' : IsPath τ PEmpty.elim PEmpty.elim u M' v) : Isotopic τ u M M' v :=
  ⟨h, h', isIsotopic_of_regularIsotopic (regularIsotopic_of_move τ _ _ hm h h')⟩

/-- A curl on the right of a strand can be taken away. -/
theorem isotopic_kink (hτ : ∀ x, τ (τ x) = x) (x : Λ) (over : Bool) :
    Isotopic τ [x] [([x], cup x, []), ([], cross x x over, [τ x]), ([x], cap (τ x), [])] [] [x] :=
  ⟨by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross, hτ], rfl,
    Relation.EqvGen.rel _ _ (Or.inr ⟨[], [], _, _, [], [], ⟨x, over, rfl, rfl⟩,
      by simp [Layer.whisker], rfl⟩)⟩

/-- Property.  Both sides of the first Reidemeister move are diagrams of one strand. -/
theorem exists_isPath_of_kinkMove (hτ : ∀ x, τ (τ x) = x) {M M' : List (Layer Λ PEmpty.{1})}
    (h : KinkMove τ M M') : ∃ x, IsPath τ PEmpty.elim PEmpty.elim [x] M [x] ∧
      IsPath τ PEmpty.elim PEmpty.elim [x] M' [x] := by
  obtain ⟨x, over, rfl, rfl⟩ := h
  exact ⟨x, (isotopic_kink hτ x over).1, rfl⟩

/-- Property.  The first Reidemeister move takes away one crossing, so it changes the writhe by
one. -/
theorem writhe_of_kinkMove {M M' : List (Layer Λ PEmpty.{1})} (h : KinkMove τ M M') (o : Λ → Bool) :
    |writhe o M - writhe o M'| = 1 ∧ crossParity M = crossParity M' + 1 := by
  obtain ⟨x, over, rfl, rfl⟩ := h
  cases over <;> simp [writhe, crossParity, total, cup, cap, cross]

/-- Property.  Either crossing of the curl is allowed. -/
theorem kinkMove_iff {M M' : List (Layer Λ PEmpty.{1})} : KinkMove τ M M' ↔ ∃ x,
    (M = [([x], cup x, []), ([], cross x x true, [τ x]), ([x], cap (τ x), [])] ∨
      M = [([x], cup x, []), ([], cross x x false, [τ x]), ([x], cap (τ x), [])]) ∧ M' = [] :=
  ⟨fun ⟨x, o, h, h'⟩ => ⟨x, by cases o <;> simp [h], h'⟩, fun ⟨x, h, h'⟩ =>
    h.elim (fun h => ⟨x, _, h, h'⟩) fun h => ⟨x, _, h, h'⟩⟩

/-- A curl at a cap can be taken away. -/
theorem isotopic_kinked_cap (hτ : ∀ x, τ (τ x) = x) (x : Λ) (over : Bool) :
    Isotopic τ [τ x, x] [([], cross (τ x) x over, []), ([], cap (τ x), [])]
      [([], cap x, [])] [] := by
  -- a curl on the right of `x` is a curl at a cap
  have h1 : Isotopic τ [x]
      [([], cup x, [x]), ([x], cross (τ x) x over, []), ([x], cap (τ x), [])] [] [x] := by
    have h := (isotopic_of_move (τ := τ) (u := [x]) (v := [x, x, τ x])
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, x, !over, rfl, rfl⟩)))))
      (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cross])
      (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cross])).symm
    have h' := h.context (u := [x]) (v := [x]) (B := []) (C := [([x], cap (τ x), [])]) (p := [])
      (q := []) rfl (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap, hτ])
    simpa [Layer.whisker] using h'.trans (by simpa [Layer.whisker] using isotopic_kink hτ x (!over))
  -- beside `τ x`, and closed by a cap
  have h2 := h1.context (u := [τ x, x]) (v := []) (B := []) (C := [([], cap x, [])]) (p := [τ x])
    (q := []) rfl (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap])
  -- the last cap goes below the other one, the crossing and the cup
  have h3 := (isotopic_of_move (τ := τ) (u := [τ x, x, x, τ x]) (v := [])
    (Or.inl ⟨cap x, cap (τ x), [], rfl, rfl⟩)
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap, hτ])
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap, hτ])).context (u := [τ x, x])
    (v := []) (B := [([τ x], cup x, [x]), ([τ x, x], cross (τ x) x over, [])]) (C := []) (p := [])
    (q := []) (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cross]) rfl
  have h4 := (isotopic_of_move (τ := τ) (u := [τ x, x, τ x, x]) (v := [x, τ x])
    (Or.inl ⟨cap x, cross (τ x) x over, [], rfl, rfl⟩)
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap, cross])
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap, cross])).context
    (u := [τ x, x]) (v := []) (B := [([τ x], cup x, [x])]) (C := [([], cap (τ x), [])]) (p := [])
    (q := []) (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup])
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap, hτ])
  have h5 := (isotopic_of_move (τ := τ) (u := [τ x]) (v := [τ x])
    (Or.inr (Or.inr (Or.inl ⟨x, rfl, rfl⟩)))
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap]) rfl).context
    (u := [τ x, x]) (v := []) (B := []) (C := [([], cross (τ x) x over, []), ([], cap (τ x), [])])
    (p := []) (q := [x]) rfl
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap, cross, hτ])
  simp only [Layer.whisker, List.map_cons, List.map_nil, List.nil_append, List.append_nil,
    List.cons_append, Piece.dom, Piece.cod, cap, cross, hτ] at h2 h3 h4 h5 ⊢
  exact (h5.symm.trans (h4.trans (h3.trans h2)))

/-- A curl on the left of a strand can be taken away. -/
theorem isotopic_left_kink (hτ : ∀ x, τ (τ x) = x) (x : Λ) (over : Bool) :
    Isotopic τ [x]
      [([], cup (τ x), [x]), ([τ x], cross x x over, []), ([], cap x, [x])] [] [x] := by
  -- the crossing is pushed through the cup, where it crosses the two legs of the cap
  have h1 := (isotopic_of_move (τ := τ) (u := [x]) (v := [τ x, x, x])
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, τ x, !over, rfl, rfl⟩)))))
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cross, hτ])
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cross, hτ])).symm.context
    (u := [x]) (v := [x]) (B := []) (C := [([], cap x, [x])]) (p := []) (q := []) rfl
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap])
  have h2 := (isotopic_kinked_cap hτ (τ x) (!over)).context (u := [x]) (v := [x])
    (B := [([x], cup (τ x), [])]) (C := []) (p := []) (q := [x])
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, hτ]) rfl
  have h3 := isotopic_of_move (τ := τ) (u := [x]) (v := [x])
    (Or.inr (Or.inr (Or.inl ⟨τ x, rfl, rfl⟩)))
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, hτ]) rfl
  simp only [Layer.whisker, List.map_cons, List.map_nil, List.nil_append, List.append_nil,
    List.cons_append, hτ, Bool.not_not] at h1 h2 h3 ⊢
  exact h1.trans (h2.trans h3)

/-- Isotopic diagrams `M` and `M'` of one strand may replace each other inside a diagram. -/
theorem isIsotopic_of_replace {x : Λ} {B C M M' : List (Layer Λ PEmpty.{1})} {p q : List Λ}
    (h : Isotopic τ [x] M M' [x]) (hM : M ≠ [])
    {D D' : {ls : List (Layer Λ PEmpty.{1}) // IsPath τ PEmpty.elim PEmpty.elim u ls v}}
    (hD : D.1 = B ++ M.map (Layer.whisker p q) ++ C)
    (hD' : D'.1 = B ++ M'.map (Layer.whisker p q) ++ C) : IsIsotopic D D' := by
  obtain ⟨ls, hls⟩ := D
  obtain ⟨ls', hls'⟩ := D'
  dsimp only at hD hD'
  subst hD hD'
  obtain ⟨b, hb, hC⟩ := (isPath_append τ _ _).1 hls
  obtain ⟨a, hB, ha⟩ := (isPath_append τ _ _).1 hb
  obtain ⟨l, M, rfl⟩ := List.exists_cons_of_ne_nil hM
  have hp := isPath_map_whisker τ _ _ p q h.1
  obtain rfl : a = p ++ [x] ++ q := ha.1.trans hp.1.symm
  obtain rfl : b = p ++ [x] ++ q := isPath_unique τ _ _ ha hp
  exact (h.context hB hC).2.2

/-- **Forgetting the framing.**  Diagrams of isotopic framed tangles are isotopic. -/
theorem isIsotopic_of_locallyEquivalent {I : Type u} {s t : List (Published3.TangleEnd I)}
    {T T' : Published3.SlicedTangle PEmpty.elim PEmpty.elim s t}
    (h : Published3.SlicedTangle.LocallyEquivalent
      (Published3.FramedMove (K := PEmpty.{1}) PEmpty.elim PEmpty.elim) T T') :
    IsIsotopic (τ := Published3.TangleEnd.flip) T T' := by
  have hτ : ∀ x : Published3.TangleEnd I, x.flip.flip = x := fun x => by
    simp [Published3.TangleEnd.flip]
  induction h with
  | rel T T' h =>
    obtain ⟨B, C, M, M', p, q, ⟨h, -⟩ | ⟨x, o, rfl, rfl⟩, hT, hT'⟩ := h
    · exact .rel _ _ (Or.inl ⟨B, C, M, M', p, q, h, hT, hT'⟩)
    · exact isIsotopic_of_replace ((isotopic_kink hτ x o).trans (isotopic_left_kink hτ x o).symm)
        (by simp) hT hT'
  | refl T => exact .refl _
  | symm T T' _ ih => exact .symm _ _ ih
  | trans T T' T'' _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- **Directed tangles.**  With the two directions as labels, isotopy is the isotopy of oriented
tangle diagrams. -/
theorem isIsotopic_iff_isotopic {u v : List Bool} {D D' : CautisKamnitzer.TangleDiagram u v} :
    IsIsotopic (τ := Bool.not) D D' ↔ D.Isotopic D' := by
  constructor <;> intro h
  · refine Relation.EqvGen.mono (fun D D' h => ?_) _ _ h
    obtain h | ⟨B, C, M, M', p, q, ⟨x, o, rfl, rfl⟩, hD, hD'⟩ := h
    · exact Or.inl h
    · exact Or.inr ⟨B, C, _, p, q, ⟨x, o, Or.inl rfl⟩, hD, by simpa using hD'⟩
  · induction h with
    | rel D D' h =>
      obtain h | ⟨B, C, M, p, q, ⟨x, o, rfl | rfl⟩, hD, hD'⟩ := h
      · exact .rel _ _ (Or.inl h)
      · exact isIsotopic_of_replace (isotopic_kink Bool.not_not x o) (by simp) hD (by simpa)
      · exact isIsotopic_of_replace (isotopic_left_kink Bool.not_not x o) (by simp) hD (by simpa)
    | refl D => exact .refl _
    | symm D D' _ ih => exact .symm _ _ ih
    | trans D D' D'' _ _ ih ih' => exact .trans _ _ _ ih ih'

/-! ### Strands in opposite directions -/

/-- A crossing of upward strands whose strand `b` is turned round on either side, by a cup and a cap
on the left, is the crossing with the downward strand. -/
theorem isotopic_turn_left (hτ : ∀ x, τ (τ x) = x) (a b : Λ) (over : Bool) :
    Isotopic τ [a, τ b] [([], cup (τ b), [a, τ b]), ([τ b], cross b a over, [τ b]),
      ([τ b, a], cap (τ b), [])] [([], cross a (τ b) (!over), [])] [τ b, a] := by
  have h1 := (isotopic_of_move (τ := τ) (u := [a]) (v := [τ b, a, b])
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, τ b, !over, rfl, rfl⟩)))))
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cross, hτ])
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cross, hτ])).symm.context
    (u := [a, τ b]) (v := [τ b, a]) (B := []) (C := [([τ b, a], cap (τ b), [])]) (p := [])
    (q := [τ b]) rfl (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap, hτ])
  have h2 := (isotopic_of_move (τ := τ) (u := [a, τ b, b, τ b]) (v := [τ b, a])
    (Or.inl ⟨cross a (τ b) (!over), cap (τ b), [], rfl, rfl⟩)
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap, cross, hτ])
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap, cross, hτ])).context
    (u := [a, τ b]) (v := [τ b, a]) (B := [([a], cup (τ b), [τ b])]) (C := []) (p := [])
    (q := []) (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, hτ]) rfl
  have h3 := (isotopic_of_move (τ := τ) (u := [τ b]) (v := [τ b])
    (Or.inr (Or.inl ⟨τ b, rfl, rfl⟩))
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, hτ]) rfl).context
    (u := [a, τ b]) (v := [τ b, a]) (B := []) (C := [([], cross a (τ b) (!over), [])])
    (p := [a]) (q := []) rfl
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross])
  simp only [Layer.whisker, List.map_cons, List.map_nil, List.nil_append, List.append_nil,
    List.cons_append, Piece.dom, Piece.cod, cap, cross, hτ, Bool.not_not] at h1 h2 h3 ⊢
  exact h1.trans (h2.trans h3)

/-- A crossing of upward strands whose strand `b` is turned round on the right. -/
theorem isotopic_turn_right (a b : Λ) (over : Bool) :
    Isotopic τ [τ b, a] [([τ b, a], cup b, []), ([τ b], cross a b over, [τ b]),
      ([], cap b, [a, τ b])] [([], cross (τ b) a (!over), [])] [a, τ b] := by
  have h1 := (isotopic_of_move (τ := τ) (u := [a]) (v := [b, a, τ b])
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, over, rfl, rfl⟩)))))
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cross])
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cross])).context
    (u := [τ b, a]) (v := [a, τ b]) (B := []) (C := [([], cap b, [a, τ b])]) (p := [τ b])
    (q := []) rfl (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap])
  have h2 := (isotopic_of_move (τ := τ) (u := [τ b, b, τ b, a]) (v := [a, τ b])
    (Or.inl ⟨cap b, cross (τ b) a (!over), [], rfl, rfl⟩)
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap, cross])
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap, cross])).symm.context
    (u := [τ b, a]) (v := [a, τ b]) (B := [([τ b], cup b, [a])]) (C := []) (p := [])
    (q := []) (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup]) rfl
  have h3 := (isotopic_of_move (τ := τ) (u := [τ b]) (v := [τ b])
    (Or.inr (Or.inr (Or.inl ⟨b, rfl, rfl⟩)))
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap]) rfl).context
    (u := [τ b, a]) (v := [a, τ b]) (B := []) (C := [([], cross (τ b) a (!over), [])])
    (p := []) (q := [a]) rfl
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross])
  simp only [Layer.whisker, List.map_cons, List.map_nil, List.nil_append, List.append_nil,
    List.cons_append, Piece.dom, Piece.cod, cap, cross] at h1 h2 h3 ⊢
  exact h1.trans (h2.trans h3)

/-- **The second Reidemeister move for opposite directions.**  Two strands in opposite directions
that cross twice can be separated; their crossings are turned from crossings of upward strands. -/
theorem isotopic_opposite (hτ : ∀ x, τ (τ x) = x) (a b : Λ) (over : Bool) :
    Isotopic τ [a, τ b] [([], cup (τ b), [a, τ b]), ([τ b], cross b a over, [τ b]),
        ([τ b, a], cap (τ b), []), ([τ b, a], cup b, []), ([τ b], cross a b (!over), [τ b]),
        ([], cap b, [a, τ b])] [] [a, τ b] ∧
      Isotopic τ [τ b, a] [([τ b, a], cup b, []), ([τ b], cross a b over, [τ b]),
        ([], cap b, [a, τ b]), ([], cup (τ b), [a, τ b]), ([τ b], cross b a (!over), [τ b]),
        ([τ b, a], cap (τ b), [])] [] [τ b, a] := by
  constructor
  · have h1 := (isotopic_turn_left hτ a b over).context (u := [a, τ b]) (v := [a, τ b]) (B := [])
      (C := [([τ b, a], cup b, []), ([τ b], cross a b (!over), [τ b]), ([], cap b, [a, τ b])])
      (p := []) (q := []) rfl (isotopic_turn_right a b (!over)).1
    have h2 := (isotopic_turn_right (τ := τ) a b (!over)).context (u := [a, τ b]) (v := [a, τ b])
      (B := [([], cross a (τ b) (!over), [])]) (C := []) (p := []) (q := [])
      (isotopic_turn_left hτ a b over).2.1 rfl
    have h3 := isotopic_of_move (τ := τ) (u := [a, τ b]) (v := [a, τ b])
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, τ b, !over, rfl, rfl⟩))))))
      (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross]) rfl
    simp only [Layer.whisker, List.map_cons, List.map_nil, List.nil_append, List.append_nil,
      List.cons_append] at h1 h2 h3 ⊢
    exact h1.trans (h2.trans h3)
  · have h1 := (isotopic_turn_right (τ := τ) a b over).context (u := [τ b, a]) (v := [τ b, a])
      (B := []) (C := [([], cup (τ b), [a, τ b]), ([τ b], cross b a (!over), [τ b]),
        ([τ b, a], cap (τ b), [])]) (p := []) (q := []) rfl (isotopic_turn_left hτ a b (!over)).1
    have h2 := (isotopic_turn_left hτ a b (!over)).context (u := [τ b, a]) (v := [τ b, a])
      (B := [([], cross (τ b) a (!over), [])]) (C := []) (p := []) (q := [])
      (isotopic_turn_right a b over).2.1 rfl
    have h3 := isotopic_of_move (τ := τ) (u := [τ b, a]) (v := [τ b, a])
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨τ b, a, !over, rfl, rfl⟩))))))
      (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross]) rfl
    simp only [Layer.whisker, List.map_cons, List.map_nil, List.nil_append, List.append_nil,
      List.cons_append] at h1 h2 h3 ⊢
    exact h1.trans (h2.trans h3)

/-- **Half turns.**  A crossing of two upward strands that is turned upside down over the right side
is the same as one that is turned over the left side: a crossing of downward strands. -/
theorem isotopic_half_turn (hτ : ∀ x, τ (τ x) = x) (a b : Λ) (over : Bool) :
    Isotopic τ [τ a, τ b] [([τ a, τ b], cup a, []), ([τ a, τ b, a], cup b, [τ a]),
        ([τ a, τ b], cross a b over, [τ b, τ a]), ([τ a], cap b, [a, τ b, τ a]),
        ([], cap a, [τ b, τ a])]
      [([], cup (τ b), [τ a, τ b]), ([τ b], cup (τ a), [b, τ a, τ b]),
        ([τ b, τ a], cross a b over, [τ a, τ b]), ([τ b, τ a, b], cap (τ a), [τ b]),
        ([τ b, τ a], cap (τ b), [])] [τ b, τ a] := by
  have h1 := (isotopic_turn_right (τ := τ) a b over).context (u := [τ a, τ b]) (v := [τ b, τ a])
    (B := [([τ a, τ b], cup a, [])]) (C := [([], cap a, [τ b, τ a])]) (p := [τ a]) (q := [τ a])
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup])
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap])
  have h2 := isotopic_turn_right (τ := τ) (τ b) a (!over)
  have h3 := (isotopic_turn_left hτ b a over).context (u := [τ a, τ b]) (v := [τ b, τ a])
    (B := [([], cup (τ b), [τ a, τ b])]) (C := [([τ b, τ a], cap (τ b), [])]) (p := [τ b])
    (q := [τ b]) (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, hτ])
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap, hτ])
  have h4 := isotopic_turn_left hτ (τ a) b (!over)
  simp only [Layer.whisker, List.map_cons, List.map_nil, List.nil_append, List.append_nil,
    List.cons_append] at h1 h2 h3 h4 ⊢
  exact (h1.trans h2).trans (h3.trans h4).symm

/-! ### Linking numbers -/

/-- Isotopy keeps the sum of the weights `w` of the pieces, if the weights of a crossing and of the
crossing back cancel, the weight of a crossing does not change when it is pushed through a turning
point, and the caps, the cups and the crossings of a strand with itself have weight `0`. -/
theorem total_eq_of_isIsotopic {G : Type*} [AddCommMonoid G] (w : Piece Λ PEmpty.{1} → G)
    (h₁ : ∀ x over, w (cross x x over) = 0)
    (h₂ : ∀ x y over, w (cross x y over) + w (cross y x (!over)) = 0)
    (hs : ∀ z x over, w (cross (τ x) z (!over)) = w (cross z x over))
    (hc : ∀ x, w (cap x) = 0 ∧ w (cup x) = 0)
    {D D' : {ls : List (Layer Λ PEmpty.{1}) // IsPath τ PEmpty.elim PEmpty.elim u ls v}}
    (h : IsIsotopic D D') : total w D.1 = total w D'.1 := by
  have hn : ∀ ls : List (Layer Λ PEmpty.{1}), nodeCount ls = 0 := fun ls => by
    rw [nodeCount, total, List.sum_eq_zero]
    rintro k hk
    obtain ⟨⟨p, g, q⟩, -, rfl⟩ := List.mem_map.1 hk
    rcases g with g | g
    exacts [g.elim, rfl]
  induction h with
  | rel D D' h =>
    rcases h with h | ⟨B, C, M, M', p, q, ⟨x, o, rfl, rfl⟩, h, h'⟩
    · exact total_eq_of_step _ _ _ w h₂ hs hc h (hn _)
    · rw [h, h']
      simp [total, Layer.whisker, hc, h₁]
  | refl D => rfl
  | symm D D' _ ih => exact ih.symm
  | trans D D' D'' _ _ ih ih' => exact ih.trans ih'

/-- The signed number of the crossings of strands of different colours, `k x` being the colour and
`o x` the direction of the strand `x`: twice the linking number of the two colours in a link. -/
def linking (k o : Λ → Bool) (ls : List (Layer Λ PEmpty.{1})) : ℤ :=
  total (fun g => match g with
    | .inr (.inr (.inr (x, y, over))) =>
      if k x = k y then 0 else (if over then 1 else -1) * (if o x = o y then 1 else -1)
    | _ => 0) ls

/-- **The linking number is an invariant of isotopy.** -/
theorem linking_eq_of_isIsotopic (k o : Λ → Bool) (hk : ∀ x, k (τ x) = k x)
    (ho : ∀ x, o (τ x) = !o x)
    {D D' : {ls : List (Layer Λ PEmpty.{1}) // IsPath τ PEmpty.elim PEmpty.elim u ls v}}
    (h : IsIsotopic D D') : linking k o D.1 = linking k o D'.1 := by
  refine total_eq_of_isIsotopic _ (fun x over => ?_) (fun x y over => ?_) (fun z x over => ?_)
    (fun _ => ⟨rfl, rfl⟩) h
  · simp [cross]
  · cases over <;> by_cases e : o x = o y <;> by_cases e' : k x = k y <;>
      simp [cross, e, e', eq_comm]
  · have := ho x
    cases over <;> cases hx : o x <;> cases hz : o z <;> cases hkx : k x <;> cases hkz : k z <;>
      simp_all [cross]

/-- An upward strand of the first of two colours: labels are colours with directions. -/
abbrev red : Bool × Bool := (false, true)

/-- An upward strand of the second colour. -/
abbrev blue : Bool × Bool := (true, true)

/-- Value.  A crossing of two strands of different colours is not isotopic to the opposite
crossing. -/
theorem not_isIsotopic_cross :
    ∃ (h : IsPath (Prod.map id not) PEmpty.elim PEmpty.elim [red, blue]
        [([], cross red blue true, [])] [blue, red])
      (h' : IsPath (Prod.map id not) PEmpty.elim PEmpty.elim [red, blue]
        [([], cross red blue false, [])] [blue, red]), ¬ IsIsotopic ⟨_, h⟩ ⟨_, h'⟩ := by
  refine ⟨by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross],
    by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross], fun r => ?_⟩
  have := linking_eq_of_isIsotopic (τ := Prod.map id not) Prod.fst Prod.snd (fun _ => rfl)
    (fun _ => rfl) r
  simp [linking, total, cross] at this

/-- Value.  **The Hopf link is not isotopic to two circles.** -/
theorem not_isIsotopic_hopf :
    ∃ (h : IsPath (Prod.map id not) PEmpty.elim PEmpty.elim [] (cups (Prod.map id not) red blue ++
        [([], cross red blue true, [(true, false), (false, false)]),
          ([], cross blue red true, [(true, false), (false, false)])] ++
        caps (Prod.map id not) red blue) [])
      (h' : IsPath (Prod.map id not) PEmpty.elim PEmpty.elim []
        (cups (Prod.map id not) red blue ++ caps (Prod.map id not) red blue) []),
      ¬ IsIsotopic ⟨_, h⟩ ⟨_, h'⟩ := by
  refine ⟨by simp [cups, caps, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross],
    by simp [cups, caps, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap], fun r => ?_⟩
  have := linking_eq_of_isIsotopic (τ := Prod.map id not) Prod.fst Prod.snd (fun _ => rfl)
    (fun _ => rfl) r
  simp [linking, total, cross, cups, caps, cup, cap] at this

end Published2.LayeredTangle.IsotopySanity
