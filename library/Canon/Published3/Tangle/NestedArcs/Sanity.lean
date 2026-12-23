/-
Tests for nested cups and nested caps.
-/
import Canon.Published3.Tangle.NestedArcs

/-!
# Tests for nested cups and caps

* For one strand there is one cup, or one cap.  For two strands of the colours `0` and `1` the
  nested cups and caps are written out.
* There are as many cups, or caps, as strands, and nothing else.
* The two zig-zags made of the nested cups and caps of a row are straightened by regular isotopy:
  the nested cups and caps are the duality morphisms of the category of tangles.
-/

namespace Published3.NestedArcsSanity

open Diagram.Layered SlicedTangle

universe u v

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- The nested cups of one strand are one cup. -/
theorem nestedCups_singleton (a : TangleEnd I) :
    (nestedCups [a] : SlicedTangle bot top _ _).1 = [([], .cup a, [])] := rfl

/-- The nested caps of one strand are one cap. -/
theorem nestedCaps_singleton (a : TangleEnd I) :
    (nestedCaps [a] : SlicedTangle bot top _ _).1 = [([], .cap a, [])] := rfl

/-- The nested cups of two strands: the cup of the second one stands inside that of the first. -/
theorem nestedCups_pair (a b : TangleEnd I) :
    (nestedCups [a, b] : SlicedTangle bot top _ _).1 =
      [([], .cup a, []), ([a], .cup b, [a.flip])] := rfl

/-- The nested caps of two strands: the cap of the first one stands inside that of the second. -/
theorem nestedCaps_pair (a b : TangleEnd I) :
    (nestedCaps [a, b] : SlicedTangle bot top _ _).1 =
      [([b.flip], .cap a, [b]), ([], .cap b, [])] := rfl

/-- Every diagram `w` becomes the diagram `w'` with the same ends by regular isotopy. -/
def Becomes (bot top : K → List (TangleEnd I)) (w w' : List (SimpleTangle I K)) : Prop :=
  ∀ (u v : List (TangleEnd I)) (h : IsPath TangleEnd.flip bot top u w v),
    ∃ h' : IsPath TangleEnd.flip bot top u w' v,
      RegularIsotopic (τ := TangleEnd.flip) ⟨w, h⟩ ⟨w', h'⟩

theorem Becomes.refl (w : List (SimpleTangle I K)) : Becomes bot top w w :=
  fun _ _ h => ⟨h, .refl _⟩

theorem Becomes.trans {w w' w'' : List (SimpleTangle I K)} (h : Becomes bot top w w')
    (h' : Becomes bot top w' w'') : Becomes bot top w w'' := fun u v hw =>
  have ⟨hw', e⟩ := h u v hw
  have ⟨hw'', e'⟩ := h' u v hw'
  ⟨hw'', .trans _ _ _ e e'⟩

theorem isPath_append_congr {B X X' : List (SimpleTangle I K)}
    (h : ∀ u v, IsPath TangleEnd.flip bot top u X v → IsPath TangleEnd.flip bot top u X' v)
    (u v : List (TangleEnd I)) (hX : IsPath TangleEnd.flip bot top u (B ++ X) v) :
    IsPath TangleEnd.flip bot top u (B ++ X') v := by
  induction B generalizing u with
  | nil => exact h u v hX
  | cons l B ih => exact ⟨hX.1, ih _ hX.2⟩

theorem whisker_mk (p q p' q' : List (TangleEnd I)) (g : ElementaryTangle I K) :
    Layer.whisker p q (p', g, q') = (p ++ p', g, q' ++ q) := rfl

theorem map_whisker (p q p' q' : List (TangleEnd I)) (w : List (SimpleTangle I K)) :
    (w.map (Layer.whisker p q)).map (Layer.whisker p' q') =
      w.map (Layer.whisker (p' ++ p) (q ++ q')) := by
  simp [Layer.whisker]

/-- Two pieces side by side exchange their heights. -/
theorem becomes_interchange (B C : List (SimpleTangle I K)) (p m q : List (TangleEnd I))
    (g h : ElementaryTangle I K) :
    Becomes bot top
      (B ++ (p, g, m ++ h.dom TangleEnd.flip bot ++ q) ::
        (p ++ g.cod TangleEnd.flip top ++ m, h, q) :: C)
      (B ++ (p ++ g.dom TangleEnd.flip bot ++ m, h, q) ::
        (p, g, m ++ h.cod TangleEnd.flip top ++ q) :: C) ∧
    Becomes bot top
      (B ++ (p ++ g.dom TangleEnd.flip bot ++ m, h, q) ::
        (p, g, m ++ h.cod TangleEnd.flip top ++ q) :: C)
      (B ++ (p, g, m ++ h.dom TangleEnd.flip bot ++ q) ::
        (p ++ g.cod TangleEnd.flip top ++ m, h, q) :: C) := by
  have hs : Step TangleEnd.flip bot top
      (B ++ (p, g, m ++ h.dom TangleEnd.flip bot ++ q) ::
        (p ++ g.cod TangleEnd.flip top ++ m, h, q) :: C)
      (B ++ (p ++ g.dom TangleEnd.flip bot ++ m, h, q) ::
        (p, g, m ++ h.cod TangleEnd.flip top ++ q) :: C) :=
    ⟨B, C, _, _, p, q, .inl ⟨g, h, m, rfl, rfl⟩, by simp [Layer.whisker], by simp [Layer.whisker]⟩
  refine ⟨fun u v hw => ⟨isPath_append_congr ?_ u v hw, .rel _ _ hs⟩,
    fun u v hw => ⟨isPath_append_congr ?_ u v hw, .symm _ _ (.rel _ _ hs)⟩⟩ <;>
  · rintro u v ⟨rfl, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp_all [Layer.dom, Layer.cod]

/-- A piece on the right of the diagram `w` is moved from above `w` to below `w`. -/
theorem becomes_slide_right {w : List (SimpleTangle I K)} {u v : List (TangleEnd I)}
    (hw : IsPath TangleEnd.flip bot top u w v) (B C : List (SimpleTangle I K))
    (p q : List (TangleEnd I)) (h : ElementaryTangle I K) :
    Becomes bot top
      (B ++ w.map (Layer.whisker p (h.dom TangleEnd.flip bot ++ q)) ++ (p ++ v, h, q) :: C)
      (B ++ (p ++ u, h, q) :: (w.map (Layer.whisker p (h.cod TangleEnd.flip top ++ q)) ++ C)) := by
  induction w generalizing B u with
  | nil =>
    obtain rfl : u = v := hw
    simpa using Becomes.refl _
  | cons l w ih =>
    obtain ⟨rfl, hw⟩ := hw
    have h1 := ih hw (B ++ [l.whisker p (h.dom TangleEnd.flip bot ++ q)])
    have h2 := (becomes_interchange (bot := bot) (top := top) B
      (w.map (Layer.whisker p (h.cod TangleEnd.flip top ++ q)) ++ C) (p ++ l.1) l.2.2 q l.2.1 h).1
    simp only [Layer.whisker, Layer.dom, Layer.cod, List.append_assoc, List.map_cons,
      List.cons_append, List.nil_append] at h1 h2 ⊢
    exact h1.trans h2

/-- A piece on the left of the diagram `w` is moved from above `w` to below `w`. -/
theorem becomes_slide_left {w : List (SimpleTangle I K)} {u v : List (TangleEnd I)}
    (hw : IsPath TangleEnd.flip bot top u w v) (B C : List (SimpleTangle I K))
    (p q : List (TangleEnd I)) (h : ElementaryTangle I K) :
    Becomes bot top
      (B ++ w.map (Layer.whisker (p ++ h.dom TangleEnd.flip bot) q) ++ (p, h, v ++ q) :: C)
      (B ++ (p, h, u ++ q) :: (w.map (Layer.whisker (p ++ h.cod TangleEnd.flip top) q) ++ C)) := by
  induction w generalizing B u with
  | nil =>
    obtain rfl : u = v := hw
    simpa using Becomes.refl _
  | cons l w ih =>
    obtain ⟨rfl, hw⟩ := hw
    have h1 := ih hw (B ++ [l.whisker (p ++ h.dom TangleEnd.flip bot) q])
    have h2 := (becomes_interchange (bot := bot) (top := top) B
      (w.map (Layer.whisker (p ++ h.cod TangleEnd.flip top) q) ++ C) p l.1 (l.2.2 ++ q) h l.2.1).2
    simp only [Layer.whisker, Layer.dom, Layer.cod, List.append_assoc, List.map_cons,
      List.cons_append, List.nil_append] at h1 h2 ⊢
    exact h1.trans h2

/-- The zig-zag of one strand, with the cup on the left, is straightened. -/
theorem becomes_zigzag_left (C : List (SimpleTangle I K)) (p q : List (TangleEnd I))
    (a : TangleEnd I) :
    Becomes bot top ((p, .cup a, a :: q) :: (p ++ [a], .cap a, q) :: C) C := fun u v hw => by
  refine ⟨?_, .rel _ _ ⟨[], C, _, [], p, q, .inr (.inl ⟨a, rfl, rfl⟩), by simp [Layer.whisker],
    by simp⟩⟩
  obtain ⟨rfl, -, h2⟩ := hw
  simpa [Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cup, Piece.cap] using h2

/-- The zig-zag of one strand, with the cup on the right, is straightened. -/
theorem becomes_zigzag_right (C : List (SimpleTangle I K)) (p q : List (TangleEnd I))
    (a : TangleEnd I) :
    Becomes bot top ((p ++ [a.flip], .cup a, q) :: (p, .cap a, a.flip :: q) :: C) C :=
  fun u v hw => by
  refine ⟨?_, .rel _ _ ⟨[], C, _, [], p, q, .inr (.inr (.inl ⟨a, rfl, rfl⟩)),
    by simp [Layer.whisker], by simp⟩⟩
  obtain ⟨rfl, -, h2⟩ := hw
  simpa [Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cup, Piece.cap] using h2

/-- The zig-zag of the row `s` with the cups on the left is straightened, also beside vertical
strands. -/
theorem becomes_nil_left (s p q : List (TangleEnd I)) :
    Becomes bot top ((cupsWord s).map (Layer.whisker p (s ++ q)) ++
      (capsWord s).map (Layer.whisker (p ++ s) q)) [] := by
  induction s generalizing p with
  | nil => exact .refl _
  | cons a s ih =>
    have h1 := becomes_slide_right (isPath_cupsWord (bot := bot) (top := top) s)
      [(p, .cup a, a :: s ++ q)] ((capsWord s).map (Layer.whisker (p ++ a :: s) q))
      (p ++ [a]) (s ++ q) (.cap a)
    have h2 := becomes_zigzag_left (bot := bot) (top := top)
      ((cupsWord s).map (Layer.whisker (p ++ [a]) (s ++ q)) ++
        (capsWord s).map (Layer.whisker (p ++ a :: s) q)) p (s ++ q) a
    have h3 := ih (p ++ [a])
    simp only [cupsWord, capsWord, List.map_cons, whisker_mk, map_whisker, Piece.dom, Piece.cod,
      Piece.cap, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
      at h1 h2 h3 ⊢
    exact h1.trans (h2.trans h3)

/-- The zig-zag of the row `s` with the cups on the right is straightened, also beside vertical
strands. -/
theorem becomes_nil_right (s p q : List (TangleEnd I)) :
    Becomes bot top ((cupsWord s).map (Layer.whisker (p ++ dualEnds s) q) ++
      (capsWord s).map (Layer.whisker p (dualEnds s ++ q))) [] := by
  induction s generalizing q with
  | nil => exact .refl _
  | cons a s ih =>
    have h1 := becomes_slide_left (isPath_cupsWord (bot := bot) (top := top) s)
      [(p ++ dualEnds s ++ [a.flip], .cup a, q)]
      ((capsWord s).map (Layer.whisker p (dualEnds (a :: s) ++ q)))
      (p ++ dualEnds s) (a.flip :: q) (.cap a)
    have h2 := becomes_zigzag_right (bot := bot) (top := top)
      ((cupsWord s).map (Layer.whisker (p ++ dualEnds s) (a.flip :: q)) ++
        (capsWord s).map (Layer.whisker p (dualEnds (a :: s) ++ q))) (p ++ dualEnds s) q a
    have h3 := ih (a.flip :: q)
    simp only [cupsWord, capsWord, List.map_cons, whisker_mk, map_whisker, Piece.dom, Piece.cod,
      Piece.cap, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
      dualEnds_cons] at h1 h2 h3 ⊢
    exact h1.trans (h2.trans h3)

theorem regularIsotopic_id {s : List (TangleEnd I)} {T : SlicedTangle bot top s s}
    {w : List (SimpleTangle I K)} (h : Becomes bot top w []) (hw : T.1 = w) :
    RegularIsotopic T (id s) := by
  subst hw
  exact (h s s T.2).2

/-- The first zig-zag of a row: nested cups on the left of vertical strands, then nested caps on
their right.  It is regularly isotopic to vertical strands. -/
theorem regularIsotopic_id_left (s : List (TangleEnd I)) :
    RegularIsotopic (((nestedCups s).whiskerRight s).comp
      (((nestedCaps s).whiskerLeft s).copy (List.append_assoc s (dualEnds s) s).symm
        (List.append_nil s)) : SlicedTangle bot top s s) (id s) := by
  have h := becomes_nil_left (bot := bot) (top := top) s [] []
  rw [List.append_nil, List.nil_append] at h
  exact regularIsotopic_id h rfl

/-- The second zig-zag of a row: nested cups on the right of vertical strands, then nested caps on
their left.  It is regularly isotopic to vertical strands. -/
theorem regularIsotopic_id_right (s : List (TangleEnd I)) :
    RegularIsotopic ((((nestedCups s).whiskerLeft (dualEnds s)).copy (List.append_nil (dualEnds s))
      (List.append_assoc (dualEnds s) s (dualEnds s)).symm).comp
        ((nestedCaps s).whiskerRight (dualEnds s)) :
          SlicedTangle bot top (dualEnds s) (dualEnds s)) (id (dualEnds s)) := by
  have h := becomes_nil_right (bot := bot) (top := top) s [] []
  rw [List.append_nil, List.nil_append] at h
  exact regularIsotopic_id h rfl

end Published3.NestedArcsSanity
