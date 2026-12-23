/-
Tests of shaded planar tangles.
-/
import Canon.Lemmas.FurtherNotions.ShadedTangle.Picture
import Canon.PlanarAlgebra.Shaded.Tangle
import Canon.PlanarAlgebra.Shaded.Witnesses.Segment
import Canon.PlanarAlgebra.PlanarOperad
import Mathlib.Data.Fintype.Basic

/-!
# Tests of shaded planar tangles

Examples and non-examples of pictures, moves, gluing and mirror images, and the comparison with
the pictures of `PlanarOperadB`, which have half of the points on the bottom edge of each disc.

The pictures up to planar isotopy are the shaded planar tangles in the unit disc, with smooth
strings, up to diffeomorphism.
-/

namespace ShadedPlanar.Sanity

/-- A disc with shaded distinguished interval and marked points. -/
theorem exists_picture_shaded_interval :
    Nonempty (Picture (fun _ : Unit => ((true, 1) : Colour)) (true, 1)) :=
  ⟨Picture.one (true, 1)⟩

theorem one_word (c : Colour) : (Picture.one c).word = [Slice.disc 0 ()] := rfl

theorem not_valid_wrong_shading :
    ¬ Valid (fun _ : Unit => ((true, 1) : Colour)) false 0 [Slice.disc 0 ()] 2 := by decide

theorem valid_disc_inside_minimum :
    Valid (fun _ : Unit => ((true, 1) : Colour)) false 0 [Slice.min 0, Slice.disc 1 ()] 4 := by
  decide

theorem not_valid_maximum_on_nothing :
    ¬ Valid (fun _ : Empty => ((false, 0) : Colour)) false 0 [Slice.max 0] 0 := by decide

theorem not_valid_open_end :
    ¬ Valid (fun _ : Empty => ((false, 0) : Colour)) false 0 [Slice.min 0] 0 := by decide

theorem valid_minimum_under_both_shadings (s : Bool) :
    Valid (fun _ : Empty => ((false, 0) : Colour)) s 0 [Slice.min 0] 2 := by
  cases s <;> decide

theorem not_valid_disc_twice :
    ¬ ∃ T : Picture (fun _ : Unit => ((false, 1) : Colour)) (false, 2),
      T.word = [Slice.disc 0 (), Slice.disc 2 ()] := fun ⟨T, h⟩ => by
  have := T.nodup
  rw [h] at this
  simp [discs, Slice.name?] at this

/-- Every input disc occurs. -/
theorem not_picture_disc_missing :
    ¬ ∃ T : Picture (fun _ : Unit => ((false, 1) : Colour)) (false, 0), T.word = [] :=
  fun ⟨T, h⟩ => by
    have := T.mem ()
    rw [h] at this
    simp [discs] at this

/-- Every slice is an extremum or a disc: none is a crossing. -/
theorem not_crossing : ∀ g : Slice Empty, ¬ (g.inp = 2 ∧ g.out Empty.elim = 2)
  | .min _, h => nomatch h.1
  | .max _, h => nomatch h.2
  | .disc _ i, _ => i.elim

/-- Strings carry no orientation: an extremum is determined by its position and its kind. -/
theorem slice_eq_of_pos_inp_out :
    ∀ g h : Slice Empty,
      g.pos = h.pos → g.inp = h.inp → g.out Empty.elim = h.out Empty.elim → g = h := by
  intro g h
  cases g <;> cases h <;> first
    | exact Empty.elim ‹Empty›
    | simp [Slice.pos, Slice.inp, Slice.out]

/-! ### Moves -/

/-- The picture of one string joining the two points of the output disc. -/
def arc : Picture (Empty.elim : Empty → Colour) (false, 1) :=
  ⟨[Slice.min 0], by decide, List.nodup_nil, nofun⟩

/-- The same string with a zigzag. -/
def wavy : Picture (Empty.elim : Empty → Colour) (false, 1) :=
  ⟨[Slice.min 0, Slice.min 2, Slice.max 1], by decide, List.nodup_nil, nofun⟩

theorem isotopic_zigzag : Isotopic wavy arc :=
  Relation.EqvGen.rel _ _ ⟨[Slice.min 0], [], [Slice.min 2, Slice.max 1], [], rfl, rfl,
    Or.inl ⟨⟨1, Or.inr rfl⟩, rfl⟩⟩

/-- Two arcs side by side, drawn in either order. -/
def arcsLeftFirst : Picture (Empty.elim : Empty → Colour) (false, 2) :=
  ⟨[Slice.min 0, Slice.min 2], by decide, List.nodup_nil, nofun⟩

/-- The right arc first. -/
def arcsRightFirst : Picture (Empty.elim : Empty → Colour) (false, 2) :=
  ⟨[Slice.min 0, Slice.min 0], by decide, List.nodup_nil, nofun⟩

theorem isotopic_exchange : Isotopic arcsLeftFirst arcsRightFirst :=
  Relation.EqvGen.rel _ _ ⟨[], [], _, _, rfl, rfl,
    Or.inr (Or.inl ⟨Slice.min 0, Slice.min 0, 0, rfl, rfl⟩)⟩

theorem isotopic_full_turn :
    ∃ T : Picture (fun _ : Unit => ((false, 1) : Colour)) (false, 1),
      T.word = [Slice.min 0, Slice.min 1, Slice.disc 2 (), Slice.max 3, Slice.max 2] ∧
        Isotopic (Picture.one (false, 1)) T :=
  ⟨⟨[Slice.min 0, Slice.min 1, Slice.disc 2 (), Slice.max 3, Slice.max 2], by decide,
      List.nodup_singleton _, fun _ => List.mem_singleton.2 rfl⟩, rfl,
    Relation.EqvGen.rel _ _ ⟨[], [], _, _, rfl, rfl, Or.inr (Or.inr ⟨0, (), rfl, Or.inl rfl⟩)⟩⟩

/-- A full turn in the other direction. -/
theorem isotopic_full_turn_back :
    ∃ T : Picture (fun _ : Unit => ((false, 1) : Colour)) (false, 1),
      T.word = [Slice.min 0, Slice.min 1, Slice.disc 2 (), Slice.max 1, Slice.max 0] ∧
        Isotopic (Picture.one (false, 1)) T :=
  ⟨⟨[Slice.min 0, Slice.min 1, Slice.disc 2 (), Slice.max 1, Slice.max 0], by decide,
      List.nodup_singleton _, fun _ => List.mem_singleton.2 rfl⟩, rfl,
    Relation.EqvGen.rel _ _ ⟨[], [], _, _, rfl, rfl, Or.inr (Or.inr ⟨0, (), rfl, Or.inr rfl⟩)⟩⟩

/-- A half turn changes the shading at the distinguished interval. -/
theorem not_valid_half_turn :
    ¬ Valid (fun _ : Unit => ((false, 1) : Colour)) false 0
      [Slice.min 0, Slice.disc 1 (), Slice.max 2] 2 := by decide

/-- Both zigzags: the new pair on the left and on the right of the leg. -/
theorem zigzag_both :
    Zigzag ([Slice.min 0, Slice.max 1] : List (Slice Empty)) ∧
      Zigzag ([Slice.min 1, Slice.max 0] : List (Slice Empty)) :=
  ⟨⟨0, Or.inl rfl⟩, ⟨0, Or.inr rfl⟩⟩

/-- The full turn of a one-box, in both directions. -/
theorem turn_both :
    Turn (fun _ : Unit => ((false, 1) : Colour)) [Slice.disc 0 ()]
        [Slice.min 0, Slice.min 1, Slice.disc 2 (), Slice.max 3, Slice.max 2] ∧
      Turn (fun _ : Unit => ((false, 1) : Colour)) [Slice.disc 0 ()]
        [Slice.min 0, Slice.min 1, Slice.disc 2 (), Slice.max 1, Slice.max 0] :=
  ⟨⟨0, (), rfl, Or.inl rfl⟩, ⟨0, (), rfl, Or.inr rfl⟩⟩

theorem not_zigzag_loop (p : ℕ) : ¬ Zigzag ([Slice.min p, Slice.max p] : List (Slice Empty)) := by
  rintro ⟨q, h | h⟩ <;> simp at h <;> omega

theorem not_exchange_nested (l : List (Slice Empty)) :
    ¬ Exchange Empty.elim [Slice.min 0, Slice.min 1] l := by
  rintro ⟨g, h, d, hl, -⟩
  simp only [List.cons.injEq, and_true] at hl
  obtain ⟨rfl, hh⟩ := hl
  cases h <;> simp [Slice.setPos, Slice.pos, Slice.out] at hh
  omega

theorem not_exchange_string_crossing (l : List (Slice Empty)) :
    ¬ Exchange Empty.elim [Slice.min 0, Slice.max 0] l := by
  rintro ⟨g, h, d, hl, -⟩
  simp only [List.cons.injEq, and_true] at hl
  obtain ⟨rfl, hh⟩ := hl
  cases h <;> simp [Slice.setPos, Slice.pos, Slice.out] at hh
  omega

/-- The empty diagram and a loop in it. -/
def emptyDiagram : Picture (Empty.elim : Empty → Colour) (false, 0) :=
  ⟨[], rfl, List.nodup_nil, nofun⟩

/-- A loop. -/
def loop : Picture (Empty.elim : Empty → Colour) (false, 0) :=
  ⟨[Slice.min 0, Slice.max 0], by decide, List.nodup_nil, nofun⟩

theorem not_step_nil {w : List (Slice Empty)} (hw : Valid Empty.elim false 0 w 0)
    (h : Step Empty.elim w [] ∨ Step Empty.elim [] w) : False := by
  rcases h with ⟨u, v, l, l', rfl, he, h⟩ | ⟨u, v, l, l', he, rfl, h⟩
  all_goals
    have hu : u = [] := by cases u <;> simp at he ⊢
    have hv : v = [] := by cases v <;> simp at he ⊢
    subst hu hv
  · obtain rfl : l' = [] := by simpa using he.symm
    rcases h with ⟨⟨p, rfl | rfl⟩, -⟩ | ⟨g, k, d, -, hk⟩ | ⟨p, i, -, -⟩
    · exact absurd hw (by simp [Valid, Slice.Fits, Slice.inp, Slice.out])
    · exact absurd hw (by simp [Valid, Slice.Fits, Slice.inp, Slice.out])
    · simp at hk
    · exact i.elim
  · obtain rfl : l = [] := by simpa using he.symm
    rcases h with ⟨⟨p, hp | hp⟩, -⟩ | ⟨g, k, d, hk, -⟩ | ⟨p, i, -, -⟩
    · simp at hp
    · simp at hp
    · simp at hk
    · exact i.elim

theorem not_isotopic_loop : ¬ Isotopic loop emptyDiagram := by
  intro h
  have key : ∀ T T' : Picture (Empty.elim : Empty → Colour) (false, 0), Isotopic T T' →
      (T.word = [] ↔ T'.word = []) := by
    intro T T' h
    induction h with
    | rel a b hab =>
      exact ⟨fun ha => by_contra fun _ => not_step_nil b.valid (Or.inr (ha ▸ hab)),
        fun hb => by_contra fun _ => not_step_nil a.valid (Or.inl (hb ▸ hab))⟩
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact absurd ((key _ _ h).2 rfl) (by simp [loop])

section TwoClicks

open BipartiteMultigraph BipartiteMultigraph.Sanity

/-- A disc with four points turned by two points, which keeps every shading, is another tangle. -/
theorem not_isotopic_two_clicks :
    ¬ Isotopic (Picture.one (false, 2))
      (⟨[Slice.min 0, Slice.min 1, Slice.disc 2 (), Slice.max 5, Slice.max 4], by decide,
        List.nodup_singleton _, fun _ => List.mem_singleton.2 rfl⟩ :
        Picture (fun _ : Unit => ((false, 2) : Colour)) (false, 2)) := by
  classical
  intro h
  let x : SegmentSpace (false, 2) := fun l => if l.1.2.head? = some (edge 0) then 1 else 0
  let l : (segment 2).Loop (false, 2) :=
    ⟨(false, [edge 0, (edge 0).rev, edge 1, (edge 1).rev]), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have e := congrFun (segmentOperations_isSubfactor.toIsPlanarStarAlgebra.isotopic h fun _ => x) l
  rw [segmentOperations_isSubfactor.toIsPlanarStarAlgebra.act_one] at e
  have h1 : x l = 1 := if_pos rfl
  rw [h1] at e
  change (1 : ℂ) = stateSum (X := fun _ : Unit => ((false, 2) : Colour)) 1 (fun _ => x)
    [Slice.min 0, Slice.min 1, Slice.disc 2 (), Slice.max 5, Slice.max 4]
    (false, [edge 0, (edge 0).rev, edge 1, (edge 1).rev]) at e
  simp only [stateSum, List.foldl_cons, List.foldl_nil, sliceStep] at e
  erw [sum_segment] at e
  dsimp only [List.take, List.nil_append, List.drop, List.append, List.cons_append] at e
  simp only [Fin.sum_univ_two] at e
  erw [sum_segment_true, sum_segment_true] at e
  simp only [Fin.sum_univ_two] at e
  have hne : edge (1 : Fin 2) ≠ edge 0 := fun h => absurd (edge_injective h) (by decide)
  simp [x, extend, IsLoop, IsPath, vertexAt, Dart.rev, edge] at e hne
  simp [hne] at e
end TwoClicks

/-! ### Gluing and mirror images -/

/-- A disc with an arc on its right. -/
def arcOnRight : Picture (fun _ : Unit => ((false, 1) : Colour)) (false, 2) :=
  ⟨[Slice.disc 0 (), Slice.min 2], by decide, List.nodup_singleton _,
    fun _ => List.mem_singleton.2 rfl⟩

theorem mirror_arcOnRight : arcOnRight.mirror.word = [Slice.disc 0 (), Slice.min 0] := rfl

theorem mirror_wavy : wavy.mirror.word = [Slice.min 0, Slice.min 0, Slice.max 1] := rfl

theorem mirrorWord_mirrorWord {ι : Type} {X : ι → Colour} {s : Bool} {a b : ℕ}
    {w : List (Slice ι)} (h : Valid X s a w b) :
    mirrorWord X a (mirrorWord X a w) = w := by
  induction w generalizing a with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    have e₁ : (g.mirror a).inp = g.inp := by cases g <;> rfl
    have e₂ : (g.mirror a).out X = g.out X := by cases g <;> rfl
    simp only [mirrorWord, e₁, e₂, ih hw, List.cons.injEq, and_true]
    cases g with
    | min p =>
      have hp : p ≤ a := hg
      show Slice.min _ = Slice.min p
      congr 1; omega
    | max p =>
      have hp : p + 2 ≤ a := hg
      show Slice.max _ = Slice.max p
      congr 1; omega
    | disc p i =>
      have hp : p ≤ a := hg.1
      show Slice.disc _ i = Slice.disc p i
      congr 1; omega

theorem glue_shifts :
    (arcOnRight.glue fun _ => Picture.one (false, 1)).word =
      [Slice.disc 0 ⟨(), ()⟩, Slice.min 2] := rfl

/-- An inner tangle placed at a disc which has strands on its left. -/
theorem glue_inside :
    ∃ T : Picture (fun _ : Unit => ((false, 1) : Colour)) (false, 2),
      T.word = [Slice.min 0, Slice.disc 2 ()] ∧
      (T.glue fun _ => arc).word = [Slice.min 0, Slice.min 2] :=
  ⟨⟨[Slice.min 0, Slice.disc 2 ()], by decide, List.nodup_singleton _,
    fun _ => List.mem_singleton.2 rfl⟩, rfl, rfl⟩

/-- A tangle inserted in the identity tangle keeps its picture. -/
theorem glue_wavy :
    ((Picture.one (false, 1)).glue fun _ => wavy).word =
      [Slice.min 0, Slice.min 2, Slice.max 1] := rfl

theorem relabel_word :
    (arcOnRight.relabel (Equiv.refl Unit)).word = arcOnRight.word := rfl

/-- A mirror image moves a minimum from one end of the row to the other. -/
theorem slice_mirror_min_left : (Slice.min 0 : Slice Empty).mirror 4 = Slice.min 4 := rfl

/-! ### Further tests of mirror images, exchanges and turns -/

/-- A mirror image moves a maximum from one end of the row to the other. -/
theorem slice_mirror_max_left : (Slice.max 0 : Slice Empty).mirror 4 = Slice.max 2 := rfl

/-- A mirror image moves a disc from one end of the row to the other. -/
theorem slice_mirror_disc_left : (Slice.disc 0 () : Slice Unit).mirror 4 = Slice.disc 4 () := rfl

/-- A disc with an arc on its left. -/
theorem mirror_disc_right_of_arc :
    ∃ T : Picture (fun _ : Unit => ((false, 1) : Colour)) (false, 2),
      T.word = [Slice.min 0, Slice.disc 2 ()] ∧
        T.mirror.word = [Slice.min 0, Slice.disc 0 ()] :=
  ⟨⟨[Slice.min 0, Slice.disc 2 ()], by decide, List.nodup_singleton _,
    fun _ => List.mem_singleton.2 rfl⟩, rfl, rfl⟩

/-- A minimum above a maximum may be lowered beside it, … -/
theorem exchange_max_min :
    Exchange Empty.elim [Slice.max 0, Slice.min 0] [Slice.min 2, Slice.max 0] :=
  ⟨Slice.max 0, Slice.min 0, 0, rfl, rfl⟩

/-- … and not between the legs of the maximum. -/
theorem not_exchange_through_max :
    ¬ Exchange Empty.elim ([Slice.max 0, Slice.min 0] : List (Slice Empty))
      [Slice.min 0, Slice.max 0] := by
  rintro ⟨g, h, d, hl, hl'⟩
  simp only [List.cons.injEq, and_true] at hl hl'
  obtain ⟨rfl, hh⟩ := hl
  cases h <;> simp [Slice.setPos, Slice.pos, Slice.out, Slice.inp] at hh hl'
  omega

/-- A maximum beside a disc with four points. -/
theorem exchange_disc_max :
    Exchange (fun _ : Unit => ((false, 2) : Colour)) [Slice.disc 0 (), Slice.max 4]
      [Slice.max 0, Slice.disc 0 ()] :=
  ⟨Slice.disc 0 (), Slice.max 0, 0, rfl, rfl⟩

/-- Isotopy is symmetric: a zigzag may be put into a string. -/
theorem isotopic_zigzag_back :
    Isotopic
      (⟨[Slice.min 0], by decide, List.nodup_nil, nofun⟩ :
        Picture (Empty.elim : Empty → Colour) (false, 1))
      ⟨[Slice.min 0, Slice.min 2, Slice.max 1], by decide, List.nodup_nil, nofun⟩ :=
  Relation.EqvGen.symm _ _ isotopic_zigzag

/-- The full turn of a two-box. -/
theorem turn_two_box :
    Turn (fun _ : Unit => ((false, 2) : Colour)) [Slice.disc 0 ()]
      [Slice.min 0, Slice.min 1, Slice.min 2, Slice.min 3, Slice.disc 4 (),
        Slice.max 7, Slice.max 6, Slice.max 5, Slice.max 4] :=
  ⟨0, (), rfl, Or.inl rfl⟩

theorem not_valid_disc_beyond_row :
    ¬ Valid (fun _ : Unit => ((false, 1) : Colour)) false 0 [Slice.disc 2 ()] 2 := by decide


/-- An exchange may leave strands between the two slices. -/
theorem exchange_gap :
    Exchange (fun _ : Unit => ((false, 1) : Colour)) [Slice.min 0, Slice.disc 4 ()]
      [Slice.disc 2 (), Slice.min 0] :=
  ⟨Slice.min 0, Slice.disc 0 (), 2, rfl, rfl⟩

/-- A minimum may be exchanged with a disc which has strands between them. -/
theorem isotopic_exchange_gap :
    Isotopic
      (⟨[Slice.min 0, Slice.min 0, Slice.disc 4 ()], by decide, List.nodup_singleton _,
        fun _ => List.mem_singleton.2 rfl⟩ : Picture (fun _ : Unit => ((false, 1) : Colour)) (false, 3))
      ⟨[Slice.min 0, Slice.disc 2 (), Slice.min 0], by decide, List.nodup_singleton _,
        fun _ => List.mem_singleton.2 rfl⟩ :=
  Relation.EqvGen.rel _ _ ⟨[Slice.min 0], [], _, _, rfl, rfl,
    Or.inr (Or.inl ⟨Slice.min 0, Slice.disc 0 (), 2, rfl, rfl⟩)⟩

/-- The mirror image of a picture moves a maximum at the left end of its row to the right end. -/
theorem mirror_max_left :
    (⟨[Slice.min 0, Slice.min 2, Slice.min 4, Slice.max 0], by decide, List.nodup_nil, nofun⟩ :
        Picture (Empty.elim : Empty → Colour) (false, 2)).mirror.word =
      [Slice.min 0, Slice.min 0, Slice.min 0, Slice.max 4] := rfl

/-! ### Comparison with pictures that have points above and below each disc -/

/-- The colour of a disc of the planar operad. -/
def ofRectColour : PlanarOperadB.Colour → Colour
  | some k => (false, k)
  | none => (true, 0)

/-- The slices of a picture of the planar operad with the bottom points bent up to the right: the
row so far is `a` top points followed by the `c` current lower points in the opposite order. -/
def ofRectWord {ι : Type} (X : ι → PlanarOperadB.Colour) (a : ℕ) :
    ℕ → List (PlanarOperadB.Slice ι) → List (Slice ι)
  | _, [] => []
  | c, (p, Sum.inl false) :: w => Slice.max (a + c - (p + 2)) :: ofRectWord X a (c - 2) w
  | c, (p, Sum.inl true) :: w => Slice.min (a + c - p) :: ofRectWord X a (c + 2) w
  | c, (p, Sum.inr i) :: w =>
    Slice.disc (a + c - p) i ::
      (maxes (a + c - p - (X i).size) (X i).size ++ ofRectWord X a c w)

/-- The bent picture of the multiplication of two one-boxes fits the all-top conventions. -/
theorem valid_ofRect_multiplication :
    Valid (fun _ : Bool => ((false, 1) : Colour)) false 0
      (mins 0 1 ++ ofRectWord (fun _ : Bool => some 1) 1 1
        [PlanarOperadB.Slice.disc 0 false, PlanarOperadB.Slice.disc 0 true]) 2 := by decide

/-- The identity of the planar operad becomes, up to isotopy, the identity tangle here. -/
theorem isotopic_ofRect_one :
    ∃ T : Picture (fun _ : Unit => ofRectColour (some 1)) (false, 1),
      T.word = mins 0 1 ++ ofRectWord (fun _ : Unit => some 1) 1 1
          [PlanarOperadB.Slice.disc 0 ()] ∧
        Isotopic T (Picture.one (false, 1)) :=
  ⟨⟨[Slice.min 0, Slice.disc 2 (), Slice.max 1], by decide, List.nodup_singleton _,
      fun _ => List.mem_singleton.2 rfl⟩, rfl,
    Relation.EqvGen.trans _
      ⟨[Slice.disc 0 (), Slice.min 0, Slice.max 1], by decide, List.nodup_singleton _,
        fun _ => List.mem_singleton.2 rfl⟩ _
      (Relation.EqvGen.rel _ _ ⟨[], [Slice.max 1], _, _, rfl, rfl,
        Or.inr (Or.inl ⟨Slice.min 0, Slice.disc 0 (), 0, rfl, rfl⟩)⟩)
      (Relation.EqvGen.rel _ _ ⟨[Slice.disc 0 ()], [], _, [], rfl, rfl,
        Or.inl ⟨⟨0, Or.inl rfl⟩, rfl⟩⟩)⟩

/-- A wavy string inserted at a disc with strands on its left is moved right as a whole. -/
theorem glue_inside_wavy :
    ∃ T : Picture (fun _ : Unit => ((false, 1) : Colour)) (false, 2),
      T.word = [Slice.min 0, Slice.disc 2 ()] ∧
      (T.glue fun _ => wavy).word = [Slice.min 0, Slice.min 2, Slice.min 4, Slice.max 3] :=
  ⟨⟨[Slice.min 0, Slice.disc 2 ()], by decide, List.nodup_singleton _,
    fun _ => List.mem_singleton.2 rfl⟩, rfl, rfl⟩

/-- Two discs are filled each with its own tangle. -/
theorem glue_two_discs :
    ∃ T : Picture (fun _ : Bool => ((false, 1) : Colour)) (false, 2),
      T.word = [Slice.disc 0 false, Slice.disc 2 true] ∧
      (T.glue (I := fun _ => Empty) (X := fun _ => Empty.elim)
        fun b => bif b then arc else wavy).word =
        [Slice.min 0, Slice.min 2, Slice.max 1, Slice.min 2] :=
  ⟨⟨[Slice.disc 0 false, Slice.disc 2 true], by decide, by decide,
    fun b => by cases b <;> decide⟩, rfl, rfl⟩

/-- There are exactly two colours without marked points, one for each shading. -/
theorem colour_zero_iff (c : Colour) : c.2 = 0 ↔ c = (false, 0) ∨ c = (true, 0) := by
  obtain ⟨s, k⟩ := c
  cases s <;> simp

/-- The two colours without marked points differ. -/
theorem colour_zero_ne : ((false, 0) : Colour) ≠ (true, 0) := by simp

/-! ### Laws of gluing -/

theorem glueWord_cons {J : Type} {I : J → Type} (z : ∀ j, List (Slice (I j))) (g : Slice J)
    (w : List (Slice J)) : glueWord z (g :: w) = glueWord z [g] ++ glueWord z w := by
  simp [glueWord]

theorem glueWord_append {J : Type} {I : J → Type} (z : ∀ j, List (Slice (I j)))
    (u v : List (Slice J)) : glueWord z (u ++ v) = glueWord z u ++ glueWord z v :=
  List.flatMap_append

/-- Gluing a tangle into the identity tangle gives that tangle. -/
theorem one_glue {ι : Type} {X : ι → Colour} {Y : Colour} (S : Picture X Y) :
    ((Picture.one Y).glue fun _ => S).word = S.word.map fun g => g.map (Sigma.mk ()) := by
  show glueWord (fun _ => S.word) [Slice.disc 0 ()] = _
  simp only [glueWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine List.map_congr_left fun g _ => ?_
  cases g <;> simp [Slice.map, Slice.shift, Slice.setPos, Slice.pos]

/-- Gluing identity tangles into every disc changes only the names of the discs. -/
theorem glue_one {J : Type} {Y : J → Colour} {Z : Colour} (T : Picture Y Z) :
    (T.glue fun j => Picture.one (Y j)).word =
      T.word.map fun g => g.map fun j => (⟨j, ()⟩ : Σ _ : J, Unit) := by
  show glueWord (fun _ => [Slice.disc 0 ()]) T.word = _
  induction T.word with
  | nil => rfl
  | cons g w ih =>
    rw [glueWord_cons, ih]
    cases g <;> rfl

theorem glueWord_map_shift {J K : Type} {I : K → Type} (f : J → K) (z : ∀ k, List (Slice (I k)))
    (p : ℕ) (w : List (Slice J)) :
    glueWord z (w.map fun g => (g.map f).shift p) =
      (glueWord (fun j => z (f j)) w).map
        fun g => (g.map fun q => (⟨f q.1, q.2⟩ : Σ k, I k)).shift p := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [List.map_cons, glueWord_cons, glueWord_cons (w := w), List.map_append, ih]
    congr 1
    cases g with
    | min q => rfl
    | max q => rfl
    | disc q j =>
      simp only [Slice.map, Slice.shift, Slice.setPos, Slice.pos, glueWord, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.map_map]
      refine List.map_congr_left fun g _ => ?_
      cases g <;> simp [Nat.add_assoc]

/-- Gluing in two stages does not depend on which stage is made first. -/
theorem glue_glue {J : Type} {I : J → Type} {H : (Σ j, I j) → Type}
    {X : ∀ q, H q → Colour} {Y : ∀ j, I j → Colour} {Z : J → Colour} {W : Colour}
    (T : Picture Z W) (S : ∀ j, Picture (Y j) (Z j))
    (R : ∀ q : Σ j, I j, Picture (X q) (Y q.1 q.2)) :
    ((T.glue S).glue R).word =
      (T.glue fun j => (S j).glue fun i => R ⟨j, i⟩).word.map fun g =>
        g.map fun q => (⟨⟨q.1, q.2.1⟩, q.2.2⟩ : Σ q, H q) := by
  show glueWord (fun q => (R q).word) (glueWord (fun j => (S j).word) T.word) =
    (glueWord (fun j => glueWord (fun i => (R ⟨j, i⟩).word) (S j).word) T.word).map _
  induction T.word with
  | nil => rfl
  | cons g w ih =>
    rw [glueWord_cons, glueWord_cons (w := w), glueWord_append, ih, List.map_append]
    congr 1
    cases g with
    | min q => rfl
    | max q => rfl
    | disc q j =>
      simp only [glueWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      change glueWord _ _ = _
      rw [glueWord_map_shift, List.map_map]
      refine List.map_congr_left fun g _ => ?_
      cases g <;> rfl

/-- A disc with an arc on its right, inserted to the right of another arc. -/
theorem glue_arcOnRight :
    ∃ T : Picture (fun _ : Unit => ((false, 2) : Colour)) (false, 3),
      T.word = [Slice.min 0, Slice.disc 2 ()] ∧
      (T.glue fun _ => arcOnRight).word =
        [Slice.min 0, Slice.disc 2 ⟨(), ()⟩, Slice.min 4] :=
  ⟨⟨[Slice.min 0, Slice.disc 2 ()], by decide, List.nodup_singleton _,
    fun _ => List.mem_singleton.2 rfl⟩, rfl, rfl⟩

/-- A minimum does not stand beyond the row of strands below it. -/
theorem not_valid_minimum_beyond_row :
    ¬ Valid (fun _ : Empty => ((false, 0) : Colour)) false 0 [Slice.min 1] 2 := by decide

/-- Strands do not appear without a minimum or a disc. -/
theorem not_valid_empty_word :
    ¬ Valid (fun _ : Empty => ((false, 0) : Colour)) false 0 [] 2 := by decide

/-- A tangle with seven discs of both shadings, nested between an arc, with eight marked points
on the output disc. -/
theorem exists_picture_seven_discs :
    ∃ T : Picture
      (![(false, 2), (true, 1), (false, 1), (true, 2), (false, 3), (true, 3), (false, 0)] :
        Fin 7 → Colour) (false, 4),
      discs T.word = List.finRange 7 ∧ T.word.length = 17 := by
  refine ⟨⟨[Slice.min 0, Slice.disc 0 0, Slice.disc 1 1, Slice.max 2, Slice.disc 6 2,
    Slice.disc 3 3, Slice.max 1, Slice.disc 0 4, Slice.max 3, Slice.disc 5 5, Slice.max 2,
    Slice.disc 4 6, Slice.max 7, Slice.max 3, Slice.max 6, Slice.max 0, Slice.max 4], by decide, by decide, by decide⟩,
    by decide, rfl⟩

theorem step_map_shift {ι κ : Type} {X : ι → Colour} {X' : κ → Colour} (f : ι → κ)
    (hf : ∀ i, X' (f i) = X i) (p : ℕ) {w w' : List (Slice ι)} (h : Step X w w') :
    Step X' (w.map fun g => (g.map f).shift p) (w'.map fun g => (g.map f).shift p) := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  refine ⟨u.map fun g => (g.map f).shift p, v.map fun g => (g.map f).shift p,
    l.map fun g => (g.map f).shift p, l'.map fun g => (g.map f).shift p, by simp, by simp, ?_⟩
  rcases h with ⟨⟨q, hl⟩, rfl⟩ | ⟨g, k, d, rfl, rfl⟩ | ⟨q, i, rfl, hl⟩
  · refine Or.inl ⟨⟨p + q, ?_⟩, rfl⟩
    rcases hl with rfl | rfl
    · exact Or.inl (by simp [Slice.map, Slice.shift, Slice.setPos, Slice.pos, Nat.add_assoc])
    · exact Or.inr (by simp [Slice.map, Slice.shift, Slice.setPos, Slice.pos, Nat.add_assoc])
  · refine Or.inr (Or.inl ⟨(g.map f).shift p, (k.map f).shift p, d, ?_, ?_⟩) <;>
      cases g <;> cases k <;>
      simp [Slice.map, Slice.shift, Slice.setPos, Slice.pos, Slice.inp, Slice.out, hf,
        Nat.add_assoc]
  · refine Or.inr (Or.inr ⟨p + q, f i, rfl, ?_⟩)
    rcases hl with rfl | rfl
    · exact Or.inl (by
        simp [mins, maxes, Function.comp_def, Slice.map, Slice.shift, Slice.setPos, Slice.pos, hf,
          Nat.add_assoc])
    · exact Or.inr (by
        simp [mins, maxes, Function.comp_def, Slice.map, Slice.shift, Slice.setPos, Slice.pos, hf,
          Nat.add_assoc])

/-- The class of a glued tangle depends only on the class of the tangle inserted in the disc. -/
theorem isotopic_glue_inner {ι : Type} {X : ι → Colour} {Y Z : Colour}
    (T : Picture (fun _ : Unit => Y) Z) {S S' : Picture X Y} (h : Isotopic S S') :
    Isotopic (T.glue fun _ => S) (T.glue fun _ => S') := by
  induction h with
  | rel A B hAB =>
    refine Relation.EqvGen.rel _ _ ?_
    show Step _ (glueWord (fun _ => A.word) T.word) (glueWord (fun _ => B.word) T.word)
    have key : ∀ w : List (Slice Unit), (discs w).length = 1 → ∃ (u v : List (Slice Unit)) (p : ℕ),
        w = u ++ Slice.disc p () :: v ∧ discs u = [] ∧ discs v = [] := by
      intro w
      induction w with
      | nil => simp [discs]
      | cons g w ih =>
        cases g with
        | min q =>
          intro hw
          obtain ⟨u, v, p, rfl, hu, hv⟩ := ih hw
          exact ⟨Slice.min q :: u, v, p, rfl, hu, hv⟩
        | max q =>
          intro hw
          obtain ⟨u, v, p, rfl, hu, hv⟩ := ih hw
          exact ⟨Slice.max q :: u, v, p, rfl, hu, hv⟩
        | disc q i =>
          intro hw
          exact ⟨[], w, q, rfl, rfl, List.eq_nil_of_length_eq_zero (Nat.succ.inj hw)⟩
    have free : ∀ (w : List (Slice Unit)), discs w = [] →
        glueWord (fun _ => A.word) w = glueWord (fun _ => B.word) w := by
      intro w
      induction w with
      | nil => intro; rfl
      | cons g w ih =>
        intro hw
        cases g with
        | min q => rw [glueWord_cons, glueWord_cons (w := w), ih hw]; rfl
        | max q => rw [glueWord_cons, glueWord_cons (w := w), ih hw]; rfl
        | disc q i => exact absurd hw (List.cons_ne_nil _ _)
    have hlen : (discs T.word).length = 1 :=
      le_antisymm (by simpa using T.nodup.length_le_card (α := Unit))
        (List.length_pos_of_mem (T.mem ()))
    obtain ⟨u, v, p, hw, hu, hv⟩ := key T.word hlen
    rw [hw, glueWord_append, glueWord_append, glueWord_cons, glueWord_cons (w := v), free u hu,
      free v hv]
    obtain ⟨a, b, l, l', h₁, h₂, h⟩ :=
      step_map_shift (X' := fun q : Σ _ : Unit, ι => X q.2) (Sigma.mk ()) (fun _ => rfl) p hAB
    refine ⟨glueWord (fun _ => B.word) u ++ a, b ++ glueWord (fun _ => B.word) v, l, l', ?_, ?_, h⟩
    · simp [glueWord, List.append_assoc] at h₁ ⊢
      rw [h₁]; simp [List.append_assoc]
    · simp [glueWord, List.append_assoc] at h₂ ⊢
      rw [h₂]; simp [List.append_assoc]
  | refl A => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- A disc can have any even number of marked points. -/
theorem exists_colour_points (n : ℕ) :
    ∃ (Y : Colour) (g : Slice Unit), g.out (fun _ => Y) = 2 * n :=
  ⟨(false, n), Slice.disc 0 (), rfl⟩

/-- The two shadings give two different colours of tangles without points and discs. -/
theorem exists_colour_shading :
    ∃ (Y Y' : Colour) (T : Picture (Empty.elim : Empty → Colour) Y)
      (T' : Picture (Empty.elim : Empty → Colour) Y'), T.word = [] ∧ T'.word = [] ∧ Y ≠ Y' :=
  ⟨(false, 0), (true, 0), ⟨[], rfl, List.nodup_nil, nofun⟩, ⟨[], rfl, List.nodup_nil, nofun⟩,
    rfl, rfl, by simp⟩

/-! ### Planar isotopy and diffeomorphisms -/

section Diffeomorphisms

variable {ι : Type} {X : ι → Colour} {Y : Colour} {n : ℕ}

/-- Every picture describes a shaded planar tangle in the unit disc, with smooth strings. The discs
of the tangle have the colours of the discs of the picture. -/
theorem exists_isTangleOf (T : Picture X Y) (e : ι ≃ Fin n) : ∃ R : FurtherNotions.ShadedTangle,
    R.IsTangleOf T e ∧ R.colour 0 = Y ∧
      ∀ (i : ι) (j : Fin (R.diagram.n + 1)), (j : ℕ) = e i + 1 → R.colour j = X i :=
  have ⟨R, h⟩ := FurtherNotions.ShadedTangle.exists_isTangleOf T e
  ⟨R, h, h.colour_zero, fun _ _ => h.colour_eq⟩

/-- Two pictures are isotopic exactly when an orientation-preserving diffeomorphism of the disc
carries the tangle of the one onto the tangle of the other. -/
theorem isotopic_iff_diffeomorphic {T T' : Picture X Y} {e : ι ≃ Fin n}
    {R R' : FurtherNotions.ShadedTangle} (h : R.IsTangleOf T e) (h' : R'.IsTangleOf T' e) :
    Isotopic T T' ↔ R.Diffeomorphic R' :=
  h.isotopic_iff h'

/-- Every shaded planar tangle is the tangle of a picture, which is unique up to isotopy. -/
theorem exists_picture_forall_iff (R : FurtherNotions.ShadedTangle) (e : ι ≃ Fin R.diagram.n) :
    ∃ T : Picture (fun i => R.colour (e i).succ) (R.colour 0),
      ∀ T', R.IsTangleOf T' e ↔ Isotopic T T' :=
  R.exists_picture_forall_iff e

end Diffeomorphisms

end ShadedPlanar.Sanity
