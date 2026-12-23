/-
Tests for `Canon.RibbonDiagram.Figure`.
-/
import Canon.RibbonDiagram.Figure
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.TubePoints
import Canon.Lemmas.RibbonGraph.FigurePoints

/-!
# Tests for the drawing of a diagram of a coloured ribbon graph

* The drawing of every expression is the figure of a ribbon diagram of the cube, from the framed
  points of the source row to those of the target row; an example is the closure of a strand, the
  unknot.
* Values.  A strand is the vertical ribbon over the centre of the square, directed upwards for
  the sign `+`, framed by the first coordinate direction.  In a juxtaposition the first graph
  is on the side of small second coordinate; in a composition the first graph is below.  In a
  crossing and in an inverse crossing the ribbons of the first row pass in front, on the side
  of large first coordinate, and they start on the side of small, respectively large, second
  coordinate.  A twist turns the framing from the first coordinate direction towards the
  second, an inverse twist the other way.  A cup lies in the upper half of the cube and a cap
  in the lower half, and their ribbons run upwards at the end of sign `+`.  A change of
  bracketing slides the ribbons to their new places.  A coupon is the square between the
  heights `1 / 3` and `2 / 3`, coloured by its morphism, with its legs below and above, which are
  vertical at their ends.
* Failing examples: a crossing is not drawn as an inverse crossing, a twist not as an inverse
  twist, a cup not as a cap.
-/

namespace RibbonDiagramB

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### The drawing is the figure of a ribbon diagram of the cube -/

/-- Real example. The drawing of the closure of a strand, the unknot coloured `V`, is the figure
of a ribbon diagram of the cube without ends. -/
theorem exists_diagram_figure_closure_id (V : C) :
    ∃ E : RibbonGraphB.Diagram (Boundary.empty : Boundary C) Boundary.empty,
      E.figure = figure (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true)))) :=
  isDrawn_closure_id V

/-- The drawing of an expression all of whose coupons are drawn by ribbon diagrams, for
instance of an expression without coupons, is the figure of a ribbon diagram of the cube, from
the framed points of the source row to the framed points of the target row. -/
theorem exists_diagram_figure {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y)
    (h : CouponsDrawn T) :
    ∃ E : RibbonGraphB.Diagram (boundary X) (boundary Y), E.figure = figure T :=
  isDrawn_of_couponsDrawn T h

/-- **The drawing of every expression**, with any coupons, is the figure of a ribbon diagram of the
cube, from the framed points of the source row to the framed points of the target row. -/
theorem exists_diagram_figure_all {X Y : FreeMonoidalCategory (C × Bool)}
    (T : RibbonDiagramB C X Y) :
    ∃ E : RibbonGraphB.Diagram (boundary X) (boundary Y), E.figure = figure T :=
  isDrawn T

/-- The drawings of a crossing, of an inverse crossing, of a twist, of an inverse twist, of a
cup, of a cap and of a change of bracketing are figures of ribbon diagrams of the cube between
the framed points of their rows. -/
theorem exists_diagram_figure_generators (X Y : FreeMonoidalCategory (C × Bool)) (V : C)
    (s : X ⟶ Y) :
    (∃ E : RibbonGraphB.Diagram ((boundary X).tensor (boundary Y))
        ((boundary Y).tensor (boundary X)), E.figure = figure (RibbonDiagramB.crossing X Y)) ∧
    (∃ E : RibbonGraphB.Diagram ((boundary Y).tensor (boundary X))
        ((boundary X).tensor (boundary Y)), E.figure = figure (RibbonDiagramB.crossingInv X Y)) ∧
    (∃ E : RibbonGraphB.Diagram (boundary X) (boundary X),
        E.figure = figure (RibbonDiagramB.twist X)) ∧
    (∃ E : RibbonGraphB.Diagram (boundary X) (boundary X),
        E.figure = figure (RibbonDiagramB.twistInv X)) ∧
    (∃ E : RibbonGraphB.Diagram Boundary.empty ((point (V, true)).tensor (point (V, false))),
        E.figure = figure (RibbonDiagramB.cup V)) ∧
    (∃ E : RibbonGraphB.Diagram ((point (V, false)).tensor (point (V, true))) Boundary.empty,
        E.figure = figure (RibbonDiagramB.cap V)) ∧
    ∃ E : RibbonGraphB.Diagram (boundary X) (boundary Y),
      E.figure = figure (RibbonDiagramB.struct s) :=
  ⟨isDrawn_crossing X Y, isDrawn_crossingInv X Y, isDrawn_twist X, isDrawn_twistInv X,
    isDrawn_cup V, isDrawn_cap V, isDrawn_struct s⟩

/-! ### Strands, juxtaposition and composition -/

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The framed points of a row with one entry: the centre of the square, framed by the first
coordinate direction, with the colour and the sign of the entry. -/
theorem boundary_of_pts (a : C × Bool) :
    (boundary (FreeMonoidalCategory.of a)).pts = {((1 / 2, 1 / 2), (1, 0), a.1, a.2)} :=
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The framed points of a juxtaposition of two entries: the first at the second coordinate
`1 / 4` and the second at `3 / 4`, on the line of first coordinate `1 / 2`. -/
theorem boundary_tensor_of_pts (a b : C × Bool) :
    (boundary ((FreeMonoidalCategory.of a).tensor (FreeMonoidalCategory.of b))).pts =
      {((1 / 2, 1 / 4), (1, 0), a.1, a.2), ((1 / 2, 3 / 4), (1, 0), b.1, b.2)} := by
  show Boundary.movePt Block.lHalf '' {((1 / 2, 1 / 2), (1, 0), a.1, a.2)} ∪
    Boundary.movePt Block.rHalf '' {((1 / 2, 1 / 2), (1, 0), b.1, b.2)} = _
  rw [image_singleton, image_singleton]
  have h1 : Boundary.movePt Block.lHalf (((1 / 2 : ℝ), (1 / 2 : ℝ)), ((1 : ℝ), (0 : ℝ)), a.1, a.2)
      = ((1 / 2, 1 / 4), (1, 0), a.1, a.2) := by
    simp only [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect]
    norm_num
  have h2 : Boundary.movePt Block.rHalf (((1 / 2 : ℝ), (1 / 2 : ℝ)), ((1 : ℝ), (0 : ℝ)), b.1, b.2)
      = ((1 / 2, 3 / 4), (1, 0), b.1, b.2) := by
    simp only [Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect]
    norm_num
  rw [h1, h2]
  rfl

/-- Value. A strand is drawn as the vertical ribbon over the centre of the square: directed
upwards for the sign `+` and downwards for the sign `-`, framed by the first coordinate
direction, of the colour of the strand; there is no coupon. -/
theorem figure_id_of (a : C × Bool) :
    figure (RibbonDiagramB.id (FreeMonoidalCategory.of a)) =
      ({z | ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
        z = ((1 / 2, 1 / 2, t), (0, 0, x * outward a.2), (y, 0, w), a.1)}, ∅) := by
  show (point a).cylinder = _
  simp [Boundary.cylinder, point]

/-- Value. In a juxtaposition the first graph is drawn on the side of small second coordinate:
of two strands side by side, the first of sign `+` and the second of sign `-`, the ribbon at
the second coordinate `1 / 4` has the first colour and runs upwards, and the ribbon at `3 / 4`
has the second colour and runs downwards. -/
theorem figure_tensor_id_id (V W : C) :
    (∀ z ∈ (figure ((RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))).tensor
        (RibbonDiagramB.id (FreeMonoidalCategory.of (W, false))))).1,
      (z.1.2.1 = 1 / 4 ∧ z.2.2.2 = V ∧ 0 < z.2.1.2.2) ∨
        (z.1.2.1 = 3 / 4 ∧ z.2.2.2 = W ∧ z.2.1.2.2 < 0)) ∧
    ∃ z ∈ (figure ((RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))).tensor
        (RibbonDiagramB.id (FreeMonoidalCategory.of (W, false))))).1,
      z.1 = (1 / 2, 1 / 4, 0) ∧ z.2.2.2 = V := by
  have e : figure ((RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))).tensor
      (RibbonDiagramB.id (FreeMonoidalCategory.of (W, false)))) =
      (point (V, true)).tubeFigure (fun _ => Block.lHalf) ⊔
        (point (W, false)).tubeFigure (fun _ => Block.rHalf) := rfl
  rw [e]
  constructor
  · rintro z (hz | hz)
    · obtain ⟨t, -, h1, h2, h3⟩ := Boundary.of_mem_tubeFigure_single (boundary_of_pts (V, true))
        contDiff_const hz
      refine Or.inl ⟨?_, h3, by simpa [outward] using h2⟩
      rw [h1]
      simp only [Block.lHalf, Block.app_rect]
      norm_num
    · obtain ⟨t, -, h1, h2, h3⟩ := Boundary.of_mem_tubeFigure_single (boundary_of_pts (W, false))
        contDiff_const hz
      refine Or.inr ⟨?_, h3, by simpa [outward] using h2⟩
      rw [h1]
      simp only [Block.rHalf, Block.app_rect]
      norm_num
  · obtain ⟨z, hz, h1, -, h3⟩ := Boundary.exists_mem_tubeFigure_single
      (boundary_of_pts (V, true)) (P := fun _ => Block.lHalf) contDiff_const
      (t := 0) ⟨le_rfl, zero_le_one⟩
    refine ⟨z, Or.inl hz, ?_, h3⟩
    rw [h1]
    simp only [Block.lHalf, Block.app_rect]
    norm_num

/-! ### Cups and caps -/

/-- The drawing of a cup is the ribbon along the arc over the centre of the square with its
ends on the top face, directed against the arc. -/
theorem figure_cup (V : C) :
    figure (RibbonDiagramB.cup V) = arcFigure true 0 (1 / 2, 1 / 2) (1, 0) (-1) V := by
  show Boundary.arcsFigure true 0 (Boundary.point (1 / 2, 1 / 2) centre_mem_openSquare V true) = _
  rw [Boundary.arcsFigure_point]
  simp [outward]

/-- The drawing of a cap is the ribbon along the arc over the centre of the square with its
ends on the bottom face, directed against the arc. -/
theorem figure_cap (V : C) :
    figure (RibbonDiagramB.cap V) = arcFigure false 0 (1 / 2, 1 / 2) (1, 0) (-1) V := by
  show Boundary.arcsFigure false 0 (Boundary.point (1 / 2, 1 / 2) centre_mem_openSquare V true) = _
  rw [Boundary.arcsFigure_point]
  simp [outward]

/-- Value. A cup of colour `V` is drawn in the upper half of the cube, in the plane of first
coordinate `1 / 2`; it ends on the top face at the second coordinates `1 / 4` and `3 / 4`, and
on the side of the first end, which has the sign `+`, it runs upwards. -/
theorem figure_cup_points (V : C) :
    (∀ z ∈ (figure (RibbonDiagramB.cup V)).1, z.1.1 = 1 / 2 ∧ 1 / 2 ≤ z.1.2.2 ∧ z.1.2.2 ≤ 1 ∧
      z.2.2.2 = V ∧ (z.1.2.1 < 1 / 2 → 0 < z.2.1.2.2) ∧ (1 / 2 < z.1.2.1 → z.2.1.2.2 < 0)) ∧
    (∃ z ∈ (figure (RibbonDiagramB.cup V)).1, z.1 = (1 / 2, 1 / 4, 1)) ∧
    ∃ z ∈ (figure (RibbonDiagramB.cup V)).1, z.1 = (1 / 2, 3 / 4, 1) := by
  rw [figure_cup]
  refine ⟨fun z hz => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := of_mem_arcFigure_centre (by norm_num) hz
    simp only [level, outward, if_true, mul_one, neg_neg] at h3 h4 h5 h6
    exact ⟨h1, by linarith, by linarith, h2, h5, h6⟩
  · simpa [level] using (exists_mem_arcFigure_centre true (-1) V).1
  · simpa [level] using (exists_mem_arcFigure_centre true (-1) V).2.1

/-- Value. A cap of colour `V` is drawn in the lower half of the cube; it ends on the bottom
face at the second coordinates `1 / 4` and `3 / 4`, and on the side of the first end, which has
the sign `-`, it runs downwards. -/
theorem figure_cap_points (V : C) :
    (∀ z ∈ (figure (RibbonDiagramB.cap V)).1, z.1.1 = 1 / 2 ∧ 0 ≤ z.1.2.2 ∧ z.1.2.2 ≤ 1 / 2 ∧
      z.2.2.2 = V ∧ (z.1.2.1 < 1 / 2 → z.2.1.2.2 < 0) ∧ (1 / 2 < z.1.2.1 → 0 < z.2.1.2.2)) ∧
    (∃ z ∈ (figure (RibbonDiagramB.cap V)).1, z.1 = (1 / 2, 1 / 4, 0)) ∧
    ∃ z ∈ (figure (RibbonDiagramB.cap V)).1, z.1 = (1 / 2, 3 / 4, 0) := by
  rw [figure_cap]
  refine ⟨fun z hz => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := of_mem_arcFigure_centre (by norm_num) hz
    simp only [level, outward, Bool.false_eq_true, if_false, zero_sub, mul_neg, mul_one,
      neg_neg] at h3 h4 h5 h6
    exact ⟨h1, by linarith, by linarith, h2, fun h => by linarith [h5 h],
      fun h => by linarith [h6 h]⟩
  · simpa [level] using (exists_mem_arcFigure_centre false (-1) V).1
  · simpa [level] using (exists_mem_arcFigure_centre false (-1) V).2.1

/-- Failing example. A cup is not drawn as a cap. -/
theorem figure_cup_ne_figure_cap (V : C) :
    figure (RibbonDiagramB.cup V) ≠ figure (RibbonDiagramB.cap V) := by
  intro h
  obtain ⟨z, hz, hz1⟩ := (figure_cup_points V).2.1
  rw [h] at hz
  have := ((figure_cap_points V).1 z hz).2.2.1
  rw [hz1] at this
  norm_num at this

/-- Value. In a composition the first graph is drawn below the second: a cup followed by two
strands lies above the height `1 / 4`, which it reaches. -/
theorem figure_comp_cup_id (V : C) :
    (∀ z ∈ (figure ((RibbonDiagramB.cup V).comp (RibbonDiagramB.id _))).1, 1 / 4 ≤ z.1.2.2) ∧
    ∃ z ∈ (figure ((RibbonDiagramB.cup V).comp (RibbonDiagramB.id _))).1, z.1.2.2 = 1 / 4 := by
  have e : figure ((RibbonDiagramB.cup V).comp (RibbonDiagramB.id _)) =
      (figure (RibbonDiagramB.cup V)).map (squeeze false) ⊔
        (boundary ((FreeMonoidalCategory.of (V, true)).tensor
          (FreeMonoidalCategory.of (V, false)))).cylinder.map (squeeze true) := rfl
  rw [e]
  constructor
  · rintro z (⟨z', hz', rfl⟩ | ⟨z', ⟨a, -, t, ht, x, -, y, -, w, rfl⟩, rfl⟩)
    · have h := ((figure_cup_points V).1 z' hz').2.1
      simp only [squeeze, level, Bool.false_eq_true, if_false]
      linarith
    · simp only [squeeze, level, if_true]
      linarith [ht.1]
  · obtain ⟨z', hz', h⟩ := (exists_mem_arcFigure_centre true (-1) V).2.2
    rw [← figure_cup] at hz'
    refine ⟨_, Or.inl ⟨z', hz', rfl⟩, ?_⟩
    simp only [squeeze, level, outward, Bool.false_eq_true, if_false, if_true] at h ⊢
    rw [h]
    norm_num

/-! ### Crossings -/

/-- Value. In a crossing of a strand `(V, +)` with a strand `(W, -)`, the first strand starts
on the side of small second coordinate, and half-way up it passes in front, at the first
coordinate `3 / 4`, while the second strand passes behind, at `1 / 4`. -/
theorem figure_crossing_points (V W : C) :
    (∀ z ∈ (figure (RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, false)))).1,
      (z.1.2.2 = 1 / 2 → (z.1.1 = 3 / 4 ∧ z.2.2.2 = V ∧ 0 < z.2.1.2.2) ∨
        (z.1.1 = 1 / 4 ∧ z.2.2.2 = W ∧ z.2.1.2.2 < 0)) ∧
      (z.1.2.2 = 0 → (z.1 = (1 / 2, 1 / 4, 0) ∧ z.2.2.2 = V ∧ 0 < z.2.1.2.2) ∨
        (z.1 = (1 / 2, 3 / 4, 0) ∧ z.2.2.2 = W ∧ z.2.1.2.2 < 0))) ∧
    (∃ z ∈ (figure (RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, false)))).1, z.1.1 = 3 / 4 ∧ z.1.2.2 = 1 / 2) ∧
    ∃ z ∈ (figure (RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, false)))).1, z.1 = (1 / 2, 1 / 4, 0) := by
  have e : figure (RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
      (FreeMonoidalCategory.of (W, false))) =
      (point (V, true)).tubeFigure (Block.cross Block.front Block.lHalf Block.rHalf) ⊔
        (point (W, false)).tubeFigure (Block.cross Block.back Block.rHalf Block.lHalf) := rfl
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · rintro z (hz | hz)
    · obtain ⟨t, -, h1, h2, h3⟩ := Boundary.of_mem_tubeFigure_single (boundary_of_pts (V, true))
        (Block.contDiff_cross _ _ _) hz
      have h2' : 0 < z.2.1.2.2 := by simpa [outward] using h2
      refine ⟨fun ht => Or.inl ⟨?_, h3, h2'⟩, fun ht => Or.inl ⟨?_, h3, h2'⟩⟩
      · rw [h1] at ht ⊢
        have ht' : t = 1 / 2 := ht
        have := Block.cross_app_centre_fst (1 / 2) (1 / 2) 0 (1 / 2) (t := t)
          (by rw [ht']; norm_num) (by rw [ht']; norm_num)
        simp only [Block.front, Block.lHalf, Block.rHalf]
        rw [this]
        norm_num
      · rw [h1] at ht ⊢
        have ht' : t = 0 := ht
        rw [ht', Block.cross_zero]
        simp only [Block.lHalf, Block.app_rect]
        norm_num
    · obtain ⟨t, -, h1, h2, h3⟩ := Boundary.of_mem_tubeFigure_single (boundary_of_pts (W, false))
        (Block.contDiff_cross _ _ _) hz
      have h2' : z.2.1.2.2 < 0 := by simpa [outward] using h2
      refine ⟨fun ht => Or.inr ⟨?_, h3, h2'⟩, fun ht => Or.inr ⟨?_, h3, h2'⟩⟩
      · rw [h1] at ht ⊢
        have ht' : t = 1 / 2 := ht
        have := Block.cross_app_centre_fst 0 (1 / 2) (1 / 2) 0 (t := t) (by rw [ht']; norm_num)
          (by rw [ht']; norm_num)
        simp only [Block.back, Block.lHalf, Block.rHalf]
        rw [this]
        norm_num
      · rw [h1] at ht ⊢
        have ht' : t = 0 := ht
        rw [ht', Block.cross_zero]
        simp only [Block.rHalf, Block.app_rect]
        norm_num
  · obtain ⟨z, hz, h1, -, -⟩ := Boundary.exists_mem_tubeFigure_single
      (boundary_of_pts (V, true)) (Block.contDiff_cross Block.front Block.lHalf Block.rHalf)
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    refine ⟨z, Or.inl hz, ?_, by rw [h1]⟩
    rw [h1]
    have := Block.cross_app_centre_fst (1 / 2) (1 / 2) 0 (1 / 2) (t := 1 / 2) (by norm_num)
      (by norm_num)
    simp only [Block.front, Block.lHalf, Block.rHalf]
    rw [this]
    norm_num
  · obtain ⟨z, hz, h1, -, -⟩ := Boundary.exists_mem_tubeFigure_single
      (boundary_of_pts (V, true)) (Block.contDiff_cross Block.front Block.lHalf Block.rHalf)
      (t := 0) ⟨le_rfl, zero_le_one⟩
    refine ⟨z, Or.inl hz, ?_⟩
    rw [h1, Block.cross_zero]
    simp only [Block.lHalf, Block.app_rect]
    norm_num

/-- Value. In the inverse crossing of a strand `(V, +)` with a strand `(W, -)`, the first
strand starts on the side of large second coordinate, and half-way up it again passes in
front, at the first coordinate `3 / 4`, while the second strand passes behind. -/
theorem figure_crossingInv_points (V W : C) :
    (∀ z ∈ (figure (RibbonDiagramB.crossingInv (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, false)))).1,
      (z.1.2.2 = 1 / 2 → (z.1.1 = 3 / 4 ∧ z.2.2.2 = V ∧ 0 < z.2.1.2.2) ∨
        (z.1.1 = 1 / 4 ∧ z.2.2.2 = W ∧ z.2.1.2.2 < 0)) ∧
      (z.1.2.2 = 0 → (z.1 = (1 / 2, 3 / 4, 0) ∧ z.2.2.2 = V ∧ 0 < z.2.1.2.2) ∨
        (z.1 = (1 / 2, 1 / 4, 0) ∧ z.2.2.2 = W ∧ z.2.1.2.2 < 0))) ∧
    (∃ z ∈ (figure (RibbonDiagramB.crossingInv (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, false)))).1, z.1.1 = 3 / 4 ∧ z.1.2.2 = 1 / 2) ∧
    ∃ z ∈ (figure (RibbonDiagramB.crossingInv (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, false)))).1, z.1 = (1 / 2, 3 / 4, 0) := by
  have e : figure (RibbonDiagramB.crossingInv (FreeMonoidalCategory.of (V, true))
      (FreeMonoidalCategory.of (W, false))) =
      (point (W, false)).tubeFigure (Block.cross Block.back Block.lHalf Block.rHalf) ⊔
        (point (V, true)).tubeFigure (Block.cross Block.front Block.rHalf Block.lHalf) := rfl
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · rintro z (hz | hz)
    · obtain ⟨t, -, h1, h2, h3⟩ := Boundary.of_mem_tubeFigure_single (boundary_of_pts (W, false))
        (Block.contDiff_cross _ _ _) hz
      have h2' : z.2.1.2.2 < 0 := by simpa [outward] using h2
      refine ⟨fun ht => Or.inr ⟨?_, h3, h2'⟩, fun ht => Or.inr ⟨?_, h3, h2'⟩⟩
      · rw [h1] at ht ⊢
        have ht' : t = 1 / 2 := ht
        have := Block.cross_app_centre_fst 0 (1 / 2) 0 (1 / 2) (t := t) (by rw [ht']; norm_num)
          (by rw [ht']; norm_num)
        simp only [Block.back, Block.lHalf, Block.rHalf]
        rw [this]
        norm_num
      · rw [h1] at ht ⊢
        have ht' : t = 0 := ht
        rw [ht', Block.cross_zero]
        simp only [Block.lHalf, Block.app_rect]
        norm_num
    · obtain ⟨t, -, h1, h2, h3⟩ := Boundary.of_mem_tubeFigure_single (boundary_of_pts (V, true))
        (Block.contDiff_cross _ _ _) hz
      have h2' : 0 < z.2.1.2.2 := by simpa [outward] using h2
      refine ⟨fun ht => Or.inl ⟨?_, h3, h2'⟩, fun ht => Or.inl ⟨?_, h3, h2'⟩⟩
      · rw [h1] at ht ⊢
        have ht' : t = 1 / 2 := ht
        have := Block.cross_app_centre_fst (1 / 2) (1 / 2) (1 / 2) 0 (t := t)
          (by rw [ht']; norm_num) (by rw [ht']; norm_num)
        simp only [Block.front, Block.lHalf, Block.rHalf]
        rw [this]
        norm_num
      · rw [h1] at ht ⊢
        have ht' : t = 0 := ht
        rw [ht', Block.cross_zero]
        simp only [Block.rHalf, Block.app_rect]
        norm_num
  · obtain ⟨z, hz, h1, -, -⟩ := Boundary.exists_mem_tubeFigure_single
      (boundary_of_pts (V, true)) (Block.contDiff_cross Block.front Block.rHalf Block.lHalf)
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    refine ⟨z, Or.inr hz, ?_, by rw [h1]⟩
    rw [h1]
    have := Block.cross_app_centre_fst (1 / 2) (1 / 2) (1 / 2) 0 (t := 1 / 2) (by norm_num)
      (by norm_num)
    simp only [Block.front, Block.lHalf, Block.rHalf]
    rw [this]
    norm_num
  · obtain ⟨z, hz, h1, -, -⟩ := Boundary.exists_mem_tubeFigure_single
      (boundary_of_pts (V, true)) (Block.contDiff_cross Block.front Block.rHalf Block.lHalf)
      (t := 0) ⟨le_rfl, zero_le_one⟩
    refine ⟨z, Or.inr hz, ?_⟩
    rw [h1, Block.cross_zero]
    simp only [Block.rHalf, Block.app_rect]
    norm_num

/-- Failing example. A crossing is not drawn as the inverse crossing with the same source: in
the crossing of `(V, +)` with `(W, -)` the strand that passes in front runs upwards, in the
inverse crossing of `(W, -)` with `(V, +)` it runs downwards. -/
theorem figure_crossing_ne_figure_crossingInv (V W : C) :
    figure (RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, false))) ≠
      figure (RibbonDiagramB.crossingInv (FreeMonoidalCategory.of (W, false))
        (FreeMonoidalCategory.of (V, true))) := by
  intro h
  obtain ⟨z, hz, hz1, hz2⟩ := (figure_crossing_points V W).2.1
  have h1 := ((figure_crossing_points V W).1 z hz).1 hz2
  have e : figure (RibbonDiagramB.crossingInv (FreeMonoidalCategory.of (W, false))
      (FreeMonoidalCategory.of (V, true))) =
      (point (V, true)).tubeFigure (Block.cross Block.back Block.lHalf Block.rHalf) ⊔
        (point (W, false)).tubeFigure (Block.cross Block.front Block.rHalf Block.lHalf) := rfl
  rw [h, e] at hz
  rcases hz with hz | hz
  · obtain ⟨t, -, h3, -, -⟩ := Boundary.of_mem_tubeFigure_single (boundary_of_pts (V, true))
      (Block.contDiff_cross _ _ _) hz
    have ht : t = 1 / 2 := by
      have := hz2
      rw [h3] at this
      exact this
    have hx := Block.cross_app_centre_fst 0 (1 / 2) 0 (1 / 2) (t := t) (by rw [ht]; norm_num)
      (by rw [ht]; norm_num)
    have hz1' := hz1
    rw [h3] at hz1'
    simp only [Block.back, Block.lHalf, Block.rHalf] at hz1'
    rw [hx] at hz1'
    norm_num at hz1'
  · obtain ⟨t, -, -, h4, -⟩ := Boundary.of_mem_tubeFigure_single (boundary_of_pts (W, false))
      (Block.contDiff_cross _ _ _) hz
    have h4' : z.2.1.2.2 < 0 := by simpa [outward] using h4
    rcases h1 with ⟨-, -, h5⟩ | ⟨h5, -, -⟩
    · linarith
    · rw [hz1] at h5
      norm_num at h5

/-! ### Twists -/

/-- Value. A twist turns the framing from the first coordinate direction towards the second:
below the height `1 / 2` the framing vectors of a twisted strand have a non-negative second
coordinate, and somewhere a positive one. -/
theorem figure_twist_points (a : C × Bool) :
    (∀ z ∈ (figure (RibbonDiagramB.twist (FreeMonoidalCategory.of a))).1,
      z.1.2.2 ≤ 1 / 2 → 0 ≤ z.2.2.1.2.1) ∧
    ∃ z ∈ (figure (RibbonDiagramB.twist (FreeMonoidalCategory.of a))).1,
      z.1.2.2 < 1 / 2 ∧ 0 < z.2.2.1.2.1 := by
  have e : figure (RibbonDiagramB.twist (FreeMonoidalCategory.of a)) =
      (boundary (FreeMonoidalCategory.of a)).tubeFigure Block.fullTurn := rfl
  rw [e]
  constructor
  · intro z hz hle
    obtain ⟨t, -, y, hy, h1, h2⟩ := Boundary.framing_of_mem_tubeFigure_centre
      (boundary_of_pts a) Block.contDiff_fullTurn Block.fullTurn_app_centre hz
    rw [h1] at hle
    rw [h2]
    exact mul_nonneg hy.le (Block.fullTurn_lin_snd_nonneg hle)
  · obtain ⟨t, ht, hpos⟩ := Block.exists_fullTurn_lin_snd_pos
    obtain ⟨z, hz, h1, h2⟩ := Boundary.exists_framing_mem_tubeFigure_centre
      (boundary_of_pts a) Block.contDiff_fullTurn Block.fullTurn_app_centre
      (t := t) ⟨ht.1, by linarith [ht.2]⟩
    refine ⟨z, hz, ?_, ?_⟩
    · rw [h1]
      exact ht.2
    · rw [h2]
      exact hpos

/-- Value. An inverse twist turns the framing the other way: below the height `1 / 2` the
framing vectors have a non-positive second coordinate, and somewhere a negative one. -/
theorem figure_twistInv_points (a : C × Bool) :
    (∀ z ∈ (figure (RibbonDiagramB.twistInv (FreeMonoidalCategory.of a))).1,
      z.1.2.2 ≤ 1 / 2 → z.2.2.1.2.1 ≤ 0) ∧
    ∃ z ∈ (figure (RibbonDiagramB.twistInv (FreeMonoidalCategory.of a))).1,
      z.1.2.2 < 1 / 2 ∧ z.2.2.1.2.1 < 0 := by
  have e : figure (RibbonDiagramB.twistInv (FreeMonoidalCategory.of a)) =
      (boundary (FreeMonoidalCategory.of a)).tubeFigure fun t => Block.fullTurn (1 - t) := rfl
  have hP : ContDiff ℝ ∞ fun t : ℝ => Block.fullTurn (1 - t) :=
    Block.contDiff_fullTurn.comp (contDiff_const.sub contDiff_id)
  have hc : ∀ t : ℝ, (Block.fullTurn (1 - t)).app (1 / 2, 1 / 2) = (1 / 2, 1 / 2) :=
    fun t => Block.fullTurn_app_centre (1 - t)
  rw [e]
  constructor
  · intro z hz hle
    obtain ⟨t, -, y, hy, h1, h2⟩ := Boundary.framing_of_mem_tubeFigure_centre
      (boundary_of_pts a) hP hc hz
    rw [h1] at hle
    rw [h2]
    have hle' : t ≤ 1 / 2 := hle
    exact mul_nonpos_of_nonneg_of_nonpos hy.le (Block.fullTurn_lin_snd_nonpos (by linarith))
  · obtain ⟨t, ht, hneg⟩ := Block.exists_fullTurn_lin_snd_neg
    obtain ⟨z, hz, h1, h2⟩ := Boundary.exists_framing_mem_tubeFigure_centre
      (boundary_of_pts a) hP hc (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨z, hz, ?_, ?_⟩
    · rw [h1]
      show 1 - t < 1 / 2
      linarith [ht.1]
    · rw [h2, sub_sub_cancel]
      exact hneg

/-- Failing example. A twist is not drawn as an inverse twist. -/
theorem figure_twist_ne_figure_twistInv (a : C × Bool) :
    figure (RibbonDiagramB.twist (FreeMonoidalCategory.of a)) ≠
      figure (RibbonDiagramB.twistInv (FreeMonoidalCategory.of a)) := by
  intro h
  obtain ⟨z, hz, h1, h2⟩ := (figure_twist_points a).2
  rw [h] at hz
  linarith [(figure_twistInv_points a).1 z hz h1.le]

/-! ### Changes of bracketing and coupons -/

/-- Value. The change of bracketing that removes an empty row in front of a strand slides the
strand from the second coordinate `3 / 4` on the bottom face to the centre on the top face. -/
theorem figure_struct_leftUnitor (a : C × Bool) :
    (∀ z ∈ (figure (RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of a)).hom)).1,
      (z.1.2.2 = 0 → z.1 = (1 / 2, 3 / 4, 0)) ∧ (z.1.2.2 = 1 → z.1 = (1 / 2, 1 / 2, 1)) ∧
        z.2.2.2 = a.1) ∧
    (∃ z ∈ (figure (RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of a)).hom)).1,
      z.1 = (1 / 2, 3 / 4, 0)) ∧
    ∃ z ∈ (figure (RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of a)).hom)).1,
      z.1 = (1 / 2, 1 / 2, 1) := by
  have e : figure (RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of a)).hom) =
      (point a).tubeFigure (Block.slide (Block.rHalf.comp Block.one) Block.one) := by
    show (⨆ z ∈ ([(Block.rHalf.comp Block.one, Block.one)].zip [a]),
      (point z.2).tubeFigure (Block.slide z.1.1 z.1.2)) = _
    simp
  have h0 : ((Block.rHalf.comp Block.one).app (1 / 2, 1 / 2)) = (1 / 2, 3 / 4) := by
    rw [Block.app_comp, Block.app_one, Block.rHalf, Block.app_rect]
    norm_num
  rw [e]
  refine ⟨fun z hz => ?_, ?_, ?_⟩
  · obtain ⟨t, -, h1, -, h3⟩ := Boundary.of_mem_tubeFigure_single (boundary_of_pts a)
      (Block.contDiff_slide _ _) hz
    refine ⟨fun ht => ?_, fun ht => ?_, h3⟩
    · rw [h1] at ht ⊢
      have ht' : t = 0 := ht
      rw [ht', Block.slide_of_le (by norm_num), h0]
    · rw [h1] at ht ⊢
      have ht' : t = 1 := ht
      rw [ht', Block.slide_of_ge (by norm_num), Block.app_one]
  · obtain ⟨z, hz, h1, -, -⟩ := Boundary.exists_mem_tubeFigure_single (boundary_of_pts a)
      (Block.contDiff_slide (Block.rHalf.comp Block.one) Block.one) (t := 0)
      ⟨le_rfl, zero_le_one⟩
    refine ⟨z, hz, ?_⟩
    rw [h1, Block.slide_of_le (by norm_num), h0]
  · obtain ⟨z, hz, h1, -, -⟩ := Boundary.exists_mem_tubeFigure_single (boundary_of_pts a)
      (Block.contDiff_slide (Block.rHalf.comp Block.one) Block.one) (t := 1)
      ⟨zero_le_one, le_rfl⟩
    refine ⟨z, hz, ?_⟩
    rw [h1, Block.slide_of_ge (by norm_num), Block.app_one]

/-- The leg of a coupon over the centre of a face is a vertical segment. -/
theorem leg_half (top : Bool) :
    leg top (1 / 2) = fun s => (1 / 2, 1 / 2, (if top then 2 / 3 else 0) + s / 3) := by
  funext s
  simp only [leg]
  norm_num

/-- The leg of a coupon over the point of second coordinate `y` joins that point of the face to
the point of the base of the coupon of second coordinate `1 / 4 + y / 2`: it leaves the bottom
face at `y` and meets the bottom base at the height `1 / 3`, and it leaves the top base at the
height `2 / 3` and meets the top face at `y`. -/
theorem leg_ends (y : ℝ) :
    leg false y 0 = (1 / 2, y, 0) ∧ leg false y 1 = (1 / 2, 1 / 4 + y / 2, 1 / 3) ∧
      leg true y 0 = (1 / 2, 1 / 4 + y / 2, 2 / 3) ∧ leg true y 1 = (1 / 2, y, 1) := by
  have h0 : smoothStep (1 / 3) (2 / 3) (0 : ℝ) = 0 := smoothStep_of_le (by norm_num) (by norm_num)
  have h1 : smoothStep (1 / 3) (2 / 3) (1 : ℝ) = 1 := smoothStep_of_ge (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [leg, h0, h1]; norm_num) <;> ring

/-- The leg of a coupon is vertical at both of its ends, over every point of a face, so that it
continues the ribbons on the other side of the face and meets the base of the coupon squarely. -/
theorem deriv_leg_ends (top : Bool) (y : ℝ) :
    deriv (leg top y) 0 = (0, 0, 1 / 3) ∧ deriv (leg top y) 1 = (0, 0, 1 / 3) := by
  have h3 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (if top then (2 / 3 : ℝ) else 0) + s / 3) (1 / 3) s :=
    fun s => by
      simpa using ((hasDerivAt_id s).div_const 3).const_add (if top then (2 / 3 : ℝ) else 0)
  have key : ∀ (c s₀ : ℝ), (∀ᶠ s in nhds s₀, smoothStep (1 / 3) (2 / 3) s = c) →
      deriv (leg top y) s₀ = (0, 0, 1 / 3) := by
    intro c s₀ h
    have e : leg top y =ᶠ[nhds s₀] fun s => (1 / 2,
        y + (if top then 1 - c else c) * (1 / 4 - y / 2),
        (if top then (2 / 3 : ℝ) else 0) + s / 3) := by
      filter_upwards [h] with s hs
      simp only [leg, hs]
    rw [e.deriv_eq]
    exact ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (h3 s₀))).deriv
  exact ⟨key 0 0 (Filter.eventually_of_mem (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
      fun s hs => smoothStep_of_le (by norm_num) (le_of_lt hs)),
    key 1 1 (Filter.eventually_of_mem (Ioi_mem_nhds (by norm_num : (2 / 3 : ℝ) < 1))
      fun s hs => smoothStep_of_ge (by norm_num) (le_of_lt hs))⟩

/-- The velocity of the leg of a coupon over the centre of a face. -/
theorem deriv_leg_half (top : Bool) (s : ℝ) : deriv (leg top (1 / 2)) s = (0, 0, 1 / 3) := by
  rw [leg_half]
  have h : HasDerivAt (fun s : ℝ => (if top then (2 / 3 : ℝ) else 0) + s / 3) (1 / 3) s := by
    simpa using ((hasDerivAt_id s).div_const 3).const_add (if top then (2 / 3 : ℝ) else 0)
  exact ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk h)).deriv

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the leg of a coupon over the centre of a face: a vertical ribbon of length
`1 / 3`, framed by the first coordinate direction, directed upwards for the sign `+`. -/
theorem mem_legFigure_one (top : Bool) (a : C × Bool)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (legFigure top Block.one a).1 ↔ ∃ s ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ b > (0 : ℝ),
      ∃ c : ℝ, z = ((1 / 2, 1 / 2, (if top then 2 / 3 else 0) + s / 3),
        (0, 0, x * outward a.2 * (1 / 3)), (b, 0, c * (1 / 3)), a.1) := by
  have hy : (Block.one.app ((1 / 2 : ℝ), (1 / 2 : ℝ))).2 = 1 / 2 := by simp
  have key : ∀ s x b c : ℝ,
      ((leg top (1 / 2) s, (x * outward a.2) • deriv (leg top (1 / 2)) s,
        b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • deriv (leg top (1 / 2)) s, a.1) :
          (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) =
      ((1 / 2, 1 / 2, (if top then 2 / 3 else 0) + s / 3),
        (0, 0, x * outward a.2 * (1 / 3)), (b, 0, c * (1 / 3)), a.1) := by
    intro s x b c
    rw [deriv_leg_half, leg_half]
    simp
  simp only [legFigure, hy, mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, x, hx, b, hb, c, rfl⟩
    exact ⟨s, hs, x, hx, b, hb, c, key s x b c⟩
  · rintro ⟨s, hs, x, hx, b, hb, c, rfl⟩
    exact ⟨s, hs, x, hx, b, hb, c, (key s x b c).symm⟩

/-- Value. A coupon with one leg `(V, +)` below and one leg `(W, +)` above, coloured by
`f : V ⟶ W`, is drawn as one square coloured by `f`, in the plane of first coordinate `1 / 2`,
between the second coordinates `1 / 4` and `3 / 4` and the heights `1 / 3` and `2 / 3`; its
legs are the vertical ribbons over the centre of the square below and above it, of the colours
`V` and `W`, which run upwards. -/
theorem figure_coupon_of (V W : C) (f : V ⟶ W) :
    (∃ κ : unitSquare → ℝ × ℝ × ℝ,
      (figure (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, true)) f)).2 = {(κ, Arrow.mk f)} ∧
      ∀ q : unitSquare, κ q = (1 / 2, 1 / 4 + q.1.1 / 2, 1 / 3 + q.1.2 / 3)) ∧
    (∀ z ∈ (figure (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, true)) f)).1,
      z.1.1 = 1 / 2 ∧ z.1.2.1 = 1 / 2 ∧ 0 < z.2.1.2.2 ∧
        ((z.1.2.2 ≤ 1 / 3 ∧ z.2.2.2 = V) ∨ (2 / 3 ≤ z.1.2.2 ∧ z.2.2.2 = W))) ∧
    (∃ z ∈ (figure (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, true)) f)).1, z.1 = (1 / 2, 1 / 2, 0)) ∧
    ∃ z ∈ (figure (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, true)) f)).1, z.1 = (1 / 2, 1 / 2, 1) := by
  have e : figure (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true))
      (FreeMonoidalCategory.of (W, true)) f) =
      legFigure false Block.one (V, true) ⊔ legFigure true Block.one (W, true) ⊔
        (∅, {(unitSquare.domRestrict square, Arrow.mk f)}) := by
    show (⨆ z ∈ ([Block.one].zip [(V, true)]), legFigure false z.1 z.2) ⊔
      (⨆ z ∈ ([Block.one].zip [(W, true)]), legFigure true z.1 z.2) ⊔
      (∅, {(unitSquare.domRestrict square, Arrow.mk (𝟙 V ≫ f ≫ 𝟙 W))}) = _
    simp
  rw [e]
  refine ⟨⟨unitSquare.domRestrict square, ?_, fun q => rfl⟩, ?_, ?_, ?_⟩
  · simp [legFigure]
  · rintro z ((hz | hz) | hz)
    · obtain ⟨s, hs, x, hx, b, -, c, rfl⟩ := (mem_legFigure_one false (V, true) z).1 hz
      refine ⟨rfl, rfl, ?_, Or.inl ⟨?_, rfl⟩⟩
      · simp only [outward, if_true, mul_one]
        positivity
      · simp only [Bool.false_eq_true, if_false]
        linarith [hs.2]
    · obtain ⟨s, hs, x, hx, b, -, c, rfl⟩ := (mem_legFigure_one true (W, true) z).1 hz
      refine ⟨rfl, rfl, ?_, Or.inr ⟨?_, rfl⟩⟩
      · simp only [outward, if_true, mul_one]
        positivity
      · simp only [if_true]
        linarith [hs.1]
    · exact absurd hz (by simp)
  · refine ⟨_, Or.inl (Or.inl ((mem_legFigure_one false (V, true) _).2
      ⟨0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩)), ?_⟩
    simp
  · refine ⟨_, Or.inl (Or.inr ((mem_legFigure_one true (W, true) _).2
      ⟨1, ⟨zero_le_one, le_rfl⟩, 1, one_pos, 1, one_pos, 0, rfl⟩)), ?_⟩
    norm_num

/-- Value. A coupon between two strands of sign `-` has both legs directed downwards: the leg
below it leaves it and the leg above it enters it. -/
theorem figure_coupon_down (V : C) :
    (∀ z ∈ (figure (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, false))
        (FreeMonoidalCategory.of (V, false)) (𝟙 _))).1, z.2.1.2.2 < 0) ∧
    ∃ z ∈ (figure (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, false))
        (FreeMonoidalCategory.of (V, false)) (𝟙 _))).1, z.1 = (1 / 2, 1 / 2, 0) := by
  have e : (figure (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, false))
      (FreeMonoidalCategory.of (V, false)) (𝟙 _))).1 =
      (legFigure false Block.one (V, false)).1 ∪ (legFigure true Block.one (V, false)).1 := by
    show ((⨆ z ∈ ([Block.one].zip [(V, false)]), legFigure false z.1 z.2) ⊔
      (⨆ z ∈ ([Block.one].zip [(V, false)]), legFigure true z.1 z.2) ⊔ (∅, _)).1 = _
    simp
  rw [e]
  constructor
  · rintro z (hz | hz) <;>
    · obtain ⟨s, -, x, hx, b, -, c, rfl⟩ := (mem_legFigure_one _ (V, false) z).1 hz
      simp only [outward, Bool.false_eq_true, if_false]
      linarith
  · exact ⟨_, Or.inl ((mem_legFigure_one false (V, false) _).2
      ⟨0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩), by simp⟩

/-- Value. The colour of a coupon is its morphism read between the two rows bracketed to the
right: under a row of three strands bracketed to the left it is preceded by the inverse
associator. -/
theorem figure_coupon_colour_three (U V W X : C) (f : (U ⊗ V) ⊗ W ⟶ X) :
    (figure (RibbonDiagramB.coupon (((FreeMonoidalCategory.of (U, true)).tensor
        (FreeMonoidalCategory.of (V, true))).tensor (FreeMonoidalCategory.of (W, true)))
      (FreeMonoidalCategory.of (X, true)) f)).2 =
      {(unitSquare.domRestrict square, Arrow.mk ((α_ U V W).inv ≫ f))} := by
  show ((⨆ _z ∈ _, legFigure false _ _) ⊔ (⨆ _z ∈ _, legFigure true _ _) ⊔
    (∅, {(unitSquare.domRestrict square, Arrow.mk _)})).2 = _
  simp [legFigure, rowIso, tensorListAppend, endObjs, obj, signedObj, Prod.snd_iSup, tensorList]
  show Arrow.mk (((tensorListAppend [U, V] [W]) ≪≫ _).hom ≫ f ≫ 𝟙 X) = _
  show Arrow.mk ((((U ◁ 𝟙 (V ⊗ W)) ≫ (α_ U V W).inv) ≫
    ((𝟙 (U ⊗ V) ≫ (𝟙 U ⊗ₘ 𝟙 V)) ⊗ₘ 𝟙 W)) ≫ f ≫ 𝟙 X) = _
  simp

/-! ### Coloured points

The coloured points of a figure (`RibbonGraphB.Figure.points`) are the positions of the points of
its ribbons with their colours. The tests of this section name one coloured point of the
drawing of each construction; a drawing with the two sides of a crossing, the two halves of a
composite or of a juxtaposition, the two faces of a cup, or the two sides of a coupon exchanged
does not contain it. -/

/-- Parallel strands are drawn as the vertical ribbons over the points of the row. -/
theorem figure_id_eq (X : FreeMonoidalCategory (C × Bool)) :
    (RibbonDiagramB.id X : RibbonDiagramB C X X).figure = (boundary X).cylinder :=
  rfl

/-- A crossing is drawn as the figure of the braiding of the category of ribbon diagrams over
the square. -/
theorem figure_crossing_eq (X Y : FreeMonoidalCategory (C × Bool)) :
    (RibbonDiagramB.crossing X Y : RibbonDiagramB C _ _).figure =
      (boundary X).braidFigure (boundary Y) :=
  rfl

/-- A full twist is drawn as the figure of the twist of the category of ribbon diagrams over
the square. -/
theorem figure_twist_eq (X : FreeMonoidalCategory (C × Bool)) :
    (RibbonDiagramB.twist X : RibbonDiagramB C X X).figure =
      (boundary X).tubeFigure Block.fullTurn :=
  rfl

/-- In a crossing of two strands, the strand of the first colour passes in front: at the
height `1 / 3` it is in the front half of the square, at the point `(3 / 4, 1 / 4)`. -/
theorem mem_points_figure_crossing (V W : C) :
    (((3 / 4 : ℝ), (1 / 4 : ℝ), (1 / 3 : ℝ)), V) ∈
      (RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, true))).figure.points := by
  show _ ∈ (Boundary.braidFigure (point (V, true)) (point (W, true))).points
  rw [Boundary.braidFigure, Figure.points_sup, Boundary.points_tubeFigure]
  refine Or.inl ⟨((1 / 2, 1 / 2), (1, 0), V, true), rfl, 1 / 3, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [Block.cross_third, Block.app_comp]
  simp only [Block.lHalf, Block.front, Block.app_rect]
  norm_num

/-- A composite is drawn with its first factor in the lower half of the cube: the front strand
of a crossing followed by parallel strands is at the height `1 / 6` where it is at the height
`1 / 3` in the crossing. -/
theorem mem_points_figure_comp (V W : C) :
    (((3 / 4 : ℝ), (1 / 4 : ℝ), (1 / 6 : ℝ)), V) ∈
      ((RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, true))).comp (RibbonDiagramB.id _)).figure.points := by
  show _ ∈ (Figure.map (squeeze false) _ ⊔ Figure.map (squeeze true) _).points
  rw [Figure.points_sup, Figure.points_map]
  refine Or.inl ⟨_, mem_points_figure_crossing V W, ?_⟩
  simp only [squeeze, level, Bool.false_eq_true, if_false, Prod.mk.injEq, true_and]
  norm_num

/-- A juxtaposition is drawn with its first factor in the half `y < 1 / 2` of the cube: a strand
juxtaposed with the empty row is over the point `(1 / 2, 1 / 4)`. -/
theorem mem_points_figure_tensor (V : C) :
    (((1 / 2 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ)), V) ∈
      ((RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))).tensor
        (RibbonDiagramB.id FreeMonoidalCategory.unit)).figure.points := by
  show _ ∈ (Figure.map (Block.tube fun _ => Block.lHalf) (point (V, true)).cylinder ⊔
    Figure.map (Block.tube fun _ => Block.rHalf) (Boundary.empty : Boundary C).cylinder).points
  rw [Figure.points_sup, Figure.points_map, Boundary.points_cylinder]
  refine Or.inl ⟨((1 / 2, 1 / 2, 1 / 2), V),
    ⟨((1 / 2, 1 / 2), (1, 0), V, true), rfl, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
  simp only [Block.tube, Block.lHalf, Block.app_rect, Prod.mk.injEq, and_true]
  norm_num

/-- A cup is drawn with its ends on the top face of the cube: it starts at the point of the top
face over `(1 / 2, 1 / 4)`. -/
theorem mem_points_figure_cup (V : C) :
    (((1 / 2 : ℝ), (1 / 4 : ℝ), (1 : ℝ)), V) ∈ (RibbonDiagramB.cup V).figure.points := by
  show _ ∈ (Boundary.arcsFigure true 0 (point (V, true))).points
  rw [Boundary.points_arcsFigure]
  refine ⟨((1 / 2, 1 / 2), (1, 0), V, true), rfl, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  simp only [arc, arcBump, arcHeight, level, outward, if_true,
    smoothStep_of_le (by norm_num : (1 / 3 : ℝ) < 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3),
    Prod.mk.injEq, and_true]
  norm_num

/-- The square of a coupon stands upright in the plane of first coordinate `1 / 2`: its bottom
left corner is at the height `1 / 3` and its top right corner at the height `2 / 3`. -/
theorem square_corners :
    square (0, 0) = (1 / 2, 1 / 4, 1 / 3) ∧ square (1, 1) = (1 / 2, 3 / 4, 2 / 3) := by
  constructor <;> simp only [square, Prod.mk.injEq, true_and] <;> norm_num

/-- The leg of a coupon with one strand below it runs up from the bottom face: at the height
`1 / 6` it is over the centre of the square. -/
theorem mem_points_figure_coupon (V W : C)
    (f : obj (FreeMonoidalCategory.of (V, true)) ⟶ obj (FreeMonoidalCategory.of (W, true))) :
    (((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 6 : ℝ)), V) ∈
      (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, true)) f).figure.points := by
  show _ ∈ ((⨆ z ∈ [(Block.one, (V, true))], legFigure false z.1 z.2) ⊔
    (⨆ z ∈ [(Block.one, (W, true))], legFigure true z.1 z.2) ⊔ (∅, _)).points
  rw [Figure.points_sup, Figure.points_sup]
  refine Or.inl (Or.inl ?_)
  rw [Figure.points_iSup, mem_iUnion]
  refine ⟨(Block.one, (V, true)), ?_⟩
  rw [Figure.points_iSup, mem_iUnion]
  refine ⟨List.mem_singleton.2 rfl, ?_⟩
  show _ ∈ (legFigure false Block.one (V, true)).1.image (fun z => (z.1, z.2.2.2))
  rw [points_legFigure]
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  simp only [leg, Block.app_one, Bool.false_eq_true, if_false, Prod.mk.injEq, and_true,
    true_and]
  norm_num

/-- A leg of sign `-` keeps the colour of its strand, and not the dual one. -/
theorem mem_points_figure_coupon_neg (V : C) :
    (((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)), V) ∈
      (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, false))
        (FreeMonoidalCategory.of (V, false)) (𝟙 _)).figure.points := by
  show _ ∈ ((⨆ z ∈ [(Block.one, (V, false))], legFigure false z.1 z.2) ⊔
    (⨆ z ∈ [(Block.one, (V, false))], legFigure true z.1 z.2) ⊔ (∅, _)).points
  rw [Figure.points_sup, Figure.points_sup]
  refine Or.inl (Or.inl ?_)
  rw [Figure.points_iSup, mem_iUnion]
  refine ⟨(Block.one, (V, false)), ?_⟩
  rw [Figure.points_iSup, mem_iUnion]
  refine ⟨List.mem_singleton.2 rfl, ?_⟩
  show _ ∈ (legFigure false Block.one (V, false)).1.image (fun z => (z.1, z.2.2.2))
  rw [points_legFigure]
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  simpa using (leg_ends (1 / 2)).1

/-- A coupon with two strands above and two below keeps the order of the rows: on both faces
the first colour is at the point of second coordinate `1 / 4`. -/
theorem mem_points_figure_coupon_row (V W : C)
    (f : obj ((FreeMonoidalCategory.of (V, true)).tensor (FreeMonoidalCategory.of (W, true))) ⟶
      obj ((FreeMonoidalCategory.of (V, true)).tensor (FreeMonoidalCategory.of (W, true)))) :
    (((1 / 2 : ℝ), (1 / 4 : ℝ), (0 : ℝ)), V) ∈
        (RibbonDiagramB.coupon _ _ f).figure.points ∧
      (((1 / 2 : ℝ), (1 / 4 : ℝ), (1 : ℝ)), V) ∈
        (RibbonDiagramB.coupon _ _ f).figure.points := by
  have hy : ((Block.lHalf.comp Block.one).app ((1 / 2 : ℝ), (1 / 2 : ℝ))).2 = 1 / 4 := by
    rw [Block.app_comp, Block.app_one, Block.lHalf, Block.app_rect]
    norm_num
  let L := [(Block.lHalf.comp Block.one, (V, true)), (Block.rHalf.comp Block.one, (W, true))]
  have e : ∀ top, (((1 / 2 : ℝ), (1 / 4 : ℝ), if top then (1 : ℝ) else 0), V) ∈
      (⨆ z ∈ L, legFigure top z.1 z.2).points := fun top => by
    rw [Figure.points_iSup, mem_iUnion]
    refine ⟨(Block.lHalf.comp Block.one, (V, true)), ?_⟩
    rw [Figure.points_iSup, mem_iUnion]
    refine ⟨List.mem_cons_self, ?_⟩
    show _ ∈ (legFigure top _ (V, true)).1.image (fun z => (z.1, z.2.2.2))
    rw [points_legFigure]
    refine ⟨if top then 1 else 0, ⟨by cases top <;> simp, by cases top <;> simp⟩, ?_⟩
    rw [hy]
    cases top
    · simpa using (leg_ends (1 / 4)).1
    · simpa using (leg_ends (1 / 4)).2.2.2
  show _ ∈ ((⨆ z ∈ L, legFigure false z.1 z.2) ⊔ (⨆ z ∈ L, legFigure true z.1 z.2) ⊔
      (∅, _)).points ∧
    _ ∈ ((⨆ z ∈ L, legFigure false z.1 z.2) ⊔ (⨆ z ∈ L, legFigure true z.1 z.2) ⊔ (∅, _)).points
  rw [Figure.points_sup, Figure.points_sup]
  exact ⟨Or.inl (Or.inl (e false)), Or.inl (Or.inr (e true))⟩

/-- A change of bracketing that moves nothing keeps the colours of a two-strand row in order:
the first colour is over the point of second coordinate `1 / 4`. -/
theorem mem_points_figure_struct_row (V W : C) :
    (((1 / 2 : ℝ), (1 / 4 : ℝ), (0 : ℝ)), V) ∈
      (RibbonDiagramB.struct (𝟙 ((FreeMonoidalCategory.of (V, true)).tensor
        (FreeMonoidalCategory.of (W, true))))).figure.points := by
  show _ ∈ (⨆ z ∈ [((Block.lHalf.comp Block.one, Block.lHalf.comp Block.one), (V, true)),
      ((Block.rHalf.comp Block.one, Block.rHalf.comp Block.one), (W, true))],
    (point z.2).tubeFigure (Block.slide z.1.1 z.1.2)).points
  rw [Figure.points_iSup, mem_iUnion]
  refine ⟨((Block.lHalf.comp Block.one, Block.lHalf.comp Block.one), (V, true)), ?_⟩
  rw [Figure.points_iSup, mem_iUnion]
  refine ⟨List.mem_cons_self, ?_⟩
  rw [Boundary.points_tubeFigure]
  refine ⟨((1 / 2, 1 / 2), (1, 0), V, true), rfl, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  rw [Block.slide_of_le (by norm_num), Block.app_comp, Block.app_one]
  simp only [Block.lHalf, Block.app_rect]
  norm_num

/-- In a twist and in an inverse twist of two strands the row turns as a whole: half-way up it has
half its size and has made half a turn, so that the first strand, which starts over the point
`(1 / 2, 1 / 4)`, is over the point `(1 / 2, 5 / 8)`. -/
theorem mem_points_figure_twist_row (V W : C) :
    (((1 / 2 : ℝ), (5 / 8 : ℝ), (1 / 2 : ℝ)), V) ∈
        (RibbonDiagramB.twist ((FreeMonoidalCategory.of (V, true)).tensor
          (FreeMonoidalCategory.of (W, true)))).figure.points ∧
      (((1 / 2 : ℝ), (5 / 8 : ℝ), (1 / 2 : ℝ)), V) ∈
        (RibbonDiagramB.twistInv ((FreeMonoidalCategory.of (V, true)).tensor
          (FreeMonoidalCategory.of (W, true)))).figure.points := by
  have h : smoothStep (4 / 9) (5 / 9) (1 / 2) = 1 / 2 := by
    have := smoothStep_midpoint (a := 4 / 9) (b := 5 / 9) (by norm_num)
    norm_num at this
    exact this
  have hb : (Block.fullTurn (1 / 2)).app (1 / 2, 1 / 4) = (1 / 2, 5 / 8) := by
    rw [Block.fullTurn, smoothStep_of_ge (by norm_num) (by norm_num),
      smoothStep_of_le (by norm_num) (by norm_num), h,
      show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring]
    simp only [Block.spin, Block.app, Real.cos_pi, Real.sin_pi]
    norm_num
  have hm : ((1 / 2, 1 / 4), (1, 0), V, true) ∈
      (boundary ((FreeMonoidalCategory.of (V, true)).tensor
        (FreeMonoidalCategory.of (W, true)))).pts := by
    rw [boundary_tensor_of_pts]
    exact Or.inl rfl
  constructor
  · show _ ∈ ((boundary _).tubeFigure Block.fullTurn).points
    rw [Boundary.points_tubeFigure]
    refine ⟨_, hm, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [hb]
  · show _ ∈ ((boundary _).tubeFigure fun t => Block.fullTurn (1 - t)).points
    rw [Boundary.points_tubeFigure]
    refine ⟨_, hm, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hb]

end RibbonDiagramB
