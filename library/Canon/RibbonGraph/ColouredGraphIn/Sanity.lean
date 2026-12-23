/-
Tests for the coloured ribbon graphs of an oriented manifold, as figures.
-/
import Canon.RibbonGraph.ColouredGraphIn
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.Dumbbell
import Canon.Lemmas.RibbonGraph.InManifoldFigure
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Lemmas.RibbonGraph.LoopFraming
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.RibbonGraph.SphereGraph
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Tests for `RibbonGraphB.IsColouredGraphIn`

* Link with the structure `RibbonGraphB.InManifold`: the property, which asks for a diagram and
  an embedding of a neighbourhood of it, holds exactly of the points, ribbons and coupons of a
  ribbon graph of the manifold, and that graph is unique.
* Examples: the empty graph of any manifold; every closed ribbon diagram of the cube, in space
  and in the 3-sphere; an annulus; two coupons joined by a band, with the objects that the band
  contributes to the two coupons; the same graph coloured by rational vector spaces, with the
  diagonal map `ℚ → ℚ²` on a coupon; a strand through a coupon: a band coloured `ℚ` below the
  coupon of the diagonal map and a band coloured `ℚ²` above it.
* Non-examples: a single point; points without bands and coupons; bands or coupons without
  points; a non-compact set; one core with two colours; any non-empty figure of the real line.
* Properties: compactness; the points are those of the bands and of the coupons; one colour and
  one direction at each point of a band; the framing is transverse; the coupons are embedded
  squares, taken with all their parametrisations; the colour of a coupon is the colour of a
  coupon of a diagram that draws the graph; transport by orientation-preserving diffeomorphisms.
-/

namespace RibbonGraphB.ColouredGraphInSanity

universe v u

open CategoryTheory MonoidalCategory Set Module
open scoped Manifold ContDiff

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {S : Set M}
  {R : Set (Σ x : M, TangentSpace I x × TangentSpace I x × C)}
  {K : Set ((unitSquare → M) × Arrow C)}

/-! ### Link with the structure of ribbon graphs in a manifold -/

/-- Link. The property holds exactly of the points, the ribbons and the coupons of the ribbon
graphs of the manifold, in the sense of the structure `RibbonGraphB.InManifold`: the empty
figure belongs to the empty graph, and a figure drawn by a diagram to the graph of the
drawing. -/
theorem isColouredGraphIn_iff_exists_inManifold :
    IsColouredGraphIn o S R K ↔
      ∃ T : InManifold C o, T.support = S ∧ T.strands = R ∧ T.coupons = K := by
  constructor
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨Λ, U, ψ, hU, hΛ, hψ, hinj, ho, rfl, hF⟩)
    · exact ⟨InManifold.void o, InManifold.void_support o, rfl, rfl⟩
    · exact ⟨(InManifold.Drawing.mk Λ U ψ hU hΛ hψ hinj ho).graph,
        InManifold.Drawing.support_graph _, congrArg Prod.fst hF, congrArg Prod.snd hF⟩
  · rintro ⟨T, rfl, rfl, rfl⟩
    rcases T.exists_drawing with ⟨h1, h2, h3⟩ | ⟨P, h1, h2⟩
    · exact Or.inl ⟨T.support_eq_carrier.trans h1, h2, h3⟩
    · exact Or.inr ⟨P.diagram, P.nhd, P.chart, P.2.1, P.2.2.1, P.2.2.2.1, P.2.2.2.2.1,
        P.2.2.2.2.2, h1.trans T.support_eq_carrier.symm, h2⟩

/-- Link. The points, the ribbons and the coupons of a ribbon graph of the manifold form a
coloured ribbon graph in the sense of the property. -/
theorem isColouredGraphIn_of_inManifold (T : InManifold C o) :
    IsColouredGraphIn o T.support T.strands T.coupons :=
  isColouredGraphIn_iff_exists_inManifold.2 ⟨T, rfl, rfl, rfl⟩

/-- Link. The property holds exactly when some ribbon graph of the manifold has the set `S` as
its carrier and the pair `(R, K)` as its figure. -/
theorem isColouredGraphIn_iff_exists_figure :
    IsColouredGraphIn o S R K ↔ ∃ T : InManifold C o, T.carrier = S ∧ T.figure = (R, K) :=
  isColouredGraphIn_iff_exists_inManifold.trans
    ⟨fun ⟨T, hS, hR, hK⟩ => ⟨T, T.support_eq_carrier.symm.trans hS, Prod.ext hR hK⟩,
      fun ⟨T, hS, hF⟩ =>
        ⟨T, T.support_eq_carrier.trans hS, congrArg Prod.fst hF, congrArg Prod.snd hF⟩⟩

/-- Link. The ribbon graph of the manifold with the given points, ribbons and coupons is
unique. -/
theorem existsUnique_inManifold (h : IsColouredGraphIn o S R K) :
    ∃! T : InManifold C o, T.support = S ∧ T.strands = R ∧ T.coupons = K := by
  obtain ⟨T, hS, hR, hK⟩ := isColouredGraphIn_iff_exists_inManifold.1 h
  exact ⟨T, ⟨hS, hR, hK⟩, fun T' ⟨hS', hR', hK'⟩ =>
    InManifold.ext
      ((T'.support_eq_carrier.symm.trans (hS'.trans hS.symm)).trans T.support_eq_carrier)
      (hR'.trans hR.symm) (hK'.trans hK.symm)⟩

/-! ### Examples -/

/-- Example. The empty figure is a coloured ribbon graph in every oriented manifold, of any
dimension. -/
theorem isColouredGraphIn_empty (o : Manifold.Orientation I M) :
    IsColouredGraphIn (C := C) o ∅ ∅ ∅ :=
  isColouredGraphIn_iff_exists_inManifold.2 ⟨InManifold.void o, InManifold.void_support o, rfl, rfl⟩

/-- Example. Every ribbon diagram of the cube without free ends is a coloured ribbon graph in
space with its standard orientation: its points are the points of the diagram, and its ribbons
and coupons are those of the figure of the diagram. -/
theorem isColouredGraphIn_space (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    IsColouredGraphIn spaceManifoldOrientation Λ.support
      (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id Λ.figure).1
      (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id Λ.figure).2 :=
  isColouredGraphIn_iff_exists_inManifold.2
    ⟨spaceGraph Λ, (spaceDrawing Λ).support_graph.trans (image_id _), rfl, rfl⟩

/-- Example. Every ribbon diagram of the cube without free ends, read through the inverse
stereographic projection, is a coloured ribbon graph in the 3-sphere with its standard
orientation. -/
theorem isColouredGraphIn_sphere (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    IsColouredGraphIn (Manifold.sphereOrientation 3)
      ((fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) '' Λ.support)
      (Figure.image (𝓡 3) (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2])
        Λ.figure).1
      (Figure.image (𝓡 3) (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2])
        Λ.figure).2 :=
  isColouredGraphIn_iff_exists_inManifold.2 ⟨sphereGraph Λ, sphereGraph_support Λ, rfl, rfl⟩

/-- Example, an annulus. The circle `RibbonGraphB.Diagram.loopStrand` of the cube, framed
towards the viewer, coloured by `X` and directed by `ε`, is a coloured ribbon graph in space:
a knot coloured by an object.  It has no coupon, and all its points have the colour `X`. -/
theorem isColouredGraphIn_loop (X : C) (ε : Bool) :
    ∃ (S : Set (ℝ × ℝ × ℝ)) (R : Set (Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x ×
        TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C)),
      IsColouredGraphIn spaceManifoldOrientation S R ∅ ∧ S = Diagram.loopStrand '' Icc 0 1 ∧
        R.Nonempty ∧ ∀ z ∈ R, z.2.2.2 = X := by
  have hΛ := isColouredGraphIn_space
    (Diagram.loop (C := C) Boundary.empty_pts Boundary.empty_pts X ε)
  have hK : (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
      (Diagram.loop (C := C) Boundary.empty_pts Boundary.empty_pts X ε).figure).2 = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro w ⟨w₀, ⟨c, -⟩, -⟩
    exact c.elim0
  rw [hK] at hΛ
  refine ⟨_, _, hΛ, ?_, ?_, ?_⟩
  · ext p
    constructor
    · rintro (hp | hp)
      · obtain ⟨_, ⟨r, rfl⟩, hp⟩ := hp
        exact hp
      · obtain ⟨_, ⟨c, rfl⟩, -⟩ := hp
        exact c.elim0
    · exact fun hp => Or.inl (mem_iUnion.2 ⟨(0 : Fin 1), hp⟩)
  · refine ⟨_, mem_image_of_mem _ ((Diagram.mem_figure_loop Boundary.empty_pts
      Boundary.empty_pts X ε _).2 ⟨0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩)⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨s, -, a, -, b, -, c, rfl⟩ :=
      (Diagram.mem_figure_loop Boundary.empty_pts Boundary.empty_pts X ε z).1 hz
    rfl

/-- Example, with coupons and their colours. Two coupons joined by a band, drawn in the cube
and read through the inverse stereographic projection, form a coloured ribbon graph in the
3-sphere.  Its coupons are exactly the squares that are, up to parametrisation, the image of
one of the two rectangles of the diagram, each with the morphism that colours this rectangle,
and all its bands have the colour `X` of the band of the diagram.

The lower coupon has no band on its bottom base and the upper one none on its top base, so
these bases carry the unit object.  On the top base of the lower coupon and on the bottom base
of the upper one the band contributes `X` when it is directed upwards and the dual of `X` when
it is directed downwards.  So every coupon of the graph is coloured by a morphism from the unit
object to `X` or to its dual, or by a morphism from `X` or its dual to the unit object. -/
theorem isColouredGraphIn_dumbbell (ε : Bool) (col : (dumbbellGraph ε).Colouring C) :
    ∃ (S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (R : Set (Σ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C))
      (K : Set ((unitSquare → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) × Arrow C)),
      IsColouredGraphIn (Manifold.sphereOrientation 3) S R K ∧
        Knot.stereoInv !₂[1 / 2, 1 / 2, 1 / 2] ∈ S ∧
        (∀ w, w ∈ K ↔ ∃ c : Fin 2, w.2 = Arrow.mk (col.coupon c) ∧
          IsSameCoupon (fun q : unitSquare => Knot.stereoInv
            !₂[(Diagram.dumbbellPlaque c q).1, (Diagram.dumbbellPlaque c q).2.1,
              (Diagram.dumbbellPlaque c q).2.2]) w.1) ∧
        (∀ z ∈ R, z.2.2.2 = col.ribbon 0) ∧
        ∀ w ∈ K,
          (w.2.left = 𝟙_ C ∧ w.2.right = if ε then col.ribbon 0 else (col.ribbon 0)ᘁ) ∨
            (w.2.left = (if ε then col.ribbon 0 else (col.ribbon 0)ᘁ) ∧ w.2.right = 𝟙_ C) := by
  refine ⟨_, _, _, isColouredGraphIn_sphere
    (Diagram.dumbbell Boundary.empty_pts Boundary.empty_pts ε col), ?_, fun w => ?_, ?_, ?_⟩
  · refine ⟨((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)), Or.inl (mem_iUnion.2 ⟨(0 : Fin 1),
      (1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩), rfl⟩
    show Diagram.dumbbellStrand (1 / 2) = _
    rw [Diagram.dumbbellStrand_apply]
    norm_num
  · constructor
    · rintro ⟨w₀, ⟨c, rfl⟩, hf, hs⟩
      exact ⟨c, hf, hs⟩
    · rintro ⟨c, hf, hs⟩
      exact ⟨_, ⟨c, rfl⟩, hf, hs⟩
  · rintro _ ⟨z, ⟨r, s, -, a, -, b, -, c, rfl⟩, rfl⟩
    have hr : ∀ r' : Fin 1, col.ribbon r' = col.ribbon 0 :=
      fun r' => congrArg col.ribbon (Subsingleton.elim r' 0)
    exact hr r
  · rintro w ⟨w₀, ⟨c, rfl⟩, hf, -⟩
    have hf' : w.2 = Arrow.mk (col.coupon c) := hf
    rw [hf']
    fin_cases c
    · exact Or.inl (by cases ε <;> exact ⟨rfl, rfl⟩)
    · exact Or.inr (by cases ε <;> exact ⟨rfl, rfl⟩)

/-- Example over the rational vector spaces. In the category of finite-dimensional vector
spaces over `ℚ`, whose unit object is `ℚ`, the 3-sphere contains a coloured ribbon graph of two
coupons joined by a band directed upwards: the band is coloured by `ℚ²`, the lower coupon, with
nothing attached below it and the band above it, by the diagonal map `ℚ → ℚ²`, and the upper
coupon by the sum of the coordinates `ℚ² → ℚ`. -/
theorem isColouredGraphIn_dumbbell_diagonal :
    ∃ (S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (R : Set (Σ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × FGModuleCat.{0} ℚ))
      (K : Set ((unitSquare → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ×
        Arrow (FGModuleCat.{0} ℚ))),
      IsColouredGraphIn (Manifold.sphereOrientation 3) S R K ∧
        (∀ z ∈ R, z.2.2.2 = FGModuleCat.of ℚ (ℚ × ℚ)) ∧
        (∃ w, (w, Arrow.mk (FGModuleCat.ofHom (LinearMap.prod LinearMap.id LinearMap.id) :
          𝟙_ (FGModuleCat.{0} ℚ) ⟶ FGModuleCat.of ℚ (ℚ × ℚ))) ∈ K) ∧
        ∃ w, (w, Arrow.mk (FGModuleCat.ofHom (LinearMap.coprod LinearMap.id LinearMap.id) :
          FGModuleCat.of ℚ (ℚ × ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ))) ∈ K := by
  let col : (dumbbellGraph true).Colouring (FGModuleCat.{0} ℚ) :=
    { ribbon := fun _ => FGModuleCat.of ℚ (ℚ × ℚ)
      coupon := fun c => match c with
        | ⟨0, _⟩ => (FGModuleCat.ofHom (LinearMap.prod LinearMap.id LinearMap.id) :
            𝟙_ (FGModuleCat.{0} ℚ) ⟶ FGModuleCat.of ℚ (ℚ × ℚ))
        | ⟨1, _⟩ => (FGModuleCat.ofHom (LinearMap.coprod LinearMap.id LinearMap.id) :
            FGModuleCat.of ℚ (ℚ × ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) }
  obtain ⟨S, R, K, h, -, hK, hR, -⟩ := isColouredGraphIn_dumbbell true col
  exact ⟨S, R, K, h, hR, ⟨_, (hK _).2 ⟨0, rfl, IsSameCoupon.refl _⟩⟩,
    ⟨_, (hK _).2 ⟨1, rfl, IsSameCoupon.refl _⟩⟩⟩

/-- Example, a strand through a coupon, over the rational vector spaces. Space contains a
coloured ribbon graph with a coupon coloured by the diagonal map `ℚ → ℚ²`, a band coloured by
`ℚ` that ends at the middle of the bottom base of this coupon, and a band coloured by `ℚ²` that
starts at the middle of its top base.  A ribbon graph of a manifold has no free ends: the two
bands end on two further coupons, below and above, coloured by any morphisms `f` from the unit
object to `ℚ` and `g` from `ℚ²` to the unit object. -/
theorem isColouredGraphIn_strand_diagonal
    (f : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ FGModuleCat.of ℚ ℚ)
    (g : FGModuleCat.of ℚ (ℚ × ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) :
    ∃ (S : Set (ℝ × ℝ × ℝ))
      (R : Set (Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x ×
        TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × FGModuleCat.{0} ℚ))
      (K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow (FGModuleCat.{0} ℚ))),
      IsColouredGraphIn spaceManifoldOrientation S R K ∧
        ∃ (w : unitSquare → ℝ × ℝ × ℝ) (z z' : Σ x : ℝ × ℝ × ℝ,
            TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × FGModuleCat.{0} ℚ),
          (w, Arrow.mk (FGModuleCat.ofHom (LinearMap.prod LinearMap.id LinearMap.id) :
            FGModuleCat.of ℚ ℚ ⟶ FGModuleCat.of ℚ (ℚ × ℚ))) ∈ K ∧
          z ∈ R ∧ z.2.2.2 = FGModuleCat.of ℚ ℚ ∧
          z.1 = w ⟨(1 / 2, 0), ⟨by norm_num, by norm_num⟩, ⟨le_rfl, zero_le_one⟩⟩ ∧
          z' ∈ R ∧ z'.2.2.2 = FGModuleCat.of ℚ (ℚ × ℚ) ∧
          z'.1 = w ⟨(1 / 2, 1), ⟨by norm_num, by norm_num⟩, ⟨zero_le_one, le_rfl⟩⟩ := by
  let d : FGModuleCat.of ℚ ℚ ⟶ FGModuleCat.of ℚ (ℚ × ℚ) :=
    FGModuleCat.ofHom (LinearMap.prod LinearMap.id LinearMap.id)
  let c₀ : RibbonDiagramB (FGModuleCat.{0} ℚ) FreeMonoidalCategory.unit
      (FreeMonoidalCategory.of (FGModuleCat.of ℚ ℚ, true)) :=
    RibbonDiagramB.coupon _ _ f
  let c₁ : RibbonDiagramB (FGModuleCat.{0} ℚ) (FreeMonoidalCategory.of (FGModuleCat.of ℚ ℚ, true))
      (FreeMonoidalCategory.of (FGModuleCat.of ℚ (ℚ × ℚ), true)) :=
    RibbonDiagramB.coupon _ _ d
  let c₂ : RibbonDiagramB (FGModuleCat.{0} ℚ)
      (FreeMonoidalCategory.of (FGModuleCat.of ℚ (ℚ × ℚ), true)) FreeMonoidalCategory.unit :=
    RibbonDiagramB.coupon _ _ g
  have hT := RibbonDiagramB.isDrawn (c₀.comp (c₁.comp c₂))
  have hfig := figure_drawnGraph (c₀.comp (c₁.comp c₂)) hT
  have hy : (Block.one.app (1 / 2, 1 / 2)).2 = 1 / 2 := by
    simp [Block.app, Block.one]
  have e : (RibbonDiagramB.rowIso (FreeMonoidalCategory.of (FGModuleCat.of ℚ ℚ, true))).hom ≫ d ≫
      (RibbonDiagramB.rowIso (FreeMonoidalCategory.of (FGModuleCat.of ℚ (ℚ × ℚ), true))).inv =
      d := by
    show 𝟙 _ ≫ d ≫ 𝟙 _ = d
    rw [Category.id_comp, Category.comp_id]
  have h1K : (unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk d) ∈ c₁.figure.2 :=
    Or.inr (congrArg (fun k : tensorList (RibbonDiagramB.endObjs
      (FreeMonoidalCategory.of (FGModuleCat.of ℚ ℚ, true))) ⟶ tensorList (RibbonDiagramB.endObjs
        (FreeMonoidalCategory.of (FGModuleCat.of ℚ (ℚ × ℚ), true))) =>
      (unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk k)) e.symm)
  have h1R : (RibbonDiagramB.leg false (Block.one.app (1 / 2, 1 / 2)).2 1,
      ((1 : ℝ) * outward true) •
        deriv (RibbonDiagramB.leg false (Block.one.app (1 / 2, 1 / 2)).2) 1,
      (1 : ℝ) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        (0 : ℝ) • deriv (RibbonDiagramB.leg false (Block.one.app (1 / 2, 1 / 2)).2) 1,
      FGModuleCat.of ℚ ℚ) ∈ c₁.figure.1 := by
    simp only [c₁, RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends,
      RibbonDiagramB.rowIso, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton,
      iSup_iSup_eq_left, Iso.refl_hom, Iso.refl_inv]
    exact Or.inl (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, 1, one_pos, 1, one_pos, 0, rfl⟩)
  have h1R' : (RibbonDiagramB.leg true (Block.one.app (1 / 2, 1 / 2)).2 0,
      ((1 : ℝ) * outward true) •
        deriv (RibbonDiagramB.leg true (Block.one.app (1 / 2, 1 / 2)).2) 0,
      (1 : ℝ) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        (0 : ℝ) • deriv (RibbonDiagramB.leg true (Block.one.app (1 / 2, 1 / 2)).2) 0,
      FGModuleCat.of ℚ (ℚ × ℚ)) ∈ c₁.figure.1 := by
    simp only [c₁, RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends,
      RibbonDiagramB.rowIso, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton,
      iSup_iSup_eq_left, Iso.refl_hom, Iso.refl_inv]
    exact Or.inl (Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩)
  have hleg : RibbonDiagramB.leg false (Block.one.app (1 / 2, 1 / 2)).2 1 =
      RibbonDiagramB.square (1 / 2, 0) := by
    rw [hy]
    simp only [RibbonDiagramB.leg, RibbonDiagramB.square,
      smoothStep_of_ge (by norm_num : (1 / 3 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 1)]
    norm_num
  have hleg' : RibbonDiagramB.leg true (Block.one.app (1 / 2, 1 / 2)).2 0 =
      RibbonDiagramB.square (1 / 2, 1) := by
    rw [hy]
    simp only [RibbonDiagramB.leg, RibbonDiagramB.square,
      smoothStep_of_le (by norm_num : (1 / 3 : ℝ) < 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    norm_num
  have hTK : (squeeze true ∘ (squeeze false ∘ unitSquare.domRestrict RibbonDiagramB.square),
      Arrow.mk d) ∈ (c₀.comp (c₁.comp c₂)).figure.2 :=
    Or.inr ⟨_, Or.inl ⟨_, h1K, rfl⟩, rfl⟩
  have hTR := fun z (hz : z ∈ c₁.figure.1) =>
    (show (Figure.map (squeeze true) (Figure.map (squeeze false) (c₁.figure))).1 ⊆
      (c₀.comp (c₁.comp c₂)).figure.1 from fun z hz => Or.inr (by
        obtain ⟨z', hz', rfl⟩ := hz
        exact ⟨z', Or.inl hz', rfl⟩))
      (mem_image_of_mem _ (mem_image_of_mem _ hz))
  refine ⟨_, _, _, isColouredGraphIn_of_inManifold (drawnGraph _ hT), ?_⟩
  rw [show (drawnGraph _ hT).coupons = _ from congrArg Prod.snd hfig,
    show (drawnGraph _ hT).strands = _ from congrArg Prod.fst hfig]
  refine ⟨squeeze true ∘ (squeeze false ∘ unitSquare.domRestrict RibbonDiagramB.square), _, _,
    ⟨_, hTK, rfl, IsSameCoupon.refl _⟩, mem_image_of_mem _ (hTR _ h1R), rfl, ?_,
    mem_image_of_mem _ (hTR _ h1R'), rfl, ?_⟩
  · show id (squeeze true (squeeze false (RibbonDiagramB.leg false _ 1))) = _
    rw [hleg]
    rfl
  · show id (squeeze true (squeeze false (RibbonDiagramB.leg true _ 0))) = _
    rw [hleg']
    rfl

/-! ### Non-examples -/

/-- Non-example. A single point, whatever its decoration, is not a ribbon graph: a band and a
coupon have more than one point. -/
theorem not_isColouredGraphIn_singleton (x : M) : ¬ IsColouredGraphIn o {x} R K := by
  intro h
  obtain ⟨T, hS, -, -⟩ := isColouredGraphIn_iff_exists_inManifold.1 h
  exact T.support_ne_singleton x hS

/-- Non-example. A non-empty set of points without bands and without coupons is not a ribbon
graph. -/
theorem not_isColouredGraphIn_of_nonempty (hS : S.Nonempty) :
    ¬ IsColouredGraphIn (C := C) o S ∅ ∅ := by
  intro h
  obtain ⟨T, rfl, hR, hK⟩ := isColouredGraphIn_iff_exists_inManifold.1 h
  obtain ⟨x, hx⟩ := hS
  rw [T.support_eq_figure, hR, hK] at hx
  simp at hx

/-- Non-example. Coloured points of bands without any point of the graph do not form a ribbon
graph: the points of the bands are points of the graph. -/
theorem not_isColouredGraphIn_empty_of_strands (hR : R.Nonempty) :
    ¬ IsColouredGraphIn o ∅ R K := by
  intro h
  obtain ⟨T, hS, rfl, -⟩ := isColouredGraphIn_iff_exists_inManifold.1 h
  obtain ⟨z, hz⟩ := hR
  have := T.fst_mem_support_of_mem_strands hz
  rw [hS] at this
  exact this

/-- Non-example. Coupons without any point of the graph do not form a ribbon graph: the points
of the coupons are points of the graph. -/
theorem not_isColouredGraphIn_empty_of_coupons (hK : K.Nonempty) :
    ¬ IsColouredGraphIn o ∅ R K := by
  intro h
  obtain ⟨T, hS, -, rfl⟩ := isColouredGraphIn_iff_exists_inManifold.1 h
  obtain ⟨w, hw⟩ := hK
  have := T.range_subset_support_of_mem_coupons hw
    (mem_range_self ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩)
  rw [hS] at this
  exact this

/-- Non-example. The whole of space is not a ribbon graph, whatever its decoration: a ribbon
graph is compact. -/
theorem not_isColouredGraphIn_univ
    {R : Set (Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x ×
      TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C)}
    {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)} :
    ¬ IsColouredGraphIn spaceManifoldOrientation univ R K := by
  intro h
  obtain ⟨T, hS, -, -⟩ := isColouredGraphIn_iff_exists_inManifold.1 h
  have h := T.isCompact_support
  rw [hS] at h
  exact noncompact_univ (ℝ × ℝ × ℝ) h

/-- Non-example. The real line contains no ribbon graph with a point, for any orientation: a
manifold with such a graph has dimension three. -/
theorem eq_empty_of_isColouredGraphIn_real {o : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ} {S : Set ℝ}
    {R : Set (Σ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x × TangentSpace 𝓘(ℝ, ℝ) x × C)}
    {K : Set ((unitSquare → ℝ) × Arrow C)} (h : IsColouredGraphIn o S R K) : S = ∅ := by
  obtain ⟨T, rfl, -, -⟩ := isColouredGraphIn_iff_exists_inManifold.1 h
  by_contra hne
  have h3 := T.finrank_eq_three (nonempty_iff_ne_empty.2 hne)
  rw [Module.finrank_self] at h3
  norm_num at h3

/-! ### Properties -/

/-- Property. A ribbon graph is compact. -/
theorem isCompact_of_isColouredGraphIn (h : IsColouredGraphIn o S R K) : IsCompact S := by
  obtain ⟨T, rfl, -, -⟩ := isColouredGraphIn_iff_exists_inManifold.1 h
  exact T.isCompact_support

/-- Property. A ribbon graph is the union of its bands, annuli and coupons: its points are the
points of the cores recorded in `R` and the points of the squares recorded in `K`. -/
theorem eq_union_of_isColouredGraphIn (h : IsColouredGraphIn o S R K) :
    S = Sigma.fst '' R ∪ ⋃ w ∈ K, range w.1 := by
  obtain ⟨T, rfl, rfl, rfl⟩ := isColouredGraphIn_iff_exists_inManifold.1 h
  exact T.support_eq_figure

/-- Property. The decoration determines the set of points. -/
theorem eq_of_isColouredGraphIn {S' : Set M} (h : IsColouredGraphIn o S R K)
    (h' : IsColouredGraphIn o S' R K) : S = S' :=
  (eq_union_of_isColouredGraphIn h).trans (eq_union_of_isColouredGraphIn h').symm

/-- Property. A manifold that contains a ribbon graph with a point has dimension three. -/
theorem finrank_eq_three_of_isColouredGraphIn (h : IsColouredGraphIn o S R K)
    (hS : S.Nonempty) : finrank ℝ E = 3 := by
  obtain ⟨T, rfl, -, -⟩ := isColouredGraphIn_iff_exists_inManifold.1 h
  exact T.finrank_eq_three hS

/-- Property. Every band and every annulus carries one object and one direction: two entries
of `R` at the same point have the same colour, and their tangent vectors are positive multiples
of each other. -/
theorem colour_eq_of_isColouredGraphIn (h : IsColouredGraphIn o S R K) {x : M}
    {τ n τ' n' : TangentSpace I x} {X X' : C}
    (hz : (⟨x, τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ R)
    (hz' : (⟨x, τ', n', X'⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ R) :
    X = X' ∧ ∃ t : ℝ, 0 < t ∧ τ' = t • τ := by
  obtain ⟨T, -, rfl, -⟩ := isColouredGraphIn_iff_exists_inManifold.1 h
  exact T.eq_of_mem_strands hz hz'

/-- Non-example. A core that carries two different colours at one point is not part of a
ribbon graph. -/
theorem not_isColouredGraphIn_of_two_colours {x : M} {τ n τ' n' : TangentSpace I x} {X X' : C}
    (hX : X ≠ X')
    (hz : (⟨x, τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ R)
    (hz' : (⟨x, τ', n', X'⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ R) :
    ¬ IsColouredGraphIn o S R K :=
  fun h => hX (colour_eq_of_isColouredGraphIn h hz hz').1

/-- Property. The framing is nowhere tangent to the core: at every entry of `R` the tangent
vector and the framing vector are linearly independent. -/
theorem linearIndependent_of_isColouredGraphIn (h : IsColouredGraphIn o S R K) {x : M}
    {τ n : TangentSpace I x} {X : C}
    (hz : (⟨x, τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ R) :
    LinearIndependent ℝ ![τ, n] := by
  obtain ⟨T, -, rfl, -⟩ := isColouredGraphIn_iff_exists_inManifold.1 h
  exact T.linearIndependent_of_mem_strands hz

/-- Property. Only the direction of a band and the side marked by its framing are recorded:
with a tangent vector `R` contains its positive multiples, and with a framing vector its
positive multiples and their sums with multiples of the tangent vector. -/
theorem smul_mem_of_isColouredGraphIn (h : IsColouredGraphIn o S R K) {x : M}
    {τ n : TangentSpace I x} {X : C}
    (hz : (⟨x, τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ R) {t b : ℝ}
    (ht : 0 < t) (hb : 0 < b) (c : ℝ) :
    (⟨x, t • τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ R ∧
      (⟨x, τ, b • n + c • τ, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ R := by
  obtain ⟨T, -, rfl, -⟩ := isColouredGraphIn_iff_exists_inManifold.1 h
  exact ⟨T.smul_tangent_mem_strands hz ht, T.add_framing_mem_strands hz hb c⟩

/-- Property. A coupon is an embedded square, and `K` contains it with all the
parametrisations that keep its two bases and their direction. -/
theorem coupon_of_isColouredGraphIn (h : IsColouredGraphIn o S R K) {w : unitSquare → M}
    {f : Arrow C} (hw : (w, f) ∈ K) :
    Function.Injective w ∧ Continuous w ∧ range w ⊆ S ∧
      ∀ w' : unitSquare → M, IsSameCoupon w w' → (w', f) ∈ K := by
  obtain ⟨T, rfl, -, rfl⟩ := isColouredGraphIn_iff_exists_inManifold.1 h
  exact ⟨(T.injective_of_mem_coupons hw).1, (T.injective_of_mem_coupons hw).2,
    T.range_subset_support_of_mem_coupons hw, fun w' hw' => T.mem_coupons_of_isSameCoupon hw hw'⟩

/-- Property, the colours of the coupons. Every coupon of a coloured ribbon graph is the image
of a coupon `c` of a ribbon diagram of the cube that draws the graph, and its colour is the
colour of `c`: a morphism from the object carried by the bottom base of `c`, the tensor product
of the objects contributed by the bands attached there, to the object carried by its top
base. -/
theorem exists_coupon_of_isColouredGraphIn (h : IsColouredGraphIn o S R K)
    {w : unitSquare → M} {f : Arrow C} (hw : (w, f) ∈ K) :
    ∃ (P : InManifold.Drawing C o) (c : Fin P.diagram.graph.coupons),
      P.chart '' P.diagram.support = S ∧ Figure.image I P.chart P.diagram.figure = (R, K) ∧
        IsSameCoupon (fun q : unitSquare => P.chart (P.diagram.plaque c q)) w ∧
        f = Arrow.mk (P.diagram.colouring.coupon c) ∧
        f.left = P.diagram.graph.baseColour P.diagram.colouring.ribbon c false ∧
        f.right = P.diagram.graph.baseColour P.diagram.colouring.ribbon c true := by
  obtain ⟨T, rfl, rfl, rfl⟩ := isColouredGraphIn_iff_exists_inManifold.1 h
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact absurd hw (notMem_empty _)
  · obtain ⟨w₀, ⟨c, rfl⟩, hf, hs⟩ := hw
    have hf' : f = Arrow.mk (P.diagram.colouring.coupon c) := hf
    subst hf'
    exact ⟨P, c, P.support_graph.symm, rfl, hs, rfl, rfl, rfl⟩

/-- Property. An orientation-preserving diffeomorphism carries coloured ribbon graphs to
coloured ribbon graphs: points are moved by the map, tangent and framing vectors by its
differential, squares by composition, and the colours are kept. -/
theorem isColouredGraphIn_image {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {o' : Manifold.Orientation I' M'} (h : IsColouredGraphIn o S R K)
    (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ) :
    IsColouredGraphIn o' (ψ '' S)
      ((fun z => (⟨ψ z.1, mfderiv I I' ψ z.1 z.2.1, mfderiv I I' ψ z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : M', TangentSpace I' x × TangentSpace I' x × C)) '' R)
      ((fun w => (ψ ∘ w.1, w.2)) '' K) := by
  obtain ⟨T, rfl, rfl, rfl⟩ := isColouredGraphIn_iff_exists_inManifold.1 h
  exact isColouredGraphIn_iff_exists_inManifold.2
    ⟨T.mapDiffeomorph ψ hψ, T.mapDiffeomorph_support ψ hψ, rfl, rfl⟩

end RibbonGraphB.ColouredGraphInSanity
