/-
Tests for ribbon graphs presented by closed diagrams.
-/
import Canon.Published2.ColouredRibbonGraph.Presented
import Canon.Skein.Module.RibbonCoefficients.Sanity

/-!
# Tests for ribbon graphs presented by diagrams

* The points of the graph are the images of the points of the diagram, its ribbons and coupons are
  the image of the figure of the diagram, and the embedding of the cube carries the graph presented
  in space onto the graph presented in the cube.
* Examples in space: the empty diagram presents the empty graph, a coupon without legs presents a
  rectangle, and the unknot a graph with a point.
* Diagrams with the same figure present the same graph.  The two framings of an annulus present
  different graphs of space.
* The unknot and the coupon present different graphs, and not every graph is presented in a cube:
  two unknots in two disjoint copies of space are not.
* In the skein module of any oriented manifold the class of the graph which a closed expression
  draws in a cube is `d` times the class of the empty graph, when the evaluation of the expression
  is `d` times the identity.
-/

namespace Published2.ColouredRibbonGraph.PresentedSanity

universe v u

open CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped Manifold ContDiff

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {β : ℝ × ℝ × ℝ → M}

/-- Test. The points of the graph are the images of the points of the diagram. -/
theorem support_presentedIn (hβ : IsOrientedCube o β)
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    (presentedIn hβ D).support = β '' D.support :=
  InManifold.support_eq_carrier _

/-- Test. The ribbons and coupons of the graph are the images of those of the diagram. -/
theorem figure_presentedIn (hβ : IsOrientedCube o β)
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    (presentedIn hβ D).figure = Figure.image I β D.figure :=
  rfl

/-- Test. Diagrams with the same figure present the same graph: the numbering and the
parametrisation of the ribbons play no role. -/
theorem presentedIn_eq_of_figure_eq (hβ : IsOrientedCube o β)
    {D D' : Diagram (Boundary.empty : Boundary C) Boundary.empty} (h : D.figure = D'.figure) :
    presentedIn hβ D = presentedIn hβ D' :=
  InManifold.ext_figure (congrArg (Figure.image I β) h)

/-- Test. The graph lies in the image of the open cube. -/
theorem support_subset (hβ : IsOrientedCube o β)
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    (presentedIn hβ D).support ⊆ β '' openCube := by
  rw [support_presentedIn]
  exact image_mono (support_subset_openCube_of_pts_eq_empty D rfl rfl)

/-- Example. A diagram without points presents the empty graph. -/
theorem presentedIn_eq_void (hβ : IsOrientedCube o β)
    {D : Diagram (Boundary.empty : Boundary C) Boundary.empty} (h : D.support = ∅) :
    presentedIn hβ D = InManifold.void o :=
  InManifold.eq_of_support_eq_empty (by rw [support_presentedIn, h, image_empty])
    (InManifold.void_support o)

/-- Example. In space, with the identity as coordinate cube, a coupon without legs presents the
rectangle `{1 / 2} × [1 / 4, 3 / 4] × [1 / 3, 2 / 3]`. -/
theorem support_floating (f : 𝟙_ C ⟶ 𝟙_ C) :
    (presentedIn RibbonSkein.isOrientedCube_id
        (Diagram.floating Boundary.empty_pts Boundary.empty_pts f)).support =
      {p : ℝ × ℝ × ℝ | p.1 = 1 / 2 ∧ p.2.1 ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
        p.2.2 ∈ Icc (1 / 3 : ℝ) (2 / 3)} := by
  rw [← support_drawnGraph_coupon_unit f]
  refine congrArg InManifold.support (InManifold.ext_figure ?_)
  rw [figure_drawnGraph, figure_presentedIn, Diagram.floating_figure, figure_coupon_unit]

/-- Test. The embedding of the cube carries the graph which a diagram presents in space onto the one
which it presents in the cube, as coloured ribbon graphs. -/
theorem carries_presentedIn (hβ : IsOrientedCube o β)
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    InManifold.Carries β (presentedIn RibbonSkein.isOrientedCube_id D) (presentedIn hβ D) := by
  refine ⟨?_, ?_, ?_⟩
  · show _ '' D.figure.1 = _ '' (_ '' D.figure.1)
    rw [image_image]
    refine image_congr fun z _ => ?_
    rw [mfderiv_id]
    rfl
  · rintro w ⟨w₀, hw₀, hc, hs⟩
    exact ⟨(β ∘ w.1, w.2), ⟨w₀, hw₀, hc, hs.comp_left β⟩, rfl, IsSameCoupon.refl _⟩
  · rintro w' ⟨w₀, hw₀, hc, hs⟩
    exact ⟨w₀, ⟨w₀, hw₀, rfl, IsSameCoupon.refl _⟩, hc, hs⟩

/-- Non-example. The two framings of an annulus on one circle, towards the viewer and away from the
viewer, present different graphs of space. -/
theorem presentedIn_loop_ne (X : C) (ε : Bool) :
    presentedIn RibbonSkein.isOrientedCube_id
        (Diagram.loop Boundary.empty_pts Boundary.empty_pts X ε) ≠
      presentedIn RibbonSkein.isOrientedCube_id
        (Diagram.loopBack Boundary.empty_pts Boundary.empty_pts X ε) := by
  refine (spaceGraph_ne_of_figure_ne fun h => ?_).symm
  exact Diagram.loopBack_figure_ne rfl rfl X ε
    (Prod.ext h (Diagram.loopBack_figure_snd rfl rfl X ε))

/-- Non-example. Not every ribbon graph is presented in a cube: in the disjoint union of two copies
of space some graph is presented by no diagram in no oriented coordinate cube. -/
theorem exists_ne_presentedIn (X : C) :
    ∃ T : InManifold C (spaceManifoldOrientation.sum spaceManifoldOrientation),
      ∀ (β : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) ⊕ (ℝ × ℝ × ℝ))
        (hβ : IsOrientedCube (spaceManifoldOrientation.sum spaceManifoldOrientation) β)
        (D : Diagram (Boundary.empty : Boundary C) Boundary.empty), presentedIn hβ D ≠ T := by
  obtain ⟨T, -, -, h⟩ := RibbonSkein.RibbonCoefficientsSanity.exists_not_support_subset_cube X X
  refine ⟨T, fun β hβ D hT => h β hβ ?_⟩
  rw [← hT, support_presentedIn]
  exact image_mono ((support_subset_openCube_of_pts_eq_empty D rfl rfl).trans
    (openCube_subset_interior_cube.trans interior_subset))

/-- Value. In the skein module of any oriented manifold a graph presented in a cube by a diagram
with the figure of a closed expression `T` is `d` times the empty graph, when the
Reshetikhin–Turaev evaluation of `T` is `d` times the identity. -/
theorem mk_presentedIn {k : Type*} [CommRing k] [BraidedCategory C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    (hβ : IsOrientedCube o β) {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {T : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hT : D.figure = T.figure) (d : k) (h : RibbonDiagramB.eval θ T = d • 𝟙 (𝟙_ C)) :
    RibbonSkein.skeinModule.mk k θ (presentedIn hβ D) =
      d • RibbonSkein.skeinModule.mk k θ (InManifold.void o) := by
  refine RibbonSkein.mk_eq_smul_of_figure_eq (T := presentedIn hβ D) (T' := InManifold.void o) hθ hβ
    (D := T) (D' := RibbonDiagramB.id FreeMonoidalCategory.unit) ⟨D, hT⟩
    (RibbonDiagramB.isDrawn_id _) (congrArg (Figure.image I β) hT) ?_ d h
  rw [figure_id_unit, InManifold.void_figure]
  simp [Figure.image]

end Published2.ColouredRibbonGraph.PresentedSanity
