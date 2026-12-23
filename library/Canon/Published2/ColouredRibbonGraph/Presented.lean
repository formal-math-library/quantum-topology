/-
The ribbon graph of an oriented 3-manifold which a closed ribbon diagram presents.
-/
import Canon.Skein.Module.RibbonCoefficients
import Canon.Lemmas.RibbonGraph.SpaceDrawing

/-!
# Ribbon graphs presented by diagrams

A closed coloured ribbon diagram of the cube, with no free end, presents a ribbon graph in every
oriented 3-manifold with an oriented coordinate cube: its image.  In space, with the identity as
coordinate cube, this is the diagram itself.

## Main definitions

* `Published2.ColouredRibbonGraph.presentedIn hβ D`: the ribbon graph which the diagram `D`
  presents in the oriented coordinate cube `β`.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace Published2.ColouredRibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The ribbon graph `β(D)` of the oriented manifold `(M, o)` which the closed coloured ribbon
diagram `D` presents in the oriented coordinate cube `β` of `M`: the image of `D` under the
orientation-preserving embedding `β` of the cube.  The bands and annuli of `D` go to bands and
annuli with the same colours, their directions and framings moved by the differential of `β`, and
the coupons of `D` to coupons with the same colours.  With the identity of space as `β` it is the
ribbon graph of `ℝ³` presented by `D`.

See more: haioun-wrt-boundary-crane-yetter p.17
See more: cooke-excision-skein-categories p.6
See more: Costantino, Geer, Patureau-Mirand, Quantum invariants of 3-manifolds via link surgery
presentations and non-semi-simple categories, arXiv:1202.3553, Section 4.2
Convention: the diagram has no free ends and lies in the open cube `(0, 1)³`; `β` is given on all of space, where it is a local diffeomorphism that preserves the orientation, and is injective on `[0, 1]³`. -/
def presentedIn {β : ℝ × ℝ × ℝ → M} (hβ : RibbonGraphB.IsOrientedCube o β)
    (D : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty) : RibbonGraphB.InManifold C o where
  carrier := β '' D.support
  strands := (RibbonGraphB.Figure.image I β D.figure).1
  coupons := (RibbonGraphB.Figure.image I β D.figure).2
  exists_drawing := Or.inr ⟨RibbonGraphB.InManifold.Drawing.mk D (interior (Set.Icc 0 1)) β
    isOpen_interior ((RibbonGraphB.support_subset_openCube_of_pts_eq_empty D rfl rfl).trans
      RibbonGraphB.openCube_subset_interior_cube) hβ.1.contMDiffOn
    (hβ.2.2.mono interior_subset) fun p _ => hβ.2.1 p, rfl, rfl⟩

end Published2.ColouredRibbonGraph

end
