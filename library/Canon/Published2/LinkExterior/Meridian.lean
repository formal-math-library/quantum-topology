/-
Meridians in the exterior of a link, as closed curves and as homology classes.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Links2.Homology.CurveClass

/-!
# Meridians in the exterior of a link

The exterior of a link is the complement of an open tubular neighbourhood.  Its boundary consists of
one torus for each component of the link, and on each torus runs the meridian of the component, the
boundary of a disc of the tubular neighbourhood.  For a link of the 3-sphere the classes of the
meridians form a basis of the first homology of the exterior.

## Main definitions

* `Published2.LinkExterior.meridian T i`: the meridian of the `i`-th component, a closed curve in
  the exterior of the tube `T`.
* `Published2.LinkExterior.meridianClass T i`: its class in the first homology of the exterior.
-/

open AlgebraicTopology
open scoped Manifold

universe u

namespace Published2.LinkExterior

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The **meridian** of the `i`-th component of a link with tubular neighbourhood `T`, as a closed
curve in the exterior of the link: the circle `u ↦ T i (0, u)` on the `i`-th boundary torus, which
bounds a disc of the tubular neighbourhood.

See more: motegi-takata-slope-graph-knots p.7
Convention: the meridian over the parameter `0` of the component, run counterclockwise in the disc coordinate of the tube. -/
noncomputable def meridian (T : Knot.Tube L) (i : Fin n) : C(Circle, T.exterior) where
  toFun u := ⟨T i (0, u), T.apply_mem_exterior_iff.2 (Circle.norm_coe u).ge⟩
  continuous_toFun := ((T.continuous i).comp (by fun_prop)).subtype_mk _

/-- The class of the meridian of the `i`-th component in the first homology of the exterior of the
link.

See more: motegi-takata-slope-graph-knots p.7
Convention: the source has the exterior of a curve in a solid torus; here the link is in any 3-manifold. -/
noncomputable def meridianClass (T : Knot.Tube L) (i : Fin n) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
      (TopCat.of T.exterior) :=
  Homology.curveClass (meridian T i)

end Published2.LinkExterior
