/-
Surfaces glued from ideal triangles and developed in the hyperbolic plane with given shears.
-/
import Canon.Teichmuller.IdealTriangle
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

/-!
# Ideal triangles developed in the hyperbolic plane

A hyperbolic surface with an ideal triangulation is put together from ideal triangles of the
hyperbolic plane.  Two neighbouring triangles are placed side by side in the plane: the second one
is the mirror image of the first across the common side, shifted along this side by a hyperbolic
translation.  From one triangle to the next this develops the universal covering of the surface, or
any other surface glued from triangles in a tree-like pattern, in the plane.

## Main definition

* `Published2.ShearedTriangles.IsShearDevelopment side x dev`: the map `dev` develops the surface
  glued from ideal triangles according to the labelling `side` of their sides, with the shear
  parameters `x`.
-/

open Set Topology UpperHalfPlane
open scoped MatrixGroups

namespace Published2.ShearedTriangles

open Surface Teichmuller

variable {F E : Type*}

/-- Let the sides of a family of ideal triangles be glued according to the labelling `side`, the
side `k` of the triangle `p` being a part of the edge `side p k`.  The map `dev` **develops** the
glued surface in the hyperbolic plane **with the shear parameters** `x` when it is an immersion that
sends each triangle to an ideal triangle of the hyperbolic plane, in such a way that neighbouring
triangles are shifted by `log (x e)` against each other along their common edge `e`.

See more: bonahon-wong-quantum-traces p.4
Convention: the developed surface is any surface glued from ideal triangles, finitely or infinitely many, such as the universal covering of a surface with an ideal triangulation. -/
structure IsShearDevelopment (side : F → Fin 3 → E) (x : E → ℝ) (dev : IdealRealization side → ℍ) :
    Prop where
  /-- The map is continuous. -/
  continuous : Continuous dev
  /-- The map is injective near every point. -/
  injOn : ∀ a, ∃ U ∈ 𝓝 a, InjOn dev U
  /-- Each triangle is sent to an ideal triangle, its corners in counterclockwise order: an isometry
  moves it to the triangle with the vertices `0`, `∞` and `-1`. -/
  exists_isStandardFace : ∀ p k, ∃ g : SL(2, ℝ),
    IsStandardFace (fun y => g • dev (IdealRealization.mk side p y)) k
  /-- When the side `k` of `p` lies on the half-line from `0` to `∞`, with `p` on its left, the
  triangle `q` on the other side is the mirror image of `p`, stretched by the factor `x e`. -/
  range_eq : ∀ p q k l, (p, k) ≠ (q, l) → side p k = side q l → ∀ g : SL(2, ℝ),
    IsStandardFace (fun y => g • dev (IdealRealization.mk side p y)) k →
      range (fun y => g • dev (IdealRealization.mk side q y)) = shearedTriangle (x (side p k))

end Published2.ShearedTriangles
