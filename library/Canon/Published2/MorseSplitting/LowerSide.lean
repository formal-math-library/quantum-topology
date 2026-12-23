/-
The lower side of a surface that splits a Morse function on a three-manifold.
-/
import Canon.Export.Manifold.PseudoGradient

/-!
# Lower sides of a Morse function

A surface in a three-manifold that is transverse to a gradient-like field of a Morse function `f`
and separates the critical points of index at most one from the others cuts the manifold into a
lower and an upper side. On a closed connected orientable manifold they are the two handlebodies of
a Heegaard splitting.

## Main definition

* `Published2.MorseSplitting.IsLowerSide f U`: the set `U` is the lower side of such a surface.
-/

open scoped Manifold ContDiff

namespace Published2.MorseSplitting

/-- The subset `U` of the smooth three-manifold `M` is a *lower side* of the Morse function `f`:
some surface is transverse to a gradient-like field of `f`, it separates the critical points of
index at most one from those of index at least two, and `U` consists of the surface and of the part
of `M` on the side of the former.

See more: jtz-naturality-mapping-class p.40 ; ozsvath-szabo-holomorphic-disks p.5
Convention: `U` is `M₋`, closed and with its boundary surface; the field and the surface are not part of the data; `M` has no boundary, hence no sutures, and need not be compact; `f` is Morse, with no birth-death points. -/
def IsLowerSide {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (f : M → ℝ) (U : Set M) : Prop :=
  ∃ (X : ∀ x : M, TangentSpace (𝓡 3) x) (h : M → ℝ),
    Export.Manifold.IsSplitting f X h ∧ U = {x | h x ≤ 0}

end Published2.MorseSplitting
