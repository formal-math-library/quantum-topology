/-
Oriented hypersurfaces whose orientation is given by the outward normal of a sublevel set.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Level surfaces oriented by the outward normal

A regular level set `g = a` of a function on an oriented manifold is oriented by the rule that the
gradient of `g` comes first.  As it bounds the part where `g < a`, this is the orientation of the
boundary, outward normal first.  An oriented surface that is mapped to the manifold can be compared
with this orientation at each of its points.

## Main definition

* `Published2.LevelSurface.IsOutward oS oM f g x`: at the point `x` the hypersurface `f : S → M` is
  oriented as a level set of `g : M → ℝ`, by the outward normal of the sublevel sets.
-/

open Function Module
open scoped Manifold

namespace Published2.LevelSurface

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J 1 M]

/-- The oriented hypersurface `f : S → M` of an oriented manifold has at the point `x` **the
orientation of a level set** of the function `g` on `M`, that of the boundary of a sublevel set with
its outward normal.

This is the rule that the gradient of `g`, followed by the tangent space of the level set, gives the
oriented tangent space of `M`, at the one point `x`: the hypersurface is immersed there and tangent
to a regular level set, and tangent vectors `e₁, …, eₙ` of `S` at `x` form a positive basis exactly
when `ν, df e₁, …, df eₙ` is a positive basis of the tangent space of `M` at `f x`, where `ν` is the
gradient or any other tangent vector along which `g` increases.

See more: hutchings-lee-circle-valued-morse-sw p.8
See more: standard textbooks
See more: zemke-link-cobordisms-functoriality p.7
Convention: outward normal first; for a surface in a 3-manifold this is the same as outward normal last. -/
def IsOutward (oS : Manifold.Orientation I S) (oM : Manifold.Orientation J M) (f : S → M)
    (g : M → ℝ) (x : S) : Prop :=
  Injective (mfderiv I J f x) ∧ mvfderiv J g (f x) ≠ 0 ∧
    ∃ h : finrank ℝ E + 1 = finrank ℝ E',
      ∀ (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x))
        (c : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J (f x))),
        0 < mvfderiv J g (f x) (c (Fin.cast h 0)) →
          (∀ i : Fin (finrank ℝ E), c (Fin.cast h i.succ) = mfderiv I J f x (b i)) →
            (b.orientation = oS.toFun x ↔ c.orientation = oM.toFun (f x))

end Published2.LevelSurface
