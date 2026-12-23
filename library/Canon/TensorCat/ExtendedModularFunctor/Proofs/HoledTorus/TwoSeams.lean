/-
Surfaces glued from two spheres with three holes along two seams.
-/
import Canon.Bordism.ParametrizedGluing

/-!
# Two seams

A torus with two holes is glued from two spheres with three holes along two seams, in either
order.

## Main definitions

* `StatementNotions.HoledTorus.TwoSeams T`: the two orders of gluing `T`.
* `StatementNotions.HoledTorus.TwoSeams.firstSeam`, `secondSeam`: the two curves in `T`.
-/

open BordismB BordismB.ParametrizedSurface

noncomputable section

namespace StatementNotions.HoledTorus

/-- The surface `T` glued from two standard spheres with three holes: along the last hole of the
left one and the first of the right one and then along the two remaining ends, or the other way
round. -/
structure TwoSeams (T : ParametrizedSurface) where
  /-- The left sphere. -/
  left : ParametrizedSurface
  /-- The right sphere. -/
  right : ParametrizedSurface
  /-- The two spheres together. -/
  both : ParametrizedSurface
  /-- What is left of `T` when it is cut along the first seam only. -/
  first : ParametrizedSurface
  /-- What is left of `T` when it is cut along the second seam only. -/
  second : ParametrizedSurface
  /-- The left sphere is standard. -/
  leftStandard : StandardSphere left 3
  /-- The right sphere is standard. -/
  rightStandard : StandardSphere right 3
  /-- The disjoint union. -/
  union : Union left right both
  /-- The second seam is glued. -/
  closeSecond : Gluing both (union.indexEquiv.symm (.inr (rightStandard.order 0)))
    (union.indexEquiv.symm (.inl (leftStandard.order 2))) first
  /-- The first seam is glued. -/
  closeFirst : Gluing both (union.indexEquiv.symm (.inl (leftStandard.order 0)))
    (union.indexEquiv.symm (.inr (rightStandard.order 2))) second
  /-- The end of the left sphere, after the gluing of the second seam. -/
  leftStart : first.index
  /-- The end of the right sphere, after the gluing of the second seam. -/
  rightEnd : first.index
  /-- The end of the right sphere, after the gluing of the first seam. -/
  rightStart : second.index
  /-- The end of the left sphere, after the gluing of the first seam. -/
  leftEnd : second.index
  /-- The first seam is glued last. -/
  glueFirst : Gluing first leftStart rightEnd T
  /-- The second seam is glued last. -/
  glueSecond : Gluing second rightStart leftEnd T
  keep_leftStart : closeSecond.keep leftStart = union.indexEquiv.symm (.inl (leftStandard.order 0))
  keep_rightEnd : closeSecond.keep rightEnd = union.indexEquiv.symm (.inr (rightStandard.order 2))
  keep_rightStart :
    closeFirst.keep rightStart = union.indexEquiv.symm (.inr (rightStandard.order 0))
  keep_leftEnd : closeFirst.keep leftEnd = union.indexEquiv.symm (.inl (leftStandard.order 2))
  /-- The hole of the left sphere. -/
  leftHole : T.index
  /-- The hole of the right sphere. -/
  rightHole : T.index
  keep_leftHole : closeSecond.keep (glueFirst.keep leftHole) =
    union.indexEquiv.symm (.inl (leftStandard.order 1))
  keep_rightHole : closeSecond.keep (glueFirst.keep rightHole) =
    union.indexEquiv.symm (.inr (rightStandard.order 1))
  keep_keep : ∀ k, closeSecond.keep (glueFirst.keep k) = closeFirst.keep (glueSecond.keep k)
  /-- The order of the gluings does not matter. -/
  toFun_toFun : ∀ x ∈ both.body,
    glueFirst.toFun (closeSecond.toFun x) = glueSecond.toFun (closeFirst.toFun x)

variable {T : ParametrizedSurface} (X : TwoSeams T)

/-- The two holes are different. -/
theorem TwoSeams.leftHole_ne_rightHole : X.leftHole ≠ X.rightHole := fun h => by
  have h' := X.keep_leftHole
  rw [h, X.keep_rightHole] at h'
  exact Sum.inr_ne_inl (X.union.indexEquiv.symm.injective h')

/-- The curve of the first seam. -/
def TwoSeams.firstSeam : Set T.surface.carrier :=
  X.glueFirst.toFun '' (X.first.disc X.leftStart '' Metric.sphere 0 1)

/-- The curve of the second seam. -/
def TwoSeams.secondSeam : Set T.surface.carrier :=
  X.glueSecond.toFun '' (X.second.disc X.rightStart '' Metric.sphere 0 1)

end StatementNotions.HoledTorus

end
