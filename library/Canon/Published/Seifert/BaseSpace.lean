/-
The projection of a Seifert fibred space to its base.
-/
import Canon.Manifold3.SeifertFibred
import Mathlib.Topology.ContinuousMap.Basic

/-!
# The projection of a Seifert fibred space to its base

A Seifert fibration cuts a 3-manifold `M` into circles, the fibres.  Its base is the space that
results when each fibre is collapsed to a point.  Around the image of the core of a fibred solid
torus of type `(p, q)` the base is a disc divided by the rotation through `2πp/q`, so that it is a
2-dimensional orbifold, with a cone point for each exceptional fibre.

## Main definitions

* `Published.Seifert.BaseSpace S`: the space of fibres of the Seifert fibration `S`.
* `Published.Seifert.projection S`: the map from `M` to the base that collapses the fibres.
-/

universe u

namespace Published.Seifert

open Manifold3

variable {M : Type u} [TopologicalSpace M]

/-- The base space of a Seifert fibration `S` of `M`: the quotient space of `M` whose points are
the fibres of `S`. -/
def BaseSpace (S : SeifertFibration M) : Type u :=
  Quotient S.fibres

/-- The base space carries the quotient topology. -/
instance (S : SeifertFibration M) : TopologicalSpace (BaseSpace S) :=
  instTopologicalSpaceQuotient

/-- The **projection** of a Seifert fibred space `M` to its base space: the continuous map that
sends each point of `M` to the fibre through it, so that each fibre is collapsed to a point.

See more: cmmn-complexity-non-orientable p.5 -/
def projection (S : SeifertFibration M) : C(M, BaseSpace S) where
  toFun := Quotient.mk _
  continuous_toFun := continuous_quotient_mk'

end Published.Seifert
