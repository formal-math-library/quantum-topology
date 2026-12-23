/-
The cone on a simplicial set, as a quotient of the cylinder.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The cone on a simplicial set

The cone on a simplicial set `L` is the cylinder `L × Δ[1]` with its end `L × {1}` collapsed to a
point.

## Main definitions

* `Published3.simplicialCone L`: the cone on `L`.
* `Published3.simplicialCone.quotientMap L`: the quotient map from the cylinder to the cone.
* `Published3.simplicialCone.base L`: the inclusion of `L` as the base of the cone.
* `Published3.simplicialCone.conePoint L`: the cone point.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial SSet

namespace Published3

/-- The end `L × {1}` of the cylinder on `L`, which becomes the cone point. -/
noncomputable abbrev simplicialCone.collapsedEnd (L : SSet.{u}) : L ⟶ L ⊗ Δ[1] :=
  ι₁

/-- The *cone* on a simplicial set `L`: the quotient of the cylinder `L × Δ[1]` in which the end
`L × {1}` is collapsed to a single point, that is, the pushout of the inclusion of `L × {1}` in
`L × Δ[1]` and the map from `L` to the point.  The cone on the empty simplicial set is a point.

See more: lurie-htt p.257
See more: standard textbooks
Convention: the unreduced cone, with `L` at the end `0` of the cylinder and the cone point at the end `1`; it is the alternative join of `L` with a point, not the join. -/
noncomputable def simplicialCone (L : SSet.{u}) : SSet.{u} :=
  pushout (simplicialCone.collapsedEnd L) (stdSimplex.isTerminalObj₀.from L)

namespace simplicialCone

/-- The quotient map from the cylinder `L × Δ[1]` to the cone on `L`.

See more: lurie-htt p.257 -/
noncomputable def quotientMap (L : SSet.{u}) : L ⊗ Δ[1] ⟶ simplicialCone L :=
  pushout.inl _ _

/-- The inclusion of `L` in the cone on `L` as its base, the image of the end `L × {0}` of the
cylinder.

See more: lurie-htt p.257 -/
noncomputable def base (L : SSet.{u}) : L ⟶ simplicialCone L :=
  ι₀ ≫ quotientMap L

/-- The *cone point* of the cone on `L`: the vertex to which the end `L × {1}` of the cylinder is
collapsed.

See more: standard textbooks -/
noncomputable def conePoint (L : SSet.{u}) : (simplicialCone L) _⦋0⦌ :=
  yonedaEquiv (pushout.inr _ _)

end simplicialCone

end Published3
