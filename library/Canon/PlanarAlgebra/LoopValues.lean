import Canon.PlanarAlgebra.Trace

/-!
# Planar algebras and their loop values

A planar algebra is a general planar algebra whose two spaces of closed networks, with unshaded
and with shaded outer region, are one-dimensional, so that each is the ground field, and whose
two loop values, the values of the partition function on a closed string with each of the two
shadings, are not zero.

## Main definitions

* `PlanarAlgebraB.Presentation.IsPlanarAlgebra`: planar algebras, in terms of the loop values.
-/

universe u v w

namespace PlanarAlgebraB.Presentation

variable {K : Type w} [Field K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- A planar algebra over the field `K`: a general planar algebra, given by its presenting map
`Φ`, such that the space `P 0` of closed networks with unshaded outer region and the space
`Φ.straight 1 1` of closed networks with shaded outer region, drawn on the right of a straight
string, both have dimension one over `K`, and such that the two loop values
`Φ.loopParameter false` and `Φ.loopParameter true` are both non-zero: these are the values of the
partition function on a single closed string whose outer region is unshaded and shaded.

See more: jones-planar-algebras-i p.21
See more: jones-planar-algebras-i p.22
See more: jones-planar-algebras-i p.21
Convention: the space `P_{1,1}` of the source is `Φ.straight 1 1`; the identifications of the two spaces with `K` that send the empty network to `1` are part of the partition function, through which the loop values are read. -/
def IsPlanarAlgebra (Φ : Presentation K L P incl) : Prop :=
  Module.finrank K (P 0) = 1 ∧ Module.finrank K (Φ.straight 1 1) = 1 ∧
    Φ.loopParameter false ≠ 0 ∧ Φ.loopParameter true ≠ 0

end PlanarAlgebraB.Presentation
