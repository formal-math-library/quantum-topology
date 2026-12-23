import Mathlib.Topology.Constructions

universe u v

/-- The smash product `X ∧ Y = X × Y / (X × {y₀} ∪ {x₀} × Y)` of based spaces `(X, x₀)` and
`(Y, y₀)`: the quotient of `X × Y` identifying all points of the wedge `X × {y₀} ∪ {x₀} × Y`.
It is defined for types with chosen points; for topological spaces it carries the quotient of
the product topology (of `Top`, not the compactly generated one), by the instance below.
Universes: `X : Type u` and `Y : Type v` are independent, and `X ∧ Y : Type (max u v)`.
Not claimed here: the monoidal structure on `S_*` of Lurie's Remark 4.8.2.14 (unit `S⁰`, `⊗`
preserving colimits in each variable), of which this is only the classical point-set formula on
objects; functoriality, unit, associativity and symmetry isomorphisms, and homotopy invariance,
for arbitrary spaces; that `X ∧ Y` is a cell complex when `X` and `Y` are (Hatcher then gives
`X × Y` the cell-complex topology, this never does).
Original citation: Hatcher, Algebraic Topology, §0.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §3, pointed pushouts,
Example (2) (p. 3-30); Schwede, Global homotopy theory, arXiv:1802.09382; May, Sigurdsson,
Parametrized Homotopy Theory, arXiv:math/0411656.
Catalogue: ht-con-smash-product-of-pointed-spaces-point-set. -/
def SmashProduct {X : Type u} {Y : Type v} (x₀ : X) (y₀ : Y) : Type (max u v) :=
  Quot fun p q : X × Y => (p.1 = x₀ ∨ p.2 = y₀) ∧ (q.1 = x₀ ∨ q.2 = y₀)

namespace SmashProduct
variable {X : Type u} {Y : Type v}

/-- The quotient topology on `X ∧ Y` from the product topology on `X × Y`.
Original citation: Hatcher, Algebraic Topology, §0.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §3, pointed pushouts,
Example (2) (p. 3-30); Schwede, Global homotopy theory, arXiv:1802.09382; May, Sigurdsson,
Parametrized Homotopy Theory, arXiv:math/0411656.
Catalogue: ht-con-smash-product-of-pointed-spaces-point-set. -/
instance instTopologicalSpace [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X) (y₀ : Y) :
    TopologicalSpace (SmashProduct x₀ y₀) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The class `x ∧ y` of `(x, y)`.
Regime: the standard definition assumes `X` and `Y` are pointed spaces; here `X` and `Y` are any types with
chosen points; recovered by adding `[TopologicalSpace X] [TopologicalSpace Y]`.
Original citation: Hatcher, Algebraic Topology, §0.
See more: Schwede, Global homotopy theory, arXiv:1802.09382; Cohen, Bundles, Homotopy, and Manifolds,
Definition 5.4; Cohen, Bundles, Manifolds, and Homotopy, Definition 6.4.
Catalogue: ht-con-smash-product-of-pointed-spaces-point-set. -/
def mk (x₀ : X) (y₀ : Y) (x : X) (y : Y) : SmashProduct x₀ y₀ := Quot.mk _ (x, y)

/-- The basepoint `x₀ ∧ y₀`, the class of the wedge.
Regime: the standard definition assumes `X` and `Y` are pointed spaces; here `X` and `Y` are any types with
chosen points; recovered by adding `[TopologicalSpace X] [TopologicalSpace Y]`.
Original citation: Hatcher, Algebraic Topology, §0.
See more: Schwede, Global homotopy theory, arXiv:1802.09382; Cohen, Bundles, Homotopy, and Manifolds,
Definition 5.4; Cohen, Bundles, Manifolds, and Homotopy, Definition 6.4.
Catalogue: ht-con-smash-product-of-pointed-spaces-point-set. -/
def base (x₀ : X) (y₀ : Y) : SmashProduct x₀ y₀ := mk x₀ y₀ x₀ y₀

end SmashProduct
