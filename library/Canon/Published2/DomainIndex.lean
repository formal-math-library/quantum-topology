/-
The Maslov index of a domain of a combinatorial Heegaard diagram.
-/
import Canon.Topology.ThreeManifold.HeegaardFloer.AdmissibleDiagram
import Canon.Topology.ThreeManifold.HeegaardFloer.EmptyPolygon

/-!
# The index of a domain

In a pointed Heegaard diagram the discs from one generator to another have domains, which give an
integer to every region.  By a formula of Lipshitz the Maslov index of a disc can be read off its
domain: it is the Euler measure of the domain plus the average coefficients at the points of the two
generators.  The differential of the hat complex counts discs of index one, whose domains avoid the
basepoints.

## Main definitions

* `Published2.DomainIndex.eulerMeasure D φ`: the Euler measure.
* `Published2.DomainIndex.pointMeasure x φ`: the point measure at a generator.
* `Published2.DomainIndex.maslovIndex x y φ`: the Maslov index.
* `Published2.DomainIndex.indexOneDomains x y`: the domains of index one, over which the
  differential sums.
-/

namespace Published2.DomainIndex

variable (D : PointedHeegaardDiagram)

/-- The *Euler measure* of the 2-chain `φ`.  It is additive, and for a single region it is the Euler
characteristic less a quarter of the number of corners: so a disc with `2 n` corners has Euler
measure `1 - n / 2`.

See more: sarkar-wang-algorithm-heegaard-floer p.4
Convention: the source integrates the curvature of a metric with geodesic circles that meet at right angles; the formula here is this integral by the Gauss–Bonnet theorem. A region is planar, so its Euler characteristic is two less the number of its boundary cycles. -/
noncomputable def eulerMeasure (φ : D.Region → ℤ) : ℚ :=
  ∑ R, φ R * (2 - Nat.card (D.boundaryCycles R) -
    Nat.card {c : D.Point × Bool × Bool // D.corner c.1 c.2.1 c.2.2 = R} / 4)

variable {D}

/-- The *point measure* of the 2-chain `φ` at the generator `x`: the sum over the points of `x` of
the average of the four coefficients around the point.

See more: sarkar-wang-algorithm-heegaard-floer p.4 -/
def pointMeasure (x : D.Generator) (φ : D.Region → ℤ) : ℚ :=
  ∑ p ∈ x.points, (∑ s : Bool, ∑ t : Bool, (φ (D.corner p s t) : ℚ)) / 4

/-- The *Maslov index* of the domain `φ` from the generator `x` to the generator `y`, by the formula
of Lipshitz: the Euler measure plus the point measures at `x` and at `y`.

See more: sarkar-wang-algorithm-heegaard-floer p.4
Convention: in the source the index is the expected dimension of a moduli space of holomorphic curves, and the formula is a theorem; here the formula is the definition, for every 2-chain. -/
noncomputable def maslovIndex (x y : D.Generator) (φ : D.Region → ℤ) : ℚ :=
  eulerMeasure D φ + pointMeasure x φ + pointMeasure y φ

/-- The *domains of index one* from the generator `x` to the generator `y`, among the domains that
are zero at all the basepoints.  The differential of `x` in the hat complex sums over them: the
coefficient of `y` counts the holomorphic discs with these domains.

See more: sarkar-wang-algorithm-heegaard-floer p.4 -/
def indexOneDomains [DecidableEq D.Point] (x y : D.Generator) : Set (D.Region → ℤ) :=
  {φ ∈ D.domainsZero x y | maslovIndex x y φ = 1}

end Published2.DomainIndex
