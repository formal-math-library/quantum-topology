/-
Knot types, the connected sum of knots, prime knots and the algebra of knots.
-/
import Canon.Knot.ConnectedSum
import Canon.Topology.Knot.Isotopy
import Canon.Topology.Knot.PeriodicCurve
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Congruence.Defs

/-!
# Knot types, connected sums, prime knots and the algebra of knots

The isotopy classes of oriented knots in `ℝ³` form a set `KnotType`.  The connected sum of knots
makes it a commutative monoid, whose unit is the class of the trivial knot and whose
indecomposable elements are the prime knots; its monoid algebra over `ℤ` is the algebra of knots.

The connected sum is presented as a relation, `KnotType.IsConnectedSum K₁ K₂ K`, read off
representatives by `Knot.IsConnectedSum`.  The monoid of knots is presented by generators and
relations, so that no property of the sum is needed to define it.

## Main definitions

* `KnotType`: the set of isotopy classes of oriented knots; `KnotType.mk k` is the class of the
  parametrized knot `k` and `KnotType.unknot` the class of the trivial knot.
* `Knot.Link.knotType`: the class of a knot given as a periodic curve.
* `KnotType.IsConnectedSum`: a knot type is a connected sum of two knot types.
* `KnotType.IsPrime`: a knot type is prime.
* `KnotMonoid`: the monoid of knot types under the connected sum, presented by the relation
  `KnotType.connectedSumRel`.
* `KnotAlgebra`: the algebra of knots, with `KnotAlgebra.of K` the element of a knot type `K`.
-/

open scoped Manifold

/-- The set `𝒦` of oriented knot types: the isotopy classes of oriented knots in `ℝ³`.

An oriented knot is a smooth embedding of the circle up to reparametrization by the
diffeomorphisms of the circle of degree one, an `OrientedKnot`.  Two oriented knots are put in
the same class when they have parametrizations that a smooth isotopy joins, or when a finite
chain of such steps leads from one to the other.

Knots are taken in `ℝ³` in place of the sphere `S³`, and an isotopy is a smooth family of
embeddings of the circle: two knots in `ℝ³` are so joined exactly when an ambient isotopy
carries one to the other.  The free module `R𝒦` on this set over a commutative ring `R` is
Mathlib's `KnotType →₀ R`.

See more: ohtsuki-problems-invariants p.26
See more: ohtsuki-problems-invariants p.40
See more: ohtsuki-problems-invariants p.26 -/
def KnotType : Type := Quot OrientedKnot.Isotopic

/-- The knot type of a parametrized knot `k`: the isotopy class of the oriented knot that `k`
parametrizes. -/
def KnotType.mk (k : ParametrizedKnot) : KnotType :=
  Quot.mk _ (Quot.mk (ParametrizedKnot.Reparam 1) k)

/-- The trivial knot type: the class of the round circle `z ↦ (re z, im z, 0)`. -/
noncomputable def KnotType.unknot : KnotType := KnotType.mk ParametrizedKnot.standardCircle

/-- The knot type of a knot `K` given as a periodic curve `ℝ → ℝ³`: the class of the map
`z ↦ K (arg z)` of the circle. -/
noncomputable def Knot.Link.knotType
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : KnotType :=
  KnotType.mk K.toParametrizedKnot

/-- The knot type `K` is a *connected sum* of the knot types `K₁` and `K₂`, written
`K = K₁ # K₂` in the sources: there are knots `k₁`, `k₂`, `k` of the types `K₁`, `K₂`, `K` such
that `k` is a connected sum of `k₁` and `k₂` in the sense of `Knot.IsConnectedSum`, where each
summand is cut open at a point and the loose ends of one are joined to those of the other, with
matching orientations.

See more: cdm-vassiliev-book p.25
See more: clay-rolfsen-ordered-groups p.42
See more: cdm-vassiliev-book p.25
Convention: the operation `#` on knot types is given by its graph, a relation between three knot types; that any two knot types have exactly one connected sum, the same in either order, are the theorems `KnotType.exists_isConnectedSum`, `KnotType.IsConnectedSum.unique` and `KnotType.IsConnectedSum.comm`. -/
def KnotType.IsConnectedSum (K₁ K₂ K : KnotType) : Prop :=
  ∃ k₁ k₂ k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
    k₁.knotType = K₁ ∧ k₂.knotType = K₂ ∧ k.knotType = K ∧ Knot.IsConnectedSum k₁ k₂ k

/-- A knot type `K` is *prime* if it is not trivial and is not a connected sum of two nontrivial
knot types: whenever `K` is a connected sum of `K₁` and `K₂`, one of the two is the trivial knot
type.

See more: cdm-vassiliev-book p.25
See more: cdm-vassiliev-book p.25
Convention: the trivial knot is not counted among the prime knots. -/
def KnotType.IsPrime (K : KnotType) : Prop :=
  K ≠ unknot ∧ ∀ K₁ K₂, IsConnectedSum K₁ K₂ K → K₁ = unknot ∨ K₂ = unknot

/-- Three parametrized knots `k₁`, `k₂`, `k`, maps of the same circle, in the position of a sum
cut by the plane `x = 0`: the knot `k` crosses the plane at exactly two points, transversally;
`k₁` follows `k` where `k` lies in `x ≤ 0` and elsewhere runs in the half-plane `z = 0`,
`x > 0`; and `k₂` follows `k` where `k` lies in `x ≥ 0` and elsewhere runs in the half-plane
`z = 0`, `x < 0`. -/
def ParametrizedKnot.IsConnectedSum (k₁ k₂ k : ParametrizedKnot) : Prop :=
  {z | k z 0 = 0}.ncard = 2 ∧
    (∀ t, k (Circle.exp t) 0 = 0 → deriv (fun t => k (Circle.exp t) 0) t ≠ 0) ∧
    (∀ z, k z 0 ≤ 0 → k₁ z = k z) ∧ (∀ z, 0 < k z 0 → 0 < k₁ z 0 ∧ k₁ z 2 = 0) ∧
    (∀ z, 0 ≤ k z 0 → k₂ z = k z) ∧ (∀ z, k z 0 < 0 → k₂ z 0 < 0 ∧ k₂ z 2 = 0)

/-- The relations of the monoid of knots, between words in knot types: the word `K₁ K₂` of two
knot types is related to the one-letter word `K` whenever `K` is a connected sum of `K₁` and
`K₂`, and the one-letter word of the trivial knot type is related to the empty word.

See more: cdm-vassiliev-book p.27
See more: cdm-vassiliev-book p.74
See more: cdm-vassiliev-book p.27 -/
def KnotType.connectedSumRel (a b : FreeMonoid KnotType) : Prop :=
  (∃ K₁ K₂ K, IsConnectedSum K₁ K₂ K ∧ a = .of K₁ * .of K₂ ∧ b = .of K) ∨ (a = .of unknot ∧ b = 1)

/-- The monoid of knots: the set of knot types with the connected sum as product and the trivial
knot type as unit.  It is presented as the quotient of the free monoid on the knot types by the
congruence that the relations `KnotType.connectedSumRel` generate, in which the product of the
classes of `K₁` and `K₂` is the class of any connected sum of `K₁` and `K₂`.

See more: cdm-vassiliev-book p.27
See more: cdm-vassiliev-book p.74
See more: cdm-vassiliev-book p.27
Convention: given by generators and relations, so that the definition does not rest on the theorems that connected sums exist, are unique and commute; by these the monoid is commutative (`KnotMonoid.mul_comm`) and the knot types correspond bijectively to its elements (`KnotMonoid.of_bijective`). -/
abbrev KnotMonoid : Type := (conGen KnotType.connectedSumRel).Quotient

/-- The algebra of knots `ℤ𝒦`: the monoid algebra over the integers of the monoid of knots.  Its
elements are the finite formal sums of knot types with integer coefficients, and the product of
two knot types is their connected sum.

See more: cdm-vassiliev-book p.27
See more: cdm-vassiliev-book p.74
See more: cdm-vassiliev-book p.27 -/
abbrev KnotAlgebra : Type := MonoidAlgebra ℤ KnotMonoid

/-- The element of the algebra of knots given by a knot type `K`: the basis element of the class
of `K` in the monoid of knots.

See more: cdm-vassiliev-book p.27
See more: cdm-vassiliev-book p.74
See more: cdm-vassiliev-book p.27 -/
noncomputable def KnotAlgebra.of (K : KnotType) : KnotAlgebra :=
  MonoidAlgebra.of ℤ KnotMonoid (FreeMonoid.of K : FreeMonoid KnotType)
