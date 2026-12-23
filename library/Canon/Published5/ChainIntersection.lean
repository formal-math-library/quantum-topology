/-
The intersection number of a singular 1-chain and a singular 2-chain in a space over the 3-sphere.
-/
import Canon.Knot.BlanchfieldPairing

/-!
# The intersection number of a 1-chain and a 2-chain

Let `E` be a 3-manifold with a local homeomorphism `p` to the unit sphere `S³` of `ℝ⁴`, such as a
covering of an open subset.  A singular 1-chain `c` and a singular 2-chain `d` of `E` have an
intersection number exactly if each of them misses the boundary of the other.  One moves them into
general position and counts their common points with signs.

A move of `c` adds the boundary of a 2-chain that misses `∂d`, and a 1-chain that misses `d`; a move
of `d` respects `c` in the same way.

In a covering with covering transformation `t`, the intersection numbers of `c` with the translates
`tᵏ d` are the coefficients of `Knot.intersectionPolynomial`.

## Main definition

* `Published5.IsChainIntersection p c d m`: the integer `m` is the intersection number of `c` and
  `d`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Metric
open scoped Manifold

noncomputable section

namespace Published5

variable {E : Type} [TopologicalSpace E]

namespace ChainIntersection

/-- The simplices of the chain `a` miss those of the chain `b`. -/
def AreDisjoint {i j : ℕ} (a : singularChain E i) (b : singularChain E j) : Prop :=
  ∀ σ ∈ a.support, ∀ τ ∈ b.support,
    Disjoint (Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋i⦌) σ))
      (Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋j⦌) τ))

/-- The chain `a'` arises from `a` by a **move** that respects the chain `b`: one adds the boundary
of a chain `u` that misses the boundary of `b`, and a chain `v` that misses `b`. -/
def IsMove {i j : ℕ} (b : singularChain E j) (a a' : singularChain E i) : Prop :=
  ∃ (u : singularChain E (i + 1)) (v : singularChain E i),
    singularChainBoundary E (i + 1) u = a' - a - v ∧
      AreDisjoint u (singularChainBoundary E j b) ∧ AreDisjoint v b

/-- The pairs of parameters at which a 1-simplex and a 2-simplex of `E` have the same value. -/
def meetings (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of E)) _⦋2⦌) :
    Set (stdSimplex ℝ (Fin 2) × stdSimplex ℝ (Fin 3)) :=
  {z | TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ z.1 =
    TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋2⦌) τ z.2}

/-- The chains `c` and `d` are in **general position**: their simplices become smooth after
composition with `p`, and a simplex of `c` meets a simplex of `d` in finitely many points, which are
interior to both and at which the two are transversal. -/
def InGeneralPosition (p : E → EuclideanSpace ℝ (Fin 4)) (c : singularChain E 1)
    (d : singularChain E 2) : Prop :=
  (∀ σ ∈ c.support, Manifold.IsSmoothOnSimplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4)) 1
    fun x => p (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ x)) ∧
  (∀ τ ∈ d.support, Manifold.IsSmoothOnSimplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4)) 2
    fun y => p (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋2⦌) τ y)) ∧
  ∀ σ ∈ c.support, ∀ τ ∈ d.support, (meetings σ τ).Finite ∧ ∀ z ∈ meetings σ τ,
    (∀ i, 0 < z.1.1 i) ∧ (∀ i, 0 < z.2.1 i) ∧ Knot.crossingDet p σ τ z.1 z.2 ≠ 0

/-- The number of common points of two chains in general position, extended bilinearly from
simplices: each point counts with the sign of its frame, the 1-chain first. -/
def signedCount (p : E → EuclideanSpace ℝ (Fin 4)) (c : singularChain E 1)
    (d : singularChain E 2) : ℤ :=
  c.sum fun σ m => d.sum fun τ n =>
    m * n * ∑ᶠ z ∈ meetings σ τ, (SignType.sign (Knot.crossingDet p σ τ z.1 z.2) : ℤ)

end ChainIntersection

open ChainIntersection

/-- The integer `m` is the **intersection number** of the singular 1-chain `c` and the singular
2-chain `d` of the 3-manifold `E`, each of which misses the boundary of the other: after a move of
`c` that respects `d`, and a move of `d` that respects the new 1-chain, the two are in general
position, and `m` is the number of their common points, counted with signs and with the
multiplicities of the simplices.

The manifold is a Hausdorff space with a local homeomorphism `p` to `S³`, through which smoothness,
transversality and signs are read.  A common point is positive if the velocity of the 1-simplex,
followed by the two partial derivatives of the 2-simplex, is a positive frame of `S³`.

Two chains that miss each other's boundaries have exactly one intersection number.

See more: standard textbooks
Convention: for 3-manifolds over `S³`, such as coverings of link exteriors; a relation, existence and uniqueness being theorems; `S³` is oriented outward normal first; in these dimensions the order of the two chains does not matter. -/
def IsChainIntersection (p : E → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (c : singularChain E 1)
    (d : singularChain E 2) (m : ℤ) : Prop :=
  (T2Space E ∧ IsLocalHomeomorph p) ∧
  (AreDisjoint (singularChainBoundary E 1 c) d ∧ AreDisjoint c (singularChainBoundary E 2 d)) ∧
  ∃ (c' : singularChain E 1) (d' : singularChain E 2), IsMove d c c' ∧ IsMove c' d d' ∧
    InGeneralPosition (fun x => p x) c' d' ∧ m = signedCount (fun x => p x) c' d'

end Published5
