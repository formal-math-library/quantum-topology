/-
Sets of attaching circles on a surface and the Heegaard moves between them.
-/
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.FloerAnalysis.Moves
import Canon.StandardForms.Blanchfield
import Canon.Surface.Basic

/-!
# Attaching circles

One half of a Heegaard diagram is a set of attaching circles: disjoint simple closed curves on a
closed surface along which one attaches two-handles to get a handlebody.  Their classes span half
of the first homology of the surface.  The curves are changed by isotopies and by handleslides, and
all this happens away from the basepoints of the diagram.

## Main definitions

* `Published2.AttachingCircles.IsCircleSystem`: disjoint smooth circles off a set of points.
* `Published2.AttachingCircles.IsAttachingSet`: `g` such circles on a closed surface of genus `g`
  with linearly independent classes.
* `Published2.AttachingCircles.IsPointedSet`: `g + k - 1` such circles that span half of the first
  homology, with one of `k` basepoints in every component of the complement.
* `Published2.AttachingCircles.IsMove`: one isotopy or handleslide.
* `Published2.AttachingCircles.AreJoined`: a chain of isotopies and handleslides.
-/

open Set AlgebraicTopology
open scoped Manifold ContDiff

namespace Published2.AttachingCircles

section Moves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ}

/-- The closed curves `γ i` on the surface `S` are smoothly embedded circles, pairwise disjoint,
and none of them meets the set `avoid`.

See more: ozsvath-szabo-holomorphic-disks p.6 -/
def IsCircleSystem (avoid : Set S) (γ : Fin n → Circle → S) : Prop :=
  (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i)) ∧
    (Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) ∧ ∀ i, Disjoint (range (γ i)) avoid

/-- The circles `γ'` are obtained from the circles `γ` by **one Heegaard move** in the complement
of the set `avoid`: an isotopy during which the circles stay disjoint and never meet `avoid`, or a
handleslide over a pair of pants that contains no point of `avoid`.

See more: ozsvath-szabo-holomorphic-disks p.5 ; ozsvath-szabo-holomorphic-disks p.7 -/
def IsMove (avoid : Set S) (γ γ' : Fin n → Circle → S) : Prop :=
  FloerAnalysis.IsSmoothCircleIsotopy avoid γ γ' ∨ FloerAnalysis.IsSmoothHandleslide avoid γ γ'

/-- The circles `γ` and `γ'` are **joined by isotopies and handleslides** in the complement of the
set `avoid`: a finite chain of such moves leads from `γ` to `γ'`.

See more: ozsvath-szabo-holomorphic-disks p.7
Convention: the chain may be empty. -/
def AreJoined (avoid : Set S) : (Fin n → Circle → S) → (Fin n → Circle → S) → Prop :=
  Relation.ReflTransGen (IsMove avoid)

end Moves

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ}

/-- The classes in `H₁(S; ℤ)` of disjoint smoothly embedded circles. -/
noncomputable def IsCircleSystem.homologyClass {avoid : Set S} {γ : Fin n → Circle → S}
    (h : IsCircleSystem avoid γ) (i : Fin n) : (singularHomologyB ℤ 1).obj (TopCat.of S) :=
  StandardForms.Blanchfield.curveClass ⟨γ i, (h.1 i).isEmbedding.continuous⟩

/-- The curves `γ i` are a **set of attaching circles** on the smooth closed surface `S`: they are as
many as the genus of `S`, they are disjoint smoothly embedded circles, and their classes in
`H₁(S; ℤ)` are linearly independent.

See more: ozsvath-szabo-holomorphic-disks p.5 ; ozsvath-szabo-holomorphic-disks p.7 -/
structure IsAttachingSet (γ : Fin n → Circle → S) : Prop where
  /-- The charts of the surface fit together smoothly. -/
  isManifold : IsManifold 𝓘(ℝ, ℂ) ∞ S
  /-- The surface is closed, and the number of circles is its genus. -/
  isOfType : Surface.IsOfType S n 0 0
  /-- The circles are smooth and disjoint. -/
  isCircleSystem : IsCircleSystem ∅ γ
  /-- The classes of the circles are linearly independent. -/
  linearIndependent : LinearIndependent ℤ isCircleSystem.homologyClass

/-- The curves `γ i` are a **set of attaching circles of a diagram with `k` basepoints** `w m` on
the closed surface `S` of genus `g`: they are `g + k - 1` disjoint smoothly embedded circles off
the basepoints, their classes span a half-dimensional subspace of `H₁(S; ℤ)`, and every component
of the complement of the circles contains exactly one basepoint.

With one basepoint these are the sets of attaching circles away from it.

See more: manolescu-ozsvath-sarkar-combinatorial p.6 ; sarkar-wang-algorithm-heegaard-floer p.2
Convention: exactly one basepoint means one index `m`, so the basepoints are distinct; the dimension of a subgroup of `H₁(S; ℤ)` is its rank. -/
structure IsPointedSet {k : ℕ} (w : Fin k → S) (γ : Fin n → Circle → S) : Prop where
  /-- The surface is closed, and the number of circles is its genus plus `k - 1`. -/
  exists_isOfType : ∃ g, Surface.IsOfType S g 0 0 ∧ n + 1 = g + k
  /-- The circles are smooth, disjoint and off the basepoints. -/
  isCircleSystem : IsCircleSystem (range w) γ
  /-- The classes of the circles span half of the first homology. -/
  two_mul_finrank : 2 * (range isCircleSystem.homologyClass).finrank ℤ =
    Module.finrank ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S))
  /-- Every component of the complement contains exactly one basepoint. -/
  existsUnique_mem : ∀ p ∉ ⋃ i, range (γ i),
    ∃! m, w m ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ p

end Published2.AttachingCircles
