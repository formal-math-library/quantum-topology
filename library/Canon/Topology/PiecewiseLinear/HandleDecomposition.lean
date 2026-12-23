/-
Handle decompositions of compact PL manifolds.
-/
import Canon.Topology.PiecewiseLinear.Spine

/-!
# Handle decompositions

A handle of index `i` on a PL `n`-manifold is a PL cube `[-1, 1]ⁱ × [-1, 1]ⁿ⁻ⁱ` attached to the
boundary along `∂[-1, 1]ⁱ × [-1, 1]ⁿ⁻ⁱ`.  A handle decomposition builds a compact manifold from
the empty one by attaching handles one at a time.

## Main definitions

* `Geometry.SimplicialComplex.HasHandleDecomposition`: handle decompositions with indices in a
  given set.
-/

noncomputable section

namespace Geometry.SimplicialComplex

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The attaching region `∂[-1, 1]ⁱ × [-1, 1]ⁿ⁻ⁱ` of the handle of index `i`: the points of the
cube with one of the first `i` coordinates of absolute value `1`. -/
def attachingRegion (n i : ℕ) : Set (Fin n → ℝ) :=
  {p ∈ Icc (-1 : Fin n → ℝ) 1 | ∃ k : Fin n, (k : ℕ) < i ∧ |p k| = 1}

/-- The manifold `B` is the manifold `A` with one handle of index `i` attached: a PL embedded
cube meets `A` exactly in the image of the attaching region, which lies in the boundary of `A`,
and together with `A` makes up `B`. -/
def IsHandleStep (n i : ℕ) (A B : SimplicialComplex ℝ E) : Prop :=
  i ≤ n ∧ ∃ h : (Fin n → ℝ) → E, IsPLEmbeddingOn (Icc (-1) 1) h ∧
    A.space ∪ h '' Icc (-1) 1 = B.space ∧
    A.space ∩ h '' Icc (-1) 1 = h '' attachingRegion n i ∧
    h '' attachingRegion n i ⊆ (A.boundary n).space

variable [DecidableEq E]

/-- The complex `W` has a handle decomposition of dimension `n` whose handles all have index in
`I`: there are compact PL `n`-manifolds with boundary in the space of `W`, the first empty and the
last with the polyhedron of `W`, each obtained from the one before by attaching one handle of
such an index.

Convention: handles are cubes glued in the given embedding, one at a time and in any order of index; the stages are combinatorial manifolds with boundary, the corners needing no smoothing in the PL category; with no handle at all `W` is empty.

See more: beke-hayden-tour-dimension-four p.2 -/
def HasHandleDecomposition (W : SimplicialComplex ℝ E) (n : ℕ) (I : Set ℕ) : Prop :=
  ∃ (m : ℕ) (S : Fin (m + 1) → SimplicialComplex ℝ E),
    (S 0).space = ∅ ∧ (S (Fin.last m)).space = W.space ∧
    (∀ j, (S j).IsCombinatorialManifoldWithBoundary n) ∧
    ∀ j : Fin m, ∃ i ∈ I, IsHandleStep n i (S j.castSucc) (S j.succ)

end Geometry.SimplicialComplex
