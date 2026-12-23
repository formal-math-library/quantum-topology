import Canon.Lemmas.FactorizationHomology.FramedManifold
import Mathlib.Topology.Sets.Opens

/-!
# Open subsets of framed manifolds

An open subset of a framed manifold is a framed manifold. The inclusions of open subsets are the
simplest framed embeddings: factorization homology is a functor for them.
-/

namespace Published3

open FactorizationHomology

/-- **An open subset** `U` of a framed `n`-manifold `M`, as a framed `n`-manifold: its tangent
spaces are those of `M`, and they have the same coordinates.

See more: standard textbooks -/
def openFramedManifold {n : ℕ} (M : FramedManifold n) (U : TopologicalSpace.Opens M.support) :
    FramedManifold n where
  graph := {g | g ∈ M.graph ∧ g.1 ∈ Subtype.val '' (U : Set M.support)}
  isFramingGraph := by
    obtain ⟨W, hW, hU⟩ := isOpen_induced_iff.1 U.isOpen
    have h : {g | g ∈ M.graph ∧ g.1 ∈ Subtype.val '' (U : Set M.support)} =
        {g | g ∈ M.graph ∧ g.1 ∈ W} := by
      rw [← hU, Subtype.image_preimage_coe]
      exact Set.ext fun g => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨g.2.1, g.2.2, h.1⟩, h.2⟩⟩
    exact h ▸ M.isFramingGraph.inter_open hW

end Published3
