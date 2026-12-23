/-
Neighbourhoods of two-dimensional spines of four-dimensional two-handlebodies.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.Blocks
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.DerivedCollapse
import Canon.Lemmas.HandleCalculus.Collapse.Handles

/-!
# Neighbourhoods of spines

A collapse keeps a complex nonempty, and the dual cells at vertices that span no tetrahedron of a
triangulated four-manifold with boundary form a block decomposition.

## Main results

* `HandleCalculus.exists_blockDecomposition_of_triangulation`: the decomposition.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends
open HandleCalculus.Shadow (BlockDecomposition)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A collapse does not end in the empty complex unless it starts there. -/
theorem nonempty_faces_of_reflTransGen {S L : SimplicialComplex ℝ E}
    (h : Relation.ReflTransGen IsElementaryCollapse S L) (hne : S.faces.Nonempty) :
    L.faces.Nonempty := by
  classical
  induction h with
  | refl => exact hne
  | @tail M L _ hstep _ =>
    obtain ⟨σ, τ, hσ, hτ, hτσ, hcard, -, hL⟩ := hstep
    obtain ⟨u, huσ, huτ⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : τ.card < σ.card)
    refine ⟨{u}, hL ▸ ⟨M.down_closed hσ (Finset.singleton_subset_iff.2 huσ)
      (Finset.singleton_nonempty u), ?_⟩⟩
    rintro (h | h)
    · have h1 := (congrArg Finset.card h).trans hcard
      have h2 := (M.nonempty_of_mem_faces hτ).card_pos
      rw [Finset.card_singleton] at h1
      omega
    · exact huτ (h ▸ Finset.mem_singleton_self u)

variable [FiniteDimensional ℝ E] [DecidableEq E]

/-- In a triangulation of a combinatorial four-manifold with boundary the dual cells at a set of
vertices spanning no tetrahedra form a block decomposition. -/
theorem exists_blockDecomposition_of_triangulation {W T : SimplicialComplex ℝ E}
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (hT : T.faces.Finite)
    (hTW : T.space = W.space) {c : Finset E → E} (hc : IsCentreMap T c) {V : Set E}
    (hV : ∀ r ∈ T.faces, ↑r ⊆ V → r.card ≤ 3) (hne : ∃ v ∈ V, {v} ∈ T.faces) :
    Nonempty (BlockDecomposition W.space
      (⋃ v ∈ {v : E | v ∈ V ∧ {v} ∈ T.faces}, dualCell T c {v})) := by
  have hTm : T.IsCombinatorialManifoldWithBoundary 4 :=
    isCombinatorialManifoldWithBoundary_of_bijOn (m := 3) hW hT (f := id)
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _,
        hTW ▸ bijOn_id _⟩
  exact hTW ▸ (exists_blockDecomposition_dualCell hTm hc hV hne).elim fun B _ => ⟨B⟩

end HandleCalculus
