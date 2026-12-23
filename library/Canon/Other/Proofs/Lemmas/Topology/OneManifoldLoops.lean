import Canon.Other.Proofs.Lemmas.Topology.OneManifoldArcs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Loops of one-manifolds without circles

In a space with arcs none of whose components is a circle each loop runs inside one arc, so is
null-homotopic.

## Main results

* `Canon.HasArcs.subsingleton_fundamentalGroup`
-/

noncomputable section

open Set Topology Function

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A space with arcs and without circles has no essential loops. -/
theorem HasArcs.subsingleton_fundamentalGroup (hX : HasArcs X)
    (hno : ∀ x : X, IsEmpty (connectedComponent x ≃ₜ Circle)) (x : X) :
    Subsingleton (FundamentalGroup X x) := by
  suffices key : ∀ γ : Path x x, γ.Homotopic (Path.refl x) by
    refine ⟨fun p q => ?_⟩
    induction p using Path.Homotopic.Quotient.ind with | mk γ =>
    induction q using Path.Homotopic.Quotient.ind with | mk δ =>
    exact Path.Homotopic.Quotient.eq.2 ((key γ).trans (key δ).symm)
  intro γ
  obtain ⟨n, G, hG, hdisj, hcov⟩ := hX.exists_disjoint_arcs hno (isCompact_range γ.continuous)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ⟨0, γ.source⟩)
  have hsub : range γ ⊆ range (G i) := by
    refine (isPreconnected_range γ.continuous).subset_left_of_subset_union (hG i).isOpen_range
      (isOpen_biUnion (s := {j | j ≠ i}) fun j _ => (hG j).isOpen_range) ?_
      (fun y hy => ?_) ⟨x, ⟨0, γ.source⟩, hi⟩
    · exact disjoint_iUnion₂_right.2 fun j hj => hdisj fun h => hj h.symm
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hy)
      rcases eq_or_ne j i with rfl | hne
      exacts [.inl hj, .inr (mem_biUnion (show j ∈ {j | j ≠ i} from hne) hj)]
  let e : ℝ ≃ₜ range (G i) := (hG i).isEmbedding.toHomeomorph
  have : SimplyConnectedSpace (range (G i)) := e.symm.toHomotopyEquiv.simplyConnectedSpace
  let γ' : Path (⟨x, hi⟩ : range (G i)) ⟨x, hi⟩ :=
    { toFun := fun t => ⟨γ t, hsub ⟨t, rfl⟩⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  exact (SimplyConnectedSpace.paths_homotopic γ' (Path.refl _)).map
    ⟨Subtype.val, continuous_subtype_val⟩

end Canon
