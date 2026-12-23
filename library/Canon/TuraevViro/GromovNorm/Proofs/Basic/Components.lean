/-
The upper growth rates of the components add up.
-/
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.Cut
import Canon.TuraevViro.GromovNorm.Proofs.Basic.Clopen
import Canon.TuraevViro.GromovNorm.Proofs.Basic.Small

/-!
# Growth rates of components

A compact manifold has finitely many components, each of them open and closed, so a bound for the
upper growth rate of each component gives their sum as a bound for the manifold.

## Main results

* `TuraevViro.componentsBound`
-/

noncomputable section

open Set Topology TopologicalSpace
open scoped Manifold

namespace TuraevViro

/-- **The rates of the components add up to a bound for the rate.** -/
theorem componentsBound : Assembly.ComponentsBound := by
  intro M _ hM a ha T
  classical
  have := hM.compactSpace
  have := hM.manifold.t2Space
  obtain ⟨cs, -⟩ := Manifold3.exists_smoothStructure_halfSpace hM.manifold
  let : ChartedSpace (EuclideanHalfSpace 3) M := cs
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  have : Finite (ConnectedComponents M) := finite_of_compact_of_discrete
  let := Fintype.ofFinite (ConnectedComponents M)
  have hW : ∀ s : Finset (ConnectedComponents M),
      IsOpen (ConnectedComponents.mk ⁻¹' (s : Set (ConnectedComponents M))) := fun s =>
    (isOpen_discrete _).preimage ConnectedComponents.continuous_coe
  let W : Finset (ConnectedComponents M) → Opens M := fun s => ⟨_, hW s⟩
  have key : ∀ s, ∀ S : GluedTetrahedra (W s),
      S.upperGrowthRate ≤ ((∑ C ∈ s, a C : ℝ) : EReal) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro S
      have : IsEmpty (W ∅) := ⟨fun x => by simpa [W] using x.2⟩
      simpa using S.upperGrowthRate_le_zero_of_isEmpty
    | insert C s hC ih =>
      intro S
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
      rw [Finset.sum_insert hC]
      let U : Opens (W (insert (ConnectedComponents.mk x) s)) :=
        ⟨Subtype.val ⁻¹' connectedComponent x,
          isOpen_connectedComponent.preimage continuous_subtype_val⟩
      let V : Opens (W (insert (ConnectedComponents.mk x) s)) :=
        ⟨Subtype.val ⁻¹' (W s : Set M), (hW s).preimage continuous_subtype_val⟩
      have hU : ∀ y : M, y ∈ connectedComponent x ↔
          ConnectedComponents.mk y = ConnectedComponents.mk x := fun y => by
        rw [ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]
      have hUV : IsCompl (U : Set (W (insert (ConnectedComponents.mk x) s))) V := by
        refine IsCompl.of_eq (eq_empty_of_forall_notMem fun y hy => hC ?_) (eq_univ_of_forall ?_)
        · exact (hU _).1 hy.1 ▸ show ConnectedComponents.mk (y : M) ∈ s from hy.2
        · intro y
          rcases Finset.mem_insert.1 (show _ ∈ insert _ s from y.2) with h | h
          · exact .inl ((hU _).2 h)
          · exact .inr h
      have hmem : ∀ y ∈ connectedComponent x, y ∈ W (insert (ConnectedComponents.mk x) s) :=
        fun y hy => Finset.mem_insert.2 (.inl ((hU y).1 hy))
      have hsub : ∀ y ∈ W s, y ∈ W (insert (ConnectedComponents.mk x) s) :=
        fun y hy => Finset.mem_insert_of_mem hy
      let eU : U ≃ₜ ↥(connectedComponent x) :=
        { toFun := fun y => ⟨y.1.1, y.2⟩
          invFun := fun y => ⟨⟨y.1, hmem _ y.2⟩, y.2⟩ }
      let eV : V ≃ₜ W s :=
        { toFun := fun y => ⟨y.1.1, y.2⟩
          invFun := fun y => ⟨⟨y.1, hsub _ y.2⟩, y.2⟩ }
      exact S.upperGrowthRate_le_of_clopen
        (.ofOther (hM.manifold.toOther.of_isOpenEmbedding
          (hW _).isOpenEmbedding_subtypeVal)) hUV
        (Assembly.upperGrowthRate_le_of_homeomorph eU.symm (ha x))
        (Assembly.upperGrowthRate_le_of_homeomorph eV.symm ih)
  rw [finsum_eq_sum_of_fintype]
  exact Assembly.upperGrowthRate_le_of_homeomorph
    { toFun := Subtype.val
      invFun := fun x => (⟨x, Finset.mem_univ _⟩ : W Finset.univ) } (key Finset.univ) T

end TuraevViro

end
