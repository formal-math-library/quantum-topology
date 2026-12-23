import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.Basic
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover
import Canon.Other.Proofs.Manifold.Aspherical

/-!
# Pieces carried along a homeomorphism

## Main results

* `Canon.isBallExhausted_components_of_homeomorph`: exhaustion of the universal covers of the
  components passes along a homeomorphism.
-/

noncomputable section

open Set Topology Function

universe u

namespace Canon

/-- A homeomorphism of subspaces matches the components, so it carries the exhaustion by balls
of their universal covers. -/
theorem isBallExhausted_components_of_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {A : Set X} {Q : Set Y} (Φ : A ≃ₜ Q) [LocallyPathConnectedSpace Q]
    {n : ℕ} (hball : ∀ y ∈ Q, ∀ (V : Type u) [TopologicalSpace V]
      (q : V → connectedComponentIn Q y), IsUniversalCover q → IsBallExhausted n (univ : Set V))
    {z : X} (hz : z ∈ A) :
    LocallyPathConnectedSpace (connectedComponentIn A z) ∧
      ∀ (V : Type u) [TopologicalSpace V] (q : V → connectedComponentIn A z),
        IsUniversalCover q → IsBallExhausted n (univ : Set V) := by
  let z' : Q := Φ ⟨z, hz⟩
  have himg : Φ '' connectedComponent ⟨z, hz⟩ = connectedComponent z' :=
    (Φ.continuous.image_connectedComponent_subset _).antisymm fun w hw => ⟨Φ.symm w, by
      have h' := Φ.symm.continuous.mapsTo_connectedComponent z' hw
      rwa [show Φ.symm z' = ⟨z, hz⟩ from Φ.symm_apply_apply _] at h', Φ.apply_symm_apply w⟩
  let k : connectedComponentIn A z ≃ₜ connectedComponentIn Q (z' : Y) :=
    ((Homeomorph.setCongr (connectedComponentIn_eq_image hz)).trans
      ((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans
        (Φ.image (connectedComponent ⟨z, hz⟩)))).trans
      ((Homeomorph.setCongr himg).trans ((IsEmbedding.subtypeVal.homeomorphImage _).trans
        (Homeomorph.setCongr (connectedComponentIn_eq_image z'.2).symm)))
  have : LocallyPathConnectedSpace (connectedComponentIn Q (z' : Y)) := by
    have := (isOpen_connectedComponent (x := z')).locallyPathConnectedSpace
    exact locallyPathConnectedSpace_of_isLocalHomeomorph
      ((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr
        (connectedComponentIn_eq_image z'.2).symm)).symm.isLocalHomeomorph
  exact ⟨locallyPathConnectedSpace_of_isLocalHomeomorph k.isLocalHomeomorph,
    fun V _ q hq => hball _ z'.2 V (k ∘ q) ⟨hq.isCoveringMap.homeomorph_comp k,
      k.surjective.comp hq.surjective, hq.simplyConnectedSpace⟩⟩

end Canon
