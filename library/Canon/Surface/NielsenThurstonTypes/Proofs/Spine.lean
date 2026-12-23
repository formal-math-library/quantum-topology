/-
Spines of punctured surfaces of negative Euler characteristic.
-/
import Canon.Surface.NielsenThurstonTypes.Proofs.SizeBound
import Canon.Lemmas.Surface.FatGraph.CollapsibleCount
import Canon.Lemmas.Surface.TypeCompact

/-!
# Spines of punctured surfaces

A fat graph whose blown up thickening is a punctured surface is connected and not empty.  When the
Euler characteristic of the surface is negative it is no circle and cannot be contracted as
a whole.

* `Surface.IsPuncturedSurface.connectedSpace`: punctured surfaces are connected.
* `Surface.IsPuncturedSurface.isEmpty_homeomorph_of_card_eq_two`: no spine is a circle.
* `Surface.FatGraph.exists_isWalk_blowUp_of_homeomorph`,
  `Surface.FatGraph.exists_isWalk_of_homeomorph`: spines are connected.
* `Surface.FatGraph.not_isContractible_univ`: no spine can be contracted as a whole.
-/

noncomputable section

open AlgebraicTopology

namespace Surface

variable {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- A punctured surface is connected. -/
theorem IsPuncturedSurface.connectedSpace (hS : IsPuncturedSurface ι g n) : ConnectedSpace S :=
  hS.isOfType.connectedSpace

/-- A surface of negative Euler characteristic is not the thickening of a single edge. -/
theorem IsPuncturedSurface.isEmpty_homeomorph_of_card_eq_two (hS : IsPuncturedSurface ι g n)
    (hχ : 2 < 2 * g + n) (H : FatGraph) (hcard : Nat.card H.Dart = 2) :
    IsEmpty (H.Thickening ≃ₜ S) := by
  refine ⟨fun θ => ?_⟩
  have h := H.two_mul_eulerCharacteristic_thickening
  rw [eulerCharacteristic_congr θ, hS.isOfType.eulerCharacteristic_eq_of_punctured, hcard] at h
  have : Nonempty H.Dart := (Nat.card_pos_iff.1 (hcard ▸ Nat.two_pos)).1
  have : Nonempty H.Vertex := ⟨H.tail (Classical.arbitrary _)⟩
  have hV := Nat.card_pos (α := H.Vertex)
  omega

namespace FatGraph

variable {G : FatGraph}

/-- A spine of a punctured surface has a dart. -/
theorem nonempty_dart_of_homeomorph (hS : IsPuncturedSurface ι g n)
    (θ : G.blowUp.Thickening ≃ₜ S) : Nonempty G.Dart := by
  have := hS.connectedSpace
  obtain ⟨q⟩ := θ.symm (Classical.arbitrary S)
  exact ⟨G.shrink q.1⟩

/-- In the blown up spine of a punctured surface any two vertices are joined by edge paths. -/
theorem exists_isWalk_blowUp_of_homeomorph (hS : IsPuncturedSurface ι g n)
    (θ : G.blowUp.Thickening ≃ₜ S) (a b : G.blowUp.Dart) : ∃ l, G.blowUp.IsWalk a l b := by
  have := hS.connectedSpace
  have : ConnectedSpace G.blowUp.Thickening := θ.symm.surjective.connectedSpace θ.symm.continuous
  exact exists_isWalk_of_preconnectedSpace a b

/-- In the spine of a punctured surface any two vertices are joined by edge paths. -/
theorem exists_isWalk_of_homeomorph (hS : IsPuncturedSurface ι g n)
    (θ : G.blowUp.Thickening ≃ₜ S) (a b : G.Dart) : ∃ l, G.IsWalk a l b :=
  exists_isWalk_of_blowUp (exists_isWalk_blowUp_of_homeomorph hS θ) a b

/-- A spine of a surface of negative Euler characteristic is not contractible. -/
theorem not_isContractible_univ (hS : IsPuncturedSurface ι g n) (hχ : 2 < 2 * g + n)
    (θ : G.blowUp.Thickening ≃ₜ S) : ¬ G.IsContractible Set.univ := fun h => by
  have h1 := two_mul_card_vertex_sub_card_dart_blowUp hS θ
  have h2 := card_dart_blowUp_le_of_isContractible (exists_isWalk_of_homeomorph hS θ) h
  omega

end FatGraph

end Surface

end
