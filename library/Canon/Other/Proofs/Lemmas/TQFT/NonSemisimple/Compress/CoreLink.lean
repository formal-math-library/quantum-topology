import Canon.Other.Proofs.Lemmas.Manifold.Tube.CoreBand
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SurgeryTrade.Basic

/-!
# The cores of tubes in a bordism as a framed link

The cores of disjoint tubes inside a bordism, framed towards the longitudes, are a framed link.

## Main results

* `Canon.Bordism.isFramedLinkBand_straightCore`
* `Canon.Bordism.exists_coreLink`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Bordism

variable {X Y : ClosedOrientedManifold 2} (W : Bordism X Y) {n : ℕ}
  {σ : Fin n → Circle × ℂ → W.carrier}

/-- The framed cores of disjoint tubes are the bands of a framed link. -/
theorem isFramedLinkBand_straightCore
    (hl : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (collarModel 2) ∞ (σ i))
    (hi : ∀ i, Injective (σ i))
    (hd : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j))) :
    IsFramedLinkBand fun i => W.straightCore (σ i) :=
  isFramedLinkBand_tubeCoreBand hl hi hd

/-- The cores of disjoint tubes, framed towards their longitudes, are a framed link. -/
theorem exists_coreLink
    (hl : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (collarModel 2) ∞ (σ i))
    (hi : ∀ i, Injective (σ i))
    (hd : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j))) :
    ∃ K : FramedLink (collarModel 2) W.carrier, ∃ e : Fin n ≃ Fin K.numComponents,
      (∀ i, K.band (e i) = W.straightCore (σ i)) ∧ K.image = ⋃ i, coreCircle (σ i) := by
  have hband := W.isFramedLinkBand_straightCore hl hi hd
  refine ⟨⟨n, _, hband⟩, Equiv.refl _, fun i => rfl, Set.ext fun x => ?_⟩
  rw [FramedLink.mem_image, mem_iUnion]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨i, Circle.exp (2 * Real.pi * t), rfl⟩
  · rintro ⟨i, z, rfl⟩
    obtain ⟨t, ht⟩ := Circle.exp_surjective z
    refine ⟨i, t / (2 * Real.pi), congrArg (σ i) (Prod.ext ?_ rfl)⟩
    show Circle.exp (2 * Real.pi * (t / (2 * Real.pi))) = z
    rw [mul_div_cancel₀ _ (by positivity), ht]

end Canon.Bordism

end
