/-
A stage in standard position carried onto the surgered standard surface.
-/
import Canon.Trisection.Proofs.Standard.Joint
import Canon.Trisection.Proofs.Standard.Pattern
import Canon.Trisection.Proofs.Standard.PositiveCollar
import Canon.Trisection.Proofs.Standard.Surgered

/-!
# Carrying a stage onto the standard surface

A stage one of whose companions has systems in standard position with `k` shared curves is carried
onto the manifold surgered along the first `k` meridians, its surface onto the standard one.

## Main results

* `HandleCalculus.Standard.exists_surgeredDiffeomorph`: the diffeomorphism.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Standard

open Canon Manifold3

variable {Y : ClosedOrientedManifold 3} {n G k : ℕ}

/-- **A stage in standard position is the surgered standard surface.** -/
theorem exists_surgeredDiffeomorph [ConnectedSpace Y.carrier] (σ : Stage Y n G) (ρ : Stage Y 0 G)
    (hside : σ.side = ρ.side) (hp : IsPattern k ρ.left.curve ρ.right.curve) (m : HandleModel G)
    {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier]
    {b : Fin k → SignedBand m.f.ZeroSet} {ψ : SphereThree → N.carrier} {U : Set N.carrier}
    (hN : IsSurgeredSplitting m k N b ψ U) :
    ∃ (φ : σ.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.f.ZeroSet)
      (Φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier) (δ : ℝ),
      0 < δ ∧ IsOrientationPreserving σ.surface.orientation (-m.orientation) φ ∧
        IsOrientationPreserving Y.orientation N.orientation Φ ∧
        Φ '' closure σ.side = closure U ∧ Φ '' σ.sideᶜ = Uᶜ ∧
        ∀ p t, |t| < δ → Φ (σ.collar (p, t)) = turnedCollar m ψ (φ p, t) := by
  obtain ⟨α, hα⟩ := exists_levelDiffeomorph ρ.isSideCollar
    (hside ▸ σ.isSideCollar : IsSideCollar σ.collar ρ.side)
  let x : CutVertex G σ.surface.carrier := ρ.left.map α
  let y : CutVertex G σ.surface.carrier := ρ.right.map α
  have himage : ∀ s : Set ρ.surface.carrier,
      (fun p => σ.collar (p, 0)) '' (α '' s) = (fun p => ρ.collar (p, 0)) '' s := fun s => by
    rw [image_image]
    exact image_congr fun p _ => hα p
  have hpat : IsPattern k x.curve y.curve := by
    obtain ⟨s, hs, heq, hmeet, hoff⟩ := hp
    refine ⟨s, hs, fun i hi => ?_, fun i hi => (hmeet i hi).of_image α
      (CutVertex.range_map_curve _ _ _) (CutVertex.range_map_curve _ _ _), fun i j hij => ?_⟩
    · rw [CutVertex.range_map_curve, CutVertex.range_map_curve, heq i hi]
    · rw [CutVertex.range_map_curve, CutVertex.range_map_curve]
      exact disjoint_image_of_injective α.injective (hoff i j hij)
  obtain ⟨φ, π, hφ, hφy, hφx⟩ := exists_patternDiffeomorph m x y hpat
  have hxd : ∀ i, ∃ D : ℂ → Y.carrier, ContinuousOn D (closedBall 0 1) ∧
      MapsTo D (closedBall 0 1) (closure σ.side) ∧ InjOn D (sphere 0 1) ∧
      D '' sphere 0 1 = (fun p => σ.collar (p, 0)) '' (x.curve i).range := fun i => by
    rw [hside, CutVertex.range_map_curve, himage]
    exact exists_disc_of_boundsSmoothDiscIn (ρ.left_disc i)
  have hyd : ∀ i, ∃ D : ℂ → Y.carrier, ContinuousOn D (closedBall 0 1) ∧
      MapsTo D (closedBall 0 1) (closure (closure σ.side)ᶜ) ∧ InjOn D (sphere 0 1) ∧
      D '' sphere 0 1 = (fun p => σ.collar (p, -0)) '' (y.curve i).range := fun i => by
    rw [hside, neg_zero, CutVertex.range_map_curve, himage]
    exact exists_disc_of_boundsSmoothDiscIn (ρ.right_disc i)
  have hxr : ∀ i, φ '' (x.curve i).range = (mixedCurve m k (π i)).range := fun i => by
    rw [hφx, mixedCurve]
    split_ifs <;> rfl
  let S' : ClosedOrientedManifold 2 := ⟨m.f.ZeroSet, -m.orientation⟩
  have : ConnectedSpace S'.carrier := m.connectedSpace
  obtain ⟨hσi, hσo⟩ := σ.isSmoothHandlebody_sides
  obtain ⟨Ψ₁, δ₁, hδ₁, hs₁, hi₁, hg₁⟩ := exists_extension (S' := S') σ.isSideCollar hσi
    hN.isSideCollar hN.isSmoothHandlebody φ x hxd fun i => by
      rw [hxr]
      exact hN.discs (π i)
  obtain ⟨Ψ₂, δ₂, hδ₂, hs₂, hi₂, hg₂⟩ := exists_extension (S' := S')
    (U' := (closure U)ᶜ) σ.isSideCollar.turn hσo hN.isSideCollar.turn hN.isSmoothHandlebody_compl
    φ y hyd fun i => by
      rw [hφy]
      simp only [neg_zero]
      exact hN.discs_compl (π i)
  rw [σ.isSideCollar.closure_compl_closure] at hs₂ hi₂
  rw [hN.isSideCollar.closure_compl_closure] at hi₂
  obtain ⟨Φ, he₁, he₂, he⟩ := σ.isSideCollar.exists_diffeomorph_of_sides hN.isSideCollar
    φ.bijective hs₁ hi₁ hs₂ hi₂ (lt_min hδ₁ hδ₂) (α := φ)
    (fun p t ht => hg₁ p t (ht.trans_le (min_le_left _ _))) fun p t ht => by
      simpa using hg₂ p (-t) (by rw [abs_neg]; exact ht.trans_le (min_le_right _ _))
  exact ⟨φ, Φ, _, lt_min hδ₁ hδ₂, hφ,
    isOrientationPreserving_of_collars (S' := S') σ.isOrientationPreserving
      (σ.isSideCollar.isLocalDiffeomorph.mdifferentiable (by simp)) hN.isOrientationPreserving
      (hN.isSideCollar.isLocalDiffeomorph.mdifferentiable (by simp)) φ hφ Φ (lt_min hδ₁ hδ₂) he
      (Classical.arbitrary _),
    he₁.image_eq.trans hi₁, he₂.image_eq.trans hi₂, he⟩

end HandleCalculus.Standard

end
