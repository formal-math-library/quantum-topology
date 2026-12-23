/-
Level copies and presentations of pairs under diffeomorphisms.
-/
import Canon.Bridge.Proofs.Kirby.PairPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Position
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GraphPullback
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.JoinBands
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LevelCopy

/-!
# Level copies and presentations of pairs under diffeomorphisms

## Main results

* `HandleCalculus.IsLevelCopy.tangentMap_injective`
* `HandleCalculus.IsPairPresentation.map`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Canon (SpatialFramedLink ClosedOrientedManifold toSphereThree)

namespace HandleCalculus

/-- A presentation of a manifold with loops, followed by an orientation preserving
diffeomorphism, presents the image. -/
theorem IsPairPresentation.map {Y Y' : ClosedOrientedManifold 3} {m : ℕ}
    {T : Fin m → ℝ → TangentBundle (𝓡 3) Y.carrier}
    {T' : Fin m → ℝ → TangentBundle (𝓡 3) Y'.carrier} {F K : SpatialFramedLink}
    {e : Fin m ≃ Fin K.numComponents} (h : IsPairPresentation Y T F K e)
    (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'.carrier)
    (hφ : (Manifold.Orientation.ofOther Y.orientation).Preserves
      (Manifold.Orientation.ofOther Y'.orientation) φ)
    (hT : ∀ i t, tangentMap (𝓡 3) (𝓡 3) φ (T i t) = T' i t) :
    IsPairPresentation Y' T' F K e := by
  obtain ⟨hd, τ, ψ, σ, hτ, g, hK⟩ := h
  refine ⟨hd, τ, φ ∘ ψ, fun i => φ ∘ σ i, hτ, g.comp_orientationPreserving φ ?_, fun i t => ?_⟩
  · intro x
    have h1 := (Manifold.Orientation.preservesAt_iff_other _ _ φ x).1 (hφ x)
    exact h1
  have hoff : ((K.toFramedLink.band (e i) t).proj) ∉ F.toLink.image := fun hm =>
    disjoint_left.1 hd (K.toFramedLink.proj_band_mem_image _ t)
      ((image_toFramedLink F).symm ▸ hm)
  rw [← hT i t, ← hK i t, ← tangentMap_comp_at _ (φ.contMDiff.mdifferentiableAt (by simp))
    ((g.isLocalDiffeomorphAt_comp_toSphereThree hoff).mdifferentiableAt (by simp))]
  rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- Vectors of a copy of a level with one image in the four-manifold are equal. -/
theorem IsLevelCopy.tangentMap_injective {N : Cerf.Node M} {o : Manifold.Orientation (𝓡 4) M}
    {Y : ClosedOrientedManifold 3} {j : Y.carrier → M} (h : IsLevelCopy N o Y j) :
    Injective (tangentMap (𝓡 3) (𝓡 4) j) := by
  rintro ⟨x, v⟩ ⟨x', v'⟩ e
  obtain rfl : x = x' := h.2.1.injective (congrArg Bundle.TotalSpace.proj e)
  exact congrArg (fun w => (⟨x, w⟩ : TangentBundle (𝓡 3) Y.carrier))
    (h.2.2.2.1 x (eq_of_heq (Bundle.TotalSpace.mk.inj e).2))

end HandleCalculus

end
