import Canon.Other.Proofs.Skein.FramedLink
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Pushing framed links forward by maps that are local diffeomorphisms along them

The differential of an injective map carries a framed link to a framed link as soon as the map is
a local diffeomorphism at every point of the link.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]

/-- A band pushed forward by a map that is injective on it and a local diffeomorphism along it. -/
theorem IsFramedLinkBand.map_at_injOn {n : ℕ} {band : Fin n → ℝ → TangentBundle I M}
    (h : IsFramedLinkBand band) {f : M → N}
    (hinj : ∀ i j s t, f (band i s).proj = f (band j t).proj → (band i s).proj = (band j t).proj)
    (hf : ∀ i t, IsLocalDiffeomorphAt I J ∞ f (band i t).proj) :
    IsFramedLinkBand fun i t => tangentMap I J f (band i t) := by
  refine ⟨fun i t => ?_, fun i t => congrArg (tangentMap I J f) (h.periodic i t),
    fun i j s t hst => h.injective i j s t (hinj i j s t hst), fun i t => ?_⟩
  · have h1 : ContMDiffAt I.tangent J.tangent ∞ (tangentMap I J f) (band i t) := by
      obtain ⟨Φ, hΦ, hfΦ⟩ := hf i t
      have hT : ContMDiffOn I.tangent J.tangent ∞ (tangentMapWithin I J f Φ.source)
          (Bundle.TotalSpace.proj ⁻¹' Φ.source) :=
        (Φ.contMDiffOn_toFun.congr hfΦ).contMDiffOn_tangentMapWithin (by simp)
          Φ.open_source.uniqueMDiffOn
      refine ((hT.contMDiffAt ((Φ.open_source.preimage
        (FiberBundle.continuous_proj E (TangentSpace I))).mem_nhds hΦ)).congr_of_eventuallyEq ?_)
      filter_upwards [(Φ.open_source.preimage
        (FiberBundle.continuous_proj E (TangentSpace I))).mem_nhds hΦ] with p hp
      rw [tangentMapWithin_eq_tangentMap (Φ.open_source.uniqueMDiffWithinAt hp)
        ((Φ.contMDiffOn_toFun.congr hfΦ).contMDiffAt
          (Φ.open_source.mem_nhds hp) |>.mdifferentiableAt (by simp))]
    exact h1.comp t (h.smooth i t)
  · set γ : ℝ → M := fun u => (band i u).proj
    have hd : MDifferentiableAt 𝓘(ℝ) I γ t :=
      (h.contMDiff_proj i).mdifferentiableAt (by simp)
    have hv : curveVelocity J (f ∘ γ) t = mfderiv I J f (γ t) (curveVelocity I γ t) := by
      rw [curveVelocity, mfderiv_comp t ((hf i t).mdifferentiableAt (by simp)) hd]
      rfl
    have himm : Function.Injective (mfderiv I J f (γ t)) :=
      ((hf i t).mfderivToContinuousLinearEquiv (by simp)).injective
    have hli := (h.independent i t).map' (mfderiv I J f (γ t)).toLinearMap
      (LinearMap.ker_eq_bot.2 himm)
    show LinearIndependent ℝ (M := TangentSpace J (f (γ t)))
      ![curveVelocity J (f ∘ γ) t, mfderiv I J f (γ t) (band i t).2]
    rw [hv]
    have e : (![mfderiv I J f (γ t) (curveVelocity I γ t), mfderiv I J f (γ t) (band i t).2] :
        Fin 2 → TangentSpace J (f (γ t))) =
        (mfderiv I J f (γ t)).toLinearMap ∘ ![curveVelocity I γ t, (band i t).2] := by
      funext j; fin_cases j <;> rfl
    rw [e]
    exact hli

/-- A band pushed forward by a map that is injective and a local diffeomorphism along it. -/
theorem IsFramedLinkBand.map_at {n : ℕ} {band : Fin n → ℝ → TangentBundle I M}
    (h : IsFramedLinkBand band) {f : M → N} (hinj : Function.Injective f)
    (hf : ∀ i t, IsLocalDiffeomorphAt I J ∞ f (band i t).proj) :
    IsFramedLinkBand fun i t => tangentMap I J f (band i t) :=
  h.map_at_injOn (fun _ _ _ _ e => hinj e) hf

/-- The image of a framed link under an injective map that is a local diffeomorphism at every point
of the link, framed by the differential. -/
def FramedLink.mapAt (L : FramedLink I M) {f : M → N} (hinj : Function.Injective f)
    (hf : ∀ i t, IsLocalDiffeomorphAt I J ∞ f (L.band i t).proj) : FramedLink J N where
  numComponents := L.numComponents
  band i t := tangentMap I J f (L.band i t)
  isFramedLinkBand := L.isFramedLinkBand.map_at hinj hf

theorem FramedLink.image_mapAt (L : FramedLink I M) {f : M → N} (hinj : Function.Injective f)
    (hf : ∀ i t, IsLocalDiffeomorphAt I J ∞ f (L.band i t).proj) :
    (L.mapAt hinj hf).image = f '' L.image := by
  ext x
  simp only [Set.mem_image, FramedLink.mem_image]
  exact ⟨fun ⟨i, t, h⟩ => ⟨_, ⟨i, t, rfl⟩, h⟩, fun ⟨_, ⟨i, t, rfl⟩, h⟩ => ⟨i, t, h⟩⟩

end Canon

end
