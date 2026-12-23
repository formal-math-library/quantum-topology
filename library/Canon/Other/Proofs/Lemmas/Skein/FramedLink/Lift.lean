import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.Pieces

/-!
# Links lifted through an injective map

An injective map that is a local diffeomorphism at the points of an open set lifts every framed
link lying over the image of that set: the framed points of the lift are carried onto those of the
link.

## Main results

* `Canon.FramedLink.exists_lift_of_injective`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {B : Type*} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {f : A → B} {O : Set A}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A framed link over the image of an open set on which an injective map is a local
diffeomorphism lifts to that set. -/
theorem FramedLink.exists_lift_of_injective [Nonempty A] (L : FramedLink J B) (hfi : Injective f)
    (hO : IsOpen O) (hf : ∀ a ∈ O, IsLocalDiffeomorphAt I J ∞ f a) (hL : L.image ⊆ f '' O) :
    ∃ K : FramedLink I A, K.image ⊆ O ∧ tangentMap I J f '' K.support = L.support := by
  have hnhds : ∀ a ∈ O, f '' O ∈ 𝓝 (f a) := fun a ha => by
    have h := hf a ha
    have hla : h.localInverse (f a) = a :=
      hfi (h.localInverse_right_inv h.localInverse_mem_source)
    filter_upwards [h.localInverse.open_source.mem_nhds h.localInverse_mem_source,
      h.localInverse_isLocalDiffeomorphAt.contMDiffAt.continuousAt.preimage_mem_nhds
        (show O ∈ 𝓝 (h.localInverse (f a)) by rw [hla]; exact hO.mem_nhds ha)] with z hz hzO
    exact ⟨_, hzO, h.localInverse_right_inv hz⟩
  let U : TopologicalSpace.Opens B := ⟨f '' O, isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨a, ha, rfl⟩
    exact hnhds a ha)⟩
  have hg : ∀ z ∈ U, IsLocalDiffeomorphAt J I ∞ (invFun f) z := by
    rintro _ ⟨a, ha, rfl⟩
    have h := hf a ha
    refine h.localInverse_isLocalDiffeomorphAt.congr_of_eventuallyEq ?_
    filter_upwards [h.localInverse.open_source.mem_nhds h.localInverse_mem_source] with z hz
    exact hfi ((invFun_eq ⟨_, h.localInverse_right_inv hz⟩).trans
      (h.localInverse_right_inv hz).symm)
  have hgi : InjOn (invFun f) U := by
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ e
    rw [leftInverse_invFun hfi a, leftInverse_invFun hfi b] at e
    rw [e]
  obtain ⟨K, e, he⟩ := L.exists_push U hL (invFun f) hg hgi
  have hback : ∀ i t, tangentMap I J f (K.band (e i) t) = L.band i t := fun i t => by
    obtain ⟨a, ha, hp⟩ := hL (L.proj_band_mem_image i t)
    have hU : (L.band i t).proj ∈ U := ⟨a, ha, hp⟩
    have hd : MDifferentiableAt I J f (invFun f (L.band i t).proj) := by
      rw [← hp, leftInverse_invFun hfi a]
      exact (hf a ha).mdifferentiableAt (by simp)
    have hev : f ∘ invFun f =ᶠ[𝓝 (L.band i t).proj] id := by
      filter_upwards [U.2.mem_nhds hU] with z ⟨b, _, hb⟩
      exact invFun_eq ⟨b, hb⟩
    rw [he, ← tangentMap_comp_at _ hd ((hg _ hU).mdifferentiableAt (by simp)), tangentMap,
      hev.mfderiv_eq, hev.self_of_nhds, mfderiv_id]
    rfl
  refine ⟨K, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    obtain ⟨j, rfl⟩ := e.surjective i
    obtain ⟨a, ha, hp⟩ := hL (L.proj_band_mem_image j t)
    rw [show (K.band (e j) t).proj = invFun f (L.band j t).proj from
      congrArg Bundle.TotalSpace.proj (he j t), ← hp, leftInverse_invFun hfi a]
    exact ha
  · rw [FramedLink.support, FramedLink.support, image_iUnion]
    exact (e.surjective.iUnion_comp _).symm.trans (iUnion_congr fun i => by
      rw [← range_comp]
      exact congrArg range (funext (hback i)))

end Canon

end
