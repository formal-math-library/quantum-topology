import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.Basic
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover
import Canon.Other.Proofs.Manifold.Aspherical
import Mathlib.Topology.Homotopy.Lifting

/-!
# Components over an injectively included subspace

If the fundamental group of a subspace injects, then in a covering with simply connected total
space each component over the subspace is a copy of the universal cover of the subspace. So it
is exhausted by balls when that cover is.

## Main results

* `Canon.IsUniversalCover.exists_isEmbedding_component`: universal covers embed as components.
* `Canon.IsBallExhausted.component_preimage`: exhaustion by balls passes to the components.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon

variable {W X V : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace V]

/-- An embedding carries exhaustion by balls to its range. -/
theorem IsBallExhausted.range_of_isEmbedding {n : ℕ} {F : V → W} (hF : IsEmbedding F)
    (h : IsBallExhausted n (univ : Set V)) : IsBallExhausted n (range F) := fun C hC hc => by
  obtain ⟨b, hb, -, hCb⟩ := h _ (subset_univ _) (hF.isInducing.isCompact_preimage' hc hC)
  refine ⟨F ∘ b, hF.comp hb, range_comp_subset_range b F, fun y hy => ?_⟩
  obtain ⟨v, rfl⟩ := hC hy
  obtain ⟨u, rfl⟩ := hCb hy
  exact mem_range_self u

/-- Each component over a subspace with injecting fundamental group, in a covering with simply
connected total space, is the embedded universal cover of the subspace. -/
theorem IsUniversalCover.exists_isEmbedding_component [SimplyConnectedSpace W] {p : W → X}
    (hp : IsCoveringMap p) {A : Set X} [LocallyPathConnectedSpace A]
    (hinj : ∀ (a : A) (γ : Path a a),
      (γ.map continuous_subtype_val).Homotopic (Path.refl (a : X)) → γ.Homotopic (Path.refl a))
    {q : V → A} (hq : IsUniversalCover q) {x : W} (hx : p x ∈ A) :
    ∃ F : V → W, IsEmbedding F ∧ (∀ v, p (F v) = q v) ∧
      range F = connectedComponentIn (p ⁻¹' A) x := by
  have := hq.simplyConnectedSpace
  have := locallyPathConnectedSpace_of_isLocalHomeomorph hq.isCoveringMap.isLocalHomeomorph
  obtain ⟨v₀, hv₀⟩ := hq.surjective ⟨p x, hx⟩
  obtain ⟨F, ⟨hF₀, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨fun v => (q v : X), continuous_subtype_val.comp hq.isCoveringMap.continuous⟩ v₀ x
    (congrArg Subtype.val hv₀).symm
  have hpF : ∀ v, p (F v) = q v := congrFun hF
  -- injective, as loops in the subspace that die upstairs die in it
  have hFinj : Function.Injective F := fun a b hab => by
    obtain ⟨γ⟩ := PathConnectedSpace.joined a b
    have hqab : q a = q b := Subtype.ext (by rw [← hpF, ← hpF, hab])
    let δ : Path (q a) (q a) := (γ.map hq.isCoveringMap.continuous).cast rfl hqab
    let ε : Path (F a) (F a) := (γ.map F.continuous).cast rfl hab
    have hX : (δ.map continuous_subtype_val).Homotopic (Path.refl (q a : X)) := by
      have h := (SimplyConnectedSpace.paths_homotopic ε (Path.refl _)).map ⟨p, hp.continuous⟩
      convert h.pathCast (hpF a).symm (hpF a).symm using 1
      · ext t
        exact (hpF (γ t)).symm
      · ext t
        exact (hpF a).symm
    have h1 := hq.isCoveringMap.liftPath_apply_one_eq_of_homotopicRel (γ₀ := δ.toContinuousMap)
      (γ₁ := (Path.refl (q a)).toContinuousMap) (hinj _ δ hX) a δ.source (Path.refl (q a)).source
    rw [show hq.isCoveringMap.liftPath δ.toContinuousMap a δ.source = γ.toContinuousMap from
      ((hq.isCoveringMap.eq_liftPath_iff' δ.source).2 ⟨rfl, γ.source⟩).symm] at h1
    rw [show hq.isCoveringMap.liftPath (Path.refl (q a)).toContinuousMap a
        (Path.refl (q a)).source = ContinuousMap.const I a from
      hq.isCoveringMap.liftPath_const rfl] at h1
    simpa using h1.symm
  -- the lift to the preimage of the subspace is a local homeomorphism, hence an open embedding
  have hcov : IsCoveringMap (A.restrictPreimage p) :=
    ((isCoveringMap_iff_isCoveringMapOn_univ.1 hp).mono (subset_univ A)
      ).isCoveringMap_restrictPreimage
  let G : V → p ⁻¹' A := fun v => ⟨F v, by rw [mem_preimage, hpF]; exact (q v).2⟩
  have hG : Continuous G := F.continuous.subtype_mk _
  have hqG : A.restrictPreimage p ∘ G = q := funext fun v => Subtype.ext (hpF v)
  have hGinj : Function.Injective G := fun a b h => hFinj (congrArg Subtype.val h)
  have hGloc : IsLocalHomeomorph G :=
    IsLocalHomeomorph.of_comp (g := A.restrictPreimage p)
      (by rw [hqG]; exact hq.isCoveringMap.isLocalHomeomorph) hcov.isLocalHomeomorph hG
  have hGe : IsOpenEmbedding G := hGloc.isOpenEmbedding_of_injective hGinj
  refine ⟨F, IsEmbedding.subtypeVal.comp hGe.isEmbedding, hpF, ?_⟩
  -- the range is closed under paths
  have := locallyPathConnectedSpace_of_isLocalHomeomorph hcov.isLocalHomeomorph
  have hGx : G v₀ = ⟨x, hx⟩ := Subtype.ext hF₀
  have hrange : range G = connectedComponent (⟨x, hx⟩ : p ⁻¹' A) := by
    refine Subset.antisymm ((isPreconnected_range hG).subset_connectedComponent ⟨v₀, hGx⟩) ?_
    rw [← pathComponent_eq_connectedComponent]
    rintro y ⟨η⟩
    let κ : C(I, A) := ⟨A.restrictPreimage p ∘ η, hcov.continuous.comp η.continuous⟩
    have hκ : κ 0 = q v₀ := by
      rw [hv₀]
      exact Subtype.ext (congrArg (fun z : p ⁻¹' A => p z) η.source)
    refine ⟨hq.isCoveringMap.liftPath κ v₀ hκ 1, ?_⟩
    have hsame := hcov.eq_of_comp_eq
      (hG.comp (hq.isCoveringMap.liftPath κ v₀ hκ).continuous) η.continuous
      (by rw [← Function.comp_assoc, hqG, hq.isCoveringMap.liftPath_lifts]; rfl) 0
      (by rw [Function.comp_apply, hq.isCoveringMap.liftPath_zero, hGx, η.source])
    exact (congrFun hsame 1).trans η.target
  rw [connectedComponentIn_eq_image (show x ∈ p ⁻¹' A from hx), ← hrange, ← range_comp]
  rfl

/-- The components over a subspace with injecting fundamental group are exhausted by balls if a
universal cover of the subspace is. -/
theorem IsBallExhausted.component_preimage [SimplyConnectedSpace W] {p : W → X}
    (hp : IsCoveringMap p) {A : Set X} [LocallyPathConnectedSpace A]
    (hinj : ∀ (a : A) (γ : Path a a),
      (γ.map continuous_subtype_val).Homotopic (Path.refl (a : X)) → γ.Homotopic (Path.refl a))
    {q : V → A} (hq : IsUniversalCover q) {n : ℕ} (hV : IsBallExhausted n (univ : Set V))
    {x : W} (hx : p x ∈ A) : IsBallExhausted n (connectedComponentIn (p ⁻¹' A) x) := by
  obtain ⟨F, hF, -, hrange⟩ := hq.exists_isEmbedding_component hp hinj hx
  exact hrange ▸ hV.range_of_isEmbedding hF

end Canon

end
