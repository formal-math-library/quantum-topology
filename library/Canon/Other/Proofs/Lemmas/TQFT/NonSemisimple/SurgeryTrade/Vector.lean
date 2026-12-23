import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedUnion
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.ExactPullback
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Pullback
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgeryExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgeryTarget
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphId
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SurgeryTrade.Adapted

/-!
# The surgery trade in the state space

A state whose manifold is surgery on the core of a tube in a filling, where the meridian of the
core takes the degree of a Kirby colour, is a multiple of the sum, weighted by that colour, of the
fillings with the core coloured by its modules.

## Main results

* `Canon.IsStatePairing.exists_vector_eq_smul_sum_of_surgery`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism EmbeddedRibbonGraph UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r} {P : StatePairing r}

/-- The surgery trade: a state whose manifold is surgery on the core of a tube in a filling, the
meridian of the core taking the degree of a Kirby colour, is a multiple of the sum of the fillings
with the core coloured by the modules of that colour, weighted by it. -/
theorem IsStatePairing.exists_vector_eq_smul_sum_of_surgery (hP : IsStatePairing P) (hr : ¬ 4 ∣ r)
    (W : DecoratedCobordism (DecoratedSurface.empty r) S)
    (x : Bordism (DecoratedSurface.empty r).surface S.surface)
    (σ : Fin 1 → Circle × ℂ → x.carrier) (τ : Fin 1 → Circle × ℂ → W.Carrier)
    (ψ : x.carrier → W.Carrier) (h : x.IsSurgeryAlong W.bordism σ τ ψ)
    (G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) x.carrier)
    (hG : Disjoint G.image (range (σ 0))) (hGW : EmbeddedRibbonGraph.IsCarriedBy ψ G W.graph)
    (K : FramedLink (collarModel 2) x.carrier) (hK : K.numComponents = 1)
    (hKband : ∀ i t, K.band i t = x.straightCore (σ 0) t)
    (γ : C(Circle, W.Complement)) (z : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hγ : ∀ w : Circle, (γ w : W.Carrier) = ψ (σ 0 (1, (w : ℂ))))
    (hz : RelativeCohomologyOne.toHomologyHom W.omega (loopHomologyClass γ) = z)
    (Ω : UnrolledWeightModule r →₀ ℂ) (hΩ : IsKirbyColour r z Ω)
    (V : UnrolledWeightModule r → DecoratedCobordism (DecoratedSurface.empty r) S) (w : ℤ)
    (hV : ∀ U ∈ Ω.support, (V U).weight = w ∧
      ∃ φ, IsCoreFilling W ψ G K (fun _ => U) (V U) φ) :
    ∃ a : ℂ, a ≠ 0 ∧ universalSpace.vector (P S) W =
      a • ∑ U ∈ Ω.support, Ω U • universalSpace.vector (P S) (V U) := by
  obtain ⟨W', hWW', hW', -⟩ := W.exists_adaptedCollars
  obtain ⟨-, φW, ho, -, hout, hcarW, fW, hfs, hfW, hω⟩ := id hWW'
  -- the surgery onto the moved manifold, and its inverse
  have h₂ := h.map_target (W'' := W.bordism.mapDiffeomorph φW ho) φW ho
    (fun _ => EventuallyEq.rfl) fun _ => EventuallyEq.rfl
  obtain ⟨φ₁, hs, hleft⟩ := h₂.symm
  set ψ₁ : x.carrier → W'.Carrier := φW ∘ ψ
  set O : Set x.carrier := (⋃ i, coreCircle (σ i))ᶜ
  obtain ⟨δ, hδ, hav⟩ := W'.bordism.exists_shrink_avoiding hs.gluing.link hs.range_subset
  obtain ⟨havi, havo⟩ := hav δ ⟨hδ, le_rfl⟩
  let x₁ : Bordism (DecoratedSurface.empty r).surface S.surface :=
    W'.bordism.pushCollars hs.gluing (fun p hp => hs.isLocalDiffeomorphAt hp) hs.range_subset
      hδ havi havo
  have hright : ∀ y ∈ (⋃ i, coreCircle ((φW ∘ τ i) ∘ discConj))ᶜ,
      φ₁ y ∈ O ∧ ψ₁ (φ₁ y) = y := fun y hy => by
    obtain ⟨p, hp, rfl⟩ : y ∈ ψ₁ '' O := by
      rw [h₂.gluing.image_compl]
      intro hm
      obtain ⟨i, c, hc⟩ := mem_iUnion.1 hm
      exact hy (mem_iUnion.2 ⟨i, c, (congrArg (φW ∘ τ i)
        (Prod.ext rfl (map_zero Complex.conjCLE) : discConj (c, (0 : ℂ)) = (c, 0))).trans hc⟩)
    rw [hleft p hp]
    exact ⟨hp, rfl⟩
  have hcol : ∀ q, ψ₁ (x₁.outCollar q) =
      W'.bordism.outCollar (Prod.map id (Manifold.shrinkCoord δ) q) := fun q =>
    (hright _ (havo q)).2
  have hshrink : ∀ {Z : ClosedOrientedManifold 2} (c : Z.Collar → W'.Carrier) (u : Z.carrier),
      c ∘ Prod.map id (Manifold.shrinkCoord δ) =ᶠ[𝓝 (u, 0)] c := fun c u =>
    (Bordism.eventually_halfLineCoord_lt u (show 0 < δ / 8 by linarith)).mono fun p hp =>
      congrArg (fun s => c (p.1, s)) (Manifold.shrinkCoord_of_le hδ hp.le)
  have h₁ : x₁.IsSurgeryAlong W'.bordism σ (fun i => φW ∘ τ i) ψ₁ :=
    { gluing := h₂.gluing
      range_subset := h₂.range_subset
      range_newTube_subset := h₂.range_newTube_subset
      comp_inCollar := fun u => EventuallyEq.trans
        (Eventually.of_forall fun q => (hright _ (havi q)).2) (hshrink _ u)
      comp_outCollar := fun u =>
        EventuallyEq.trans (Eventually.of_forall hcol) (hshrink _ u) }
  have hface : ∀ y, x₁.outFace y = x.outFace y := fun y => by
    show φ₁ (W'.bordism.outCollar (y, Manifold.shrinkCoord δ 0)) = x.outFace y
    rw [Manifold.shrinkCoord_zero hδ]
    exact (congrArg φ₁ (hout y).symm).trans (hs.comp_outCollar y).self_of_nhds
  have hx0 : ∀ q, x₁.outCollar q ∈ O := fun q => (hright _ (havo q)).1
  -- the graph read exactly
  have hGO : G.image ⊆ O := fun u hu hm => by
    obtain ⟨i, c, hc⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 hG hu ⟨(c, 0), by rw [← hc, Subsingleton.elim i 0]⟩
  have hO : IsOpen O := h₂.isClosed_cores.isOpen_compl
  have hW'im : W'.graph.image = ψ₁ '' G.image := by
    rw [← hcarW.image_eq, ← hGW.image_eq, ← image_comp]
  have hld : ∀ p ∈ O, IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ ψ₁ p :=
    fun p hp => h₂.isLocalDiffeomorphAt hp
  obtain ⟨G₁, -, hG₁O, hG₁W, hG₁s, hG₁c⟩ := exists_strandsAlong_eq_of_injOn hO h₂.gluing.injOn
    hld W'.graph (hW'im.subset.trans (image_mono hGO))
  have hGG : G₁.image = G.image :=
    (h₂.gluing.injOn.image_eq_image_iff hG₁O hGO).1 (hG₁W.image_eq.trans hW'im)
  have hne : Nonempty x.carrier := ⟨σ 0 (1, 0)⟩
  have hGW' : IsCarriedBy ψ₁ G W'.graph := hGW.trans_of_contMDiffOn
    (fun u hu => (h.isLocalDiffeomorphAt (hGO hu)).mdifferentiableAt (by simp)) isOpen_univ
    (subset_univ _) φW.contMDiff.contMDiffOn
    (fun y _ => (φW.mfderivToContinuousLinearEquiv (by simp) y).injective) hcarW
  have hid : IsCarriedBy id G G₁ := hGW'.of_comp hO h₂.gluing.injOn hld hG₁O
    (fun u hu => ⟨mdifferentiableAt_id, eventually_of_mem (hO.mem_nhds (hGO hu)) fun v hv =>
      ⟨hv, rfl⟩⟩) hG₁W
  have hx₁ : x₁.HasAdaptedEnds G₁ S.endPoints :=
    (hW'.shrink hδ).of_strandsAlong_eq (f := ψ₁) hcol (range_subset_iff.2 hx0) hG₁O
      h₂.gluing.injOn (fun p hp => ⟨(hld p hp).mdifferentiableAt (by simp),
        (bijective_differential (hld p hp) (by simp)).1⟩) hG₁W hG₁s hG₁c
  have hKim : K.image ⊆ ⋃ i, coreCircle (σ i) := fun p hp => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hp
    exact mem_iUnion.2 ⟨0, Circle.exp (2 * Real.pi * t),
      (congrArg Bundle.TotalSpace.proj (hKband i t)).symm⟩
  let γ₁ : C(Circle, W'.Complement) := fW.comp γ
  refine exists_vector_eq_of_adapted (x := x₁) (G := G₁) (K := K) (ψ := ψ₁) hr hP hWW' hW' h₁
    (hGG.symm ▸ hG) hG₁W hG₁s hG₁c hx₁ ?_ hK hKband (γ := γ₁)
    (fun v => (hfW _).trans (congrArg φW (hγ v))) ?_ hΩ fun U hU => ⟨(hV U hU).1, ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ hm
    exact hx0 q (mem_iUnion.2 ⟨0, hm⟩)
  · rw [← hz, ← hω]
    refine Eq.trans ?_ (RelativeCohomologyOne.toHomologyHom_map fW hfs W'.omega _).symm
    rw [singularHomologyMap_loopHomologyClass]
  obtain ⟨φ, hφ⟩ := (hV U hU).2
  obtain ⟨hd, hcar⟩ := hφ.carried
  have hd₁ : Disjoint (K.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r))
      fun _ => U).1.image G₁.image := hGG.symm ▸ hd
  refine ⟨φ, hφ.isOrientationPreserving, fun y => (hφ.outFace y).trans (hface y).symm, ⟨hd₁, ?_⟩,
    fun f g hf hg hfp hgp => ?_⟩
  · exact IsCarriedBy.trans (g := id) φ.contMDiff contMDiff_id
      (fun y a b hab => by rw [differential, mfderiv_id] at hab; exact hab) hcar
      ((isCarriedBy_id _).union hid hd hd₁)
  let ι : C(↥(K.image ∪ G₁.image)ᶜ, ↥(K.image ∪ G.image)ᶜ) :=
    ⟨fun p => ⟨p.1, hGG ▸ p.2⟩, continuous_subtype_val.subtype_mk _⟩
  let ι' : C(↥(K.image ∪ G.image)ᶜ, ↥(K.image ∪ G₁.image)ᶜ) :=
    ⟨fun p => ⟨p.1, hGG.symm ▸ p.2⟩, continuous_subtype_val.subtype_mk _⟩
  let g₀ : C(↥(K.image ∪ G.image)ᶜ, W.Complement) :=
    ⟨fun p => ⟨φW.symm (g (ι' p)).1, fun hm => (g (ι' p)).2
        (hcarW.image_eq.subset ⟨_, hm, φW.apply_symm_apply _⟩)⟩,
      (φW.symm.continuous.comp (continuous_subtype_val.comp
        (g.continuous.comp ι'.continuous))).subtype_mk _⟩
  have hι : MapsTo ι (Subtype.val ⁻¹' (x₁.outFace '' range S.basePoint))
      (Subtype.val ⁻¹' (x.outFace '' range S.basePoint)) := fun p ⟨y, hy, e⟩ =>
    ⟨y, hy, (hface y).symm.trans e⟩
  have hι' : MapsTo ι' (Subtype.val ⁻¹' (x.outFace '' range S.basePoint))
      (Subtype.val ⁻¹' (x₁.outFace '' range S.basePoint)) := fun p ⟨y, hy, e⟩ =>
    ⟨y, hy, (hface y).trans e⟩
  have hg₀ : ∀ p, (g₀ p).1 = ψ p.1 := fun p =>
    (congrArg φW.symm (hgp (ι' p))).trans (φW.symm_apply_apply _)
  have hg₀s : MapsTo g₀ (Subtype.val ⁻¹' (x.outFace '' range S.basePoint))
      (Subtype.val ⁻¹' W.basePoints) := fun p ⟨y, hy, e⟩ =>
    .inr ⟨y, hy, ((hg₀ p).trans ((congrArg ψ e).symm.trans (h.comp_outCollar y).self_of_nhds)).symm⟩
  have key : RelativeCohomologyOne.map ι' hι' (RelativeCohomologyOne.map f hf (V U).omega) =
      RelativeCohomologyOne.map ι' hι' (RelativeCohomologyOne.map g hg W'.omega) := by
    rw [RelativeCohomologyOne.map_map, RelativeCohomologyOne.map_map,
      hφ.omega_eq (f.comp ι') g₀ (hf.comp hι') hg₀s (fun p => hfp _) hg₀, ← hω,
      RelativeCohomologyOne.map_map]
    exact RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p => Subtype.ext
      ((hfW (g₀ p)).trans (φW.apply_symm_apply (g (ι' p)).1))) _ _ _
  have hback : ∀ c : RelativeCohomologyOne ↥(K.image ∪ G₁.image)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' (x₁.outFace '' range S.basePoint)),
      RelativeCohomologyOne.map ι hι (RelativeCohomologyOne.map ι' hι' c) = c :=
    fun c => (RelativeCohomologyOne.map_map ι hι ι' hι' c).trans
      ((RelativeCohomologyOne.map_congr (g := ContinuousMap.id _) (ContinuousMap.ext fun p => rfl)
        _ (mapsTo_id _) c).trans (RelativeCohomologyOne.map_id c))
  exact (hback _).symm.trans ((congrArg _ key).trans (hback _))

end Canon

end
