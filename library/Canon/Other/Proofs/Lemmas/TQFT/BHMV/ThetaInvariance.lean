import Canon.Other.Proofs.Lemmas.Manifold.Link.IsotopyStep
import Canon.Other.Proofs.Lemmas.Skein.SurfaceAlgebra.Components
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPieceLift
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaValue
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ClosedSides
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Transport

/-!
# Equivalent closed linked bordisms have the same values of `θ_p`

An isotopy of links in a closed manifold restricts to each open and closed piece, and a diagram
presents every link isotopic to one that it presents. So the values of `θ_p` on a closed linked
bordism are carried along equivalences.

## Main results

* `Canon.FramedLink.IsIsotopic.of_clopen_range`
* `Canon.LinkedBordism.IsThetaValue.of_isEquivalent`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

namespace FramedLink

variable {X : ClosedOrientedManifold 3} {A : Type*} [TopologicalSpace A] [T2Space A]
  [Nonempty A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A] [IsManifold (𝓡 3) ∞ A]
  {j : A → X.carrier}

/-- In a family of links the components over an open and closed set form a family. -/
theorem IsSmoothFamily.exists_over {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle (𝓡 3) X.carrier}
    (hΦ : IsSmoothFamily Φ) {U : Set X.carrier} (hU : IsClopen U) :
    ∃ (k : ℕ) (u : Fin k ↪ Fin n) (hΨ : IsSmoothFamily fun i => Φ (u i)),
      (∀ i q, (Φ (u i) q).proj ∈ U) ∧
      ∀ s, (hΨ.member s).support =
        (hΦ.member s).support ∩ Bundle.TotalSpace.proj ⁻¹' U := by
  classical
  let S := Finset.univ.filter fun i => (Φ i (0, 0)).proj ∈ U
  have hiff : ∀ i q, (Φ i q).proj ∈ U → ∀ q', (Φ i q').proj ∈ U := fun i q hq q' =>
    (isPreconnected_range ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3) : X.carrier → Type _)).comp (hΦ.1 i).continuous)).subset_isClopen hU
      ⟨_, mem_range_self q, hq⟩ (mem_range_self (f := fun q => (Φ i q).proj) q')
  have hmem : ∀ j, (Φ (S.orderEmbOfFin rfl j) (0, 0)).proj ∈ U := fun j =>
    (Finset.mem_filter.1 (S.orderEmbOfFin_mem rfl j)).2
  refine ⟨S.card, (S.orderEmbOfFin rfl).toEmbedding,
    ⟨fun j => hΦ.1 _, fun s => ((hΦ.member s).sublink
      (S.orderEmbOfFin rfl).toEmbedding).isFramedLinkBand⟩,
    fun j q => hiff _ _ (hmem j) q, fun s => Subset.antisymm ?_ ?_⟩
  · intro v hv
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hv
    exact ⟨mem_iUnion.2 ⟨_, t, rfl⟩, hiff _ _ (hmem j) _⟩
  · rintro v ⟨hv, hvU⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
    obtain ⟨j, hj⟩ := (Set.ext_iff.1 (S.range_orderEmbOfFin rfl) i).2
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hiff _ _ hvU _⟩)
    exact mem_iUnion.2 ⟨j, t, congrArg (fun x => Φ x (s, t)) hj⟩

/-- An isotopy restricts to an open and closed piece. -/
theorem IsIsotopic.of_clopen_range {K K' : FramedLink (𝓡 3) X.carrier} (h : K.IsIsotopic K')
    (hj : ContMDiff (𝓡 3) (𝓡 3) ∞ j) (hji : Injective j)
    (hd : ∀ p, Bijective (mfderiv (𝓡 3) (𝓡 3) j p)) (hc : IsClopen (range j))
    {L : FramedLink (𝓡 3) A}
    (hL : tangentMap (𝓡 3) (𝓡 3) j '' L.support =
      K.support ∩ Bundle.TotalSpace.proj ⁻¹' range j) :
    ∃ L' : FramedLink (𝓡 3) A, L.IsIsotopic L' ∧
      tangentMap (𝓡 3) (𝓡 3) j '' L'.support =
        K'.support ∩ Bundle.TotalSpace.proj ⁻¹' range j := by
  obtain ⟨e, r, Φ, hs, hb, h0, h1⟩ := isIsotopic_iff_isotopyStep.1 h
  have hΦ : IsSmoothFamily Φ := ⟨hs, hb⟩
  obtain ⟨k, u, hΨ, hr, hsupp⟩ := hΦ.exists_over hc
  have hK : (hΦ.member 0).support = K.support :=
    iUnion_congr fun i => congrArg range (funext fun t => h0 i t)
  have hK' : (hΦ.member 1).support = K'.support := by
    refine (iUnion_congr fun i => ?_).trans (e.surjective.iUnion_comp fun i => range (K'.band i))
    show range (fun t => Φ i (1, t)) = range (K'.band (e i))
    rw [show (fun t => Φ i (1, t)) = fun t => K'.band (e i) (if r i then -t else t) from
      funext (h1 i)]
    cases r i
    · rfl
    · exact (Equiv.neg ℝ).surjective.range_comp (K'.band (e i))
  obtain ⟨L', hL'⟩ := exists_map_eq_of_image_subset hj hji hd (hΨ.member 1) (by
    rintro x hx
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact hr i (1, t))
  have hL'' : tangentMap (𝓡 3) (𝓡 3) j '' L'.support = (hΨ.member 1).support := by
    rw [← hL', FramedLink.support_map]
  refine ⟨L', isIsotopic_of_family_in_range hj hji hd hΨ hr ?_ hL'', ?_⟩
  · rw [hL, hsupp, hK]
  · rw [hL'', hsupp, hK']

end FramedLink

namespace ClosedOrientedManifold

variable {M : ClosedOrientedManifold 3} {L K : FramedLink (𝓡 3) M.carrier}

/-- A diagram presents every link isotopic to one that it presents. -/
theorem IsLinkPresentedBy.of_isIsotopic {D : LinkDiagram} {S : Finset D.Component}
    (h : M.IsLinkPresentedBy L D S) (hLK : K.IsIsotopic L) : M.IsLinkPresentedBy K D S := by
  obtain ⟨F, hF, strand, e, hv, he, τ, ψ, σ, hτ, hg, L', hL, ι, hι⟩ := h
  exact ⟨F, hF, strand, e, hv, he, τ, ψ, σ, hτ, hg, L', .trans _ _ _ hLK hL, ι, hι⟩

/-- Isotopic links have the same invariants of pairs. -/
theorem IsPairValue.of_isIsotopic {p : ℕ} {a : ℂˣ} {x : ℂ} (h : M.IsPairValue p a L x)
    (hLK : K.IsIsotopic L) : M.IsPairValue p a K x :=
  let ⟨hp, D, S, hD, hx⟩ := h
  ⟨hp, D, S, hD.of_isIsotopic hLK, hx⟩

end ClosedOrientedManifold

/-- Equivalent closed linked bordisms have the same values of `θ_p`. -/
theorem LinkedBordism.IsThetaValue.of_isEquivalent {p : ℕ} {a : ℂˣ} {x : ℂ}
    {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty}
    (hx : W.IsThetaValue p a x) (h : W.IsEquivalent W') : W'.IsThetaValue p a x := by
  have : IsEmpty ExtendedSurface.empty.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  obtain ⟨hw, φ, hφo, -, -, hiso⟩ := h
  obtain ⟨n, M, f, L, v, hf, hfd, hfu, hfs, hv, rfl⟩ := hx
  obtain ⟨C, κ, hκ⟩ : ∃ (C : ClosedOrientedManifold 3)
      (κ : C.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ W'.bordism.carrier),
      IsOrientationPreserving C.orientation W'.bordism.orientation κ :=
    W'.bordism.exists_closedOrientedManifold_diffeomorph
  have hsymm : ∀ y, Injective (mfderiv (collarModel 2) (𝓡 3) κ.symm y) := fun y =>
    (bijective_differential (κ.symm.isLocalDiffeomorph y) (by simp)).injective
  set K₀ := (W.link.mapAt φ.injective fun _ _ => φ.isLocalDiffeomorph _).map κ.symm.contMDiff
    κ.symm.injective hsymm
  set K₁ := W'.link.map κ.symm.contMDiff κ.symm.injective hsymm
  have hK : K₀.IsIsotopic K₁ := hiso.map _ _ _
  -- the embeddings into the closed model
  let g : ∀ i, (M i).carrier → C.carrier := fun i z => κ.symm (φ (f i z))
  have hgl : ∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (g i) := fun i z =>
    (((hf i).2.2.1 z).comp _ _ (φ.isLocalDiffeomorph _)).comp _ _ (κ.symm.isLocalDiffeomorph _)
  have hgi : ∀ i, Injective (g i) := fun i =>
    κ.symm.injective.comp (φ.injective.comp (hf i).2.1)
  have hgd : ∀ i p, Bijective (mfderiv (𝓡 3) (𝓡 3) (g i) p) := fun i z =>
    ((hgl i z).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hgc : ∀ i, IsClopen (range (g i)) := fun i =>
    ⟨(isCompact_range (hgl i).contMDiff.continuous).isClosed, (hgl i).isOpen_range⟩
  have hdis : Pairwise (onFun Disjoint fun i => range (g i)) := fun i i' hne => by
    show Disjoint (range (κ.symm ∘ φ ∘ f i)) (range (κ.symm ∘ φ ∘ f i'))
    rw [range_comp κ.symm, range_comp κ.symm, range_comp φ, range_comp φ]
    exact (disjoint_image_iff κ.symm.injective).2 ((disjoint_image_iff φ.injective).2 (hfd hne))
  have hφd : MDifferentiable (collarModel 2) (collarModel 2) φ := φ.mdifferentiable (by simp)
  have hκd : MDifferentiable (collarModel 2) (𝓡 3) κ.symm := κ.symm.mdifferentiable (by simp)
  have hfdiff : ∀ i, MDifferentiable (𝓡 3) (collarModel 2) (f i) := fun i =>
    (hf i).2.2.1.mdifferentiable (by simp)
  have hK₀ : K₀.support = ⋃ i, tangentMap (𝓡 3) (𝓡 3) (g i) '' (L i).support := by
    rw [FramedLink.support_map, FramedLink.support_mapAt, ← hfs, image_iUnion, image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [image_image, image_image]
    refine image_congr fun q _ => ?_
    exact (congrArg (tangentMap (collarModel 2) (𝓡 3) κ.symm)
      (tangentMap_comp_at q (hφd _) (hfdiff i _)).symm).trans
      (tangentMap_comp_at q (hκd _) ((hφd _).comp _ (hfdiff i _))).symm
  have hover : ∀ i, tangentMap (𝓡 3) (𝓡 3) (g i) '' (L i).support =
      K₀.support ∩ Bundle.TotalSpace.proj ⁻¹' range (g i) := fun i => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨hK₀ ▸ mem_iUnion.2 ⟨i, q, hq, rfl⟩, q.proj, rfl⟩
    · rintro u ⟨hu, hui⟩
      rw [hK₀] at hu
      obtain ⟨i', q, hq, rfl⟩ := mem_iUnion.1 hu
      by_cases hi : i' = i
      · subst hi
        exact ⟨q, hq, rfl⟩
      · exact absurd hui (disjoint_left.1 (hdis hi) ⟨q.proj, rfl⟩)
  have hex : ∀ i, ∃ L' : FramedLink (𝓡 3) (M i).carrier, (L i).IsIsotopic L' ∧
      tangentMap (𝓡 3) (𝓡 3) (g i) '' L'.support =
        K₁.support ∩ Bundle.TotalSpace.proj ⁻¹' range (g i) := fun i =>
    have := (hf i).1
    hK.of_clopen_range (hgl i).contMDiff (hgi i) (hgd i) (hgc i) (hover i)
  choose L' hL' hL's using hex
  refine ⟨n, M, fun i z => φ (f i z), L', v, fun i => ⟨(hf i).1, φ.injective.comp (hf i).2.1,
      fun z => ((hf i).2.2.1 z).comp _ _ (φ.isLocalDiffeomorph _),
      hφo.comp (hf i).2.2.2 hφd (hfdiff i)⟩, fun i i' hne => ?_, ?_, ?_,
    fun i => (hv i).of_isIsotopic (.symm _ _ (hL' i)), by rw [hw]⟩
  · show Disjoint (range (φ ∘ f i)) (range (φ ∘ f i'))
    rw [range_comp, range_comp _ (f i')]
    exact (disjoint_image_iff φ.injective).2 (hfd hne)
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 (hfu.ge (mem_univ (φ.symm y)))
    exact mem_iUnion.2 ⟨i, z, (congrArg φ hz).trans (φ.apply_symm_apply y)⟩
  · refine ((injective_tangentMap κ.symm.injective hsymm).image_injective ?_)
    rw [image_iUnion]
    refine Eq.trans (iUnion_congr fun i => ?_) (show ⋃ i, K₁.support ∩
      Bundle.TotalSpace.proj ⁻¹' range (g i) = _ from ?_)
    · rw [← hL's i, image_image]
      refine image_congr fun q _ => ?_
      exact (tangentMap_comp_at q (hκd _) ((hφd _).comp _ (hfdiff i _))).symm
    · have huniv : (⋃ i, range (g i)) = univ := eq_univ_of_forall fun y => by
        obtain ⟨i, z, hz⟩ := mem_iUnion.1 (hfu.ge (mem_univ (φ.symm (κ y))))
        exact mem_iUnion.2 ⟨i, z, by show κ.symm (φ (f i z)) = y; rw [hz]; simp⟩
      rw [← inter_iUnion, ← preimage_iUnion, huniv, preimage_univ, inter_univ,
        FramedLink.support_map]
      rfl

end Canon
