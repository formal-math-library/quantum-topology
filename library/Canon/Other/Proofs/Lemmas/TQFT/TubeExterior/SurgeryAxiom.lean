import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureDual
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Skein.Threading.UnionMapThreading
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PairUnique
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Reduction
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SkeinVector
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaExistence
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaInvariance
import Canon.Other.Proofs.Lemmas.TQFT.Morse.SlabBoundary
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.ComponentEvaluation
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.CompositeSurgery
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.PairRatio
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.PresentedTubes
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.PulledLink
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.StraightCores
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.WeightShift

/-!
# The surgery axiom for the spaces of `θ_p`

The vector of a filling surgered along tubes, with a link, is a multiple of the vector of the
filling with that link beside the cores of the tubes coloured with the Kirby colour. So the links
in a connected filling span the vectors of the links in all fillings surgered from it.

## Main results

* `Canon.WeightedBordism.exists_vector_withLink_eq_smul`: the vectors of a surgered filling.
* `Canon.WeightedBordism.vector_mem_linkSpan_of_isSurgeryAlong`
-/

noncomputable section

open Set Function Topology Polynomial
open scoped Manifold ContDiff

namespace Canon

namespace WeightedBordism

variable {p : ℕ} {a : ℂˣ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
  {S : ExtendedSurface} {x x' : WeightedBordism ExtendedSurface.empty S} {n : ℕ}
  {τ : Fin n → Circle × ℂ → x.bordism.carrier} {σ : Fin n → Circle × ℂ → x'.bordism.carrier}
  {ψ : x.bordism.carrier → x'.bordism.carrier}
  (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
  (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))

section Evaluation

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {f : M → x.bordism.carrier}
  (hf : ContMDiff (𝓡 3) (collarModel 2) ∞ f) (hfi : Injective f)
  (hfo : IsOrientationPreserving o x.bordism.orientation f)
  {τM : Fin n → Circle × ℂ → M} (hτM : IsFramedLinkTubes o τM) (hfτ : ∀ i q, f (τM i q) = τ i q)

include hp ha hθ hfτ hτM in
/-- The vector of the surgered filling with a link is a multiple, free of the link, of the vector
of the filling with that link beside the cores coloured with the Kirby colour. -/
theorem exists_vector_withLink_eq_smul [ConnectedSpace x.bordism.carrier]
    (h : x.bordism.IsSurgeryAlong x'.bordism τ σ ψ) :
    ∃ s : ℤ, ∀ (L : FramedLink (𝓡 3) M) (_ : ∀ i t, f (L.band i t).proj ∈ coresExterior τ)
      (C : FramedLink (𝓡 3) M) (ec : Fin n ≃ Fin C.numComponents)
      (_ : ∀ j t, C.band (ec j) t = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τM j ∘ Link.tubeCover)
        ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩)
      (_ : C.image = ⋃ j, coreCircle (τM j)) (hd : Disjoint L.image C.image)
      (L' : FramedLink (collarModel 2) x'.bordism.carrier) (hL' : _)
      (_ : L'.support = tangentMap (collarModel 2) (collarModel 2) ψ ''
        (tangentMap (𝓡 3) (collarModel 2) f '' L.support))
      (q : SkeinModule (I := collarModel 2) x.bordism.orientation ℂ a →ₗ[ℂ] bhmvSpace θ S)
      (_ : ∀ K hK, q (SkeinModule.mk (I := collarModel 2) x.bordism.orientation ℂ a K) =
        bhmvSpace.vector θ (x.withLink K hK)),
      bhmvSpace.vector θ (x'.withLink L' hL') =
        (LinkDiagram.so3Eta p a ^ n * LinkDiagram.bhmvKappa p a ^ s) •
          q (SkeinModule.map ℂ a hf hfi hfo (SkeinModule.threadEach o a (L.union C hd)
            (Fin.append (fun _ => X) fun _ => Skein.levelKirbyColour a p))) := by
  have hlin : ∀ B : ClosedOrientedManifold 3, ConnectedSpace B.carrier →
      ∃ Φ : SkeinModule B.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) B.carrier) v,
        B.IsPairValue p a K v → v = Φ (SkeinModule.mk B.orientation ℂ a K) := fun B _ =>
    (B.exists_pairFunctional hp ha).imp fun _ hΦ => hΦ.1
  obtain ⟨s, hs⟩ := x.exists_weight_shift x' h
  refine ⟨s, fun L hL C ec hC hCi hd L' hL' hLL' q hq => bhmvSpace.ext_evaluate fun y => ?_⟩
  obtain ⟨ψ', h', hinl, hinr⟩ := h.exists_comp y.bordism
  obtain ⟨A, A', _, _, e, e', T, ρ, φ, g, hg, hgi, hgo, K₀, hK₀, c, ⟨hei, hed, -⟩, -, hgl, heT,
      hKT, -, heg, hsurg, hold⟩ :=
    exists_componentEvaluation hf hfi hfo hθ hlin h y h' hinl hinr
  have hgT : ∀ i r, g (τM i r) = T i r := fun i r => hei <|
    (congrFun heg (τM i r)).trans <|
      (congrArg (x.bordism.gluing y.bordism).inl (hfτ i r)).trans (congrFun (heT i) r).symm
  have H := hgl.isSurgeryExchange
  have hcores : tubeCores (fun i => T i ∘ Link.tubeCover) = ⋃ i, coreCircle (T i) :=
    tubeCores_comp_tubeCover T
  -- the link of the component misses the cores
  let Lg := L.map hg hgi hgo.injective_mfderiv
  let K := Lg.union K₀ (L.disjoint_image_map hg hgi hgo.injective_mfderiv hK₀)
  let Cg := C.map hg hgi hgo.injective_mfderiv
  have hKoff : ∀ i t, (K.band i t).proj ∉ tubeCores fun i => T i ∘ Link.tubeCover := by
    refine fun i t => hcores.symm ▸ fun hm => ?_
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
    revert hu
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [show K.band (Fin.castAdd _ k) = Lg.band k from Fin.append_left _ _ k]
      intro hu
      replace hu : T j (u, 0) = g (L.band k t).proj := hu
      rw [← hgT] at hu
      exact hL k t (mem_iUnion.2 ⟨j, u, (hfτ j (u, 0)).symm.trans (congrArg f (hgi hu))⟩)
    · rw [show K.band (Fin.natAdd _ k) = K₀.band k from Fin.append_right _ _ k]
      exact fun hu => disjoint_left.1 (hKT j) (K₀.proj_band_mem_image k t) ⟨_, hu⟩
  -- presentations of the two components
  obtain ⟨D, R, hD⟩ := A.exists_isLinkPresentedBy K₀
  obtain ⟨G₀, τ₀, ψ₀, σ₀, -, g₀, -⟩ := hD.exists_presentation (a := a) hp
  obtain ⟨F, T', ε, τF, τT, ψF, σF, σT, δ, δ₂, hδ, hδ₂, hτF, hF, gF, hτT, hT, hpos, gT, hinl',
      hinr', hout, hoff, hFT, hKT'⟩ :=
    SpatialFramedLink.exists_surgeryPresentation H hgl.link.preservesOrientationAt_tubeCover g₀ K
      hKoff
  obtain ⟨Φ, hΦ⟩ := gF.exists_presentationFunctional hp ha hτF
  obtain ⟨Φ', hΦ'⟩ := gT.exists_presentationFunctional hp ha hτT
  -- the link of the surgered component
  have hφK : IsFramedLinkBand fun i t => tangentMap (𝓡 3) (𝓡 3) φ (K.band i t) :=
    K.isFramedLinkBand.map_at_injOn (fun i j u t he => H.injOn (hKoff i u) (hKoff j t) he)
      fun i t => H.isLocalDiffeomorphAt _ (hKoff i t)
  let K' : FramedLink (𝓡 3) A'.carrier := ⟨K.numComponents, _, hφK⟩
  have hK's : K'.support = tangentMap (𝓡 3) (𝓡 3) φ ''
      (tangentMap (𝓡 3) (𝓡 3) g '' L.support ∪ K₀.support) := by
    rw [← L.support_map hg hgi hgo.injective_mfderiv, ← FramedLink.support_union _ _
      (L.disjoint_image_map hg hgi hgo.injective_mfderiv hK₀)]
    show (⋃ i, range (K'.band i)) = _
    rw [FramedLink.support, image_iUnion]
    exact iUnion_congr fun i => (range_comp (tangentMap (𝓡 3) (𝓡 3) φ) (K.band i))
  -- the cores of the component
  have hCg : ∀ j t, Cg.band (ec j) t = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j ∘ Link.tubeCover)
      ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ := fun j t => by
    show tangentMap (𝓡 3) (𝓡 3) g (C.band (ec j) t) = _
    rw [hC, ← tangentMap_comp_at _ (hg.mdifferentiableAt (by simp))
      ((hτM.isTubeSystem_tubeCover.isLocalDiffeomorph j _).mdifferentiableAt (by simp)),
      show g ∘ (τM j ∘ Link.tubeCover) = T j ∘ Link.tubeCover from funext fun r => hgT j _]
  have hdK : Disjoint K.image Cg.image := disjoint_left.2 fun z hz hz' => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hz
    obtain ⟨k, u, hu⟩ := FramedLink.mem_image.1 hz'
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hCi.subset (C.proj_band_mem_image k u))
    obtain ⟨v, hv⟩ := hj
    refine hKoff i t (hcores.symm ▸ mem_iUnion.2 ⟨j, v, ?_⟩)
    exact (hgT j _).symm.trans ((congrArg g hv).trans hu)
  have hratio := hΦ.apply_surgery hp ha H ε hδ hδ₂ hτF hF gF hτT hT gT hinl' hinr' hoff hΦ' K hKT'
    Cg ec hCg hdK K' (Equiv.refl _) (fun _ _ => rfl)
  -- the threaded link read in the component
  have hthread : SkeinModule.unionMap ℂ a hg hgi hgo K₀ hK₀
      (SkeinModule.threadEach o a (L.union C hd)
        (Fin.append (fun _ => X) fun _ => Skein.levelKirbyColour a p)) =
      SkeinModule.threadEach A.orientation a (K.union Cg hdK)
        (Fin.append (fun _ => X) fun _ => Skein.levelKirbyColour a p) := by
    refine (SkeinModule.unionMap_threadEach hg hgi hgo K₀ hK₀ (L.union C hd) _).trans ?_
    let P : Fin (L.numComponents + C.numComponents + K₀.numComponents) → ℂ[X] :=
      Fin.append (Fin.append (fun _ => X) fun _ => Skein.levelKirbyColour a p) fun _ => X
    let Q : Fin (L.numComponents + K₀.numComponents + C.numComponents) → ℂ[X] :=
      Fin.append (fun _ => X) fun _ => Skein.levelKirbyColour a p
    let π : Fin (L.numComponents + C.numComponents + K₀.numComponents) ≃
        Fin (L.numComponents + K₀.numComponents + C.numComponents) :=
      finSumFinEquiv.symm.trans
        (((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
          ((Equiv.sumAssoc _ _ _).trans
            ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
              (Equiv.sumAssoc _ _ _).symm))).trans
          ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv))
    have hP : ∀ i, Q (π i) = P i := Fin.addCases
      (Fin.addCases (fun k => by simp [P, Q, π]) fun k => by simp [P, Q, π])
      fun k => by simp [P, Q, π]
    refine ((SkeinModule.threadEach_of_band_eq
      (K := ((L.union C hd).map hg hgi hgo.injective_mfderiv).union K₀
        ((L.union C hd).disjoint_image_map hg hgi hgo.injective_mfderiv hK₀))
      (K' := K.union Cg hdK) π (fun _ => false) (fun i t => ?_) P).symm.trans ?_)
    · show (K.union Cg hdK).band (π i) t = _
      refine Fin.addCases (Fin.addCases (fun k => ?_) fun k => ?_) (fun k => ?_) i <;>
        simp [FramedLink.union, FramedLink.map, K, Lg, Cg, π]
    · exact congrArg _ (funext fun i => (hP (π.symm i)).symm.trans
        (congrArg Q (π.apply_symm_apply i)))
  -- the weights
  let hTe := hgl.link.isEmbeddedTubeFamily
  have hw := hs y.toWeightedBordism e hed.contMDiff.continuous hei T hTe
    (fun i r => congrFun (heT i) r) (T'.linkingMatrix.submatrix ε ε)
    ((SpatialFramedLink.isSymm_linkingMatrix T').submatrix ε) fun u =>
      hTe.values_mem_linkingRelation ε hδ hδ₂ gF hτT hpos hinl' hinr'
        (fun i r => hcores ▸ hout i r) (fun r hr => hcores ▸ hoff r hr) u
  rw [IntegralForm.signature_submatrix_equiv, show (T'.linkingMatrix.submatrix ε ε).toBlocks₁₁ =
    F.linkingMatrix from Matrix.ext hFT] at hw
  -- the values
  rw [map_smul, smul_eq_mul, bhmvSpace.evaluate_vector,
    hsurg Φ' (fun _ _ hv => hv.eq_apply hp ha hτT gT hΦ') L hL L' hL' hLL' K' hK's,
    hold Φ (fun _ _ hv => hv.eq_apply hp ha hτF gF hΦ) q hq, hratio, hthread, hw]
  have hκ := LinkDiagram.bhmvKappa_ne_zero ha hp
  simp only [zpow_add₀ hκ, zpow_sub₀ hκ]
  field_simp

end Evaluation

include hp ha hθ in
/-- The vectors of the links in a filling surgered along tubes from a connected filling are
combinations of those of the links in that filling. -/
theorem vector_mem_linkSpan_of_isSurgeryAlong [ConnectedSpace x.bordism.carrier]
    (h : x.bordism.IsSurgeryAlong x'.bordism τ σ ψ)
    (L' : FramedLink (collarModel 2) x'.bordism.carrier) (hL') :
    bhmvSpace.vector θ (x'.withLink L' hL') ∈ bhmvSpace.linkSpan θ x := by
  have hlin : ∀ B : ClosedOrientedManifold 3, ConnectedSpace B.carrier →
      ∃ Φ : SkeinModule B.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) B.carrier) v,
        B.IsPairValue p a K v → v = Φ (SkeinModule.mk B.orientation ℂ a K) := fun B _ =>
    (B.exists_pairFunctional hp ha).imp fun _ hΦ => hΦ.1
  have huniq : ∀ W W', LinkedBordism.IsEquivalent W W' → θ W = θ W' := fun W W' hW =>
    LinkedBordism.IsThetaValue.unique (fun A hA L s t hs ht => by
      obtain ⟨Φ, hΦ⟩ := hlin A hA
      exact (hΦ L s hs).trans (hΦ L t ht).symm) ((hθ W).of_isEquivalent hW) (hθ W')
  -- the interior as a manifold without boundary
  obtain ⟨M, _, _, _, _, o, f, hf, hfe, hfr, hfo⟩ := exists_interiorModel_of_equiv
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
      (F := EuclideanSpace ℝ (Fin 3)) (by simp)) x.bordism.orientation
  obtain ⟨w, hw⟩ := (MorseExample.dense_interior (collarModel 2) (M := x.bordism.carrier)).nonempty
  obtain ⟨w₀, -⟩ : w ∈ range f := hfr ▸ hw
  have : Nonempty M := ⟨w₀⟩
  have hinv : ∀ u ∈ range f, _ := fun u hu =>
    isLocalDiffeomorphAt_and_preservesOrientationAt_invFun hfe.injective hf hfo hu
  let τM : Fin n → Circle × ℂ → M := fun i => invFun f ∘ τ i
  have hτr : ∀ i, range (τ i) ⊆ range f := fun i => hfr ▸ h.range_subset i
  have hfτ : ∀ i r, f (τM i r) = τ i r := fun i r => invFun_eq (hτr i (mem_range_self r))
  have hτM : IsFramedLinkTubes o τM := by
    refine ⟨fun i => (h.gluing.link.tube i).comp_of_range_subset (hτr i)
      (fun u hu v hv huv => ?_) (fun u hu => (hinv u hu).1) (fun u hu => (hinv u hu).2),
      fun i j hij => disjoint_left.2 fun z ⟨r, hr⟩ ⟨r', hr'⟩ =>
        disjoint_left.1 (h.gluing.link.disjoint hij)
          ⟨r, (hfτ i r).symm.trans (congrArg f hr)⟩ ⟨r', (hfτ j r').symm.trans (congrArg f hr')⟩,
      h.gluing.link.finite⟩
    exact (invFun_eq hu).symm.trans ((congrArg f huv).trans (invFun_eq hv))
  -- the link pulled back, and the cores
  obtain ⟨L₁, hψ, hL₁, hiso⟩ := h.exists_pulledLink L' hL'
  obtain ⟨b, hb, hbf⟩ := L₁.exists_band_eq_of_injOn (I := 𝓡 3) isOpen_univ (fun z _ => hf z)
    hfe.injective.injOn (by
      rw [image_univ, hfr]
      rintro _ hz
      obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hz
      exact (hL₁ i t).1)
  let L : FramedLink (𝓡 3) M := ⟨L₁.numComponents, b, hb⟩
  have hfL : ∀ i t, f (L.band i t).proj = (L₁.band i t).proj := fun i t =>
    congrArg Bundle.TotalSpace.proj (hbf i t).2
  have hLoff : ∀ i t, f (L.band i t).proj ∈ coresExterior τ := fun i t =>
    (hfL i t).symm ▸ (hL₁ i t).2
  obtain ⟨C, ec, hC, hCi⟩ := hτM.exists_straightCores
  have hd : Disjoint L.image C.image := disjoint_left.2 fun z hz hz' => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hz
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 (hCi.subset hz')
    exact hLoff i t (mem_iUnion.2 ⟨j, u, (hfτ j _).symm.trans (congrArg f hu)⟩)
  let L'' : FramedLink (collarModel 2) x'.bordism.carrier := ⟨L₁.numComponents, _, hψ⟩
  have hL'' : ∀ i t, (L''.band i t).proj ∈ (collarModel 2).interior x'.bordism.carrier :=
    fun i t => by
      have hU := h.gluing.link.isEmbeddedTubeFamily.isOpen_coresExterior.mem_nhds (hL₁ i t).2
      exact ((h.gluing.contMDiffOn.mdifferentiableOn (by simp) _ (hL₁ i t).2).mdifferentiableAt
        hU).isInteriorPoint_of_surjective_mfderiv (PreservesOrientation.bijective
          (h.gluing.orientation _ fun j hj => (hL₁ i t).2 (mem_iUnion.2 ⟨j, hj⟩))).2 (hL₁ i t).1
  have hLL' : L''.support = tangentMap (collarModel 2) (collarModel 2) ψ ''
      (tangentMap (𝓡 3) (collarModel 2) f '' L.support) := by
    simp only [FramedLink.support, image_iUnion, ← range_comp]
    exact iUnion_congr fun i => congrArg range (funext fun t =>
      (congrArg (tangentMap (collarModel 2) (collarModel 2) ψ) (hbf i t).2).symm)
  have hvec : bhmvSpace.vector θ (x'.withLink L' hL') = bhmvSpace.vector θ (x'.withLink L'' hL'') :=
    bhmvSpace.ext_evaluate fun y => by
      rw [bhmvSpace.evaluate_vector, bhmvSpace.evaluate_vector]
      exact huniq _ _ ((x'.isEquivalent_withLink hiso hL' hL'').comp (.refl y))
  obtain ⟨q, hq⟩ := x.exists_skeinVector hθ huniq hlin
  obtain ⟨s, hs⟩ := exists_vector_withLink_eq_smul hp ha hθ hf.contMDiff
    hfe.injective hfo hτM hfτ h
  rw [hvec, hs L hLoff C ec hC hCi hd L'' hL'' hLL' q hq]
  refine Submodule.smul_mem _ _ ?_
  have hmk : ∀ K : FramedLink (𝓡 3) M, q (SkeinModule.map ℂ a hf.contMDiff hfe.injective hfo
      (SkeinModule.mk o ℂ a K)) ∈ bhmvSpace.linkSpan θ x := fun K => by
    rw [x.skeinVector_map_mk hf.contMDiff hfe.injective hfo q hq]
    exact Submodule.subset_span (mem_range_self
      (⟨K.map hf.contMDiff hfe.injective hfo.injective_mfderiv, fun i t =>
        x.isInteriorPoint_of_embedding hf.contMDiff hfo _⟩ :
        {K : FramedLink (collarModel 2) x.bordism.carrier //
          ∀ i t, (K.band i t).proj ∈ (collarModel 2).interior x.bordism.carrier}))
  exact SkeinModule.induction_on (P := fun z =>
    q (SkeinModule.map ℂ a hf.contMDiff hfe.injective hfo z) ∈ bhmvSpace.linkSpan θ x) _
    (by rw [map_zero, map_zero]; exact Submodule.zero_mem _)
    (fun r K => by rw [map_smul, map_smul]; exact Submodule.smul_mem _ r (hmk K))
    fun u v hu hv => by rw [map_add, map_add]; exact Submodule.add_mem _ hu hv

end WeightedBordism

end Canon

end
