import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Embedding
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedEnds
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Pullback
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgeryComponents
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Meridian
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.LinkImage
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphId
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DisjointUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.MarkedEndPullback
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SurgeryTrade.Basic

/-!
# Existence of core fillings

When the manifold of a state is surgery along one tube and the new tube misses the graph, the
graph is pulled back to the other manifold. With the core of the tube coloured by a projective
module of the degree that the class gives to the surgered longitude, this is a core filling.

## Main results

* `Canon.DecoratedCobordism.exists_isCarriedBy_surgery`
* `Canon.DecoratedCobordism.exists_isCoreFilling`
-/

noncomputable section

open CategoryTheory Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

namespace Bordism.IsSurgeryAlong

variable {X Y : ClosedOrientedManifold 2} {W W' : Bordism X Y} {ι : Type*}
  {τ : ι → Circle × ℂ → W.carrier} {σ : ι → Circle × ℂ → W'.carrier}
  {ψ : W.carrier → W'.carrier}

/-- The gluing map of a surgery keeps the parametrisation of the outgoing boundary. -/
theorem comp_outFace (h : W.IsSurgeryAlong W' τ σ ψ) (y : Y.carrier) :
    ψ (W.outFace y) = W'.outFace y :=
  (h.comp_outCollar y).self_of_nhds

/-- The gluing map of a surgery keeps the parametrisation of the incoming boundary. -/
theorem comp_inFace (h : W.IsSurgeryAlong W' τ σ ψ) (x : X.carrier) :
    ψ (W.inFace x) = W'.inFace x :=
  (h.comp_inCollar x).self_of_nhds

/-- The cores of a surgery inside a bordism miss the boundary. -/
theorem mem_compl_of_mem_boundary (h : W.IsSurgeryAlong W' τ σ ψ) {p : W.carrier}
    (hp : p ∈ (collarModel 2).boundary W.carrier) : p ∈ (⋃ i, coreCircle (τ i))ᶜ := fun hm => by
  obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hm
  exact disjoint_left.1 (collarModel 2).disjoint_interior_boundary
    (h.range_subset i ⟨(z, 0), rfl⟩) hp

end Bordism.IsSurgeryAlong

/-- The image of a framed link of one component with the band of the core of a tube is the core. -/
private theorem Bordism.image_eq_coreCircle {X Y : ClosedOrientedManifold 2} {x : Bordism X Y}
    {σ : Circle × ℂ → x.carrier} (K : FramedLink (collarModel 2) x.carrier)
    (hK : K.numComponents = 1) (hb : ∀ i, K.band i = x.straightCore σ) :
    K.image = coreCircle σ := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
    exact ⟨Circle.exp (2 * Real.pi * t), by rw [hb i]; rfl⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨t, w⟩, htw⟩ := Link.surjective_tubeCover (z, (0 : ℂ))
    refine ⟨_, mem_iUnion.2 ⟨⟨0, by omega⟩, t, rfl⟩, ?_⟩
    rw [hb]
    exact congrArg σ (Prod.ext (congrArg Prod.fst htw :) rfl)

namespace DecoratedCobordism

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r}
  (W : DecoratedCobordism (DecoratedSurface.empty r) S)
  {x : Bordism (DecoratedSurface.empty r).surface S.surface}
  {σ : Fin 1 → Circle × ℂ → x.carrier} {τ : Fin 1 → Circle × ℂ → W.Carrier}
  {ψ : x.carrier → W.Carrier}

/-- A graph that misses the new tube of a surgery is pulled back off the old one. -/
theorem exists_isCarriedBy_surgery (h : x.IsSurgeryAlong W.bordism σ τ ψ)
    (hoff : Disjoint (range (τ 0)) W.graph.image) :
    ∃ G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (collarModel 2) x.carrier,
      G.numEnds = W.graph.numEnds ∧ EmbeddedRibbonGraph.IsCarriedBy ψ G W.graph ∧
        Disjoint (range (σ 0)) G.image := by
  obtain ⟨G, hn, hGV, hc⟩ := EmbeddedRibbonGraph.exists_isCarriedBy_of_injOn
    h.isClosed_cores.isOpen_compl h.gluing.injOn (fun p hp => h.isLocalDiffeomorphAt hp) W.graph
    fun p hp => h.gluing.image_compl.ge fun hm => by
      obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hm
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact disjoint_left.1 hoff ⟨(z, 0), rfl⟩ hp
  refine ⟨G, hn, hc, disjoint_left.2 ?_⟩
  rintro _ ⟨⟨z, w⟩, rfl⟩ hq
  by_cases hw : w = 0
  · subst hw
    exact hGV hq (mem_iUnion.2 ⟨0, z, rfl⟩)
  · refine disjoint_left.1 hoff ⟨exchangeCircles (z, w), (h.gluing.gluing 0 z w hw).symm⟩ ?_
    exact hc.image_eq.le (mem_image_of_mem ψ hq)

/-- A core filling exists for every projective colour of the degree that the class gives to the
surgered longitude; the core of the tube is one of its strands. -/
theorem exists_isCoreFilling (h : x.IsSurgeryAlong W.bordism σ τ ψ)
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) x.carrier}
    (hn : G.numEnds = W.graph.numEnds) (hG : EmbeddedRibbonGraph.IsCarriedBy ψ G W.graph)
    (hσ : Disjoint (range (σ 0)) G.image) (K : FramedLink (collarModel 2) x.carrier)
    (hK : K.numComponents = 1) (hKb : ∀ i, K.band i = x.straightCore (σ 0))
    (δ : C(Circle, W.Complement)) (hδ : ∀ w : Circle, (δ w : W.Carrier) = ψ (σ 0 (1, (w : ℂ))))
    (U : UnrolledWeightModule r) (hP : Projective U)
    (hU : weightDegree (RelativeCohomologyOne.toHomologyHom W.omega (loopHomologyClass δ)) U) :
    ∃ (V : DecoratedCobordism (DecoratedSurface.empty r) S)
      (φ : V.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ x.carrier),
      V.weight = W.weight ∧ IsCoreFilling W ψ G K (fun _ => U) V φ ∧
        ∃ e, V.graph.strandColour e = U ∧ φ (V.graph.curve e 0) = σ 0 (1, 0) := by
  classical
  have : IsEmpty (DecoratedSurface.empty r).surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  have hτ0 : IsOrientedTube x.orientation (coreCircle (σ 0)) (σ 0) := h.gluing.link.tube 0
  set C : Set x.carrier := ⋃ i, coreCircle (σ i) with hC_def
  have hC : C = coreCircle (σ 0) := ciSup_unique (s := fun i => coreCircle (σ i))
  have hKC : (K.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r))
      (fun _ => U)).1.image = coreCircle (σ 0) :=
    (K.image_toRibbonGraph _).trans (x.image_eq_coreCircle K hK hKb)
  have hGC : G.image ⊆ Cᶜ := fun p hp hm => by
    rw [hC] at hm
    obtain ⟨z, rfl⟩ := hm
    exact disjoint_left.1 hσ ⟨(z, 0), rfl⟩ hp
  have hd : Disjoint (K.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r))
      (fun _ => U)).1.image G.image := by
    rw [hKC]
    refine hσ.mono_left fun p hp => ?_
    obtain ⟨z, rfl⟩ := hp
    exact ⟨(z, 0), rfl⟩
  set N := (K.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r))
    (fun _ => U)).1.union G hd with hN_def
  have hNimage : N.image = coreCircle (σ 0) ∪ G.image := by
    rw [hN_def, EmbeddedRibbonGraph.image_union, hKC]
  have hoffN : ∀ {p}, p ∈ N.imageᶜ → p ∈ Cᶜ := fun {p} hp hm => hp (by
    rw [hNimage]; exact .inl (hC ▸ hm))
  have hinjG : InjOn ψ G.image := h.gluing.injOn.mono hGC
  have hψN : ∀ {p}, p ∈ N.imageᶜ → ψ p ∈ W.graph.imageᶜ := fun {p} hp hm => by
    obtain ⟨q, hq, e⟩ := hG.image_eq.ge hm
    exact hp (hNimage.ge (.inr (h.gluing.injOn (hGC hq) (hoffN hp) e ▸ hq)))
  let g₀ : C(↥N.imageᶜ, W.Complement) := ⟨fun p => ⟨ψ p, hψN p.2⟩,
    (h.gluing.contMDiffOn.continuousOn.comp_continuous continuous_subtype_val
      fun p => hoffN p.2).subtype_mk _⟩
  have hg₀ : MapsTo g₀ (Subtype.val ⁻¹' (x.inFace '' range (DecoratedSurface.empty r).basePoint ∪
      x.outFace '' range S.basePoint)) (Subtype.val ⁻¹' W.basePoints) := by
    rintro p (⟨y, hy, e⟩ | ⟨y, hy, e⟩)
    · exact .inl ⟨y, hy, (h.comp_inFace y).symm.trans (congrArg ψ e)⟩
    · exact .inr ⟨y, hy, (h.comp_outFace y).symm.trans (congrArg ψ e)⟩
  obtain ⟨eE, eN, hEc, hend, hstrand⟩ := hG.exists_endEquiv hinjG hn
  have hvalue : ∀ γ : C(Circle, ↥N.imageᶜ),
      RelativeCohomologyOne.toHomologyHom (RelativeCohomologyOne.map g₀ hg₀ W.omega)
          (loopHomologyClass γ) =
        RelativeCohomologyOne.toHomologyHom W.omega (loopHomologyClass (g₀.comp γ)) := fun γ =>
    (RelativeCohomologyOne.toHomologyHom_map g₀ hg₀ W.omega _).trans
      (congrArg _ (singularHomologyMap_loopHomologyClass _ γ))
  have hcurveK : ∀ i t, (K.band i t).proj = σ 0 (Link.tubeCover (t, 0)) := fun i t => by
    rw [hKb i]; rfl
  have hmemσ : ∀ q : Circle × ℂ, σ 0 q ∈ N.image ↔ q.2 = 0 := fun q => by
    rw [hNimage]
    refine ⟨fun hq => ?_, fun hq => .inl ⟨q.1, congrArg (σ 0) (Prod.ext rfl hq.symm)⟩⟩
    rcases hq with hq | hq
    · by_contra hne
      exact hτ0.notMem hne hq
    · exact absurd hq (disjoint_left.1 hσ ⟨q, rfl⟩)
  have hNband : ∀ i : Fin K.numComponents, N.loop (finSumFinEquiv (Sum.inl i)) = K.band i :=
    fun i => Fin.append_left _ _ i
  have hNcolour : ∀ i : Fin K.numComponents, N.loopColour (finSumFinEquiv (Sum.inl i)) = U :=
    fun i => Fin.append_left (fun _ => U) G.loopColour i
  have hNcurve : ∀ (i : Fin K.numComponents) (t : ℝ),
      N.curve (.inl (finSumFinEquiv (Sum.inl i))) t = σ 0 (Link.tubeCover (t, 0)) := fun i t => by
    refine Eq.trans ?_ (hcurveK i t)
    exact congrArg (fun q => (q t).proj) (hNband i)
  -- meridians of the pulled back strands
  have hmerG : ∀ (e : G.Strand) (γ : C(Circle, ↥N.imageᶜ)),
      IsMeridianLoop x.orientation N.image (G.curve e) (G.domain e) γ →
      weightDegree (RelativeCohomologyOne.toHomologyHom W.omega (loopHomologyClass (g₀.comp γ)))
        (G.strandColour e) := fun e γ hγ => by
    obtain ⟨e', ρ, hρ, hρc, hρD, hcol, hρe⟩ := hG.exists_strand e
    obtain ⟨φ, hl, hi, ho, hax, ⟨s, hs, hsc, hsa⟩, hw⟩ := hγ
    have hoff : ∀ z, φ z ∈ Cᶜ := fun z hz => by
      obtain ⟨h0, h1⟩ := (hax z).1 (hNimage.ge (.inl (hC ▸ hz)))
      have hz' : z = !₂[0, 0, z 2] := by ext k; fin_cases k <;> simp [h0, h1]
      rw [hz', (hsa (z 2)).2] at hz
      exact hGC (.inl (mem_iUnion.2 ⟨e, _, (hsa (z 2)).1, rfl⟩)) hz
    rw [← hcol]
    refine W.omega_meridian e' _ ⟨ψ ∘ φ,
      fun z => (hl z).comp _ _ (h.isLocalDiffeomorphAt (hoff z)),
      fun z z' e => hi (h.gluing.injOn (hoff z) (hoff z') e),
      fun z => PreservesOrientationAt.comp (g := ψ) (f := φ) (o'' := W.bordism.orientation)
        (h.gluing.orientation _ fun i hi' => hoff z (mem_iUnion.2 ⟨i, hi'⟩)) (ho z)
        ((h.isLocalDiffeomorphAt (hoff z)).mdifferentiableAt (by simp))
        ((hl z).mdifferentiableAt (by simp)),
      fun z => ⟨fun hz => ?_, fun hz => ?_⟩,
      ⟨ρ ∘ s, hρ.comp hs, hρc.comp hsc, fun z => ⟨hρD (hsa z).1, ?_⟩⟩,
      fun w => congrArg ψ (hw w)⟩
    · obtain ⟨q, hq, e⟩ := hG.image_eq.ge hz
      refine (hax z).1 (hNimage.ge (.inr ?_))
      rwa [← h.gluing.injOn (hGC hq) (hoff z) e]
    · rcases hNimage.le ((hax z).2 hz) with hm | hm
      · exact absurd (hC.ge hm) (hoff z)
      · exact hG.image_eq.le (mem_image_of_mem ψ hm)
    · exact (congrArg ψ (hsa z).2).trans (hρe _ (hsa z).1)
  have hbd : ∀ p : x.carrier, p ∈ (collarModel 2).boundary x.carrier →
      p ∈ Cᶜ ∧ ψ p ∈ (collarModel 2).boundary W.Carrier := fun p hp =>
    ⟨h.mem_compl_of_mem_boundary hp,
      ((h.isLocalDiffeomorphAt (h.mem_compl_of_mem_boundary hp)).isBoundaryPoint_iff
        (by simp)).1 hp⟩
  have houtFace : ContMDiff (𝓡 2) (collarModel 2) ∞ x.outFace :=
    x.isLocalDiffeomorph_outCollar.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  let V : DecoratedCobordism (DecoratedSurface.empty r) S :=
    { bordism := x
      weight := W.weight
      graph := N
      endEquiv := (finCongr (Nat.zero_add G.numEnds)).trans (eN.trans W.endEquiv)
      isMarkedEnd := fun i b e he => by
        obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
        obtain ⟨e, rfl⟩ := finSumFinEquiv.surjective e
        have hu := EmbeddedRibbonGraph.unionEndpoint_eq_inr _ _ he
        rcases i with i | j
        · exact i.elim0
        rcases e with e | e'
        · exact e.elim0
        simp at hu
        have hje : G.endpoint (j, b) = Sum.inr e' := hu
        have heq : ((finCongr (Nat.zero_add G.numEnds)).trans (eN.trans W.endEquiv))
            (finSumFinEquiv (Sum.inr e')) = W.endEquiv (eN e') :=
          congrArg (fun k => W.endEquiv (eN k)) (Fin.ext (Nat.zero_add _))
        obtain ⟨g, F, hF⟩ := hstrand j
        have hm := W.isMarkedEnd (eE j) b (eN e') (hend j b e' hje)
        refine (congrArg (Sum.elim _ _) heq).mpr ?_
        revert hm
        rcases W.endEquiv (eN e') with q | q
        · exact q.elim0
        rintro ⟨hm, hb⟩
        refine ⟨?_, hb⟩
        have hGm : IsMarkedEnd G x.outFace (S.point q) (S.sign q) (S.colour q) j b := by
          have hpB := x.outFace_mem_boundary (S.point q).proj
          have hp : x.outFace (S.point q).proj ∈ Cᶜ := (hbd _ hpB).1
          exact IsMarkedEnd.of_carriesStrand_back h.comp_outFace h.gluing.injOn
            (hGC (G.edge_mem_image j (by fin_cases b <;> simp))) hp
            ((h.isLocalDiffeomorphAt hp).mdifferentiableAt (by simp))
            (bijective_differential (h.isLocalDiffeomorphAt hp) (by simp)).1
            (houtFace.mdifferentiableAt (by simp)) hF (hEc j).symm hm
        have hband : N.edge (finSumFinEquiv (Sum.inr j)) = G.edge j := by
          show Sum.elim _ G.edge (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = _
          rw [Equiv.symm_apply_apply]; rfl
        have hcol : N.edgeColour (finSumFinEquiv (Sum.inr j)) = G.edgeColour j := by
          show Sum.elim _ G.edgeColour (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = _
          rw [Equiv.symm_apply_apply]; rfl
        obtain ⟨h1, h2, h3, h4⟩ := hGm
        have hcv : N.curve (.inr (finSumFinEquiv (Sum.inr j))) = G.curve (.inr j) :=
          congrArg (fun q : ℝ → TangentBundle (collarModel 2) x.carrier => fun t => (q t).proj)
            hband
        refine ⟨hcol.trans h1, by rw [hband]; exact h2, ?_, by rw [hband]; exact h4⟩
        rw [EmbeddedRibbonGraph.velocity, hcv]
        exact h3
      image_inter_boundary := by
        have hout : ∀ y, x.outFace y ∈ Cᶜ := fun y => (hbd _ (x.outFace_mem_boundary y)).1
        ext p
        constructor
        · rintro ⟨hp, hpb⟩
          obtain ⟨hpC, hψp⟩ := hbd p hpb
          have hpG : p ∈ G.image := (hNimage.le hp).resolve_left fun hm => hpC (hC.ge hm)
          rcases W.image_inter_boundary.le ⟨hG.image_eq.le (mem_image_of_mem ψ hpG), hψp⟩ with
            ⟨y, -, -⟩ | ⟨y, hy, e⟩
          · exact (IsEmpty.false y).elim
          · exact .inr ⟨y, hy, h.gluing.injOn (hout y) hpC ((h.comp_outFace y).trans e)⟩
        · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
          · exact (IsEmpty.false y).elim
          · refine ⟨hNimage.ge (.inr ?_), x.outFace_mem_boundary y⟩
            obtain ⟨q, hq, e⟩ := hG.image_eq.ge (W.image_inter_boundary.ge (.inr ⟨y, hy, rfl⟩)).1
            rwa [← h.gluing.injOn (hGC hq) (hout y) (e.trans (h.comp_outFace y).symm)]
      omega := RelativeCohomologyOne.map g₀ hg₀ W.omega
      omega_inFace := fun f hf he => by
        rw [RelativeCohomologyOne.map_map]
        exact W.omega_inFace _ _ fun y => (congrArg ψ (he y)).trans (h.comp_inFace y.1)
      omega_outFace := fun f hf he => by
        rw [RelativeCohomologyOne.map_map]
        exact W.omega_outFace _ _ fun y => (congrArg ψ (he y)).trans (h.comp_outFace y.1)
      omega_meridian := fun e γ hγ => by
        rw [hvalue]
        rcases e with i | i <;> obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
        · rcases i with i | j
          · let δ' : C(Circle, ↥N.imageᶜ) := ⟨fun w => ⟨σ 0 (Link.tubeCover (0, (w : ℂ))),
                fun hm => Circle.coe_ne_zero w ((hmemσ _).1 hm)⟩,
              (hτ0.isOpenEmbedding.continuous.comp ((continuous_const
                (y := Circle.exp (2 * Real.pi * 0))).prodMk continuous_subtype_val)).subtype_mk _⟩
            have hcl : loopHomologyClass γ = loopHomologyClass δ' :=
              hτ0.loopHomologyClass_meridian_eq hmemσ (t := 0)
                ((congrArg (fun a => IsMeridianLoop x.orientation N.image a univ γ)
                  (funext (hNcurve i))).mp hγ) fun _ => rfl
            rw [← singularHomologyMap_loopHomologyClass, hcl,
              singularHomologyMap_loopHomologyClass]
            have he : g₀.comp δ' = δ := ContinuousMap.ext fun w => Subtype.ext
              ((congrArg (fun q => ψ (σ 0 (q, (w : ℂ))))
                (by simp : Circle.exp (2 * Real.pi * 0) = 1)).trans (hδ w).symm)
            rw [he]
            exact (congrArg (weightDegree (r := r) _) (hNcolour i)).mpr hU
          · have hc : N.curve (.inl (finSumFinEquiv (Sum.inr j))) = G.curve (.inl j) := by
              funext t
              show (Fin.append _ G.loop (finSumFinEquiv (Sum.inr j)) t).proj = _
              rw [finSumFinEquiv_apply_right, Fin.append_right]; rfl
            rw [hc] at hγ
            show weightDegree _ (Fin.append _ G.loopColour (finSumFinEquiv (Sum.inr j)))
            rw [finSumFinEquiv_apply_right, Fin.append_right]
            exact hmerG (.inl j) γ hγ
        · rcases i with i | j
          · exact i.elim0
          · have hc : N.curve (.inr (finSumFinEquiv (Sum.inr j))) = G.curve (.inr j) := by
              funext t
              show (Sum.elim _ G.edge (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) t).proj = _
              rw [Equiv.symm_apply_apply]; rfl
            rw [hc] at hγ
            show weightDegree _
              (Sum.elim _ G.edgeColour (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))))
            rw [Equiv.symm_apply_apply]
            exact hmerG (.inr j) γ hγ
      admissible := fun p _ => by
        by_cases hpc : σ 0 (1, 0) ∈ connectedComponent p
        · let i₀ : Fin K.numComponents := ⟨0, hK.symm ▸ Nat.one_pos⟩
          refine .inl ⟨.inl (finSumFinEquiv (Sum.inl i₀)), (hNcolour i₀).symm ▸ hP, ?_⟩
          have e : N.curve (.inl (finSumFinEquiv (Sum.inl i₀))) 0 = σ 0 (1, 0) :=
            (hNcurve i₀ 0).trans (congrArg (σ 0) (Prod.ext (by simp [Link.tubeCover]) rfl))
          rw [e]
          exact hpc
        have hdis : Disjoint (connectedComponent p) C := disjoint_left.2 fun q hq hm => by
          have : PathConnectedSpace Circle := isPathConnected_iff_pathConnectedSpace.1
            (isPathConnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) zero_le_one)
          rw [hC] at hm
          refine hpc ?_
          rw [connectedComponent_eq hq]
          exact (isPreconnected_range (hτ0.isOpenEmbedding.continuous.comp
            (continuous_id.prodMk continuous_const))).subset_connectedComponent hm ⟨1, rfl⟩
        have hsub : connectedComponent p ⊆ Cᶜ := fun q hq hm => disjoint_left.1 hdis hq hm
        have himg := h.image_connectedComponent hdis
        have hback : ∀ {q}, q ∈ Cᶜ → ψ q ∈ connectedComponent (ψ p) →
            q ∈ connectedComponent p := fun {q} hq hm => by
          obtain ⟨q', hq', e⟩ := himg.ge hm
          exact h.gluing.injOn (hsub hq') hq e ▸ hq'
        rcases W.admissible (ψ p) (disjoint_right.2 fun q hq _ => by
            obtain ⟨y, -⟩ := hq
            exact (IsEmpty.false y).elim) with ⟨e', he', hmem⟩ | ⟨γ, hγ1, hγ⟩
        · refine .inl ?_
          obtain ⟨e, t, ht, hcol, hmem'⟩ : ∃ (e : G.Strand) (t : ℝ), t ∈ G.domain e ∧
              W.graph.strandColour e' = G.strandColour e ∧
              ψ (G.curve e t) = W.graph.curve e' 0 := by
            obtain ⟨eL, eE', -, hL', hE', -, -, hl, he⟩ := hG
            rcases e' with i | i
            · obtain ⟨i, rfl⟩ := eL.surjective i
              obtain ⟨ρ, F, ⟨hc, -⟩, -⟩ := hl i
              obtain ⟨t, ht⟩ := ρ.surjective 0
              exact ⟨.inl i, t, trivial, hL' i,
                (hc t trivial).trans (congrArg (W.graph.curve (.inl (eL i))) ht)⟩
            · obtain ⟨i, rfl⟩ := eE'.surjective i
              obtain ⟨ρ, F, hc, -⟩ := he i
              exact ⟨.inr i, 0, left_mem_Icc.2 zero_le_one, hE' i,
                (hc 0 (left_mem_Icc.2 zero_le_one)).trans
                  (congrArg (W.graph.curve (.inr (eE' i))) ρ.map_zero)⟩
          have hzero : G.curve e 0 ∈ connectedComponent p := by
            have h1 : G.curve e t ∈ connectedComponent p :=
              hback (hGC (.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩))) (hmem'.symm ▸ hmem)
            have hpre : IsPreconnected (G.curve e '' G.domain e) :=
              IsPreconnected.image (by
                rcases e with i | i
                exacts [isPreconnected_univ, isPreconnected_Icc]) _
                fun u hu => (G.mdifferentiableWithinAt_curve e hu).continuousWithinAt
            rw [connectedComponent_eq h1]
            exact hpre.subset_connectedComponent ⟨t, ht, rfl⟩ ⟨0, by
              rcases e with i | i
              exacts [trivial, left_mem_Icc.2 zero_le_one], rfl⟩
          rcases e with i | i
          · refine ⟨.inl (finSumFinEquiv (Sum.inr i)), ?_, ?_⟩
            · have hc : N.strandColour (.inl (finSumFinEquiv (Sum.inr i))) =
                  G.strandColour (.inl i) := Fin.append_right _ G.loopColour i
              rw [hc, ← hcol]
              exact he'
            · have hc : N.curve (.inl (finSumFinEquiv (Sum.inr i))) 0 = G.curve (.inl i) 0 :=
                congrArg (fun q => (q 0).proj) (Fin.append_right _ G.loop i)
              rw [hc]
              exact hzero
          · refine ⟨.inr (finSumFinEquiv (Sum.inr i)), ?_, ?_⟩
            · have hc : N.strandColour (.inr (finSumFinEquiv (Sum.inr i))) =
                  G.strandColour (.inr i) :=
                congrArg (Sum.elim _ G.edgeColour) (finSumFinEquiv.symm_apply_apply (Sum.inr i))
              rw [hc, ← hcol]
              exact he'
            · have hc : N.curve (.inr (finSumFinEquiv (Sum.inr i))) 0 = G.curve (.inr i) 0 :=
                congrArg (fun q : ℝ → TangentBundle (collarModel 2) x.carrier => (q 0).proj)
                  (congrArg (Sum.elim _ G.edge) (finSumFinEquiv.symm_apply_apply (Sum.inr i)))
              rw [hc]
              exact hzero
        · obtain ⟨φ', hφ', hinv⟩ := h.symm
          have hγC : ∀ w, (γ w : W.Carrier) ∈ ψ '' connectedComponent p := fun w => by
            have : PathConnectedSpace Circle := isPathConnected_iff_pathConnectedSpace.1
              (isPathConnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) zero_le_one)
            rw [himg, connectedComponent_eq hγ1]
            exact (isPreconnected_range (continuous_subtype_val.comp γ.continuous)
              ).subset_connectedComponent ⟨1, rfl⟩ ⟨w, rfl⟩
          have hcont : ContinuousOn φ' (ψ '' connectedComponent p) :=
            hφ'.gluing.contMDiffOn.continuousOn.mono (by
              rintro _ ⟨q, hq, rfl⟩ hm
              refine h.gluing.image_compl.le (mem_image_of_mem ψ (hsub hq)) ?_
              obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
              exact mem_iUnion.2 ⟨i, z, (congrArg (τ i) (show (z, (0 : ℂ)) = discConj (z, 0) from
                Prod.ext rfl (map_zero Complex.conjCLE).symm)).trans hz⟩)
          have hq : ∀ w, φ' (γ w) ∈ connectedComponent p ∧ ψ (φ' (γ w)) = γ w := fun w => by
            obtain ⟨q, hq, e⟩ := hγC w
            rw [← e, hinv q (hsub hq)]
            exact ⟨hq, rfl⟩
          let γ' : C(Circle, ↥N.imageᶜ) := ⟨fun w => ⟨φ' (γ w), fun hm => by
              rcases hNimage.le hm with hm | hm
              · exact hsub (hq w).1 (hC.ge hm)
              · exact (γ w).2 ((hq w).2 ▸ hG.image_eq.le (mem_image_of_mem ψ hm))⟩,
            (hcont.comp_continuous (continuous_subtype_val.comp γ.continuous) hγC).subtype_mk _⟩
          refine .inr ⟨γ', (hq 1).1, fun m => ?_⟩
          rw [hvalue, show g₀.comp γ' = γ from ContinuousMap.ext fun w => Subtype.ext (hq w).2]
          exact hγ m }
  refine ⟨V, Diffeomorph.refl _ _ _, rfl, ⟨isOrientationPreserving_id _, fun _ => rfl,
    ⟨hd, EmbeddedRibbonGraph.isCarriedBy_id N⟩, fun f g hf hg hfe hge => ?_⟩,
    .inl (finSumFinEquiv (Sum.inl (⟨0, hK.symm ▸ Nat.one_pos⟩ : Fin K.numComponents))), hNcolour _,
      ?_⟩
  · rw [RelativeCohomologyOne.map_map]
    refine RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p => Subtype.ext ?_) _ _ _
    exact (congrArg ψ (hfe p)).trans (hge p).symm
  · refine (hNcurve _ 0).trans (congrArg (σ 0) (Prod.ext ?_ rfl))
    simp [Link.tubeCover]

end DecoratedCobordism

end Canon

end
