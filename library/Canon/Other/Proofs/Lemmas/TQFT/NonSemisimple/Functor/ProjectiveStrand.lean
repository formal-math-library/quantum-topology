import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgeryExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.InteriorTubeClass
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.TwoPresentations
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.CoreLink
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereCircle
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SurgeryTrade.CoreFilling
import Canon.Other.Proofs.TQFT.NonSemisimple.StateSpace

/-!
# States with projective strands span

In the component of a point of its boundary a state either has a strand with a projective colour
or a loop off the graph on which the class is no integer. In the second case a knot homologous to
the loop is traded for the surgery along it with its core in a Kirby colour, so that the vectors of
the states with such a strand span. The trade is a hypothesis here.

## Main results

* `Canon.DecoratedCobordism.exists_projective_strand`
-/

noncomputable section

open CategoryTheory Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r}

/-- Under the surgery trade every state is, as a vector, a combination of states with a projective
strand in the component of a given boundary point. -/
theorem exists_projective_strand
    (hT : ∀ {T : DecoratedSurface r} (W : DecoratedCobordism (DecoratedSurface.empty r) T)
      (x : Bordism (DecoratedSurface.empty r).surface T.surface)
      (σ : Fin 1 → Circle × ℂ → x.carrier) (τ : Fin 1 → Circle × ℂ → W.Carrier)
      (ψ : x.carrier → W.Carrier)
      (G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (collarModel 2) x.carrier)
      (K : FramedLink (collarModel 2) x.carrier) (δ : C(Circle, W.Complement)) (α : ℂ)
      (V : UnrolledWeightModule r → DecoratedCobordism (DecoratedSurface.empty r) T),
      x.IsSurgeryAlong W.bordism σ τ ψ → Disjoint (range (σ 0)) G.image →
      EmbeddedRibbonGraph.IsCarriedBy ψ G W.graph →
      K.numComponents = 1 → (∀ i, K.band i = x.straightCore (σ 0)) →
      (∀ w : Circle, (δ w : W.Carrier) = ψ (σ 0 (1, (w : ℂ)))) → (∀ n : ℤ, α ≠ n) →
      RelativeCohomologyOne.toHomologyHom W.omega (loopHomologyClass δ) = QuotientAddGroup.mk α →
      (∀ U ∈ (kirbyColour r α).support, (V U).weight = W.weight ∧
        ∃ φ, IsCoreFilling W ψ G K (fun _ => U) (V U) φ) →
      ∃ a : ℂ, a ≠ 0 ∧ universalSpace.vector (P T) W =
        a • (kirbyColour r α).sum fun U c => c • universalSpace.vector (P T) (V U))
    {T : DecoratedSurface r} (W : DecoratedCobordism (DecoratedSurface.empty r) T)
    (y : T.surface.carrier) :
    universalSpace.vector (P T) W ∈ Submodule.span ℂ (universalSpace.vector (P T) ''
      {V | ∃ e, Projective (V.graph.strandColour e) ∧
        V.graph.curve e 0 ∈ connectedComponent (V.bordism.outFace y)}) := by
  classical
  have : IsEmpty (DecoratedSurface.empty r).surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  rcases W.admissible (W.bordism.outFace y) (disjoint_right.2 fun q hq _ => by
      obtain ⟨z, -⟩ := hq
      exact (IsEmpty.false z).elim) with hgood | ⟨γ, hγy, hγ⟩
  · exact Submodule.subset_span ⟨W, hgood, rfl⟩
  -- the knot and the surgery along it
  obtain ⟨τ, hτ, hτsub, hτ1, δ, hδ, hδγ⟩ := W.bordism.exists_isOrientedTube_loopHomologyClass
    W.graph.isCompact_image.isClosed.isOpen_compl γ
  have hlink : IsFramedLinkTubes W.bordism.orientation fun _ : Fin 1 => τ :=
    ⟨fun _ => hτ, fun i j hij => absurd (Subsingleton.elim i j) hij, inferInstance⟩
  obtain ⟨d₀, hd₀, hsurg⟩ := W.bordism.exists_isSurgeryAlong hlink
    fun _ => hτsub.trans inter_subset_left
  obtain ⟨x, σ, ψ₀, hψ₀, -⟩ := hsurg d₀ ⟨hd₀, le_rfl⟩
  obtain ⟨ψ, h, -⟩ := hψ₀.symm
  set σ' : Fin 1 → Circle × ℂ → x.carrier := fun i => σ i ∘ discConj
  set τ' : Fin 1 → Circle × ℂ → W.Carrier := fun _ => τ ∘ coreReversal
  have hτA : range τ ⊆ W.graph.imageᶜ := hτsub.trans inter_subset_right
  have hoff : Disjoint (range (τ' 0)) W.graph.image := disjoint_left.2 fun q hq hm =>
    hτA ((range_comp_subset_range _ _) hq) hm
  obtain ⟨G, hn, hG, hσG⟩ := W.exists_isCarriedBy_surgery h hoff
  obtain ⟨K₀, e₀, hb₀, -⟩ := x.exists_coreLink (σ := σ') (fun i => (h.gluing.link.tube i).2)
    (fun i => (h.gluing.link.tube i).isOpenEmbedding.injective) h.gluing.link.disjoint
  have hK : K₀.numComponents = 1 := (Fin.equiv_iff_eq.1 ⟨e₀⟩).symm
  have hKb : ∀ i, K₀.band i = x.straightCore (σ' 0) := fun i => by
    obtain ⟨j, rfl⟩ := e₀.surjective i
    rw [hb₀, Subsingleton.elim j 0]
  -- the longitude read in the state is the reversed core
  have hgl : ∀ w : Circle, ψ (σ' 0 (1, (w : ℂ))) = τ (w⁻¹, 1) := fun w => by
    rw [h.gluing.gluing 0 1 w (Circle.coe_ne_zero w)]
    refine congrArg τ (Prod.ext ?_ ?_)
    · show (Circle.exp (w : ℂ).arg)⁻¹ = w⁻¹
      rw [Circle.exp_arg]
    · show ((‖(w : ℂ)‖ : ℂ)) * ((1 : Circle) : ℂ) = 1
      simp [Circle.norm_coe]
  let δ' : C(Circle, W.Complement) := ⟨fun w => ⟨τ (w⁻¹, 1), hτA (mem_range_self _)⟩,
    (hτ.isOpenEmbedding.continuous.comp (continuous_inv.prodMk continuous_const)).subtype_mk _⟩
  have hδ' : loopHomologyClass δ' = -loopHomologyClass γ := by
    rw [← hδγ, ← loopHomologyClass_inv]
    refine loopHomologyClass_eq_of_homotopic ⟨{
      toFun := fun p => ⟨τ (p.2⁻¹, ((1 - (p.1 : ℝ) : ℝ) : ℂ)), hτA (mem_range_self _)⟩
      continuous_toFun := (hτ.isOpenEmbedding.continuous.comp
        ((continuous_inv.comp continuous_snd).prodMk (Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst))))).subtype_mk _
      map_zero_left := fun w => Subtype.ext (congrArg τ (Prod.ext rfl (by simp)))
      map_one_left := fun w => Subtype.ext ((congrArg τ
        (Prod.ext rfl (by simp) : ((w⁻¹, ((1 - 1 : ℝ) : ℂ)) : Circle × ℂ) = (w⁻¹, 0))).trans
          (hδ w⁻¹).symm) }⟩
  obtain ⟨α, hα⟩ := QuotientAddGroup.mk_surjective
    (RelativeCohomologyOne.toHomologyHom W.omega (loopHomologyClass δ'))
  have hne : ∀ n : ℤ, α ≠ n := fun n e => hγ (-n) (by
    rw [← neg_neg (loopHomologyClass γ), ← hδ', map_neg, ← hα, e, Int.cast_neg,
      QuotientAddGroup.mk_neg])
  have hproj : ∀ U ∈ (kirbyColour r α).support, Projective U := fun U hU =>
    projective_of_isKirbyColour ⟨α, hne, rfl, rfl⟩ hU
  have hcomp : σ' 0 (1, 0) ∈ connectedComponent (x.outFace y) := by
    by_contra hnot
    have : PathConnectedSpace Circle := isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) zero_le_one)
    have hdis : Disjoint (connectedComponent (x.outFace y)) (⋃ i, coreCircle (σ' i)) :=
      disjoint_left.2 fun q hq hm => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        obtain rfl : i = 0 := Subsingleton.elim _ _
        refine hnot ?_
        rw [connectedComponent_eq hq]
        exact (isPreconnected_range ((h.gluing.link.tube 0).isOpenEmbedding.continuous.comp
          (continuous_id.prodMk continuous_const))).subset_connectedComponent hi ⟨1, rfl⟩
    have himg := h.image_connectedComponent hdis
    rw [h.comp_outFace] at himg
    obtain ⟨q, hq, e⟩ := himg.ge ((connectedComponent_eq hγy).ge hτ1)
    refine h.gluing.image_compl.le
      (mem_image_of_mem ψ fun hm => disjoint_left.1 hdis hq hm) (mem_iUnion.2 ⟨0, 1, ?_⟩)
    rw [e]
    exact congrArg τ (Prod.ext inv_one rfl)
  choose V φ hw hV e he hcurve using fun U : {U // U ∈ (kirbyColour r α).support} =>
    W.exists_isCoreFilling h hn hG hσG K₀ hK hKb δ' (fun w => (hgl w).symm) U.1 (hproj U.1 U.2)
      (hα ▸ weightDegree_of_mem_support_kirbyColour U.2)
  let V' : UnrolledWeightModule r → DecoratedCobordism (DecoratedSurface.empty r) T := fun U =>
    if hU : U ∈ (kirbyColour r α).support then V ⟨U, hU⟩ else W
  have hV' : ∀ U (hU : U ∈ (kirbyColour r α).support), V' U = V ⟨U, hU⟩ := fun U hU => dif_pos hU
  obtain ⟨a, -, hvec⟩ := hT W x σ' τ' ψ G K₀ δ' α V' h hσG hG hK hKb (fun w => (hgl w).symm) hne
    hα.symm fun U hU => by
      rw [hV' U hU]
      exact ⟨hw ⟨U, hU⟩, φ ⟨U, hU⟩, hV ⟨U, hU⟩⟩
  rw [hvec]
  refine Submodule.smul_mem _ a (Submodule.sum_mem _ fun U hU => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨V' U, ?_, rfl⟩))
  rw [hV' U hU]
  refine ⟨e ⟨U, hU⟩, (he ⟨U, hU⟩).symm ▸ hproj U hU, ?_⟩
  have hmem : φ ⟨U, hU⟩ ((V ⟨U, hU⟩).graph.curve (e ⟨U, hU⟩) 0) ∈
      connectedComponent (x.outFace y) := by rw [hcurve]; exact hcomp
  have hsub := (isPreconnected_connectedComponent (x := x.outFace y)).image (φ ⟨U, hU⟩).symm
    (φ ⟨U, hU⟩).symm.continuous.continuousOn |>.subset_connectedComponent
      ⟨x.outFace y, mem_connectedComponent, ((congrArg (φ ⟨U, hU⟩).symm
        ((hV ⟨U, hU⟩).outFace y)).symm.trans ((φ ⟨U, hU⟩).symm_apply_apply _))⟩
  exact hsub ⟨_, hmem, (φ ⟨U, hU⟩).symm_apply_apply _⟩

end Canon.DecoratedCobordism

end
