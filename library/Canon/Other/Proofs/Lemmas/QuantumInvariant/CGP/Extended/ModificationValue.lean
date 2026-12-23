import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.ExactPullback
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.UnionAlong
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.BoxPush
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.CorePush
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationChart
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.StrandModified
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SurgeryFormula
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension

/-!
# A modification keeps the invariant

The invariant of a triple with a computable presentation is that of each of its modifications:
the new cores are pushed out of the box, and in space the two graphs differ by coupons composed
to the identity.

## Main results

* `Canon.ColouredTriple.IsCGPInvariant.eq_of_isLocalModification`
-/

noncomputable section

open CategoryTheory Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

open Skein

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

namespace EmbeddedRibbonGraph

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*} {M : Type}
  [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

/-- What a graph covers along a map in a region is what it covers there, pushed. -/
private lemma image_pushStrand_strandsAlong {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) E3}
    {S : EmbeddedRibbonGraph κ Coupon (𝓡 3) M} {F : E3 → M}
    (h : T.strandsAlong (𝓡 3) F univ = S.strandsAlong (𝓡 3) id univ) {U : Set E3} {W : Set M}
    (hU : ∀ e, ∀ t ∈ T.domain e, (T.curve e t ∈ U ↔ F (T.curve e t) ∈ W)) :
    pushStrand (𝓡 3) F '' T.strandsAlong (𝓡 3) id U = S.strandsAlong (𝓡 3) id W := by
  have key : ∀ e t, pushStrand (𝓡 3) F (T.strandColour e,
      ⟨id (T.curve e t), differential (𝓡 3) (𝓡 3) id (T.curve e t) (T.band e t).2⟩,
      (fun a : ℝ => a • differential (𝓡 3) (𝓡 3) id (T.curve e t) (T.velocity e t)) '' Ioi 0) =
      (T.strandColour e,
        ⟨F (T.curve e t), differential (𝓡 3) (𝓡 3) F (T.curve e t) (T.band e t).2⟩,
        (fun a : ℝ => a • differential (𝓡 3) (𝓡 3) F (T.curve e t) (T.velocity e t)) '' Ioi 0) :=
    fun e t => by
      simp only [pushStrand, id_eq, differential, mfderiv_id, image_image]
      refine Prod.ext rfl (Prod.ext rfl (image_congr fun a _ => ?_))
      exact (mfderiv (𝓡 3) (𝓡 3) F (T.curve e t)).map_smul a _
  rw [← univ_inter W, strandsAlong_inter, ← h]
  ext q
  constructor
  · rintro ⟨_, ⟨e, t, ht, hU', rfl⟩, rfl⟩
    rw [key]
    exact ⟨⟨e, t, ht, mem_univ _, rfl⟩, (hU e t ht).1 hU'⟩
  · rintro ⟨⟨e, t, ht, -, rfl⟩, hW⟩
    exact ⟨_, ⟨e, t, ht, (hU e t ht).2 hW, rfl⟩, key e t⟩

end EmbeddedRibbonGraph

namespace SpaceRibbonGraph

variable {L : FramedLink (𝓡 3) E3} {G₀ G₁ : SpaceRibbonGraph r} {P V W : UnrolledWeightModule r}
  {f : CouponColour (UnrolledWeightModule r) [(P, true)] [(V, true), (W, true)]}
  {g : CouponColour (UnrolledWeightModule r) [(V, true), (W, true)] [(P, true)]}

/-- Graphs carried onto each other by the identity have one value with loops beside them. -/
private lemma valueWithLoops_eq_of_isCarriedBy_id
    (h : EmbeddedRibbonGraph.IsCarriedBy id G₀.1 G₁.1) (hd₀ : Disjoint L.image G₀.1.image)
    (hd₁ : Disjoint L.image G₁.1.image)
    (Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ) :
    G₀.valueWithLoops L Ω = G₁.valueWithLoops L Ω := by
  simp only [valueWithLoops, dif_pos hd₀, dif_pos hd₁]
  exact Finset.sum_congr rfl fun c _ => congrArg _ (value_eq_of_isIsotopic
    (isIsotopic_of_isCarriedBy_id ((EmbeddedRibbonGraph.isCarriedBy_id
      (L.toRibbonGraph c).1).union h
      (hd₀.mono_left (FramedLink.image_toRibbonGraph L c).le)
      (hd₁.mono_left (FramedLink.image_toRibbonGraph L c).le))))

/-- Loops off the box do not see a modification made there. -/
private lemma valueWithLoops_eq_of_strandModified {Φ : E3 → E3}
    (hΦ : IsPositiveEmbedding (standardOrientation 3) Φ) (hΦL : ∀ p, Φ p ∉ L.image)
    (hP : Projective P) (hfg : f ≫ g = 𝟙 _)
    (hs : G₀.1.strandsAlong (𝓡 3) _root_.id (Φ '' ColouredTriple.modificationBox) =
      placeStrand Φ '' {q | ∃ z ∈ Icc (0 : ℝ) 2, q = (P, !₂[1, 0, z], !₂[0, 0, 1])})
    (hs' : G₁.1.strandsAlong (𝓡 3) _root_.id (Φ '' ColouredTriple.modificationBox) =
      placeStrand Φ '' (ModifiedStrand.inserted f g).drawnStrands)
    (hout : G₁.1.strandsAlong (𝓡 3) _root_.id (Φ '' ColouredTriple.modificationBox)ᶜ =
      G₀.1.strandsAlong (𝓡 3) _root_.id (Φ '' ColouredTriple.modificationBox)ᶜ)
    (hc : G₁.1.couponsAlong _root_.id = G₀.1.couponsAlong _root_.id ∪
      (fun q => (q.1, Φ ∘ q.2)) '' (ModifiedStrand.inserted f g).drawnCoupons)
    (hd : ∀ c, Disjoint (G₀.1.coupon c '' Icc 0 1) (Φ '' ColouredTriple.modificationBox))
    (hd₀ : Disjoint L.image G₀.1.image) (hd₁ : Disjoint L.image G₁.1.image)
    (Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ) :
    G₀.valueWithLoops L Ω = G₁.valueWithLoops L Ω := by
  simp only [valueWithLoops, dif_pos hd₀, dif_pos hd₁]
  refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
  set A := (L.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r)) c).1
  have hAbox : A.strandsAlong (𝓡 3) _root_.id (Φ '' ColouredTriple.modificationBox) = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨e, t, ht, ⟨p, _, hp⟩, _⟩ => hΦL p (by
      rw [hp, ← FramedLink.image_toRibbonGraph
        (Coupon := CouponColour (UnrolledWeightModule r)) L c]
      exact .inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩))
  have hA₀ := hd₀.mono_left (FramedLink.image_toRibbonGraph
    (Coupon := CouponColour (UnrolledWeightModule r)) L c).le
  have hA₁ := hd₁.mono_left (FramedLink.image_toRibbonGraph
    (Coupon := CouponColour (UnrolledWeightModule r)) L c).le
  have hcoup : ∀ (G : SpaceRibbonGraph r) (h : Disjoint L.image G.1.image),
      (G.withLoops L c h).1.couponsAlong _root_.id = G.1.couponsAlong _root_.id := fun G h => by
    rw [EmbeddedRibbonGraph.couponsAlong_id_eq_coupons,
      EmbeddedRibbonGraph.couponsAlong_id_eq_coupons]
    refine congrArg _ ((congrArg RibbonPicture.coupons (RibbonPicture.ofGraph_union A G.1
      (h.mono_left (FramedLink.image_toRibbonGraph L c).le))).trans ?_)
    exact union_eq_right.2 fun _ ⟨i, _⟩ => i.elim0
  refine value_eq_of_strandModified hΦ hP hfg ?_ ?_ ?_ ?_ ?_
  · show (A.union G₀.1 hA₀).strandsAlong _ _ _ = _
    rw [EmbeddedRibbonGraph.strandsAlong_id_graphUnion, hAbox, empty_union, hs]
  · show (A.union G₁.1 hA₁).strandsAlong _ _ _ = _
    rw [EmbeddedRibbonGraph.strandsAlong_id_graphUnion, hAbox, empty_union, hs']
  · show (A.union G₁.1 hA₁).strandsAlong _ _ _ = (A.union G₀.1 hA₀).strandsAlong _ _ _
    rw [EmbeddedRibbonGraph.strandsAlong_id_graphUnion,
      EmbeddedRibbonGraph.strandsAlong_id_graphUnion, hout]
  · rw [hcoup, hcoup, hc]
  · intro i
    obtain ⟨j, hj⟩ := (hcoup G₀ hd₀).subset ⟨i, rfl⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hB
    refine disjoint_left.1 (hd j) ⟨p, hp, ?_⟩ hB
    exact congrFun (congrArg Prod.snd hj) ⟨p, hp⟩

end SpaceRibbonGraph

namespace ColouredTriple

open UnrolledWeightModule

variable {X : ColouredTriple r}

/-- Pushing strands along a map injective and with injective differentials on a set is injective
over that set. -/
private lemma injOn_pushStrand {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] {F : E3 → M}
    {V : Set E3} (hinj : InjOn F V)
    (hd : ∀ x ∈ V, Injective (differential (𝓡 3) (𝓡 3) F x)) :
    InjOn (EmbeddedRibbonGraph.pushStrand (κ := UnrolledWeightModule r) (𝓡 3) F)
      {q | q.2.1.proj ∈ V} := by
  rintro ⟨k, ⟨x, v⟩, S⟩ hx ⟨k', ⟨x', v'⟩, S'⟩ hx' h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₂
  obtain rfl : x = x' := hinj hx hx' (congrArg (fun q : TangentBundle (𝓡 3) M => q.proj) h₂ :)
  obtain rfl : v = v' :=
    hd x hx (congrArg (fun q : TangentBundle (𝓡 3) M => (q.2 : E3)) h₂ :)
  obtain rfl : k = k' := h₁
  obtain rfl : S = S' := (hd x hx).image_injective h₃
  rfl

/-- A drawn point placed in space and pushed is one placed in the manifold. -/
private lemma pushStrand_placeStrand {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] {F : E3 → M} {Φ : E3 → E3} {φ : E3 → M}
    {q : UnrolledWeightModule r × E3 × E3} (h : F ∘ Φ =ᶠ[𝓝 q.2.1] φ)
    (hF : MDifferentiableAt (𝓡 3) (𝓡 3) F (Φ q.2.1))
    (hΦ : MDifferentiableAt (𝓡 3) (𝓡 3) Φ q.2.1) :
    EmbeddedRibbonGraph.pushStrand (𝓡 3) F (placeStrand Φ q) = placeStrand φ q := by
  have e : ∀ v : E3, (differential (𝓡 3) (𝓡 3) F (Φ q.2.1)
      (differential (𝓡 3) (𝓡 3) Φ q.2.1 v) : E3) = differential (𝓡 3) (𝓡 3) φ q.2.1 v := fun v =>
    ((DFunLike.congr_fun (differential_comp hF hΦ) v).symm).trans
      (DFunLike.congr_fun h.mfderiv_eq v)
  refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext h.self_of_nhds (heq_of_eq (e _))) ?_)
  show (fun v : E3 => (differential (𝓡 3) (𝓡 3) F (Φ q.2.1) v : E3)) '' _ = _
  simp only [placeStrand, image_image]
  refine image_congr fun a _ => ?_
  rw [map_smul]
  exact congrArg (a • ·) (e _)

variable {φ : E3 → X.manifold.carrier} {P W : UnrolledWeightModule r} {α : ℂ}
  {f : CouponColour (UnrolledWeightModule r) [(P, true)]
    [(highestWeightModule r α, true), (W, true)]}
  {g : CouponColour (UnrolledWeightModule r) [(highestWeightModule r α, true), (W, true)]
    [(P, true)]}
  {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) X.manifold.carrier}
  {ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- What the two coupons draw lies in the box. -/
private lemma IsModificationWith.mem_box (h : X.IsModificationWith φ f g G ω')
    {q : UnrolledWeightModule r × E3 × E3}
    (hq : q ∈ (ModifiedStrand.inserted f g).drawnStrands) : q.2.1 ∈ modificationBox := by
  obtain ⟨e, t, -, ⟨x, hx, hxe⟩, e'⟩ :=
    h.strandsAlong_box.symm.subset (mem_image_of_mem (placeStrand φ) hq)
  exact h.isModificationBox.injective
    ((congrArg (fun q => q.2.1.proj) e').trans hxe.symm) ▸ hx

/-- The squares of the two coupons lie in the box. -/
private lemma drawnCoupons_mem_box {q : CouponLabel (UnrolledWeightModule r) (CouponColour
      (UnrolledWeightModule r)) × (Icc (0 : ℝ × ℝ) 1 → E3)}
    (hq : q ∈ (ModifiedStrand.inserted f g).drawnCoupons) (p : Icc (0 : ℝ × ℝ) 1) :
    q.2 p ∈ modificationBox := by
  obtain ⟨h0, h1, h2⟩ := ModifiedStrand.drawnCoupons_inserted_mem f g hq p
  exact ⟨h0, by simp [h1], h2.1.le, h2.2.le⟩

/-- Outside the box the modified graph covers only points of the graph. -/
private lemma IsModificationWith.image_subset (h : X.IsModificationWith φ f g G ω') :
    G.image ⊆ X.graph.image ∪ φ '' modificationBox := by
  intro y hy
  refine or_iff_not_imp_right.2 fun hB => ?_
  rcases hy with hy | hy
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨e', t', ht', he, -⟩ :=
      EmbeddedRibbonGraph.curve_mem_of_strandsAlong_eq h.strandsAlong_compl ht hB
    exact .inl (mem_iUnion.2 ⟨e', t', ht', he⟩)
  · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hy
    rcases h.couponsAlong_eq.subset ⟨c, rfl⟩ with ⟨c', hc'⟩ | ⟨q, hq, hq'⟩
    · exact .inr (mem_iUnion.2 ⟨c', p, hp, congrFun (congrArg Prod.snd hc') ⟨p, hp⟩⟩)
    · exact absurd ⟨_, drawnCoupons_mem_box hq ⟨p, hp⟩,
        congrFun (congrArg Prod.snd hq') ⟨p, hp⟩⟩ hB

/-- Cores of a surgery are pushed out of a box by an isotopy that rests near the graph, which is
read with the same degrees. -/
private theorem IsReadBy.exists_pushed {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier} {G₀ : SpaceRibbonGraph r}
    {d : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hR : X.IsReadBy L ψ G₀ d) (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ)
    (hbox : X.IsModificationBox P φ) :
    ∃ (ψ' : SphereThree → X.manifold.carrier)
      (σ' : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier),
      L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ' σ' ∧ X.IsReadBy L ψ' G₀ d ∧
      (∀ i t, σ' i (t, 0) ∉ X.graph.image ∪ φ '' modificationBox) ∧
      ψ' SphereThree.northPole ∉ X.graph.image ∪ φ '' modificationBox := by
  have hcont : ∀ i, Continuous fun t : ℝ => σ i (t, 0) := fun i => continuous_iff_continuousAt.2
    fun t => ((hg.solid_localDiffeomorph i (t, 0)).contMDiffAt.continuousAt).comp
      (f := fun t : ℝ => (t, (0 : ℂ))) (by fun_prop)
  set K : Set X.manifold.carrier :=
    (⋃ i, (fun t : ℝ => σ i (t, 0)) '' Icc 0 1) ∪ {ψ SphereThree.northPole}
  have hcore : ∀ i t, σ i (t, 0) ∈ K := fun i t => .inl (mem_iUnion.2 ⟨i, by
    have hp : Periodic (fun t : ℝ => σ i (t, 0)) 1 := fun t => hg.solid_periodic i t 0
    rw [show Icc (0 : ℝ) 1 = Icc 0 (0 + 1) by rw [zero_add], hp.image_Icc one_pos 0]
    exact mem_range_self t⟩)
  have hK : IsClosed K := ((isCompact_iUnion fun i =>
    isCompact_Icc.image (hcont i)).union isCompact_singleton).isClosed
  have hFK : Disjoint X.graph.image K := disjoint_left.2 fun y hy hyK => by
    rcases hyK with hyK | hyK
    · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hyK
      exact hR.core_notMem_graph hg i t hy
    · exact hR.pole_notMem_graph hg (eq_of_mem_singleton hyK ▸ hy)
  have haxis : ∀ z ∈ Icc (0 : ℝ) 2, φ !₂[1, 0, z] ∈ X.graph.image := fun z hz => by
    obtain ⟨e, t, ht, -, hq⟩ := hbox.strandsAlong_eq.symm.subset ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact .inl (mem_iUnion.2 ⟨e, t, ht, (congrArg (fun q => q.2.1.proj) hq).symm⟩)
  have hmeet : ∀ x ∈ modificationBox, φ x ∈ X.graph.image → x 0 = 1 ∧ x 1 = 0 := by
    rintro x hx (hm | hm)
    · obtain ⟨e, t, ht, he⟩ := mem_iUnion.1 hm
      obtain ⟨_, ⟨z, -, rfl⟩, hq⟩ :=
        hbox.strandsAlong_eq.subset ⟨e, t, ht, ⟨x, hx, he.symm⟩, rfl⟩
      obtain rfl := hbox.injective ((congrArg (fun q => q.2.1.proj) hq).trans he)
      simp
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hm
      exact absurd (mem_image_of_mem φ hx) (disjoint_left.1 (hbox.disjoint_coupon c) hc)
  obtain ⟨S, hS, hS0, hSo, ⟨U, hU, hFU, hfix⟩, hoff⟩ :=
    exists_isotopy_off_modificationBox X.manifold.orientation hbox.isLocalDiffeomorphAt
      hbox.injective X.graph.isCompact_image.isClosed hK hFK haxis hmeet
  have hnot : ∀ t y, y ∉ X.graph.image → S t y ∉ X.graph.image := fun t y hy h =>
    hy ((S t).injective (hfix t _ (hFU h)) ▸ h)
  have hKoff : ∀ y ∈ K, S 1 y ∉ X.graph.image ∪ φ '' modificationBox := fun y hy h =>
    h.elim (hnot 1 y (disjoint_right.1 hFK hy))
      (disjoint_left.1 hoff (mem_image_of_mem _ hy))
  refine ⟨S 1 ∘ ψ, fun i => S 1 ∘ σ i, hg.postcomp_diffeomorph (S 1) hSo,
    ⟨hR.disjoint, hR.carried.congr fun x hx => ?_, fun i γ γ' hγ hγ' => ?_⟩,
    fun i t => hKoff _ (hcore i t), hKoff _ (.inr rfl)⟩
  · have hxU : ψ (toSphereThree x) ∈ U :=
      hFU (hR.carried.image_eq.subset ⟨x, hx, rfl⟩)
    filter_upwards [(hg.isLocalDiffeomorphAt_comp_toSphereThree
      (disjoint_right.1 hR.disjoint hx)).contMDiffAt.continuousAt.eventually
        (hU.mem_nhds hxU)] with z hz
    exact hfix 1 _ hz
  · obtain ⟨j, hj⟩ := exists_exteriorMap hg hR.disjoint hR.carried
    rw [hR.degree i γ (j.comp γ) hγ fun w => hj _]
    refine congrArg X.omega (loopHomologyClass_eq_of_homotopic ⟨{
      toFun := fun p => ⟨S p.1 (j (γ p.2)), hnot _ _ (j (γ p.2)).2⟩
      continuous_toFun := Continuous.subtype_mk (hS.comp (f := fun p : unitInterval × Circle =>
        ((p.1 : ℝ), (j (γ p.2) : X.manifold.carrier))) (by fun_prop)) _
      map_zero_left := fun w => Subtype.ext (hS0 _)
      map_one_left := fun w => Subtype.ext ?_ }⟩)
    exact (congrArg (S 1) (hj _)).trans (hγ' w).symm

/-- **A modification keeps the invariant.** The invariant of a triple is that of each of its
modifications. -/
theorem IsCGPInvariant.eq_of_isLocalModification {hG : G.numEnds = 0} {x y : ℂ}
    (hx : X.IsCGPInvariant x) (hmod : X.IsLocalModification G ω')
    (hy : IsCGPInvariant ⟨X.manifold, G, hG, ω'⟩ y) : x = y := by
  obtain ⟨φ, P, W, α, f, g, hm⟩ := isLocalModification_iff.1 hmod
  obtain ⟨-, hr, D, d, L, Ω, v, hPr, hcomp, hv, rfl⟩ := hx
  obtain ⟨hY, -, D', d', L', Ω', v', hPr', hcomp', hv', rfl⟩ := hy
  obtain ⟨num, GX, τ, ψ, σ, hτ, hg, hR, -, hval⟩ := SurgeryRibbonDiagram.exists_read hPr
  obtain ⟨num', GY, τ', ψY, σY, hτ', hgY, hRY, hproj', hval'⟩ :=
    SurgeryRibbonDiagram.exists_read hPr'
  rw [← hval Ω v hv, ← hval' Ω' v' hv']
  have hgen : ∀ i (k : ℤ), d (num i) ≠ QuotientAddGroup.mk (k : ℂ) := fun i k =>
    hcomp.2.elim (fun h => h.2 _ k) fun h => (Fin.cast h.1 (num i)).elim0
  have hgen' : ∀ i (k : ℤ), d' (num' i) ≠ QuotientAddGroup.mk (k : ℂ) := fun i k =>
    hcomp'.2.elim (fun h => h.2 _ k) fun h => (Fin.cast h.1 (num' i)).elim0
  have hP' : L'.numComponents = 0 → GY.HasProjectiveStrand := fun h0 =>
    hcomp'.2.elim (fun h => absurd (by simpa [h0] using (Fintype.card_congr num').symm) h.1)
      fun h => hproj' h.2
  -- the cores leave the box
  obtain ⟨ψ', σ', hg', hR', hcore, hpole⟩ := hR.exists_pushed hg hm.isModificationBox
  set F := ψ' ∘ toSphereThree with hFdef
  set V := L.toLink.imageᶜ
  have hVo : IsOpen V := L.toLink.isCompact_image.isClosed.isOpen_compl
  have hFi : InjOn F V := hg'.injOn_comp_toSphereThree
  have hFl : ∀ z ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F z := fun z hz =>
    hg'.isLocalDiffeomorphAt_comp_toSphereThree hz
  have hcov : X.graph.image ∪ φ '' modificationBox ⊆ F '' V := fun y hy => by
    rcases hg'.cover y with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
    · have hn : q ≠ SphereThree.northPole := fun e => hpole (e ▸ hy)
      exact ⟨ofSphereThree q, fun h => hq ⟨_, h, toSphereThree_ofSphereThree hn⟩,
        congrArg ψ' (toSphereThree_ofSphereThree hn)⟩
    · exact (hcore i t hy).elim
  obtain ⟨T₀, hn₀, hV₀, hc₀, hs₀, hk₀⟩ := EmbeddedRibbonGraph.exists_strandsAlong_eq_of_injOn
    hVo hFi hFl X.graph (subset_union_left.trans hcov)
  obtain ⟨T₁, hn₁, hV₁, hc₁, hs₁, hk₁⟩ := EmbeddedRibbonGraph.exists_strandsAlong_eq_of_injOn
    hVo hFi hFl G (hm.image_subset.trans hcov)
  let G₀ : SpaceRibbonGraph r := ⟨T₀, hn₀.trans X.isClosed⟩
  let G₁ : SpaceRibbonGraph r := ⟨T₁, hn₁.trans hG⟩
  have hd₀ : Disjoint L.toLink.image T₀.image := disjoint_right.2 fun z hz => hV₀ hz
  have hd₁ : Disjoint L.toLink.image T₁.image := disjoint_right.2 fun z hz => hV₁ hz
  -- the box in space
  obtain ⟨Φ, hΦ, hΦV, hΦF⟩ := exists_spaceChart_modificationBox hg'
    hm.isModificationBox.isLocalDiffeomorphAt hm.isModificationBox.injective
    hm.isModificationBox.isOrientationPreserving (fun i t h => hcore i t (.inr h))
    fun h => hpole (.inr h)
  set C := Φ '' modificationBox
  have hCF : F '' C = φ '' modificationBox := by
    rw [image_image]
    exact image_congr fun x hx => (hΦF x hx).self_of_nhds
  have hiff : ∀ z ∈ V, (z ∈ C ↔ F z ∈ φ '' modificationBox) := fun z hz => by
    refine ⟨fun h => hCF ▸ mem_image_of_mem F h, fun h => ?_⟩
    rw [← hCF] at h
    obtain ⟨z', ⟨x, hx, rfl⟩, e⟩ := h
    exact ⟨x, hx, hFi (hΦV x) hz e⟩
  have hcurve : ∀ {T : EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) E3}, T.image ⊆ V → ∀ e,
      ∀ t ∈ T.domain e, (T.curve e t ∈ C ↔ F (T.curve e t) ∈ φ '' modificationBox) :=
    fun hT e t ht => hiff _ (hT (.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)))
  have hinV : ∀ {T : EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) E3}, T.image ⊆ V → ∀ {U : Set E3},
      T.strandsAlong (𝓡 3) _root_.id U ⊆ {q | q.2.1.proj ∈ V} := by
    rintro T hT U _ ⟨e, t, ht, -, rfl⟩
    exact hT (.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩))
  have hpush := injOn_pushStrand (r := r) hFi fun z hz =>
    (bijective_differential (E := E3) (F := E3) (hFl z hz) (by simp)).injective
  have hplace : ∀ {A : Set (UnrolledWeightModule r × E3 × E3)},
      (∀ q ∈ A, q.2.1 ∈ modificationBox) →
      EmbeddedRibbonGraph.pushStrand (𝓡 3) F '' (placeStrand Φ '' A) = placeStrand φ '' A ∧
        placeStrand Φ '' A ⊆ {q | q.2.1.proj ∈ V} := fun {A} hA => by
    refine ⟨?_, ?_⟩
    · rw [image_image]
      exact image_congr fun q hq => pushStrand_placeStrand (hΦF _ (hA q hq))
        ((hFl _ (hΦV _)).mdifferentiableAt (by simp)) (hΦ.2.1.mdifferentiableAt (by simp))
    · rintro _ ⟨q, -, rfl⟩
      exact hΦV _
  have hseg : ∀ q ∈ {q : UnrolledWeightModule r × E3 × E3 |
      ∃ z ∈ Icc (0 : ℝ) 2, q = (P, !₂[1, 0, z], !₂[0, 0, 1])}, q.2.1 ∈ modificationBox := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨by simp, by simp, by simpa using hz⟩
  obtain ⟨hseg₁, hseg₂⟩ := hplace hseg
  obtain ⟨hins₁, hins₂⟩ := hplace fun q hq => hm.mem_box hq
  have hS₀ : T₀.strandsAlong (𝓡 3) _root_.id C = placeStrand Φ '' {q |
      ∃ z ∈ Icc (0 : ℝ) 2, q = (P, !₂[1, 0, z], !₂[0, 0, 1])} :=
    (hpush.image_eq_image_iff (hinV hV₀) hseg₂).1 <| by
      rw [EmbeddedRibbonGraph.image_pushStrand_strandsAlong hs₀ (hcurve hV₀), hseg₁,
        hm.isModificationBox.strandsAlong_eq]
  have hS₁ : T₁.strandsAlong (𝓡 3) _root_.id C =
      placeStrand Φ '' (ModifiedStrand.inserted f g).drawnStrands :=
    (hpush.image_eq_image_iff (hinV hV₁) hins₂).1 <| by
      rw [EmbeddedRibbonGraph.image_pushStrand_strandsAlong hs₁ (hcurve hV₁), hins₁,
        hm.strandsAlong_box]
      rfl
  have hout : T₁.strandsAlong (𝓡 3) _root_.id Cᶜ = T₀.strandsAlong (𝓡 3) _root_.id Cᶜ :=
    (hpush.image_eq_image_iff (hinV hV₁) (hinV hV₀)).1 <| by
      rw [EmbeddedRibbonGraph.image_pushStrand_strandsAlong (W := (φ '' modificationBox)ᶜ) hs₁
          fun e t ht => not_congr (hcurve hV₁ e t ht),
        EmbeddedRibbonGraph.image_pushStrand_strandsAlong (W := (φ '' modificationBox)ᶜ) hs₀
          fun e t ht => not_congr (hcurve hV₀ e t ht)]
      exact hm.strandsAlong_compl
  have hcp : InjOn (fun c : CouponLabel (UnrolledWeightModule r) (CouponColour
      (UnrolledWeightModule r)) × (Icc (0 : ℝ × ℝ) 1 → E3) => (c.1, F ∘ c.2))
      {c | ∀ p, c.2 p ∈ V} := fun a ha b hb h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext h1 (funext fun p => hFi (ha p) (hb p) (congrFun h2 p))
  have hcpV : ∀ {T : EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) E3}, T.image ⊆ V →
      T.couponsAlong _root_.id ⊆ {c | ∀ p, c.2 p ∈ V} := by
    rintro T hT _ ⟨c, rfl⟩ p
    exact hT (.inr (mem_iUnion.2 ⟨c, p, p.2, rfl⟩))
  have hk : T₁.couponsAlong _root_.id = T₀.couponsAlong _root_.id ∪
      (fun q => (q.1, Φ ∘ q.2)) '' (ModifiedStrand.inserted f g).drawnCoupons := by
    refine (hcp.image_eq_image_iff (hcpV hV₁) (union_subset (hcpV hV₀) ?_)).1 ?_
    · rintro _ ⟨q, -, rfl⟩ p
      exact hΦV _
    · rw [image_union, ← EmbeddedRibbonGraph.couponsAlong_comp,
        ← EmbeddedRibbonGraph.couponsAlong_comp, image_image, comp_id, hk₀, hk₁, hm.couponsAlong_eq]
      refine congrArg _ (image_congr fun q hq => Prod.ext rfl (funext fun p => ?_))
      exact ((hΦF _ (drawnCoupons_mem_box hq p)).self_of_nhds).symm
  have hd : ∀ c, Disjoint (T₀.coupon c '' Icc 0 1) C := fun c => by
    obtain ⟨c', hc'⟩ := hk₀.subset ⟨c, rfl⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hC
    refine disjoint_left.1 (hm.isModificationBox.disjoint_coupon c')
      ⟨p, hp, congrFun (congrArg Prod.snd hc') ⟨p, hp⟩⟩ ?_
    exact (hiff _ (hV₀ (.inr (mem_iUnion.2 ⟨c, p, hp, rfl⟩)))).1 hC
  -- the values
  have hL : ∀ {T : Set E3}, Disjoint L.toLink.image T → Disjoint L.toFramedLink.image T :=
    fun h => by rwa [L.toFramedLink_image_eq]
  have hv₁ : GX.valueWithLoops L.toFramedLink (Ω ∘ num) =
      G₁.valueWithLoops L.toFramedLink (Ω ∘ num) :=
    (SpaceRibbonGraph.valueWithLoops_eq_of_isCarriedBy_id (G₁ := G₀)
        (hg'.isCarriedBy_id hR'.disjoint hd₀ hR'.carried hc₀) (hL hR'.disjoint) (hL hd₀) _).trans
      (SpaceRibbonGraph.valueWithLoops_eq_of_strandModified hΦ
        (fun p => by rw [L.toFramedLink_image_eq]; exact hΦV p)
        hm.isModificationBox.projective hm.comp_eq_id hS₀ hS₁ hout hk hd (hL hd₀) (hL hd₁) _)
  obtain ⟨d₁, hR₁⟩ := exists_isReadBy (X := ⟨X.manifold, G, hG, ω'⟩) (G := G₁) hg' hd₁ hc₁
  have hC : IsClosed C := (isCompact_modificationBox.image hΦ.2.1.continuous).isClosed
  obtain rfl : d₁ = d ∘ num := hR'.degree_eq_of_agreesOutside hg' hR₁ hm.agreesOutside hC
    (disjoint_right.2 fun _ ⟨p, _, hp⟩ => hp ▸ hΦV p) hCF hm.image_subset
  have hP₁ : G₁.HasProjectiveStrand := by
    obtain ⟨e, t, -, -, hq⟩ := hS₁.symm.subset (mem_image_of_mem (placeStrand Φ)
      ((ModifiedStrand.drawnStrands_inserted_end f g (.inl rfl) _).2 rfl).1)
    refine ⟨e, ?_⟩
    rw [← show P = G₁.1.strandColour e from congrArg Prod.fst hq]
    exact hm.isModificationBox.projective
  rw [hv₁]
  exact normalizedValue_eq_of_isReadBy (X := ⟨X.manifold, G, hG, ω'⟩) hr hY hτ hg' hR₁ hτ' hgY hRY
    hgen hgen' (fun _ => hP₁) hP' (Ω := Ω ∘ num) (Ω' := Ω' ∘ num')
    (fun i => hv.1 (num i)) (fun i => hv'.1 (num' i))

end ColouredTriple

end Canon

end
