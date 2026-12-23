import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Shrink
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Transfer
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SlabPictures
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.CubeVariation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PlanarClass
import Canon.Other.Proofs.Lemmas.Topology.CollapsedBall
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Variations of a planar cobordism in a cube

Let a decorated cobordism lie planar in a round region, with its coupons in a cube of a chart
that lies in the closed upper half, its base points strictly below. A second cobordism with the same
picture off the cube is a variation
of it there when it has the same collars and weight and its class vanishes on paths between base
points in the lower half: off the cube both classes give the meridians the degrees of the colours,
and the region less the cube is simply connected.

## Main results

* `Canon.DecoratedCobordism.IsPlanarIn.isVariation_of_picture`
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism.IsPlanarIn

open Skein (RibbonPicture IsPositiveEmbedding closedBox)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} {M M' : DecoratedCobordism S T}
  {R : RoundRegion} {ι : M.Carrier → E3}

/-- A positive chart of space goes openly into the open region. -/
private lemma isOpenEmbedding_comp_chart (hι : M.IsPlanarIn R.closed ι) {φ : E3 → M.Carrier}
    (hφ : IsPositiveEmbedding M.bordism.orientation φ) :
    IsOpenEmbedding (ι ∘ φ) ∧ range (ι ∘ φ) ⊆ R.inner := by
  have hb := IsCubeFamily.notMem_boundary hφ
  refine ⟨.of_continuous_injective_isOpenMap (hι.1.continuous.comp hφ.1.continuous)
    (hι.2.1.comp hφ.1.injective) fun U hU ↦ isOpen_iff_mem_nhds.2 ?_,
    range_subset_iff.2 fun z ↦ hι.mem_inner (hb z)⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨Φ, hzΦ, hΦ⟩ := hι.isLocalDiffeomorphAt
    ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 (hb z))
  refine Filter.mem_of_superset (x := Φ '' (Φ.source ∩ φ '' U)) ?_ ?_
  · refine (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter (hφ.1.isOpenMap _ hU)) inter_subset_left).mem_nhds ?_
    exact ⟨φ z, ⟨hzΦ, mem_image_of_mem φ hz⟩, (hΦ hzΦ).symm⟩
  · rintro _ ⟨y, ⟨hy, w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, hΦ hy⟩

/-- The open region less the cube of a chart is simply connected. -/
private lemma isSimplyConnected_inner_diff_cube (R : RoundRegion) {χ : E3 → E3}
    (hχ : IsOpenEmbedding χ) (hi : range χ ⊆ R.inner) :
    IsSimplyConnected (R.inner \ χ '' closedBox) := by
  have hc : IsCompact (closedBox : Set E3) := Skein.RibbonTangle.isCompact_closedBox
  have hconv : Convex ℝ (closedBox : Set E3) := fun a ha b hb p q hp hq hpq k ↦ by
    show |p * a k + q * b k| ≤ 1
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
    nlinarith [mul_le_mul_of_nonneg_left (ha k) hp, mul_le_mul_of_nonneg_left (hb k) hq]
  have h0 : (closedBox : Set E3) ∈ 𝓝 0 := Filter.mem_of_superset
    (closedBall_mem_nhds _ one_pos)
    fun z hz k ↦ (PiLp.norm_apply_le z k).trans (mem_closedBall_zero_iff.1 hz)
  let e := gaugeRescaleHomeomorph closedBox (closedBall (0 : E3) 1) hconv h0
    (NormedSpace.isVonNBounded_of_isBounded ℝ hc.isBounded) (convex_closedBall _ _)
    (closedBall_mem_nhds _ one_pos) (NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_closedBall)
  have hbox : e '' closedBox = closedBall 0 1 := by
    have := image_gaugeRescaleHomeomorph_closure hconv h0
      (NormedSpace.isVonNBounded_of_isBounded ℝ hc.isBounded) (convex_closedBall _ _)
      (closedBall_mem_nhds _ one_pos)
      (NormedSpace.isVonNBounded_of_isBounded ℝ (isBounded_closedBall (x := (0 : E3)) (r := 1)))
    rwa [hc.isClosed.closure_eq, isClosed_closedBall.closure_eq] at this
  have he0 : e.symm 0 = 0 := e.symm_apply_eq.2 (gaugeRescale_zero _ _).symm
  obtain ⟨h⟩ := exists_homeomorph_sdiff_image_closedBall (hχ.comp e.symm.isOpenEmbedding)
    ((range_comp_subset_range _ _).trans hi)
  rw [← hbox, image_comp, ← image_comp e.symm e] at h
  rw [show e.symm ∘ e = id from funext e.symm_apply_apply, image_id, comp_apply, he0] at h
  have : SimplyConnectedSpace ↥(R.inner \ {χ 0}) :=
    (R.isSimplyConnected_inner_diff (finite_singleton _)
      (singleton_subset_iff.2 (hi (mem_range_self 0)))).simplyConnectedSpace
  exact h.toHomotopyEquiv.simplyConnectedSpace

variable (hι : M.IsPlanarIn R.closed ι)
  (hb : ∀ x ∈ (collarModel 2).boundary M.Carrier, ι x ∉ R.inner)
  (h0 : R.centre 2 = 0) (hh : ∀ i, R.holeCentre i 2 = 0)
  (hbase : ∀ p ∈ M.basePoints, ι p 2 < 0)
  (hcol : ∀ e g g', UnrolledWeightModule.weightDegree g (M.graph.strandColour e) →
    UnrolledWeightModule.weightDegree g' (M.graph.strandColour e) → g = g')
include hι hb h0 hh hbase hcol

/-- A cobordism with the collars, the weight and, off a cube in the upper half that holds the
coupons, the picture of a planar one is a variation of it in the cube, if its class vanishes on
paths between base points in the lower half. -/
theorem isVariation_of_picture {ψ : M'.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M.Carrier}
    (hψ : IsOrientationPreserving M'.bordism.orientation M.bordism.orientation ψ)
    (hw : M'.weight = M.weight) (hin : ∀ p, ψ (M'.bordism.inCollar p) = M.bordism.inCollar p)
    (hout : ∀ p, ψ (M'.bordism.outCollar p) = M.bordism.outCollar p) {φ : E3 → M.Carrier}
    (hφ : IsPositiveEmbedding M.bordism.orientation φ) (hz : ∀ w ∈ closedBox, 0 ≤ ι (φ w) 2)
    (hpic : ((RibbonPicture.ofGraph M'.graph).map ψ : RibbonPicture _ _ (collarModel 2) M.Carrier
      ).restrict (φ '' closedBox)ᶜ = (RibbonPicture.ofGraph M.graph).restrict (φ '' closedBox)ᶜ)
    (hcoup : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, M.graph.coupon c p ∈ φ '' closedBox)
    (hl' : ∀ (p q : M'.Complement) (γ : Path p q) (hp : p.1 ∈ M'.basePoints)
      (hq : q.1 ∈ M'.basePoints), (∀ t, ι (ψ (γ t).1) 2 ≤ 0) →
        RelativeCohomologyOne.pathValue γ hp hq M'.omega = 0) :
    M.IsVariation M' ψ (φ '' closedBox) := by
  set K := φ '' closedBox
  set G := M.graph.image ∪ K
  have hKc : IsCompact K := Skein.RibbonTangle.isCompact_closedBox.image hφ.1.continuous
  obtain ⟨hχ, hχi⟩ := isOpenEmbedding_comp_chart hι hφ
  -- the two restrictions
  let j : C(↥Gᶜ, M.Complement) := ContinuousMap.inclusion (compl_subset_compl.2 subset_union_left)
  let f : C(↥Gᶜ, M'.Complement) :=
    ⟨fun p ↦ ⟨ψ.symm p.1, fun h ↦ p.2 (.inl (by
        have := (mem_image_iff_of_picture hpic
          (p := ψ.symm p.1) (by rw [ψ.apply_symm_apply]; exact fun h' ↦ p.2 (.inr h'))).2 h
        rwa [ψ.apply_symm_apply] at this))⟩,
      (ψ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hjb : MapsTo j (Subtype.val ⁻¹' M.basePoints) (Subtype.val ⁻¹' M.basePoints) := fun _ h ↦ h
  have hfb : MapsTo f (Subtype.val ⁻¹' M.basePoints) (Subtype.val ⁻¹' M'.basePoints) := by
    rintro p (⟨x, hx, hp⟩ | ⟨y, hy, hp⟩)
    · exact .inl ⟨x, hx, ψ.injective ((hin (x, 0)).trans
        (hp.trans (ψ.apply_symm_apply p.1).symm))⟩
    · exact .inr ⟨y, hy, ψ.injective ((hout (y, 0)).trans
        (hp.trans (ψ.apply_symm_apply p.1).symm))⟩
  refine ⟨hψ, hw, hin, hout, hpic, f, hfb, j, hjb, fun p ↦ ψ.apply_symm_apply p.1, fun _ ↦ rfl,
    ?_⟩
  -- on first homology
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, M.graph.map hι.1 hι.2.1 hι.2.2.1 = T₀ := ⟨_, rfl⟩
  set Ω := R.inner \ ι '' K
  have hT₀i : T₀.image = ι '' M.graph.image := hT₀ ▸ M.graph.image_map _ _ _
  have himg : ι '' G ∪ R.innerᶜ = T₀.image ∪ Ωᶜ := by
    rw [hT₀i, show ι '' G = ι '' M.graph.image ∪ ι '' K from image_union _ _ _,
      show Ωᶜ = (R.inner \ ι '' K)ᶜ from rfl, compl_sdiff, union_assoc]
  have hΩ : IsOpen Ω := R.isOpen_inner.sdiff (hKc.image hι.1.continuous).isClosed
  have hsd : IsSimplyConnected (Ω \ T₀.couponImage) := by
    have hd : Disjoint Ω T₀.couponImage := by
      subst hT₀
      refine disjoint_left.2 fun x hx hx' ↦ ?_
      obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hx'
      exact hx.2 ⟨_, hcoup c p hp, rfl⟩
    rw [sdiff_eq_left.2 hd]
    simpa only [Ω, K, ← image_comp] using isSimplyConnected_inner_diff_cube R hχ hχi
  have hpc : PathConnectedSpace ↥(ι '' G ∪ R.innerᶜ)ᶜ := isPathConnected_iff_pathConnectedSpace.1
    (himg ▸ T₀.isPathConnected_compl_image_union_of_isSimplyConnected hΩ hsd)
  obtain ⟨g, hg⟩ := hι.exists_backComplement G
  have key : (RelativeCohomologyOne.toHomologyHom
        (RelativeCohomologyOne.map f hfb M'.omega)).comp (singularHomologyMap 1 g) =
      (RelativeCohomologyOne.toHomologyHom
        (RelativeCohomologyOne.map j hjb M.omega)).comp (singularHomologyMap 1 g) := by
    have hext : ∀ L, L = T₀.image ∪ Ωᶜ →
        ∀ χ χ' : singularHomology 1 ↥Lᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
        (∀ e (γ : C(Circle, ↥Lᶜ)), IsMeridianLoop (standardOrientation 3) L (T₀.curve e)
          {u | u ∈ T₀.domain e ∧ T₀.curve e u ∈ Ω} γ →
          χ (loopHomologyClass γ) = χ' (loopHomologyClass γ)) → χ = χ' := by
      rintro L rfl χ χ' h
      refine T₀.hom_ext_meridians_of_isSimplyConnected hΩ hsd ?_ h
      subst hT₀
      intro i b e he hm
      refine hb (M.graph.edge i ((b : ℕ) : ℝ)).proj ?_ hm.1
      exact M.free_mem_boundary he
    refine hext _ himg _ _ fun e γ hγ ↦ ?_
    subst hT₀
    change M.graph.Strand at e
    set D : Set ℝ := {u | u ∈ M.graph.domain e ∧ ι (M.graph.curve e u) ∈ Ω}
    have hγ₀ : IsMeridianLoop (standardOrientation 3) (ι '' G ∪ R.innerᶜ)
        (fun u ↦ ι (M.graph.curve e u)) D γ := by
      obtain ⟨χ, h1, h2, h3, h4, ⟨s, hs, hsc, hsa⟩, h5⟩ := hγ
      refine ⟨χ, h1, h2, h3, h4, ⟨s, hs, hsc, fun u ↦ ?_⟩, h5⟩
      obtain ⟨⟨hu, hm⟩, hu'⟩ := hsa u
      rcases e with i | i
      exacts [⟨⟨hu, hm⟩, hu'⟩, ⟨⟨hu, hm⟩, hu'⟩]
    have hγM := hι.isMeridianLoop_back hb e (D := D) (fun _ h ↦ h.1) rfl g hg hγ₀
    simp only [AddMonoidHom.comp_apply, RelativeCohomologyOne.toHomologyHom_map,
      singularHomologyMap_loopHomologyClass]
    -- the value in the planar cobordism
    have h₁ : UnrolledWeightModule.weightDegree (RelativeCohomologyOne.toHomologyHom M.omega
        (loopHomologyClass (j.comp (g.comp γ)))) (M.graph.strandColour e) := by
      refine M.omega_meridian e _ ?_
      obtain ⟨χ, h1, h2, h3, h4, ⟨s, hs, hsc, hsa⟩, h5⟩ := hγM.restrict subset_union_left
        (fun u hu ↦ .inl (mem_iUnion.2 ⟨e, u, hu.1, rfl⟩)) j fun _ ↦ rfl
      exact ⟨χ, h1, h2, h3, h4, ⟨s, hs, hsc, fun u ↦ ⟨(hsa u).1.1, (hsa u).2⟩⟩, h5⟩
    -- the value in the other, along the strand that covers this one
    let T' := M'.graph.map ψ.contMDiff ψ.injective
      fun x ↦ (ψ.mfderivToContinuousLinearEquiv (by simp) x).injective
    have hcov : ∀ u ∈ D, ∃ (e' : T'.Strand) (t' : ℝ), t' ∈ T'.domain e' ∧
        T'.curve e' t' = M.graph.curve e u ∧ T'.strandColour e' = M.graph.strandColour e ∧
        ∃ a : ℝ, 0 < a ∧ (M.graph.velocity e u : EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 1)) = a • T'.velocity e' t' := by
      intro u hu
      obtain ⟨⟨p', ⟨e', t', ht', a, ha, rfl⟩, hp⟩, -⟩ :=
        (congrArg RibbonPicture.ribbons hpic).symm.subset
        (show ((M.graph.band e u, ⟨M.graph.curve e u, (1 : ℝ) • M.graph.velocity e u⟩,
          M.graph.strandColour e) : Skein.RibbonPoint _ (collarModel 2) M.Carrier) ∈
            ((RibbonPicture.ofGraph M.graph).restrict Kᶜ).ribbons from
          ⟨⟨e, u, hu.1, 1, one_pos, rfl⟩, fun hk ↦ hu.2.2 (mem_image_of_mem ι hk)⟩)
      obtain ⟨hp1, hp2⟩ := Prod.mk.inj hp
      obtain ⟨hp2, hp3⟩ := Prod.mk.inj hp2
      have ht : t' ∈ T'.domain e' := by rcases e' with i | i <;> exact ht'
      have hcur : T'.curve e' t' = M.graph.curve e u :=
        (M'.graph.curve_map _ _ _ e' t').trans (congrArg Bundle.TotalSpace.proj hp2 :)
      refine ⟨e', t', ht, hcur, ?_, a, ha, ?_⟩
      · rcases e' with i | i <;> exact hp3
      · refine Eq.trans ?_ (congrArg (a • ·) (M'.graph.velocity_map ψ.contMDiff ψ.injective
          (fun x ↦ (ψ.mfderivToContinuousLinearEquiv (by simp) x).injective) e' ht').symm)
        refine Eq.trans ?_ (map_smul (differential (collarModel 2) (collarModel 2) ψ _) a _)
        exact ((congrArg (fun q : TangentBundle (collarModel 2) M.Carrier ↦
          (q.2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) hp2).trans
            (one_smul ℝ _)).symm
    obtain ⟨e', hc, he'⟩ := IsMeridianLoop.exists_strand_covering (G := M.graph) (T := T')
      (fun _ h ↦ h.1) hcov hγM
    have hsub : T'.image ⊆ G := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := (M'.graph.image_map _ _ _).le hy
      by_cases hk : ψ x ∈ K
      exacts [.inr hk, .inl ((mem_image_iff_of_picture hpic hk).2 hx)]
    have h₂ : UnrolledWeightModule.weightDegree (RelativeCohomologyOne.toHomologyHom M'.omega
        (loopHomologyClass (f.comp (g.comp γ)))) (M.graph.strandColour e) := by
      have hcol' : M'.graph.strandColour e' = M.graph.strandColour e := by
        rcases e' with i | i <;> exact hc
      rw [← hcol']
      refine M'.omega_meridian e' _ ((he'.restrict hsub
        (fun u hu ↦ .inl (mem_iUnion.2 ⟨e', u, hu, rfl⟩))
        (ContinuousMap.inclusion (compl_subset_compl.2 hsub)) fun _ ↦ rfl).map_isLocalDiffeomorph
          ψ.symm.isLocalDiffeomorph ψ.symm.injective hψ.symm_diffeomorph (fun x ↦ ?_)
          strictMono_id continuous_id (fun u hu ↦ ?_) (fun u _ ↦ ?_) fun _ ↦ rfl)
      · refine Iff.trans ?_ (Set.ext_iff.1 (M'.graph.image_map ψ.contMDiff ψ.injective
          fun x ↦ (ψ.mfderivToContinuousLinearEquiv (by simp) x).injective) x).symm
        exact ⟨fun h ↦ ⟨_, h, ψ.apply_symm_apply x⟩,
          fun ⟨y, hy, he⟩ ↦ he ▸ (ψ.symm_apply_apply y).symm ▸ hy⟩
      · rcases e' with i | i <;> exact hu
      · exact (congrArg ψ.symm (M'.graph.curve_map _ _ _ e' u)).trans (ψ.symm_apply_apply _)
    exact hcol e _ _ h₂ h₁
  have hhom : RelativeCohomologyOne.toHomologyHom (RelativeCohomologyOne.map f hfb M'.omega) =
      RelativeCohomologyOne.toHomologyHom (RelativeCohomologyOne.map j hjb M.omega) :=
    AddMonoidHom.ext fun z ↦ by
      obtain ⟨w, rfl⟩ := hι.surjective_backComplement
        (M.graph.isCompact_image.union hKc) g hg z
      exact DFunLike.congr_fun key w
  -- on paths between base points
  refine sub_eq_zero.1 (RelativeCohomologyOne.eq_zero_of_joined _
    (by rw [map_sub, hhom, sub_self]) fun p hp q hq _ ↦ ?_)
  obtain ⟨back, hback⟩ := hι.exists_back
  obtain ⟨-, hinj, -, -, hrange, himage, -, hzero⟩ := hι
  obtain ⟨P, hP⟩ := (R.isPathConnected_lowerOpenHalf h0 hh).joinedIn (ι p.1)
    ⟨hrange.le ⟨_, rfl⟩, hbase _ hp⟩ (ι q.1) ⟨hrange.le ⟨_, rfl⟩, hbase _ hq⟩
  let γ : Path p q :=
    { toFun := fun t ↦ ⟨back ⟨P t, (hP t).1⟩, fun hx ↦ not_lt.2 (by
        rcases hx with hx | ⟨w, hw, hx⟩
        · exact (himage _ hx).2.le
        · exact hx ▸ hz w hw) ((congrArg (fun v : E3 ↦ v 2) (hback ⟨P t, (hP t).1⟩)).trans_lt
            (hP t).2)⟩
      continuous_toFun := (back.continuous.comp (P.continuous.subtype_mk _)).subtype_mk _
      source' := Subtype.ext (hinj ((hback _).trans P.source))
      target' := Subtype.ext (hinj ((hback _).trans P.target)) }
  have hlow : ∀ t, ι (γ t).1 2 ≤ 0 := fun t ↦
    (congrArg (fun v : E3 ↦ v 2) (hback ⟨P t, (hP t).1⟩)).trans_le (hP t).2.le
  refine ⟨γ, ?_⟩
  rw [map_sub, RelativeCohomologyOne.pathValue_map, RelativeCohomologyOne.pathValue_map,
    hl' _ _ _ _ _ fun t ↦ ?_, hzero _ _ _ _ _ fun t ↦ ?_, sub_self]
  · exact hlow t
  · show ι (ψ (ψ.symm (γ t).1)) 2 ≤ 0
    rw [ψ.apply_symm_apply]
    exact hlow t

end Canon.DecoratedCobordism.IsPlanarIn

end
