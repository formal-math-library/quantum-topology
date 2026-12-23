import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.GluingInclusions
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedCollar
import Canon.Other.Proofs.TQFT.NonSemisimple.CobordismCategory

/-!
# Decorated cobordisms glued along their collars

The strict form of a composite in which the manifold is that of the two bordisms glued along their
collars, the outer collars being kept. It is a composite, and its outer collars are adapted when
those of the halves are, so that it can be glued again.

## Main definitions

* `Canon.DecoratedCobordism.IsCollarGluing`.

## Main results

* `Canon.DecoratedCobordism.IsCollarGluing.isGluing`;
* `Canon.DecoratedCobordism.IsCollarGluing.hasAdaptedInCollar`, `hasAdaptedCollar`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

namespace Bordism

open Canon.Manifold

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {X X' X'' Y Y'' : ClosedOrientedManifold 2} {B : Bordism X Y} {B' : Bordism X' Y}
  {B'' : Bordism X'' Y''} {G : EmbeddedRibbonGraph κ Coupon (collarModel 2) B.carrier}
  {G' : EmbeddedRibbonGraph κ Coupon (collarModel 2) B'.carrier}
  {G'' : EmbeddedRibbonGraph κ Coupon (collarModel 2) B''.carrier} {P : EndPoints κ Y}

/-- Let a bordism with its graph be made of two parts, the second away from the outgoing collar,
the first with this collar as its own. If the collar is adapted in the first part, so it is in the
whole. -/
theorem HasAdaptedEnds.of_part (h : B'.HasAdaptedEnds G' P) (hG : B.HasGraphEnds G P)
    {j : B'.carrier → B.carrier} (hj : ContMDiff (collarModel 2) (collarModel 2) ∞ j)
    (hi : Injective j) (hc : ∀ q, B.outCollar q = j (B'.outCollar q))
    {k : B''.carrier → B.carrier} (hne : ∀ q m, B.outCollar q ≠ k m)
    (himg : G.image = j '' G'.image ∪ k '' G''.image)
    (hcoup : G.couponsAlong id = G'.couponsAlong j ∪ G''.couponsAlong k)
    (hstr : G.strandsAlong (collarModel 2) id univ =
      G'.strandsAlong (collarModel 2) j univ ∪ G''.strandsAlong (collarModel 2) k univ) :
    B.HasAdaptedEnds G P := by
  have hid : ∀ (m : B.carrier) (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
      (differential (collarModel 2) (collarModel 2) id m v :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = v := fun m v ↦ by
    rw [differential, mfderiv_id]
    rfl
  have hdiff : ∀ q v, differential (collarModel 2) (collarModel 2) B.outCollar q v =
      differential (collarModel 2) (collarModel 2) j (B'.outCollar q)
        (differential (collarModel 2) (collarModel 2) B'.outCollar q v) := fun q v ↦ by
    rw [show B.outCollar = j ∘ B'.outCollar from funext hc,
      differential_comp (hj.mdifferentiableAt (by simp))
        ((B'.isLocalDiffeomorph_outCollar q).mdifferentiableAt (by simp))]
    rfl
  -- what a strand in the collar covers in the first part
  have hmem : ∀ e, ∀ t ∈ G.domain e, ∀ q, G.curve e t = B.outCollar q →
      ∃ e' : G'.Strand, ∃ t' ∈ G'.domain e', G'.curve e' t' = B'.outCollar q ∧
        G.strandColour e = G'.strandColour e' ∧
        ((G.band e t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          differential (collarModel 2) (collarModel 2) j (G'.curve e' t') (G'.band e' t').2 ∧
        ∃ a : ℝ, 0 < a ∧ G.velocity e t =
          a • differential (collarModel 2) (collarModel 2) j (G'.curve e' t')
            (G'.velocity e' t') := fun e t ht q hq ↦ by
    obtain ⟨⟨e', t', ht', -, h'⟩⟩ | ⟨e', t', -, -, h'⟩ :=
      hstr.subset ⟨e, t, ht, mem_univ _, rfl⟩
    · simp only [Prod.mk.injEq, hid] at h'
      obtain ⟨hk', hpv, hr⟩ := h'
      have hp := congrArg Bundle.TotalSpace.proj hpv
      refine ⟨e', t', ht', hi (hp.symm.trans (hq.trans (hc q))), hk', (hid _ _).symm.trans
        (congrArg (fun x : TangentBundle (collarModel 2) B.carrier ↦
          (x.2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) hpv), ?_⟩
      obtain ⟨a, ha, e⟩ := hr.subset ⟨1, mem_Ioi.2 one_pos, one_smul ℝ _⟩
      exact ⟨a, ha, e.symm⟩
    · exact absurd (hq.symm.trans (congrArg (fun x ↦ x.2.1.proj) h')) (hne q _)
  have hlines : ∀ e, ∀ t ∈ G.domain e, G.curve e t ∈ range B.outCollar →
      ∃ i z, ∃ w : EuclideanSpace ℝ (Fin 1),
        G.curve e t = B.outCollar (P.point i, z) ∧ G.strandColour e = P.colour i ∧
        G.velocity e t = differential (collarModel 2) (collarModel 2) B.outCollar
          (P.point i, z) ((0 : EuclideanSpace ℝ (Fin 2)), w) ∧
        0 < (if P.starts i then (1 : ℝ) else -1) * w 0 := by
    rintro e t ht ⟨q, hq⟩
    obtain ⟨e', t', ht', hq', hk', -, a, ha, hv⟩ := hmem e t ht q hq.symm
    obtain ⟨i, z, w, hiz, hk'', hv', hw⟩ := h.strand e' t' ht' ⟨q, hq'.symm⟩
    obtain rfl : q = (P.point i, z) :=
      B'.isOpenEmbedding_outCollar.injective (hq'.symm.trans hiz)
    refine ⟨i, z, a • w, hq.symm, hk'.trans hk'', ?_, ?_⟩
    · rw [hv, hq']
      refine (congrArg (a • ·) (congrArg (differential (collarModel 2) (collarModel 2) j _)
        hv')).trans ?_
      rw [show ((0 : EuclideanSpace ℝ (Fin 2)), a • w) =
        a • ((0 : EuclideanSpace ℝ (Fin 2)), w) from by rw [Prod.smul_mk, smul_zero]]
      refine Eq.trans ?_ ((differential (collarModel 2) (collarModel 2) B.outCollar
        (P.point i, z)).map_smul a _).symm
      rw [hdiff]
    · show 0 < _ * (a * w 0)
      rw [mul_left_comm]
      exact mul_pos ha hw
  refine
    { isOpenEmbedding := B.isOpenEmbedding_outCollar
      isLocalDiffeomorph := B.isLocalDiffeomorph_outCollar
      isOrientationReversing := B.isOrientationReversing_outCollar
      face := fun _ ↦ rfl
      range_subset := subset_rfl
      line_mem := fun i z ↦ ?_
      coupon_notMem := fun c p hp ⟨q, hq⟩ ↦ ?_
      loop_notMem := fun l t ht ↦ ?_
      strand := hlines
      framing := fun e t ht i z hiz ↦ ?_ }
  · rw [himg, hc]
    exact Or.inl ⟨_, h.line_mem i z, rfl⟩
  · rcases hcoup.subset ⟨c, rfl⟩ with ⟨c', e⟩ | ⟨c', e⟩
    · have e' : j (G'.coupon c' p) = B.outCollar q :=
        (congrFun (congrArg Prod.snd e) ⟨p, hp⟩).trans hq.symm
      exact h.coupon_notMem c' p hp ⟨q, (hi (e'.trans (hc q))).symm⟩
    · exact hne q _ (hq.trans (congrFun (congrArg Prod.snd e) ⟨p, hp⟩).symm)
  · obtain ⟨i, z, -, hiz, -⟩ := hlines (Sum.inl l) t trivial ht
    let line : EuclideanHalfSpace 1 → B.carrier := fun z ↦ B.outCollar (P.point i, z)
    let L : Set B.carrier := ⋃ i, G.curve (Sum.inl i) '' univ
    let E : Set B.carrier := ⋃ i, G.curve (Sum.inr i) '' Icc 0 1
    have hL : IsClosed L := isClosed_iUnion_of_finite fun i ↦ by
      refine IsCompact.isClosed ?_
      show IsCompact ((fun s => (G.loop i s).proj) '' univ)
      rw [image_univ, ← Periodic.image_Icc (fun s => congrArg (fun q => q.proj)
        (G.isFramedLinkBand.periodic i s)) one_pos 0]
      exact isCompact_Icc.image (G.isFramedLinkBand.contMDiff_proj i).continuous
    have hE : IsClosed E := isClosed_iUnion_of_finite fun i ↦
      (isCompact_Icc.image_of_continuousOn
        ((Bundle.contMDiff_proj (IB := collarModel 2)
          (TangentSpace (collarModel 2) : B.carrier → Type _)).comp_contMDiffOn
            (G.smooth_edge i)).continuousOn).isClosed
    have hdisj : ∀ x, x ∈ L → x ∈ E → False := fun x hx hx' ↦ by
      obtain ⟨a, s, -, hs⟩ := mem_iUnion.1 hx
      obtain ⟨b, u, hu, hu'⟩ := mem_iUnion.1 hx'
      exact G.loop_ne_edge a b s u hu (hs.trans hu'.symm)
    have hsub : range line ⊆ L ∪ E := by
      rintro _ ⟨z, rfl⟩
      have hm : line z ∈ G.image := by
        rw [himg, show line z = _ from hc _]
        exact Or.inl ⟨_, h.line_mem i z, rfl⟩
      rcases hm with hm | hm
      · obtain ⟨i | i, s, hs, hs'⟩ := mem_iUnion.1 hm
        · exact Or.inl (mem_iUnion.2 ⟨i, s, hs, hs'⟩)
        · exact Or.inr (mem_iUnion.2 ⟨i, s, hs, hs'⟩)
      · obtain ⟨c, p, hp, hcp⟩ := mem_iUnion.1 hm
        rcases hcoup.subset ⟨c, rfl⟩ with ⟨c', e⟩ | ⟨c', e⟩
        · have e' : j (G'.coupon c' p) = B.outCollar (P.point i, z) :=
            (congrFun (congrArg Prod.snd e) ⟨p, hp⟩).trans hcp
          exact absurd ⟨_, (hi (e'.trans (hc _))).symm⟩ (h.coupon_notMem c' p hp)
        · exact absurd (hcp.symm.trans (congrFun (congrArg Prod.snd e) ⟨p, hp⟩).symm) (hne _ _)
    have hline : Continuous line := B.isOpenEmbedding_outCollar.continuous.comp
      (continuous_const.prodMk continuous_id)
    have hface : line 0 ∈ E := by
      obtain ⟨e, b, f, -, -, hp, -⟩ := hG.marked i
      exact mem_iUnion.2 ⟨e, _, ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩, hp⟩
    have hz : line z ∈ L := mem_iUnion.2 ⟨l, t, trivial, hiz⟩
    obtain ⟨x, -, hxL, hxE⟩ := isPreconnected_closed_iff.1
      (isPreconnected_range hline) L E hL hE hsub ⟨_, ⟨z, rfl⟩, hz⟩ ⟨_, ⟨0, rfl⟩, hface⟩
    exact hdisj x hxL hxE
  · obtain ⟨e', t', ht', hq', -, hb, -⟩ := hmem e t ht _ hiz
    refine hb.trans ?_
    rw [hq']
    refine (congrArg (differential (collarModel 2) (collarModel 2) j _)
      (h.framing e' t' ht' i z hq')).trans ?_
    exact (hdiff _ _).symm

end Bordism

namespace DecoratedCobordism

open Canon.Manifold

variable {r : ℕ} [r.AtLeastTwo] {S T U : DecoratedSurface r}

/-- `C` is glued from `M₁` and `M₂` along their collars: `φ` identifies its manifold and its two
collars with those of the composite of the bordisms, and graph, class and weight are those of
`IsGluing` for the two halves. -/
structure IsCollarGluing (M₁ : DecoratedCobordism S T) (M₂ : DecoratedCobordism T U)
    (C : DecoratedCobordism S U)
    (φ : (M₁.bordism.comp M₂.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C.Carrier) :
    Prop where
  isOrientationPreserving :
    IsOrientationPreserving (M₁.bordism.comp M₂.bordism).orientation C.bordism.orientation φ
  inCollar : ∀ p, C.bordism.inCollar p = φ ((M₁.bordism.comp M₂.bordism).inCollar p)
  outCollar : ∀ p, C.bordism.outCollar p = φ ((M₁.bordism.comp M₂.bordism).outCollar p)
  weight : C.weight = M₁.weight + M₂.weight - maslovIndex T.surface.cupForm
    (M₁.bordism.pushLagrangian S.lagrangian) T.lagrangian
    (M₂.bordism.pullLagrangian U.lagrangian)
  image : C.graph.image = (φ ∘ (M₁.bordism.gluing M₂.bordism).inl) '' M₁.graph.image ∪
    (φ ∘ (M₁.bordism.gluing M₂.bordism).inr) '' M₂.graph.image
  coupons : C.graph.couponsAlong id =
    M₁.graph.couponsAlong (φ ∘ (M₁.bordism.gluing M₂.bordism).inl) ∪
      M₂.graph.couponsAlong (φ ∘ (M₁.bordism.gluing M₂.bordism).inr)
  strands : C.graph.strandsAlong (collarModel 2) id univ =
    M₁.graph.strandsAlong (collarModel 2) (φ ∘ (M₁.bordism.gluing M₂.bordism).inl) univ ∪
      M₂.graph.strandsAlong (collarModel 2) (φ ∘ (M₁.bordism.gluing M₂.bordism).inr) univ
  exists_class : ∃ c : RelativeCohomologyOne C.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' (C.basePoints ∪ (φ ∘ (M₁.bordism.gluing M₂.bordism).inl) ''
        (M₁.bordism.outFace '' range T.basePoint))),
    (∃ f h, (∀ p : M₁.Complement,
        (f p : C.Carrier) = (φ ∘ (M₁.bordism.gluing M₂.bordism).inl) p.1) ∧
      RelativeCohomologyOne.map (s := Subtype.val ⁻¹' M₁.basePoints) f h c = M₁.omega) ∧
    (∃ f h, (∀ p : M₂.Complement,
        (f p : C.Carrier) = (φ ∘ (M₁.bordism.gluing M₂.bordism).inr) p.1) ∧
      RelativeCohomologyOne.map (s := Subtype.val ⁻¹' M₂.basePoints) f h c = M₂.omega) ∧
    RelativeCohomologyOne.map (ContinuousMap.id _)
      (fun _ h ↦ Or.inl h : MapsTo (ContinuousMap.id C.Complement)
        (Subtype.val ⁻¹' C.basePoints) _) c = C.omega

namespace IsCollarGluing

variable {M₁ : DecoratedCobordism S T} {M₂ : DecoratedCobordism T U}
  {C : DecoratedCobordism S U}
  {φ : (M₁.bordism.comp M₂.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C.Carrier}

section
variable (φ)

/-- The first half goes smoothly into the glued cobordism. -/
lemma contMDiff_left :
    ContMDiff (collarModel 2) (collarModel 2) ∞ (φ ∘ (M₁.bordism.gluing M₂.bordism).inl) :=
  φ.contMDiff.comp (M₁.bordism.contMDiff_gluing_inl M₂.bordism)

/-- The second half goes smoothly into the glued cobordism. -/
lemma contMDiff_right :
    ContMDiff (collarModel 2) (collarModel 2) ∞ (φ ∘ (M₁.bordism.gluing M₂.bordism).inr) :=
  φ.contMDiff.comp (M₁.bordism.contMDiff_gluing_inr M₂.bordism)

/-- The two halves fill the glued cobordism. -/
lemma range_union : range (φ ∘ (M₁.bordism.gluing M₂.bordism).inl) ∪
    range (φ ∘ (M₁.bordism.gluing M₂.bordism).inr) = univ := by
  refine eq_univ_of_forall fun p ↦ ?_
  rcases (M₁.bordism.gluing M₂.bordism).exists_inl_or_inr (φ.symm p) with ⟨w, hw⟩ | ⟨w, hw⟩
  · exact Or.inl ⟨w, (congrArg φ hw).trans (φ.apply_symm_apply p)⟩
  · exact Or.inr ⟨w, (congrArg φ hw).trans (φ.apply_symm_apply p)⟩

/-- The two halves meet in the middle surface. -/
lemma range_inter : range (φ ∘ (M₁.bordism.gluing M₂.bordism).inl) ∩
    range (φ ∘ (M₁.bordism.gluing M₂.bordism).inr) =
      (φ ∘ (M₁.bordism.gluing M₂.bordism).inl) '' M₁.bordism.outBoundary := by
  ext p
  constructor
  · rintro ⟨⟨a, rfl⟩, b, hb⟩
    obtain ⟨y, hy, -⟩ := (M₁.bordism.gluing M₂.bordism).inl_eq_inr_iff.1 (φ.injective hb).symm
    exact ⟨a, ⟨y, hy.symm⟩, rfl⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨⟨_, rfl⟩, _, (congrArg φ ((M₁.bordism.gluing M₂.bordism).inl_collar_zero y)).symm⟩

end

variable (hC : IsCollarGluing M₁ M₂ C φ)
include hC

lemma isOrientationPreserving_left :
    IsOrientationPreserving M₁.bordism.orientation C.bordism.orientation
      (φ ∘ (M₁.bordism.gluing M₂.bordism).inl) :=
  hC.isOrientationPreserving.comp (M₁.bordism.isOrientationPreserving_gluing_inl M₂.bordism)
    (φ.mdifferentiable (by simp))
    ((M₁.bordism.contMDiff_gluing_inl M₂.bordism).mdifferentiable (by simp))

lemma isOrientationPreserving_right :
    IsOrientationPreserving M₂.bordism.orientation C.bordism.orientation
      (φ ∘ (M₁.bordism.gluing M₂.bordism).inr) :=
  hC.isOrientationPreserving.comp (M₁.bordism.isOrientationPreserving_gluing_inr M₂.bordism)
    (φ.mdifferentiable (by simp))
    ((M₁.bordism.contMDiff_gluing_inr M₂.bordism).mdifferentiable (by simp))

/-- A collar gluing is a gluing. -/
theorem isGluing : IsGluing M₁ M₂ C := by
  set G := M₁.bordism.gluing M₂.bordism
  refine ⟨hC.weight, φ ∘ G.inl, φ ∘ G.inr,
    ⟨contMDiff_left φ, φ.injective.comp G.inl_injective,
      fun x ↦ (PreservesOrientation.bijective (hC.isOrientationPreserving_left x)).1,
      hC.isOrientationPreserving_left⟩,
    ⟨contMDiff_right φ, φ.injective.comp G.inr_injective,
      fun x ↦ (PreservesOrientation.bijective (hC.isOrientationPreserving_right x)).1,
      hC.isOrientationPreserving_right⟩,
    range_union φ, range_inter φ, fun y ↦ congrArg φ (G.inl_collar_zero y), fun x ↦
      (hC.inCollar (x, 0)).symm,
    fun z ↦ (hC.outCollar (z, 0)).symm, hC.image, hC.coupons, hC.strands, hC.exists_class⟩

/-- If the incoming collar of the first cobordism is adapted, so is that of the composite. -/
theorem hasAdaptedInCollar (h : M₁.HasAdaptedInCollar) : C.HasAdaptedInCollar :=
  Bordism.HasAdaptedEnds.of_part (B := C.bordism.reverse) h C.hasGraphEnds_reverse
    (contMDiff_left φ) (φ.injective.comp (M₁.bordism.gluing M₂.bordism).inl_injective)
    hC.inCollar
    (fun q _ e ↦ (M₁.bordism.gluing M₂.bordism).inl_ne_inr
      (M₁.bordism.inCollar_mem_away₁ M₂.bordism q) (φ.injective ((hC.inCollar q).symm.trans e)))
    hC.image hC.coupons hC.strands

/-- If the outgoing collar of the second cobordism is adapted, so is that of the composite. -/
theorem hasAdaptedCollar (h : M₂.HasAdaptedCollar) : C.HasAdaptedCollar :=
  Bordism.HasAdaptedEnds.of_part (B := C.bordism) h C.hasGraphEnds
    (contMDiff_right φ) (φ.injective.comp (M₁.bordism.gluing M₂.bordism).inr_injective)
    hC.outCollar
    (fun q _ e ↦ (M₁.bordism.gluing M₂.bordism).inr_ne_inl
      (M₁.bordism.outCollar_mem_away₂ M₂.bordism q) (φ.injective ((hC.outCollar q).symm.trans e)))
    (hC.image.trans (union_comm _ _)) (hC.coupons.trans (union_comm _ _))
    (hC.strands.trans (union_comm _ _))

end IsCollarGluing

end DecoratedCobordism

end Canon

end
