import Canon.Other.Proofs.Lemmas.Algebra.LagrangianExistence
import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.Manifold.RealFirstCohomologyFinite
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaExistence
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaValue
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Join

/-!
# Parts of a linked filling

A linked filling of a surface whose underlying manifold is cut into two clopen parts is equivalent
to fillings of the two corresponding parts of the surface side by side, glued to the cylinder of
their union. The Lagrangians of the parts of the surface may be any; the weights absorb the change.

## Main definitions

* `Canon.Bordism.outPart`: a clopen part of a bordism without incoming boundary.

## Main results

* `Canon.LinkedBordism.exists_isEquivalent_parts`
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

namespace Bordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y) {U : Opens W.carrier}

/-- The points of the outgoing manifold whose boundary point lies in `U`. -/
def outPreimage (U : Opens W.carrier) : Opens Y.carrier :=
  ⟨(fun y => W.outCollar (y, 0)) ⁻¹' U, U.2.preimage
    (W.isOpenEmbedding_outCollar.continuous.comp (continuous_id.prodMk continuous_const))⟩

theorem isClosed_outPreimage (hU : IsClosed (U : Set W.carrier)) :
    IsClosed (W.outPreimage U : Set Y.carrier) :=
  hU.preimage (W.isOpenEmbedding_outCollar.continuous.comp (continuous_id.prodMk continuous_const))

/-- A clopen part contains a segment of the outgoing collar as soon as it contains its foot. -/
theorem outCollar_mem_iff (hU : IsClosed (U : Set W.carrier)) (p : Y.Collar) :
    W.outCollar p ∈ U ↔ p.1 ∈ W.outPreimage U := by
  have hc : IsClopen ((fun t => W.outCollar (p.1, t)) ⁻¹' (U : Set W.carrier)) :=
    ⟨hU.preimage (W.isOpenEmbedding_outCollar.continuous.comp
        (continuous_const.prodMk continuous_id)),
      U.2.preimage (W.isOpenEmbedding_outCollar.continuous.comp
        (continuous_const.prodMk continuous_id))⟩
  rcases isClopen_iff.1 hc with h | h <;>
    exact (Set.ext_iff.1 h p.2).trans (Set.ext_iff.1 h 0).symm

/-- A clopen part of a bordism without incoming boundary, as a bordism to the part of the outgoing
manifold over it. -/
def outPart [IsEmpty X.carrier] (hU : IsClosed (U : Set W.carrier)) :
    Bordism X (Y.part (W.outPreimage U) (W.isClosed_outPreimage hU)) :=
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isCompact
  let c : (Y.part (W.outPreimage U) (W.isClosed_outPreimage hU)).Collar → Y.Collar :=
    Prod.map Subtype.val id
  have hc : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c := fun p =>
    ((W.outPreimage U).isLocalDiffeomorph_val p.1).prodMap
      ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph p.2)
  { carrier := U
    orientation := W.orientation.restrict U
    inCollar := fun p => isEmptyElim p.1
    outCollar := fun p => ⟨W.outCollar (c p), (W.outCollar_mem_iff hU _).2 p.1.2⟩
    isOpenEmbedding_inCollar :=
      ⟨⟨⟨Subsingleton.elim _ _⟩, fun p => isEmptyElim p.1⟩, by simp [range_eq_empty]⟩
    isOpenEmbedding_outCollar := by
      refine (IsOpenEmbedding.of_comp_iff _ U.2.isOpenEmbedding_subtypeVal).1 ?_
      exact W.isOpenEmbedding_outCollar.comp
        ((W.outPreimage U).2.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
    isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.1
    isLocalDiffeomorph_outCollar := fun p => by
      refine (U.isLocalDiffeomorph_val _).of_comp ?_
        ((hc p).comp _ _ (W.isLocalDiffeomorph_outCollar _))
      exact ((W.isOpenEmbedding_outCollar.continuous.comp hc.contMDiff.continuous).subtype_mk
        _).continuousAt
    isOrientationPreserving_inCollar := fun p => isEmptyElim p.1
    isOrientationReversing_outCollar := fun p => by
      have hd : MDifferentiableAt (collarModel d) (collarModel d) (W.outCollar ∘ c) p :=
        ((W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp)).comp p
          ((hc p).mdifferentiableAt (by simp))
      refine PreservesOrientationAt.of_comp_left (g := (Subtype.val : U → W.carrier))
        (o'' := -W.orientation)
        (preservesOrientationAt_neg_neg_iff.2 (W.orientation.isOrientationPreserving_restrict U _))
        (PreservesOrientationAt.comp (g := W.outCollar) (f := c)
          (W.isOrientationReversing_outCollar (c p))
          ((Y.orientation.isOrientationPreserving_restrict _).prodMap
            (isOrientationPreserving_id _)
            ((W.outPreimage U).isLocalDiffeomorph_val.mdifferentiable (n := ∞) (by simp))
            mdifferentiable_id p)
          ((W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))
          ((hc p).mdifferentiableAt (by simp)))
        ((U.isLocalDiffeomorph_val (n := ∞) _).mdifferentiableAt (by simp)) ?_
      exact (((U.isLocalDiffeomorph_val (n := ∞) _).of_comp
        (((W.isOpenEmbedding_outCollar.continuous.comp hc.contMDiff.continuous).subtype_mk
          _).continuousAt)
        ((hc p).comp _ _ (W.isLocalDiffeomorph_outCollar _)))).mdifferentiableAt (by simp)
    disjoint_collars := by simp [range_eq_empty]
    boundary_eq := by
      ext u
      have hiff : u ∈ (collarModel d).boundary U ↔
          (u : W.carrier) ∈ (collarModel d).boundary _ := by
        show (collarModel d).IsBoundaryPoint u ↔ (collarModel d).IsBoundaryPoint (u : W.carrier)
        rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
          ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
          (U.isLocalDiffeomorph_val (n := ∞) u).isInteriorPoint_iff (by simp)]
      rw [hiff, W.boundary_eq]
      constructor
      · rintro (⟨p, -⟩ | ⟨⟨y, t⟩, ht, hy⟩)
        · exact isEmptyElim p.1
        · exact Or.inr ⟨(⟨y, (W.outCollar_mem_iff hU (y, t)).1 (hy ▸ u.2)⟩, t), ht, Subtype.ext hy⟩
      · rintro (⟨p, -⟩ | ⟨p, hp, rfl⟩)
        · exact isEmptyElim p.1
        · exact Or.inr ⟨c p, hp, rfl⟩ }

end Bordism

namespace LinkedBordism

variable {S T T' : ExtendedSurface}

variable (x : LinkedBordism ExtendedSurface.empty S) {U V : Opens x.bordism.carrier}

/-- The surface of a clopen part of a filling, with some Lagrangian. -/
def partSurface (hU : IsClosed (U : Set x.bordism.carrier)) : ExtendedSurface :=
  let A := S.surface.part (x.bordism.outPreimage U) (x.bordism.isClosed_outPreimage hU)
  have := A.finiteDimensional_realFirstCohomology
  ⟨A, Classical.choose (exists_isLagrangian A.cupForm_isAlt),
    Classical.choose_spec (exists_isLagrangian A.cupForm_isAlt)⟩

/-- The framed points over a clopen part, as a link of that part. -/
def linkPart (hU : IsClosed (U : Set x.bordism.carrier)) : FramedLink (collarModel 2) U :=
  Classical.choose (x.link.exists_support_eq_preimage hU)

/-- The link of a part is the link of the whole over it. -/
theorem image_support_linkPart (hU : IsClosed (U : Set x.bordism.carrier)) :
    tangentMap (collarModel 2) (collarModel 2)
        (Subtype.val : U → x.bordism.carrier) '' (x.linkPart hU).support =
      x.link.support ∩ Bundle.TotalSpace.proj ⁻¹' (U : Set x.bordism.carrier) :=
  Classical.choose_spec (x.link.exists_support_eq_preimage hU)

/-- The link of a part lies in its interior. -/
theorem image_linkPart_subset_interior (hU : IsClosed (U : Set x.bordism.carrier)) :
    (x.linkPart hU).image ⊆ (collarModel 2).interior U := by
  intro q hq
  obtain ⟨v, hv, rfl⟩ := hq
  have hm : tangentMap (collarModel 2) (collarModel 2) (Subtype.val : U → x.bordism.carrier) v ∈
      x.link.support := ((x.image_support_linkPart hU).subset (mem_image_of_mem _ hv)).1
  have hi := x.isInteriorPoint_of_mem_support hm
  rw [tangentMap_proj] at hi
  exact ((U.isLocalDiffeomorph_val (I := collarModel 2) (n := ∞) v.proj).isInteriorPoint_iff
    (by simp)).2 hi

/-- A clopen part of a linked filling, with the weight `c`. -/
def part (hU : IsClosed (U : Set x.bordism.carrier)) (c : ℤ) :
    LinkedBordism ExtendedSurface.empty (x.partSurface hU) :=
  have : IsEmpty ExtendedSurface.empty.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  { bordism := x.bordism.outPart hU
    weight := c
    link := x.linkPart hU
    link_subset_interior := x.image_linkPart_subset_interior hU }

/-- The weight of two fillings side by side glued to a cylinder grows with that of the second. -/
theorem weight_join_comp_cylinder {P Q : ExtendedSurface}
    (x₁ : LinkedBordism ExtendedSurface.empty P) (x₂ x₂' : LinkedBordism ExtendedSurface.empty Q)
    (hb : x₂'.bordism = x₂.bordism)
    (e : (P.disjointUnion Q).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (he : IsOrientationPreserving (P.disjointUnion Q).surface.orientation
      S.surface.orientation e) :
    ((x₁.join x₂').comp (cylinder e he)).weight =
      ((x₁.join x₂).comp (cylinder e he)).weight + (x₂'.weight - x₂.weight) := by
  obtain ⟨⟨B, n⟩, L, hL⟩ := x₂
  obtain ⟨⟨B', n'⟩, L', hL'⟩ := x₂'
  dsimp only at hb
  subst hb
  have key : ∀ k l : ℤ, (0 + (x₁.weight + n') - k) + 0 - l =
      ((0 + (x₁.weight + n) - k) + 0 - l) + (n' - n) := fun k l => by ring
  exact key _ _

variable {x}

/-- A manifold cut into two clopen parts is their disjoint union, with its orientation. -/
theorem exists_diffeomorph_clopen_parts {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (o : ManifoldOrientation I M)
    {U V : Opens M} (h : IsCompl (U : Set M) (V : Set M)) :
    ∃ f : (U ⊕ V) ≃ₘ^∞⟮I, I⟯ M, ⇑f = Sum.elim Subtype.val Subtype.val ∧
      IsOrientationPreserving ((o.restrict U).sum (o.restrict V)) o f := by
  let f : U ⊕ V → M := Sum.elim Subtype.val Subtype.val
  have hl : IsLocalDiffeomorph I I ∞ f := by
    rintro (q | q)
    · exact (isLocalDiffeomorph_inl q).of_comp_right (h := f) (U.isLocalDiffeomorph_val q)
    · exact (isLocalDiffeomorph_inr q).of_comp_right (h := f) (V.isLocalDiffeomorph_val q)
  have hb : Bijective f := by
    refine ⟨Subtype.val_injective.sumElim Subtype.val_injective fun a b hab =>
      Set.disjoint_left.1 h.disjoint a.2 (hab ▸ b.2), fun q => ?_⟩
    rcases h.codisjoint.eq_top.ge (mem_univ q) with h' | h'
    exacts [⟨.inl ⟨q, h'⟩, rfl⟩, ⟨.inr ⟨q, h'⟩, rfl⟩]
  refine ⟨hl.diffeomorphOfBijective hb, rfl, ?_⟩
  show IsOrientationPreserving _ _ f
  have hd := hl.mdifferentiable (by simp)
  rintro (q | q)
  · exact PreservesOrientationAt.of_comp_right (g := f)
      ((o.restrict U).isOrientationPreserving_inl (o.restrict V) q)
      (o.isOrientationPreserving_restrict U q) (hd _)
      (isLocalDiffeomorph_inl.mdifferentiable (n := ∞) (by simp) _)
  · exact PreservesOrientationAt.of_comp_right (g := f)
      ((o.restrict U).isOrientationPreserving_inr (o.restrict V) q)
      (o.isOrientationPreserving_restrict V q) (hd _)
      (isLocalDiffeomorph_inr.mdifferentiable (n := ∞) (by simp) _)

/-- A filling and the union of its parts, reparametrised, are equivalent if their weights agree. -/
theorem isEquivalent_parts (hU : IsClosed (U : Set x.bordism.carrier))
    (hV : IsClosed (V : Set x.bordism.carrier))
    (hUV : IsCompl (U : Set x.bordism.carrier) (V : Set x.bordism.carrier)) (c₁ c₂ : ℤ)
    (e : ((x.partSurface hU).disjointUnion (x.partSurface hV)).surface.carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (he : IsOrientationPreserving ((x.partSurface hU).disjointUnion
      (x.partSurface hV)).surface.orientation S.surface.orientation e)
    (he' : ⇑e = Sum.elim Subtype.val Subtype.val) :
    ({ (precomp emptyDouble (fun z => isEmptyElim z)
        ((x.part hU c₁).sum (x.part hV c₂))).postcomp e he with
          weight := x.weight } : LinkedBordism ExtendedSurface.empty S).IsEquivalent x := by
  obtain ⟨f, hf, hfo⟩ := exists_diffeomorph_clopen_parts x.bordism.orientation hUV
  let Φ : ((x.part hU c₁).sum (x.part hV c₂)).bordism.carrier
      ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ x.bordism.carrier := f
  refine isEquivalent_of_support_eq rfl Φ hfo
    (fun z => isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) z) (fun y => ?_) ?_
  · refine Eventually.of_forall fun p => ?_
    show f (Manifold.sumProdMap _ _ (e.symm p.1, p.2)) = x.bordism.outCollar p
    have hq : p = (e (e.symm p.1), p.2) := by rw [e.apply_symm_apply]
    conv_rhs => rw [hq, he']
    rw [hf]
    rcases e.symm p.1 with q | q <;> rfl
  · refine (image_support_sum (x.part hU c₁) (x.part hV c₂) (g := Φ)
      fun q _ => Φ.mdifferentiable (by simp) q).trans ?_
    have h₁ : (⇑f ∘ Sum.inl) = (Subtype.val : U → x.bordism.carrier) := by rw [hf]; rfl
    have h₂ : (⇑f ∘ Sum.inr) = (Subtype.val : V → x.bordism.carrier) := by rw [hf]; rfl
    refine (congrArg₂ (· ∪ ·) ((congrArg (fun g => tangentMap (collarModel 2) (collarModel 2) g ''
      (x.linkPart hU).support) h₁).trans (x.image_support_linkPart hU))
      ((congrArg (fun g => tangentMap (collarModel 2) (collarModel 2) g ''
      (x.linkPart hV).support) h₂).trans (x.image_support_linkPart hV))).trans ?_
    show x.link.support ∩ _ ∪ x.link.support ∩ _ = _
    rw [← inter_union_distrib_left, ← preimage_union,
      show (U : Set x.bordism.carrier) ∪ V = univ from hUV.codisjoint.eq_top, preimage_univ,
      inter_univ]

/-- A linked filling cut into two clopen parts is, up to equivalence, fillings of the two parts of
the surface side by side, glued to the cylinder of their union. -/
theorem exists_isEquivalent_parts (x : LinkedBordism ExtendedSurface.empty S)
    {U V : Opens x.bordism.carrier} (hU : IsClosed (U : Set x.bordism.carrier))
    (hV : IsClosed (V : Set x.bordism.carrier))
    (hUV : IsCompl (U : Set x.bordism.carrier) (V : Set x.bordism.carrier)) :
    ∃ (P Q : ExtendedSurface) (x₁ : LinkedBordism ExtendedSurface.empty P)
      (x₂ : LinkedBordism ExtendedSurface.empty Q)
      (e : (P.disjointUnion Q).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
      (he : IsOrientationPreserving (P.disjointUnion Q).surface.orientation
        S.surface.orientation e),
      Nonempty (x₁.bordism.carrier ≃ₜ U) ∧ Nonempty (x₂.bordism.carrier ≃ₜ V) ∧
      (∀ q, x.bordism.outCollar (e (Sum.inl q), 0) ∈ U) ∧
      (∀ q, x.bordism.outCollar (e (Sum.inr q), 0) ∈ V) ∧
      x.IsEquivalent ((x₁.join x₂).comp (cylinder e he)) := by
  have hf : ∀ (s t : Set x.bordism.carrier) (g : S.surface.carrier → x.bordism.carrier),
      IsCompl s t → IsCompl (g ⁻¹' s) (g ⁻¹' t) := fun s t g h =>
    IsCompl.of_eq (by show g ⁻¹' s ∩ g ⁻¹' t = ∅; rw [← preimage_inter, h.disjoint.inter_eq,
      preimage_empty]) (by
      show g ⁻¹' s ∪ g ⁻¹' t = univ
      rw [← preimage_union, show s ∪ t = univ from h.codisjoint.eq_top, preimage_univ])
  obtain ⟨e, he', he⟩ := S.surface.exists_diffeomorph_parts (U := x.bordism.outPreimage U)
    (V := x.bordism.outPreimage V) (x.bordism.isClosed_outPreimage hU)
    (x.bordism.isClosed_outPreimage hV) (hf _ _ _ hUV)
  let c := x.weight - ((x.part hU x.weight).join (x.part hV 0) |>.comp (cylinder e he)).weight
  let x₁ := x.part hU x.weight
  let x₂ := x.part hV c
  refine ⟨_, _, x₁, x₂, e, he, ⟨Homeomorph.refl _⟩, ⟨Homeomorph.refl _⟩, fun q => ?_, fun q => ?_,
    ?_⟩
  · exact (congrFun he' (Sum.inl q)).symm ▸ q.2
  · exact (congrFun he' (Sum.inr q)).symm ▸ q.2
  have hw : ((x₁.join x₂).comp (cylinder e he)).weight = x.weight :=
    by
    refine (weight_join_comp_cylinder x₁ (x.part hV 0) x₂ rfl e he).trans ?_
    show _ + (c - 0) = _
    rw [sub_zero]
    exact add_sub_cancel _ _
  have : IsEmpty ExtendedSurface.empty.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  have hD : (x₁.join x₂).IsEquivalent
      (precomp (S' := ExtendedSurface.empty) emptyDouble (fun z => isEmptyElim z) (x₁.sum x₂)) :=
    cylinder_comp _ _ (preservesLagrangian_of_isEmpty inferInstance _) _
  have h₁ := hD.comp (IsEquivalent.refl (cylinder e he))
  have h₂ := isEquivalent_comp_cylinder (T := (x.partSurface hU).disjointUnion
    (x.partSurface hV)) (T' := S)
    (precomp (S' := ExtendedSurface.empty) emptyDouble (fun z => isEmptyElim z) (x₁.sum x₂)) e he
  rw [h₁.weight_eq.symm.trans hw] at h₂
  exact (h₁.trans (h₂.trans (isEquivalent_parts hU hV hUV x.weight c e he he'))).symm

end LinkedBordism

end Canon

end
