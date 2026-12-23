import Canon.Other.Proofs.Lemmas.Skein.MarkedCapping.Support

/-!
# Carrying links from one marked surface to another

Let open parts of two marked surfaces leave out only interior marked points and whole boundary
circles and be identified by an orientation preserving diffeomorphism that matches the marked
points. Then a link with its ends in the part of one surface is carried to such a link of the
other, compatibly with isotopy, stacking and the Kauffman relations.

## Main definitions

* `Canon.MarkedSurface.LinkTransfer`: the two parts and the diffeomorphism;
* `Canon.MarkedSurface.LinkTransfer.transfer`: the link carried over.
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff
open Canon.Skein

namespace Canon.MarkedSurface

/-- Open parts of two marked surfaces that carry the links with ends in them, identified by an
orientation preserving diffeomorphism under which the marked points correspond. -/
structure LinkTransfer (S T : MarkedSurface) where
  /-- The part of the first surface. -/
  source : Opens S.carrier
  /-- The part of the second surface. -/
  target : Opens T.carrier
  /-- The identification of the two parts. -/
  toDiffeomorph : source ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ target
  isOrientationPreserving :
    IsOrientationPreserving (S.orientation.restrict source) (T.orientation.restrict target)
      toDiffeomorph
  marked_iff : ∀ x, (toDiffeomorph x : T.carrier) ∈ T.marked ↔ (x : S.carrier) ∈ S.marked
  carriesLinks_source : S.CarriesLinks source
  carriesLinks_target : T.CarriesLinks target

namespace LinkTransfer

variable {S T : MarkedSurface} (E : LinkTransfer S T)

/-- The transfer in the other direction. -/
@[reducible] def symm : LinkTransfer T S where
  source := E.target
  target := E.source
  toDiffeomorph := E.toDiffeomorph.symm
  isOrientationPreserving := E.isOrientationPreserving.symm_diffeomorph
  marked_iff y := by rw [← E.marked_iff, E.toDiffeomorph.apply_symm_apply]
  carriesLinks_source := E.carriesLinks_target
  carriesLinks_target := E.carriesLinks_source

/-- An unmarked point of the part of the first surface, as a point of that part. -/
def toSource (x : S.puncturedPart E.source) : E.source := ⟨x.1.1, x.2⟩

lemma contMDiff_toSource : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ E.toSource := by
  refine (ContMDiff.subtypeVal_comp_iff E.source _).1 ?_
  exact (contMDiff_subtype_val (I := 𝓡∂ 2) (n := ∞) (U := S.punctured)).comp
    (contMDiff_subtype_val (I := 𝓡∂ 2) (n := ∞) (U := S.puncturedPart E.source))

/-- The part of the second surface that corresponds to a point of the first. -/
def toFun' (x : S.puncturedPart E.source) : T.puncturedPart E.target :=
  ⟨⟨E.toDiffeomorph ⟨x.1.1, x.2⟩, fun h => x.1.2 ((E.marked_iff _).1 h)⟩,
    (E.toDiffeomorph ⟨x.1.1, x.2⟩).2⟩

lemma contMDiff_toFun' : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ E.toFun' := by
  refine (ContMDiff.subtypeVal_comp_iff (T.puncturedPart E.target) E.toFun').1 ?_
  refine (ContMDiff.subtypeVal_comp_iff T.punctured _).1 ?_
  show ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞
    ((Subtype.val : E.target → T.carrier) ∘ (E.toDiffeomorph ∘ E.toSource))
  exact (contMDiff_subtype_val (n := ∞)).comp (E.toDiffeomorph.contMDiff.comp E.contMDiff_toSource)

/-- The identification of the unmarked points of the two parts. -/
def partDiffeomorph :
    S.puncturedPart E.source ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T.puncturedPart E.target where
  toFun := E.toFun'
  invFun := E.symm.toFun'
  left_inv x := Subtype.ext (Subtype.ext
    (congrArg Subtype.val (E.toDiffeomorph.symm_apply_apply ⟨x.1.1, x.2⟩) :))
  right_inv y := Subtype.ext (Subtype.ext
    (congrArg Subtype.val (E.toDiffeomorph.apply_symm_apply ⟨y.1.1, y.2⟩) :))
  contMDiff_toFun := E.contMDiff_toFun'
  contMDiff_invFun := E.symm.contMDiff_toFun'

lemma isOrientationPreserving_partDiffeomorph :
    IsOrientationPreserving (S.puncturedOrientation.restrict (S.puncturedPart E.source))
      (T.puncturedOrientation.restrict (T.puncturedPart E.target)) E.partDiffeomorph := by
  intro x
  have hval : ∀ {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
      [IsManifold (𝓡∂ 2) ∞ F] (V : Opens F),
      MDifferentiable (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : V → F) :=
    fun {F} _ _ _ V => (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)
  set a : S.puncturedPart E.source → E.source := E.toSource
  have ha : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ a := E.contMDiff_toSource
  have hao : PreservesOrientationAt (S.puncturedOrientation.restrict (S.puncturedPart E.source))
      (S.orientation.restrict E.source) a x :=
    PreservesOrientationAt.of_comp_left (g := (Subtype.val : E.source → S.carrier))
      (o'' := S.orientation) (ManifoldOrientation.isOrientationPreserving_restrict _ _ _)
      (PreservesOrientationAt.comp (g := (Subtype.val : S.punctured → S.carrier))
        (f := (Subtype.val : S.puncturedPart E.source → S.punctured))
        (ManifoldOrientation.isOrientationPreserving_restrict _ _ _)
        (ManifoldOrientation.isOrientationPreserving_restrict _ _ _) (hval _ _) (hval _ _))
      (hval _ _) (ha.mdifferentiableAt (by simp))
  have h₁ := PreservesOrientationAt.comp (E.isOrientationPreserving (a x)) hao
    (E.toDiffeomorph.mdifferentiable (by simp) _) (ha.mdifferentiableAt (by simp))
  have h₂ := PreservesOrientationAt.comp
    (g := (Subtype.val : E.target → T.carrier))
    (ManifoldOrientation.isOrientationPreserving_restrict _ _ _) h₁ (hval _ _)
    ((E.toDiffeomorph.mdifferentiable (by simp) _).comp x (ha.mdifferentiableAt (by simp)))
  have hd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) E.partDiffeomorph x :=
    E.partDiffeomorph.mdifferentiable (by simp) x
  refine PreservesOrientationAt.of_comp_left (g := (Subtype.val : T.puncturedPart E.target →
    T.punctured)) (o'' := T.puncturedOrientation)
    (ManifoldOrientation.isOrientationPreserving_restrict _ _ _) ?_ (hval _ _) hd
  exact PreservesOrientationAt.of_comp_left (g := (Subtype.val : T.punctured → T.carrier))
    (o'' := T.orientation) (ManifoldOrientation.isOrientationPreserving_restrict _ _ _) h₂
    (hval _ _) ((hval _ _).comp x hd)

/-- A plane chart of the first surface lies in its part. -/
lemma exists_planeChart_part {ψ : EuclideanSpace ℝ (Fin 2) → S.punctured}
    (hψ : IsPositivePlaneChart S.puncturedOrientation ψ) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → S.puncturedPart E.source, Subtype.val ∘ f = ψ ∧
      IsPositivePlaneChart (S.puncturedOrientation.restrict (S.puncturedPart E.source)) f := by
  have hall := E.carriesLinks_source.mem_planeChart hψ
  have hs : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ fun p => (⟨ψ p, hall p⟩ : S.puncturedPart E.source) :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 hψ.2.1
  exact ⟨fun p => ⟨ψ p, hall p⟩, rfl,
    Topology.IsOpenEmbedding.of_comp (fun p => (⟨ψ p, hall p⟩ : S.puncturedPart E.source))
      (S.puncturedPart E.source).isOpen.isOpenEmbedding_subtypeVal hψ.1, hs,
    fun p => (isPositiveFrame_restrict_iff (hs.mdifferentiableAt (by simp)) _).1 (hψ.2.2 p)⟩

/-- The part of the second surface reflects boundary edges. -/
lemma isEdgeReflecting_target : IsEdgeReflecting (T.puncturedPart E.target) :=
  E.carriesLinks_target.isEdgeSaturated.isEdgeReflecting

lemma exists_part {α : StatedTangle S.punctured} (h : S.IsLinkIn E.source α) :
    ∃ β : StatedTangle (S.puncturedPart E.source), IsOpensPart α β :=
  exists_isOpensPart_of_interior_subset E.carriesLinks_source.interior_subset α
    h.2

/-- A link, carried to the second surface. -/
def transfer (α : StatedTangle S.punctured) (h : S.IsLinkIn E.source α) :
    StatedTangle T.punctured :=
  ((E.exists_part h).choose.map E.partDiffeomorph).pushOpens E.isEdgeReflecting_target

variable {α β : StatedTangle S.punctured}

/-- Any part of a link gives the link carried over, up to isotopy. -/
lemma isIsotopic_transfer (h : S.IsLinkIn E.source α)
    {γ : StatedTangle (S.puncturedPart E.source)}
    (hγ : IsOpensPart α γ) :
    (E.transfer α h).IsIsotopic
      ((γ.map E.partDiffeomorph).pushOpens E.isEdgeReflecting_target) :=
  StatedTangle.IsIsotopic.pushOpens _
    (StatedTangle.IsIsotopic.map _ ((E.exists_part h).choose_spec.isIsotopic hγ))

lemma isLinkIn_push {γ : StatedTangle (S.puncturedPart E.source)} (h : S.IsLinkIn E.source α)
    (hγ : IsOpensPart α γ) :
    T.IsLinkIn E.target ((γ.map E.partDiffeomorph).pushOpens E.isEdgeReflecting_target) := by
  have key : ∀ p : γ.End, ∃ q : α.End,
      ((γ.endPoint p).proj.1.1 : S.punctured) = (α.endPoint q).proj.1 ∧
        γ.state p = α.state q := by
    intro p
    have hm : opensEnd (S.puncturedPart E.source) ((γ.endPoint p).proj, γ.state p) ∈
        α.statedEnds := by
      have : ((γ.endPoint p).proj, γ.state p) ∈ γ.statedEnds := ⟨p, rfl⟩
      rwa [hγ.2] at this
    obtain ⟨q, hq⟩ := hm
    exact ⟨q, (congrArg (fun v : (S.punctured × ℝ) × ℤˣ => v.1.1) hq).symm,
      (congrArg Prod.snd hq).symm⟩
  refine ⟨⟨fun p => ?_, fun p => ?_⟩, fun p => (E.partDiffeomorph (γ.endPoint p).proj.1).2⟩
  · obtain ⟨q, -, hs⟩ := key p
    exact hs.trans (h.1.1 q)
  obtain ⟨q, hq, -⟩ := key p
  set x : S.puncturedPart E.source := (γ.endPoint p).proj.1
  obtain ⟨b, hb, hbC⟩ := h.1.2 q
  set C := connectedComponentIn S.boundary ((α.endPoint q).proj.1 : S.carrier)
  have hxB : (x.1.1 : S.carrier) ∈ S.boundary := by
    rw [show x.1 = (α.endPoint q).proj.1 from hq]
    exact isBoundaryPoint_punctured_iff.1 (α.isTangleBand.end_boundary q.1 q.2)
  have hxC : (x.1.1 : S.carrier) ∈ C := by
    rw [show C = connectedComponentIn S.boundary (x.1.1 : S.carrier) by
      rw [show x.1 = (α.endPoint q).proj.1 from hq]]
    exact mem_connectedComponentIn hxB
  have hCU : C ⊆ E.source := E.carriesLinks_source.component_subset (h.2 q)
  set Cs : Set E.source := Subtype.val ⁻¹' C
  have hCs : IsPreconnected Cs := Topology.IsInducing.subtypeVal.isPreconnected_image.1 (by
    convert isPreconnected_connectedComponentIn (F := S.boundary)
      (x := ((α.endPoint q).proj.1 : S.carrier))
    exact image_preimage_eq_of_subset fun z hz => ⟨⟨z, hCU hz⟩, rfl⟩)
  let g : E.source → T.carrier := fun z => E.toDiffeomorph z
  have hgC : g '' Cs ⊆ T.boundary := image_subset_iff.2 fun z hz =>
    ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1
      ((isBoundaryPoint_diffeomorph E.toDiffeomorph z).2
        (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2
          (connectedComponentIn_subset S.boundary _ hz : (z : S.carrier) ∈ S.boundary)))
  refine ⟨g ⟨b, hCU hbC⟩, (E.marked_iff _).2 hb, ?_⟩
  exact (hCs.image g (continuous_subtype_val.comp
      E.toDiffeomorph.continuous).continuousOn).subset_connectedComponentIn
    (mem_image_of_mem g (show (⟨x.1.1, x.2⟩ : E.source) ∈ Cs from hxC)) hgC
    (mem_image_of_mem g (show (⟨b, hCU hbC⟩ : E.source) ∈ Cs from hbC))

/-- The link carried over is a link. -/
lemma isLinkIn_transfer (h : S.IsLinkIn E.source α) :
    T.IsLinkIn E.target (E.transfer α h) :=
  E.isLinkIn_push h (E.exists_part h).choose_spec

/-- Isotopic links are carried to isotopic links. -/
lemma transfer_isIsotopic (hα : S.IsLinkIn E.source α) (hβ : S.IsLinkIn E.source β)
    (h : α.IsIsotopic β) :
    (E.transfer α hα).IsIsotopic (E.transfer β hβ) :=
  StatedTangle.IsIsotopic.pushOpens _ (StatedTangle.IsIsotopic.map _
    (IsOpensPart.isIsotopic_of_interior_subset E.carriesLinks_source.interior_subset
      E.carriesLinks_source.isEdgeSaturated h (hα.2)
      (E.exists_part hα).choose_spec (E.exists_part hβ).choose_spec))

/-- A stack is carried to the stack. -/
lemma transfer_stack (hα : S.IsLinkIn E.source α) (hβ : S.IsLinkIn E.source β)
    (h : S.IsLinkIn E.source (α.stack β)) :
    (E.transfer (α.stack β) h).IsIsotopic ((E.transfer α hα).stack (E.transfer β hβ)) := by
  have h' := E.isIsotopic_transfer h
    ((E.exists_part hα).choose_spec.stack (E.exists_part hβ).choose_spec)
  rwa [StatedTangle.map_stack, StatedTangle.pushOpens_stack] at h'

/-- The empty link is carried to the empty link. -/
lemma transfer_empty (h : S.IsLinkIn E.source (StatedTangle.empty S.punctured)) :
    (E.transfer _ h).IsIsotopic (StatedTangle.empty T.punctured) := by
  have h' := E.isIsotopic_transfer h
    (isOpensPart_empty (U := S.puncturedPart E.source) fun z hz => by
    rw [(Tangle.support_eq_empty_iff _).2 ⟨rfl, rfl⟩] at hz
    exact absurd hz (notMem_empty z))
  have e : (StatedTangle.empty (S.puncturedPart E.source)).map E.partDiffeomorph =
      StatedTangle.empty (T.puncturedPart E.target) := by
    simp only [StatedTangle.map, StatedTangle.empty, Tangle.map, Tangle.empty]
    congr 2 <;> exact funext fun i => i.elim0
  rwa [e, StatedTangle.pushOpens_empty] at h'

/-- Carrying back undoes carrying. -/
lemma transfer_symm (h : S.IsLinkIn E.source α) :
    (E.symm.transfer (E.transfer α h) (E.isLinkIn_transfer h)).IsIsotopic α := by
  set γ := (E.exists_part h).choose with hγdef
  have hγ : IsOpensPart α γ := (E.exists_part h).choose_spec
  have h' := E.symm.isIsotopic_transfer (E.isLinkIn_transfer h)
    (γ := γ.map E.partDiffeomorph) (isOpensPart_pushOpens E.isEdgeReflecting_target _)
  refine h'.trans _ _ _ (StatedTangle.isIsotopic_of_support_eq ?_ fun p q e => ?_)
  · have hid : ∀ z, framedMap E.symm.partDiffeomorph (framedMap E.partDiffeomorph z) = z := fun z =>
      (tangentMap_comp_at z ((contMDiff_thickMap _).mdifferentiableAt (by simp))
        ((contMDiff_thickMap _).mdifferentiableAt (by simp))).symm.trans <| by
        rw [show thickMap E.symm.partDiffeomorph ∘ thickMap E.partDiffeomorph = id from
          funext fun w => Prod.ext (E.partDiffeomorph.symm_apply_apply w.1) rfl, tangentMap_id]
        rfl
    rw [Tangle.support_pushOpens E.symm.isEdgeReflecting_target, StatedTangle.support_map,
      StatedTangle.support_map]
    simp only [image_image, hid]
    rw [hγ.1, image_preimage_eq_inter_range, inter_eq_left]
    exact fun z hz => mem_range_opensFramed_iff.2
      (Tangle.mem_of_interior_subset α.toTangle E.carriesLinks_source.interior_subset
        h.2 hz)
  · have hm : (((γ.endPoint p).proj.1.1, (γ.endPoint p).proj.2), γ.state p) ∈ α.statedEnds := by
      have : ((γ.endPoint p).proj, γ.state p) ∈ γ.statedEnds := ⟨p, rfl⟩
      rwa [hγ.2] at this
    obtain ⟨q', hq'⟩ := hm
    have e' : ((γ.endPoint p).proj.1.1, (γ.endPoint p).proj.2) = (α.endPoint q).proj := by
      refine Eq.trans ?_ e
      show _ = ((E.partDiffeomorph.symm (E.partDiffeomorph (γ.endPoint p).proj.1)).1,
        (γ.endPoint p).proj.2)
      rw [E.partDiffeomorph.symm_apply_apply]
    obtain rfl : q' = q := α.endPoint_injective ((congrArg Prod.fst hq').trans e')
    exact congrArg Prod.snd hq'

section Relations

variable {αA αB : StatedTangle S.punctured}

/-- The carried link consists of the carried points. -/
lemma agreesInColumn_push {f : EuclideanSpace ℝ (Fin 2) → S.puncturedPart E.source} {c r : ℝ}
    {K : Set (FramedPoint S.punctured)} {e : Set ((S.punctured × ℝ) × ℤˣ)}
    {M : Set (EuclideanSpace ℝ (Fin 3))} (h : S.IsLinkIn E.source α)
    (ha : AgreesInColumn ((Subtype.val ∘ f) ∘ Skein.planePoint) modelBox c r K e M ∅ α) :
    AgreesInColumn (((Subtype.val ∘ (E.partDiffeomorph ∘ f))) ∘ Skein.planePoint) modelBox c r
      (opensFramed _ '' (framedMap E.partDiffeomorph '' (opensFramed _ ⁻¹' K)))
      (opensEnd _ '' ((fun q : ((S.puncturedPart E.source) × ℝ) × ℤˣ =>
        ((E.partDiffeomorph q.1.1, q.1.2), q.2)) '' (opensEnd _ ⁻¹' e))) M ∅ (E.transfer α h) :=
  ((AgreesInColumn.part (π := f ∘ Skein.planePoint) ha (E.exists_part h).choose_spec).map
    E.partDiffeomorph).pushOpens E.isEdgeReflecting_target

/-- Kauffman triples of links are carried to Kauffman triples. -/
lemma transfer_kauffman (ht : IsStatedKauffmanTriple S.puncturedOrientation α αA αB)
    (h : S.IsLinkIn E.source α) (hA : S.IsLinkIn E.source αA) (hB : S.IsLinkIn E.source αB) :
    IsStatedKauffmanTriple T.puncturedOrientation (E.transfer α h) (E.transfer αA hA)
      (E.transfer αB hB) := by
  obtain ⟨ψ, c, r, K, e, hψ, hc, h₀, h₁, h₂⟩ := ht
  obtain ⟨f, rfl, hf⟩ := E.exists_planeChart_part hψ
  exact ⟨Subtype.val ∘ (E.partDiffeomorph ∘ f), c, r, _, _,
    (hf.map E.isOrientationPreserving_partDiffeomorph).pushOpens,
    ((IsColumn.part (π := f ∘ Skein.planePoint) hc).map E.partDiffeomorph).pushOpens,
    E.agreesInColumn_push h h₀, E.agreesInColumn_push hA h₁, E.agreesInColumn_push hB h₂⟩

/-- Trivial loops are carried to trivial loops. -/
lemma transfer_trivialLoop (ht : IsStatedTrivialLoop S.puncturedOrientation β α)
    (h : S.IsLinkIn E.source α) (h' : S.IsLinkIn E.source β) :
    IsStatedTrivialLoop T.puncturedOrientation (E.transfer β h') (E.transfer α h) := by
  obtain ⟨ψ, c, r, hψ, hc, h₀⟩ := ht
  obtain ⟨f, rfl, hf⟩ := E.exists_planeChart_part hψ
  set γ := (E.exists_part h').choose
  have hγ : IsOpensPart β γ := (E.exists_part h').choose_spec
  have hsupp : (E.transfer β h').support =
      opensFramed _ '' (framedMap E.partDiffeomorph '' (opensFramed _ ⁻¹' β.support)) := by
    rw [← hγ.1, ← StatedTangle.support_map]
    exact Tangle.support_pushOpens E.isEdgeReflecting_target _
  refine ⟨Subtype.val ∘ (E.partDiffeomorph ∘ f), c, r,
    (hf.map E.isOrientationPreserving_partDiffeomorph).pushOpens, ?_, ?_⟩
  · rw [hsupp]
    exact ((IsColumn.part (π := f ∘ Skein.planePoint) hc).map E.partDiffeomorph).pushOpens
  · have hends : (E.transfer β h').statedEnds =
        opensEnd _ '' ((fun q : ((S.puncturedPart E.source) × ℝ) × ℤˣ =>
          ((E.partDiffeomorph q.1.1, q.1.2), q.2)) '' (opensEnd _ ⁻¹' β.statedEnds)) := by
      rw [← hγ.2, ← StatedTangle.statedEnds_map]
      exact StatedTangle.statedEnds_pushOpens E.isEdgeReflecting_target _
    rw [hsupp, hends]
    exact E.agreesInColumn_push h h₀

end Relations

end LinkTransfer

end Canon.MarkedSurface

end
