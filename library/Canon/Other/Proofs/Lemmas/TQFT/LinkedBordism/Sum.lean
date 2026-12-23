import Canon.Other.Proofs.Lemmas.Manifold.Glue.Sum
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Basic
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Transport
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Units
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Weights

/-!
# Disjoint union of linked bordisms up to equivalence

Disjoint union respects equivalence, commutes with gluing, and the cylinders that exchange,
reassociate and drop an empty surface are natural.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.LinkedBordism

variable {S T U S' T' U' S'' T'' : ExtendedSurface}

/-- Disjoint union respects equivalence. -/
theorem IsEquivalent.sum {M M' : LinkedBordism S T} {N N' : LinkedBordism S' T'}
    (h : M.IsEquivalent M') (h' : N.IsEquivalent N') :
    (M.sum N).IsEquivalent (M'.sum N') := by
  obtain ⟨hw, φ, hφ, hin, hout, hl⟩ := h
  obtain ⟨hw', ψ, hψ, hin', hout', hl'⟩ := h'
  let Ψ : (M.sum N).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      (M'.sum N').bordism.carrier := φ.sumCongr ψ
  let f : M'.bordism.carrier → (M'.sum N').bordism.carrier := Sum.inl
  let g : N'.bordism.carrier → (M'.sum N').bordism.carrier := Sum.inr
  have hf : ∀ x, (collarModel 2).IsInteriorPoint x →
      IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ f x :=
    fun x _ => isLocalDiffeomorph_inl (M' := N'.bordism.carrier) x
  have hg : ∀ x, (collarModel 2).IsInteriorPoint x →
      IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ g x :=
    fun x _ => isLocalDiffeomorph_inr (M' := M'.bordism.carrier) x
  have hiM : ∀ i t, (collarModel 2).IsInteriorPoint
      (((M.link.mapAt φ.injective fun _ _ => φ.isLocalDiffeomorph _).band i t).proj) :=
    fun i t => isInteriorPoint_apply φ (M.isInteriorPoint_band i t)
  have hiN : ∀ i t, (collarModel 2).IsInteriorPoint
      (((N.link.mapAt ψ.injective fun _ _ => ψ.isLocalDiffeomorph _).band i t).proj) :=
    fun i t => isInteriorPoint_apply ψ (N.isInteriorPoint_band i t)
  have hd : Disjoint (f '' {x | (collarModel 2).IsInteriorPoint x})
      (g '' {x | (collarModel 2).IsInteriorPoint x}) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, hb⟩
    exact Sum.inr_ne_inl hb
  have h₁ : Disjoint (M'.link.mapAt (f := f) Sum.inl_injective fun i t =>
        hf _ (M'.isInteriorPoint_band i t)).image
      (N'.link.mapAt (f := g) Sum.inr_injective fun i t =>
        hg _ (N'.isInteriorPoint_band i t)).image := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    obtain ⟨j, u, hj⟩ := FramedLink.mem_image.1 hx'
    exact Sum.inr_ne_inl hj
  have h₀ : Disjoint ((M.link.mapAt φ.injective fun _ _ => φ.isLocalDiffeomorph _).mapAt
        (f := f) Sum.inl_injective fun i t => hf _ (hiM i t)).image
      ((N.link.mapAt ψ.injective fun _ _ => ψ.isLocalDiffeomorph _).mapAt
        (f := g) Sum.inr_injective fun i t => hg _ (hiN i t)).image := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    obtain ⟨j, u, hj⟩ := FramedLink.mem_image.1 hx'
    exact Sum.inr_ne_inl hj
  refine ⟨show M.weight + N.weight = M'.weight + N'.weight by rw [hw, hw'], Ψ,
    hφ.sumMap hψ (φ.mdifferentiable (by simp)) (ψ.mdifferentiable (by simp)),
    Bordism.eventuallyEq_sumProdMap hin hin', Bordism.eventuallyEq_sumProdMap hout hout', ?_⟩
  refine (FramedLink.isIsotopic_of_support_eq ?_).trans _ _ _ ((FramedLink.IsIsotopic.union_mapAt hl
    hl' (f := f) Sum.inl_injective hf hiM M'.isInteriorPoint_band (g := g) Sum.inr_injective hg hiN
      N'.isInteriorPoint_band hd h₀ h₁).trans _ _ _ (FramedLink.isIsotopic_of_support_eq ?_))
  · refine ((M.sum N).link.support_mapAt Ψ.injective fun _ _ => Ψ.isLocalDiffeomorph _).trans
      ((image_support_sum M N fun x _ => Ψ.mdifferentiable (by simp) x).trans ?_)
    refine Eq.trans ?_ (FramedLink.support_union _ _ h₀).symm
    refine congrArg₂ _ ?_ ?_
    · refine Eq.trans ?_ ((FramedLink.support_mapAt _ (f := f) Sum.inl_injective fun i t => hf _
          (hiM i t)).trans
        (congrArg _ (M.link.support_mapAt φ.injective fun _ _ => φ.isLocalDiffeomorph _))).symm
      exact (image_image_tangentMap (fun v _ => φ.mdifferentiable (by simp) _) fun v hv =>
        (hf _ (isInteriorPoint_apply φ (M.isInteriorPoint_of_mem_support hv))).mdifferentiableAt
          (by simp)).symm
    · refine Eq.trans ?_ ((FramedLink.support_mapAt _ (f := g) Sum.inr_injective fun i t => hg _
          (hiN i t)).trans
        (congrArg _ (N.link.support_mapAt ψ.injective fun _ _ => ψ.isLocalDiffeomorph _))).symm
      exact (image_image_tangentMap (fun v _ => ψ.mdifferentiable (by simp) _) fun v hv =>
        (hg _ (isInteriorPoint_apply ψ (N.isInteriorPoint_of_mem_support hv))).mdifferentiableAt
          (by simp)).symm
  · refine (FramedLink.support_union _ _ h₁).trans (Eq.trans ?_ (support_sum M' N').symm)
    exact congrArg₂ _ (M'.link.support_mapAt _ _) (N'.link.support_mapAt _ _)

/-- Gluing commutes with disjoint union up to equivalence. -/
theorem sum_comp_sum (M : LinkedBordism S T) (N : LinkedBordism T U) (M' : LinkedBordism S' T')
    (N' : LinkedBordism T' U') :
    ((M.comp N).sum (M'.comp N')).IsEquivalent ((M.sum M').comp (N.sum N')) := by
  have hS : Manifold.CollarGluing.SumData (M.bordism.gluing N.bordism)
      (M'.bordism.gluing N'.bordism)
      ((M.bordism.sum M'.bordism).gluing (N.bordism.sum N'.bordism)) :=
    ⟨fun _ => rfl, fun _ => rfl⟩
  let Φ : ((M.comp N).sum (M'.comp N')).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      ((M.sum M').comp (N.sum N')).bordism.carrier := hS.diffeomorph
  have hd : MDifferentiable (collarModel 2) (collarModel 2) Φ := Φ.mdifferentiable (by simp)
  refine isEquivalent_of_support_eq
    (WeightedBordism.weight_sum_comp_sum M.toWeightedBordism N.toWeightedBordism
      M'.toWeightedBordism N'.toWeightedBordism).symm Φ
    (hS.isOrientationPreserving_diffeomorph
      (a₁ := M.bordism.isOrientationPreserving_gluing₁ N.bordism)
      (a₂ := M.bordism.isOrientationReversing_gluing₂ N.bordism)
      (b₁ := M'.bordism.isOrientationPreserving_gluing₁ N'.bordism)
      (b₂ := M'.bordism.isOrientationReversing_gluing₂ N'.bordism)
      (c₁ := (M.bordism.sum M'.bordism).isOrientationPreserving_gluing₁ (N.bordism.sum N'.bordism))
      (c₂ := (M.bordism.sum M'.bordism).isOrientationReversing_gluing₂
        (N.bordism.sum N'.bordism)))
    (fun x => Eventually.of_forall ?_) (fun x => Eventually.of_forall ?_) ?_
  · rintro ⟨a | a, t⟩ <;> rfl
  · rintro ⟨a | a, t⟩ <;> rfl
  have hl : ∀ x, (collarModel 2).IsInteriorPoint x → MDifferentiableAt (collarModel 2)
      (collarModel 2) (Φ ∘ (Sum.inl : (M.comp N).bordism.carrier → _)) x := fun x _ =>
    (hd _).comp x ((isLocalDiffeomorph_inl (n := ∞)).mdifferentiable (by simp) x)
  have hr : ∀ x, (collarModel 2).IsInteriorPoint x → MDifferentiableAt (collarModel 2)
      (collarModel 2) (Φ ∘ (Sum.inr : (M'.comp N').bordism.carrier → _)) x := fun x _ =>
    (hd _).comp x ((isLocalDiffeomorph_inr (n := ∞)).mdifferentiable (by simp) x)
  rw [image_support_sum (M.comp N) (M'.comp N') fun x _ => hd x, image_support_comp M N hl,
    image_support_comp M' N' hr, support_comp (M.sum M') (N.sum N'),
    image_support_sum M M' fun x hx =>
      (isLocalDiffeomorphAt_inl (M.sum M').bordism (N.sum N').bordism
          hx).mdifferentiableAt (by simp),
    image_support_sum N N' fun x hx =>
      (isLocalDiffeomorphAt_inr (M.sum M').bordism (N.sum N').bordism
          hx).mdifferentiableAt (by simp),
    union_union_union_comm]
  rfl

/-- Exchanging the parts of a disjoint union commutes with the cylinders of the exchange. -/
theorem sum_comp_cylinder_sumComm (M : LinkedBordism S T) (M' : LinkedBordism S' T') :
    ((M.sum M').comp (cylinder (S := T.disjointUnion T') (T := T'.disjointUnion T)
        (Diffeomorph.sumComm (𝓡 2) T.surface.carrier ∞ T'.surface.carrier)
        (isOrientationPreserving_sumComm _ _ (n := ∞)))).IsEquivalent
      ((cylinder (S := S.disjointUnion S') (T := S'.disjointUnion S)
        (Diffeomorph.sumComm (𝓡 2) S.surface.carrier ∞ S'.surface.carrier)
        (isOrientationPreserving_sumComm _ _ (n := ∞))).comp (M'.sum M)) := by
  refine ((M.sum M').comp_cylinder _ _ (ExtendedSurface.preservesLagrangian_sumComm T T')).trans
    (IsEquivalent.trans ?_
      (cylinder_comp _ _ (ExtendedSurface.preservesLagrangian_sumComm S S') (M'.sum M)).symm)
  refine isEquivalent_of_support_eq (add_comm _ _)
    (Diffeomorph.sumComm (collarModel 2) M.bordism.carrier ∞ M'.bordism.carrier)
    (isOrientationPreserving_sumComm _ _) (fun x => Eventually.of_forall ?_)
    (fun x => Eventually.of_forall ?_) ?_
  · rintro ⟨a | a, t⟩ <;> rfl
  · rintro ⟨a | a, t⟩ <;> rfl
  refine (image_support_sum M M' fun x _ =>
    (Diffeomorph.sumComm (collarModel 2) M.bordism.carrier ∞ M'.bordism.carrier).mdifferentiable
      (by simp) x).trans ?_
  exact (support_sum M' M).trans (union_comm _ _) |>.symm

/-- Reassociating a disjoint union commutes with the cylinders of the reassociation. -/
theorem sum_comp_cylinder_sumAssoc (M : LinkedBordism S T) (M' : LinkedBordism S' T')
    (M'' : LinkedBordism S'' T'') :
    (((M.sum M').sum M'').comp (cylinder (S := (T.disjointUnion T').disjointUnion T'')
        (T := T.disjointUnion (T'.disjointUnion T''))
        (Diffeomorph.sumAssoc (𝓡 2) T.surface.carrier ∞ T'.surface.carrier T''.surface.carrier)
        (isOrientationPreserving_sumAssoc _ _ _ (n := ∞) (by simp)))).IsEquivalent
      ((cylinder (S := (S.disjointUnion S').disjointUnion S'')
        (T := S.disjointUnion (S'.disjointUnion S''))
        (Diffeomorph.sumAssoc (𝓡 2) S.surface.carrier ∞ S'.surface.carrier S''.surface.carrier)
        (isOrientationPreserving_sumAssoc _ _ _ (n := ∞) (by simp))).comp
          (M.sum (M'.sum M''))) := by
  refine (((M.sum M').sum M'').comp_cylinder _ _
      (ExtendedSurface.preservesLagrangian_sumAssoc T T' T'')).trans (IsEquivalent.trans ?_
    (cylinder_comp _ _ (ExtendedSurface.preservesLagrangian_sumAssoc S S' S'')
      (M.sum (M'.sum M''))).symm)
  let Φ : ((M.sum M').sum M'').bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      (M.sum (M'.sum M'')).bordism.carrier :=
    Diffeomorph.sumAssoc (collarModel 2) M.bordism.carrier ∞ M'.bordism.carrier M''.bordism.carrier
  have hd : MDifferentiable (collarModel 2) (collarModel 2) Φ := Φ.mdifferentiable (by simp)
  refine isEquivalent_of_support_eq (add_assoc _ _ _) Φ
    (isOrientationPreserving_sumAssoc _ _ _ (by simp)) (fun x => Eventually.of_forall ?_)
    (fun x => Eventually.of_forall ?_) ?_
  · rintro ⟨(a | a) | a, t⟩ <;> rfl
  · rintro ⟨a | a | a, t⟩ <;> rfl
  have hl : ∀ x, (collarModel 2).IsInteriorPoint x → MDifferentiableAt (collarModel 2)
      (collarModel 2) (Φ ∘ (Sum.inl : (M.sum M').bordism.carrier → _)) x := fun x _ =>
    (hd _).comp x ((isLocalDiffeomorph_inl (n := ∞)).mdifferentiable (by simp) x)
  show tangentMap (collarModel 2) (collarModel 2) Φ '' ((M.sum M').sum M'').link.support =
    (M.sum (M'.sum M'')).link.support
  rw [image_support_sum (M.sum M') M'' fun x _ => hd x, image_support_sum M M' hl,
    support_sum M (M'.sum M''), image_support_sum M' M'' fun x _ =>
      (isLocalDiffeomorph_inr (n := ∞)).mdifferentiable (by simp) x, union_assoc]
  rfl

/-- Dropping an empty surface commutes with its cylinder. -/
theorem sum_comp_cylinder_sumEmpty (M : LinkedBordism S T) :
    ((M.sum (cylinder (S := ExtendedSurface.empty) (T := ExtendedSurface.empty)
        (Diffeomorph.refl (𝓡 2) ExtendedSurface.empty.surface.carrier ∞)
        (isOrientationPreserving_id _))).comp (cylinder (S := T.disjointUnion ExtendedSurface.empty)
        (T := T) (Diffeomorph.sumEmpty (𝓡 2) T.surface.carrier
          (M' := ExtendedSurface.empty.surface.carrier) ∞)
        (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp)))).IsEquivalent
      ((cylinder (S := S.disjointUnion ExtendedSurface.empty) (T := S)
        (Diffeomorph.sumEmpty (𝓡 2) S.surface.carrier
          (M' := ExtendedSurface.empty.surface.carrier) ∞)
        (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))).comp M) := by
  let E := cylinder (S := ExtendedSurface.empty) (T := ExtendedSurface.empty)
    (Diffeomorph.refl (𝓡 2) ExtendedSurface.empty.surface.carrier ∞) (isOrientationPreserving_id _)
  have : IsEmpty E.bordism.carrier := ⟨fun p => isEmptyElim p.1⟩
  refine ((M.sum E).comp_cylinder _ _ (ExtendedSurface.preservesLagrangian_sumEmpty T)).trans
    (IsEquivalent.trans ?_
      (cylinder_comp _ _ (ExtendedSurface.preservesLagrangian_sumEmpty S) M).symm)
  let Φ : (M.sum E).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M.bordism.carrier :=
    Diffeomorph.sumEmpty (collarModel 2) M.bordism.carrier (M' := E.bordism.carrier) ∞
  refine isEquivalent_of_support_eq (add_zero _) Φ
    (isOrientationPreserving_sumEmpty _ _ (by simp)) (fun x => Eventually.of_forall ?_)
    (fun x => Eventually.of_forall ?_) ?_
  · rintro ⟨a | a, t⟩
    · rfl
    · exact isEmptyElim a
  · exact fun _ => rfl
  show tangentMap (collarModel 2) (collarModel 2) Φ '' (M.sum E).link.support = M.link.support
  rw [image_support_sum M E fun x _ => Φ.mdifferentiable (by simp) x, show E.link.support = ∅
      from support_cylinder _ _, image_empty,
    union_empty]
  show tangentMap (collarModel 2) (collarModel 2) id '' M.link.support = M.link.support
  rw [tangentMap_id, image_id]

end Canon.LinkedBordism

end
