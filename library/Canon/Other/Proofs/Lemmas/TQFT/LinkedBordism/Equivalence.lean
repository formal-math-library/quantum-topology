import Canon.Other.Proofs.Lemmas.Manifold.Glue.Congr
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.MapAtIsotopy
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationEnds
import Canon.Other.Proofs.TQFT.Weighted.LinkedBordism

/-!
# Equivalence of linked bordisms

Equivalence is an equivalence relation and gluing respects it.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.LinkedBordism

variable {S T U : ExtendedSurface}

/-- The link of a linked bordism lies in the interior. -/
theorem isInteriorPoint_band (M : LinkedBordism S T) (i : Fin M.link.numComponents) (t : ℝ) :
    (collarModel 2).IsInteriorPoint (M.link.band i t).proj :=
  M.link_subset_interior (M.link.proj_band_mem_image i t)

/-- A diffeomorphism carries interior points to interior points. -/
theorem isInteriorPoint_apply {W W' : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
    [IsManifold (collarModel 2) ∞ W] [TopologicalSpace W']
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W']
    [IsManifold (collarModel 2) ∞ W'] (φ : W ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ W') {x : W}
    (hx : (collarModel 2).IsInteriorPoint x) : (collarModel 2).IsInteriorPoint (φ x) :=
  ((φ.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)).1 hx

/-- Every linked bordism is equivalent to itself. -/
theorem IsEquivalent.refl (M : LinkedBordism S T) : M.IsEquivalent M :=
  ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun _ => .rfl, fun _ => .rfl,
    FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => by
      show M.link.band i t = tangentMap (collarModel 2) (collarModel 2) id (M.link.band i t)
      rw [tangentMap_id]
      rfl⟩

/-- Equivalence is symmetric. -/
theorem IsEquivalent.symm {M N : LinkedBordism S T} (h : M.IsEquivalent N) : N.IsEquivalent M := by
  obtain ⟨hw, φ, hφ, hin, hout, hl⟩ := h
  refine ⟨hw.symm, φ.symm, hφ.symm_diffeomorph,
    fun x => (hin x).mono fun p hp => φ.symm_apply_eq.2 hp.symm,
    fun y => (hout y).mono fun p hp => φ.symm_apply_eq.2 hp.symm, ?_⟩
  refine (FramedLink.IsIsotopic.mapAt (Relation.EqvGen.symm _ _ hl) φ.symm.injective
    (fun x _ => φ.symm.isLocalDiffeomorph x) N.isInteriorPoint_band
    (fun i t => isInteriorPoint_apply φ (M.isInteriorPoint_band i t))).trans _ _ _ ?_
  refine FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => ?_
  show M.link.band i t = tangentMap (collarModel 2) (collarModel 2) φ.symm
    (tangentMap (collarModel 2) (collarModel 2) φ (M.link.band i t))
  rw [← tangentMap_comp_at _ (φ.symm.mdifferentiable (by simp) _)
    (φ.mdifferentiable (by simp) _), show φ.symm ∘ φ = id from funext φ.symm_apply_apply,
    tangentMap_id]
  rfl

/-- Equivalence is transitive. -/
theorem IsEquivalent.trans {M N P : LinkedBordism S T} (h : M.IsEquivalent N)
    (h' : N.IsEquivalent P) : M.IsEquivalent P := by
  obtain ⟨hw, φ, hφ, hin, hout, hl⟩ := h
  obtain ⟨hw', ψ, hψ, hin', hout', hl'⟩ := h'
  refine ⟨hw.trans hw', φ.trans ψ,
    hψ.comp hφ (ψ.mdifferentiable (by simp)) (φ.mdifferentiable (by simp)),
    fun x => ?_, fun y => ?_, ?_⟩
  · filter_upwards [hin x, hin' x] with p hp hp'
    simp_all
  · filter_upwards [hout y, hout' y] with p hp hp'
    simp_all
  refine Relation.EqvGen.trans _ _ _ ?_ hl'
  refine Relation.EqvGen.trans _ _ _ ?_
    (FramedLink.IsIsotopic.mapAt hl ψ.injective (fun x _ => ψ.isLocalDiffeomorph x)
      (fun i t => isInteriorPoint_apply φ (M.isInteriorPoint_band i t)) N.isInteriorPoint_band)
  refine FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => ?_
  show tangentMap (collarModel 2) (collarModel 2) ψ
      (tangentMap (collarModel 2) (collarModel 2) φ (M.link.band i t)) =
    tangentMap (collarModel 2) (collarModel 2) (ψ ∘ φ) (M.link.band i t)
  exact (tangentMap_comp_at _ (ψ.mdifferentiable (by simp) _)
    (φ.mdifferentiable (by simp) _)).symm

/-- The images of the interiors in a composite are disjoint. -/
theorem disjoint_interior_images (W : Bordism S.surface T.surface)
    (V : Bordism T.surface U.surface) :
    Disjoint ((W.gluing V).inl '' {x | (collarModel 2).IsInteriorPoint x})
      ((W.gluing V).inr '' {x | (collarModel 2).IsInteriorPoint x}) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨a, ha, rfl⟩ ⟨b, -, hb⟩
  exact (W.gluing V).inl_ne_inr (notMem_zeroSections W ha).2 hb.symm

/-- Gluing respects equivalence. -/
theorem IsEquivalent.comp {M M' : LinkedBordism S T} {N N' : LinkedBordism T U}
    (h : M.IsEquivalent M') (h' : N.IsEquivalent N') :
    (M.comp N).IsEquivalent (M'.comp N') := by
  obtain ⟨hw, φ, hφ, hin, hout, hl⟩ := h
  obtain ⟨hw', ψ, hψ, hin', hout', hl'⟩ := h'
  let G := M.bordism.gluing N.bordism
  let G' := M'.bordism.gluing N'.bordism
  let Φ : (M.comp N).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      (M'.comp N').bordism.carrier := Manifold.CollarGluing.congr (G := G) (G' := G') hout hin'
  refine ⟨?_, Φ,
    Manifold.CollarGluing.isOrientationPreserving_congr
      (hc₁ := M.bordism.isOrientationPreserving_gluing₁ N.bordism)
      (hc₂ := M.bordism.isOrientationReversing_gluing₂ N.bordism)
      (hc₁' := M'.bordism.isOrientationPreserving_gluing₁ N'.bordism)
      (hc₂' := M'.bordism.isOrientationReversing_gluing₂ N'.bordism)
      hout hin' hφ hψ,
    fun x => (hin x).mono fun p hp => congrArg G'.inl hp,
    fun z => (hout' z).mono fun p hp => congrArg G'.inr hp, ?_⟩
  · show M.weight + N.weight - maslovIndex _ _ _ _ = M'.weight + N'.weight - maslovIndex _ _ _ _
    have e₁ : M.bordism.IsEquivalent M'.bordism := ⟨φ, hφ, hin, hout⟩
    have e₂ : N.bordism.IsEquivalent N'.bordism := ⟨ψ, hψ, hin', hout'⟩
    rw [hw, hw', M.bordism.pushLagrangian_eq, M'.bordism.pushLagrangian_eq,
      N.bordism.pullLagrangian_eq, N'.bordism.pullLagrangian_eq, e₁.boundaryRelation_eq,
      e₂.boundaryRelation_eq]
  have hl₀ : ∀ x : M'.bordism.carrier, (collarModel 2).IsInteriorPoint x →
      IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ G'.inl x :=
    fun x hx => G'.isLocalDiffeomorphAt_inl (notMem_zeroSections M'.bordism hx).2
  have hr₀ : ∀ x : N'.bordism.carrier, (collarModel 2).IsInteriorPoint x →
      IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ G'.inr x :=
    fun x hx => G'.isLocalDiffeomorphAt_inr (notMem_zeroSections N'.bordism hx).1
  have hiM : ∀ i t, (collarModel 2).IsInteriorPoint
      (((M.link.mapAt φ.injective fun _ _ => φ.isLocalDiffeomorph _).band i t).proj) :=
    fun i t => isInteriorPoint_apply φ (M.isInteriorPoint_band i t)
  have hiN : ∀ i t, (collarModel 2).IsInteriorPoint
      (((N.link.mapAt ψ.injective fun _ _ => ψ.isLocalDiffeomorph _).band i t).proj) :=
    fun i t => isInteriorPoint_apply ψ (N.isInteriorPoint_band i t)
  have hd : Disjoint
      ((M.link.mapAt φ.injective fun _ _ => φ.isLocalDiffeomorph _).mapAt G'.inl_injective
        fun i t => hl₀ _ (hiM i t)).image
      ((N.link.mapAt ψ.injective fun _ _ => ψ.isLocalDiffeomorph _).mapAt G'.inr_injective
        fun i t => hr₀ _ (hiN i t)).image := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    obtain ⟨j, u, hj⟩ := FramedLink.mem_image.1 hx'
    exact G'.inl_ne_inr (notMem_zeroSections M'.bordism (hiM i t)).2 hj.symm
  refine Relation.EqvGen.trans _ _ _ ?_
    (FramedLink.IsIsotopic.union_mapAt hl hl' G'.inl_injective hl₀ hiM M'.isInteriorPoint_band
      G'.inr_injective hr₀ hiN N'.isInteriorPoint_band
      (disjoint_interior_images M'.bordism N'.bordism) hd (M'.disjoint_linkLeft_linkRight N'))
  refine FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => ?_
  show Fin.append
      (fun i t => tangentMap (collarModel 2) (collarModel 2) G'.inl
        (tangentMap (collarModel 2) (collarModel 2) φ (M.link.band i t)))
      (fun i t => tangentMap (collarModel 2) (collarModel 2) G'.inr
        (tangentMap (collarModel 2) (collarModel 2) ψ (N.link.band i t))) i t =
    tangentMap _ _ _ (Fin.append (M.linkLeft N).band (M.linkRight N).band i t)
  induction i using Fin.addCases with
  | left i =>
    refine (congrFun (Fin.append_left _ _ i) t).trans ?_
    refine Eq.trans ?_ (congrArg _ (congrFun (Fin.append_left _ _ i) t)).symm
    show tangentMap (collarModel 2) (collarModel 2) G'.inl
        (tangentMap (collarModel 2) (collarModel 2) φ (M.link.band i t)) =
      tangentMap _ _ _ (tangentMap (collarModel 2) (collarModel 2) G.inl (M.link.band i t))
    refine (tangentMap_comp_at _ ((hl₀ _ (hiM i t)).mdifferentiableAt (by simp))
      (φ.mdifferentiable (by simp) _)).symm.trans (Eq.trans ?_ (tangentMap_comp_at _
        (Φ.mdifferentiable (by simp) _)
        ((G.isLocalDiffeomorphAt_inl
          (notMem_zeroSections M.bordism (M.isInteriorPoint_band i t)).2).mdifferentiableAt
          (by simp))))
    exact congrArg (fun f => tangentMap (collarModel 2) (collarModel 2) f (M.link.band i t))
      (funext fun w => (Manifold.CollarGluing.congr_inl (G := G) (G' := G') hout hin' w).symm)
  | right i =>
    refine (congrFun (Fin.append_right _ _ i) t).trans ?_
    refine Eq.trans ?_ (congrArg _ (congrFun (Fin.append_right _ _ i) t)).symm
    show tangentMap (collarModel 2) (collarModel 2) G'.inr
        (tangentMap (collarModel 2) (collarModel 2) ψ (N.link.band i t)) =
      tangentMap _ _ _ (tangentMap (collarModel 2) (collarModel 2) G.inr (N.link.band i t))
    refine (tangentMap_comp_at _ ((hr₀ _ (hiN i t)).mdifferentiableAt (by simp))
      (ψ.mdifferentiable (by simp) _)).symm.trans (Eq.trans ?_ (tangentMap_comp_at _
        (Φ.mdifferentiable (by simp) _)
        ((G.isLocalDiffeomorphAt_inr
          (notMem_zeroSections N.bordism (N.isInteriorPoint_band i t)).1).mdifferentiableAt
          (by simp))))
    exact congrArg (fun f => tangentMap (collarModel 2) (collarModel 2) f (N.link.band i t))
      (funext fun w => (Manifold.CollarGluing.congr_inr (G := G) (G' := G') hout hin' w).symm)

end Canon.LinkedBordism

end
