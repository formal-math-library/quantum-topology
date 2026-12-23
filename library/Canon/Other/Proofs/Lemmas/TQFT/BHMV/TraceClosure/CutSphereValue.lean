import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ConnectedFiniteness
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StandardPairFinite
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.Closure
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.Squeeze
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Join

/-!
# Values of the sphere cut along two parallel copies of a surface

The bent cylinder with a skein, glued to the two outer pieces of the cut sphere with links, is the
sphere with the squeezed skein next to the two links, so a skein killed by the representation
pairs to zero with the two outer pieces.

## Main definitions

* `Canon.StandardPair.outerPart`, `Canon.StandardPair.innerPart`: the two outer pieces.

## Main results

* `Canon.StandardPair.pairing_join_eq_zero`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.StandardPair

variable {genera : List ℕ} {p₀ : standardHandlebodyUnion genera}

variable {T : ClosedOrientedManifold 2}
  {c : T.reverse.carrier × openUnitInterval → standardHandlebodyUnion genera}
  (hc : IsBoundaryCollar (Skein.thickeningOrientation T.reverse.orientation)
    (standardHandlebodyOrientation genera) c) (hp₀ : p₀ ∉ range c)
  (l' : Submodule ℝ (RealFirstCohomology T.reverse.carrier))
  (hl' : IsLagrangian T.reverse.cupForm l')
  (l : Submodule ℝ (RealFirstCohomology T.carrier)) (hl : IsLagrangian T.cupForm l)

/-- The complement of the translate, as a filling of the reversed surface. -/
abbrev outerPart : WeightedBordism ExtendedSurface.empty ⟨T.reverse, l', hl'⟩ :=
  ⟨(complement (isBoundaryCollar_shiftCollar hc) (notMem_range_shiftCollar hp₀)).flip, 0⟩

/-- The handlebodies read backwards, as a filling of the surface. -/
abbrev innerPart : WeightedBordism ExtendedSurface.empty ⟨T, l, hl⟩ :=
  ⟨(handlebodies (p₀ := p₀) hc).reverse, 0⟩

/-- The point at infinity of the complement of the translate. -/
def infinityPoint : (outerPart hc hp₀ l' hl').bordism.carrier :=
  (⟨0, .inl rfl⟩ : ((reverseDomain (isBoundaryCollar_shiftCollar hc)).outside
    (zero_mem_carrier _ (notMem_range_shiftCollar hp₀))
    (zero_notMem_range _ (notMem_range_shiftCollar hp₀))).Space)

/-- A framed point of the handlebodies off their boundary lies below the middle height. -/
theorem nearMap_notMem_image {z : (handlebodies (p₀ := p₀) hc).carrier}
    (hz : (collarModel 2).IsInteriorPoint z) :
    nearMap (S := ⟨T, l, hl⟩) hc z ∉ c '' (univ ×ˢ Ici (height 0)) := by
  rintro ⟨⟨y, t⟩, ⟨-, ht⟩, hyt⟩
  obtain ⟨q, hq, hqz⟩ := nearMap_mem_lowerPart (S := ⟨T, l, hl⟩) hc z
  obtain rfl : q = c (y, t) := (Subtype.ext hqz).trans hyt.symm
  have ht0 : height 0 = t := le_antisymm ht (not_lt.1 fun h => hq ⟨(y, t), ⟨mem_univ _, h⟩, rfl⟩)
  subst ht0
  refine (LinkedBordism.notMem_zeroSections (handlebodies (p₀ := p₀) hc) hz).1
    ⟨y, (reverseDomain (p₀ := p₀) hc).val_injective ?_⟩
  show (reverseDomain (p₀ := p₀) hc).collarMap (y, Manifold.halfLineCoord 0) =
    (reverseDomain (p₀ := p₀) hc).val z
  rw [Manifold.halfLineCoord_eq_zero.2 rfl]
  show (c (y, height 0) : EuclideanSpace ℝ (Fin 3)) - p₀ = _
  rw [hyt]
  exact add_sub_cancel_right _ _

variable {p : ℕ} {a : ℂˣ}
  {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}

/-- The bent cylinder with a skein killed by the representation pairs to zero with the two outer
pieces of the cut sphere, whatever their links. -/
theorem pairing_join_eq_zero [Nonempty T.carrier] (hp : 3 ≤ p)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    {B : bhmvSpace θ (ExtendedSurface.disjointUnion ⟨T.reverse, l', hl'⟩ ⟨T, l, hl⟩) →ₗ[ℂ]
      bhmvSpace θ (ExtendedSurface.disjointUnion ⟨T.reverse, l', hl'⟩ ⟨T, l, hl⟩) →ₗ⋆[ℂ] ℂ}
    (hB : ∀ x y, B (bhmvSpace.vector θ x) (bhmvSpace.vector θ y) = θ (x.comp y.reverse))
    (q : SkeinModule (I := collarModel 2) (Bordism.bentCylinder T).orientation ℂ a →ₗ[ℂ]
      bhmvSpace θ (ExtendedSurface.disjointUnion ⟨T.reverse, l', hl'⟩ ⟨T, l, hl⟩))
    (hq : ∀ (L : FramedLink (collarModel 2) (Bordism.bentCylinder T).carrier)
      (hL : ∀ i t, (L.band i t).proj ∈ (collarModel 2).interior (Bordism.bentCylinder T).carrier),
      q (SkeinModule.mk (I := collarModel 2) (Bordism.bentCylinder T).orientation ℂ a L) =
        bhmvSpace.vector θ ((⟨Bordism.bentCylinder T, 0⟩ : WeightedBordism ExtendedSurface.empty
          (ExtendedSurface.disjointUnion ⟨T.reverse, l', hl'⟩ ⟨T, l, hl⟩)).withLink L hL))
    {x : SkeinAlgebra T.reverse.orientation ℂ a} (hx : bhmvRepresentation ℂ a hc x = 0)
    (Lv : FramedLink (collarModel 2) (outerPart hc hp₀ l' hl').bordism.carrier) (hLv)
    (hLv' : ∀ i t, (Lv.band i t).proj ≠ infinityPoint hc hp₀ l' hl')
    (Lu : FramedLink (collarModel 2) (innerPart (p₀ := p₀) hc l hl).bordism.carrier) (hLu) :
    B (q (SkeinModule.map ℂ a TraceClosure.contMDiff_cylinderMap
        TraceClosure.injective_cylinderMap TraceClosure.isOrientationPreserving_cylinderMap x))
      (bhmvSpace.vector θ (((outerPart hc hp₀ l' hl').withLink Lv hLv).join
        ((innerPart (p₀ := p₀) hc l hl).withLink Lu hLu))) = 0 := by
  have hinv : ∀ {W W'}, LinkedBordism.IsEquivalent W W' → θ W = θ W' :=
    fun {W W'} h => LinkedBordism.thetaValue_congr hp ha hθ h
  have : ConnectedSpace orientedSphereThree.carrier := Subtype.connectedSpace
    (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
      zero_le_one)
  obtain ⟨Φ, hΦ, -⟩ := orientedSphereThree.exists_pairFunctional hp ha
  let Su : ExtendedSurface := ⟨T, l, hl⟩
  let hc' := isBoundaryCollar_shiftCollar hc
  let hp' := notMem_range_shiftCollar hp₀
  let O := (reverseDomain hc').outside (zero_mem_carrier hc' hp') (zero_notMem_range hc' hp')
  have hLv0 : ∀ i t, O.val (Lv.band i t).proj ≠ 0 := fun i t h =>
    hLv' i t (O.val_injective h)
  have hLvi : ∀ i t, (Lv.band i t).proj ∈
      (collarModel 2).interior (complement (S := T) hc' hp').carrier := hLv
  let F := farLink (S := Su) hc' hp' Lv hLvi hLv0
  have hF : Disjoint F.image (IsBoundaryCollar.lowerPart (shiftCollar c) (height 0)) :=
    disjoint_farLink_lowerPart (S := Su) hc' hp' Lv
  let Ku : FramedLink (𝓡 3) (standardHandlebodyUnion genera) :=
    Lu.map (contMDiff_nearMap (S := Su) hc) (injective_nearMap (S := Su) hc)
    (isOrientationPreserving_nearMap (p₀ := p₀) (S := Su) hc).injective_mfderiv
  have hKu : Disjoint Ku.image (c '' (univ ×ˢ Ici (height 0))) := disjoint_left.2 fun z hz => by
    obtain ⟨w, hw, rfl⟩ := (FramedLink.image_map Lu (contMDiff_nearMap (S := Su) hc)
      (injective_nearMap (S := Su) hc) _).subset hz
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hw
    exact nearMap_notMem_image hc l hl (hLu i t)
  have hd : Disjoint (Ku.map contMDiff_subtype_val Subtype.val_injective
      (isOrientationPreserving_standardHandlebodyOrientation genera).injective_mfderiv).image
        F.image := by
    refine (hF.mono_right ?_).symm
    rw [FramedLink.image_map]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, -, rfl⟩ := (FramedLink.image_map Lu (contMDiff_nearMap (S := Su) hc)
      (injective_nearMap (S := Su) hc) _).subset hw
    exact lowerPart_subset_shift (nearMap_mem_lowerPart (S := Su) hc z)
  have hj : Disjoint ((Ku.map contMDiff_subtype_val Subtype.val_injective
      (isOrientationPreserving_standardHandlebodyOrientation genera).injective_mfderiv).union F
        hd).image (range (Subtype.val ∘ squeeze c)) := by
    rw [FramedLink.image_union, FramedLink.image_map]
    refine Disjoint.union_left (disjoint_left.2 ?_) (hF.mono_right (range_val_squeeze_subset hc))
    rintro _ ⟨w, hw, rfl⟩ ⟨r, hr⟩
    exact disjoint_left.1 hKu hw
      ⟨(r.1, height (-(r.2 : ℝ))), ⟨mem_univ _, (height_neg_mem r.2).1.le⟩,
      (squeeze_apply r).symm.trans (Subtype.ext hr)⟩
  let U := SkeinModule.unionMap ℂ a (contMDiff_subtype_val.comp (contMDiff_squeeze hc))
    (Subtype.val_injective.comp (injective_squeeze hc)) (isOrientationPreserving_val_squeeze hc)
    _ hj
  let σ := sphereShift (p₀ : EuclideanSpace ℝ (Fin 3))
  have hσ := isLocalDiffeomorph_sphereShift (p₀ : EuclideanSpace ℝ (Fin 3))
  let mσ := SkeinModule.map ℂ a hσ.contMDiff (injective_sphereShift _)
    (isOrientationPreserving_sphereShift (p₀ : EuclideanSpace ℝ (Fin 3)))
  obtain ⟨Ψ, hΨl, hΨf, hΨn, hΨo⟩ := exists_diffeomorph_cutSphere hc hp₀
  let Y := LinkedBordism.precomp LinkedBordism.emptyDouble (fun z => isEmptyElim z)
    (((outerPart hc hp₀ l' hl').withLink Lv hLv).sum
      ((innerPart (p₀ := p₀) hc l hl).withLink Lu hLu))
  have hY : bhmvSpace.vector θ (((outerPart hc hp₀ l' hl').withLink Lv hLv).join
      ((innerPart (p₀ := p₀) hc l hl).withLink Lu hLu)) = bhmvSpace.vector θ Y :=
    bhmvSpace.vector_congr hinv (LinkedBordism.cylinder_comp _ _
      (LinkedBordism.preservesLagrangian_of_isEmpty (S := ExtendedSurface.empty) inferInstance _) _)
  let x₀ : WeightedBordism ExtendedSurface.empty
      (ExtendedSurface.disjointUnion ⟨T.reverse, l', hl'⟩ ⟨T, l, hl⟩) :=
    ⟨Bordism.bentCylinder T, 0⟩
  let w : ℤ := (x₀.comp Y.toWeightedBordism.reverse).weight
  rw [hY]
  refine Eq.trans (LinearMap.congr_fun (SkeinModule.hom_ext
    (o := Skein.thickeningOrientation T.reverse.orientation)
    (g := (B.flip (bhmvSpace.vector θ Y)).comp (q.comp (SkeinModule.map ℂ a
      TraceClosure.contMDiff_cylinderMap TraceClosure.injective_cylinderMap
      TraceClosure.isOrientationPreserving_cylinderMap)))
    (h := (LinkDiagram.bhmvKappa p a ^ w) • Φ.comp (mσ.comp U)) fun L => ?_) x) ?_
  swap
  · show LinkDiagram.bhmvKappa p a ^ w * Φ (mσ (U x)) = 0
    rw [show U x = 0 from unionMap_squeeze_eq_zero hc hx Ku hKu F hF hd hj]
    exact mul_eq_zero_of_right _ ((congrArg Φ (map_zero mσ)).trans (map_zero Φ))
  have hK : ∀ i t, ((L.map TraceClosure.contMDiff_cylinderMap TraceClosure.injective_cylinderMap
      TraceClosure.isOrientationPreserving_cylinderMap.injective_mfderiv).band i t).proj ∈
        (collarModel 2).interior (Bordism.bentCylinder T).carrier :=
    fun i t => TraceClosure.isInteriorPoint_cylinderMap _
  show B (q (SkeinModule.map ℂ a _ _ _ (SkeinModule.mk _ ℂ a L))) (bhmvSpace.vector θ Y) =
    LinkDiagram.bhmvKappa p a ^ w * Φ (mσ (U (SkeinModule.mk _ ℂ a L)))
  simp only [U, mσ]
  rw [SkeinModule.map_mk, hq _ hK, hB, SkeinModule.unionMap_mk, SkeinModule.map_mk]
  set W := ((x₀.withLink _ hK).comp Y.reverse)
  let Ψ' : W.bordism.carrier ≃ₘ^∞⟮collarModel 2, 𝓡 3⟯ SphereThree := Ψ
  refine LinkedBordism.thetaValue_eq_apply_of_diffeomorph hθ hΦ W Ψ' hΨo _ ?_
  have hσd : ∀ v, MDifferentiableAt (𝓡 3) (𝓡 3) σ v := hσ.mdifferentiable (by simp)
  refine Eq.trans ?_ ((FramedLink.support_map _ _ _ _).trans (congrArg (image _)
    ((FramedLink.support_union _ _ _).trans (congrArg₂ (· ∪ ·) (FramedLink.support_map _ _ _ _)
      ((FramedLink.support_union _ _ _).trans (congrArg (· ∪ _)
      ((FramedLink.support_map _ _ _ _).trans
        (congrArg (image _) (FramedLink.support_map _ _ _ _))))))))).symm
  rw [image_union, image_union]
  refine (LinkedBordism.image_support_comp _ _ (g := Ψ')
    fun x _ => Ψ'.mdifferentiable (by simp) x).trans ?_
  refine congrArg₂ (· ∪ ·) ?_ ?_
  · refine (congrArg (image _) (FramedLink.support_map L TraceClosure.contMDiff_cylinderMap
      TraceClosure.injective_cylinderMap
      TraceClosure.isOrientationPreserving_cylinderMap.injective_mfderiv)).trans ?_
    refine (image_image_tangentMap
      (fun v _ => TraceClosure.contMDiff_cylinderMap.mdifferentiable (by simp) _) ?_).trans
      (Eq.trans ?_ (image_image_tangentMap (fun v _ => ((contMDiff_subtype_val.comp
        (contMDiff_squeeze hc)) v.proj).mdifferentiableAt (by simp)) fun v _ => hσd _).symm)
    · intro v hv
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
      exact (Ψ'.mdifferentiable (by simp) _).comp _ ((LinkedBordism.isLocalDiffeomorphAt_inl _ _
        (hK i t)).mdifferentiableAt (by simp))
    refine image_tangentMap_congr fun v _ => .of_forall fun z => ?_
    refine (hΨl _).trans ?_
    show toSphereThree ((c (z.1, height (1 - (z.2 : ℝ) - 1)) : EuclideanSpace ℝ (Fin 3)) - p₀) =
      toSphereThree ((squeeze c z : EuclideanSpace ℝ (Fin 3)) - p₀)
    rw [squeeze_apply, sub_sub_cancel_left]
  have hg : ∀ z, (collarModel 2).IsInteriorPoint z → MDifferentiableAt (collarModel 2) (𝓡 3)
      (Ψ' ∘ ((Bordism.bentCylinder T).gluing (cutFilling hc hp₀).reverse).inr) z := fun z hz =>
    (Ψ'.mdifferentiable (by simp) _).comp z (((Bordism.bentCylinder T).gluing
      (cutFilling hc hp₀).reverse).isLocalDiffeomorphAt_inr
        (LinkedBordism.notMem_zeroSections (cutFilling hc hp₀).reverse hz).1
      |>.mdifferentiableAt (by simp))
  refine (LinkedBordism.image_support_sum ((outerPart hc hp₀ l' hl').withLink Lv hLv)
    ((innerPart (p₀ := p₀) hc l hl).withLink Lu hLu)
    (g := Ψ' ∘ ((Bordism.bentCylinder T).gluing (cutFilling hc hp₀).reverse).inr) hg).trans ?_
  rw [union_comm]
  refine congrArg₂ (· ∪ ·) ?_ ?_
  · refine Eq.trans ?_ ((congrArg (image _) (image_image_tangentMap
      (fun v _ => (contMDiff_nearMap (S := Su) hc).mdifferentiable (by simp) _)
      fun v _ => (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)).trans
      (image_image_tangentMap (fun v _ => ((contMDiff_subtype_val.comp
        (contMDiff_nearMap (S := Su) (p₀ := p₀) hc)) v.proj).mdifferentiableAt (by simp))
        fun v _ => hσd _)).symm
    refine image_tangentMap_congr fun v _ => .of_forall fun z => ?_
    refine (hΨn z).trans (congrArg toSphereThree ?_)
    exact (add_sub_cancel_right _ _).symm
  · refine Eq.trans ?_ ((congrArg (image _) (show F.support = tangentMap (collarModel 2) (𝓡 3)
      (farMap (S := Su) hc' hp') '' Lv.support from FramedLink.support_mapAt Lv _ _)).trans
        (image_image_tangentMap (fun v hv => ?_) fun v _ => hσd _)).symm
    swap
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
      exact (isLocalDiffeomorphAt_farMap (S := Su) hc' hp' (hLvi i t)
        (hLv0 i t)).mdifferentiableAt (by simp)
    refine image_tangentMap_congr fun v hv => ?_
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
    filter_upwards [O.continuous_val.continuousAt.preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds (hLv0 i t))] with z hz
    refine (hΨf z).trans ?_
    show Tie.farPoint (O.val z) = toSphereThree (_ + _ - _)
    rw [add_sub_cancel_right, Tie.toSphereThree_inversion hz]

end Canon.StandardPair

end
