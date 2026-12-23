import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.Height.Interpolation
import Canon.Other.Proofs.Lemmas.Skein.Threading.Union
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StandardPush
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.SphereCut
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Transport
import Canon.Other.Proofs.TQFT.BHMV.Representation

/-!
# Skeins between two parallel copies of a surface

The thickened surface squeezed between a surface in standard position and its translate lies in
space between the two. A skein killed by the representation on the state space gives zero there,
next to any link on the inner side and any link on the outer side.

## Main definitions

* `Canon.StandardPair.squeeze`: the thickened surface between the two copies.

## Main results

* `Canon.StandardPair.unionMap_squeeze_eq_zero`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.StandardPair

variable {genera : List ℕ} {S : ClosedOrientedManifold 2}
  {c : S.carrier × openUnitInterval → standardHandlebodyUnion genera}
  (hc : IsBoundaryCollar (Skein.thickeningOrientation S.orientation)
    (standardHandlebodyOrientation genera) c)

/-- The heights squeezed between one half and `sigmoid 1`. -/
def squeezeHeight : ℝ → ℝ := fun y => Real.sigmoid (Real.sigmoid y)

theorem squeezeHeight_mem (y : ℝ) : squeezeHeight y ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

theorem contDiff_squeezeHeight : ContDiff ℝ ∞ squeezeHeight :=
  (contDiff_sigmoid.of_le le_top).comp (contDiff_sigmoid.of_le le_top)

theorem deriv_squeezeHeight_pos (y : ℝ) : 0 < deriv squeezeHeight y := by
  have h : HasDerivAt squeezeHeight
      (Real.sigmoid (Real.sigmoid y) * (1 - Real.sigmoid (Real.sigmoid y)) *
        (Real.sigmoid y * (1 - Real.sigmoid y))) y :=
    (Real.hasDerivAt_sigmoid _).comp y (Real.hasDerivAt_sigmoid y)
  rw [h.deriv]
  exact mul_pos (mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _)))
    (mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _)))

/-- The thickened surface between the surface at height one half and its translate. -/
def squeeze (c : S.carrier × openUnitInterval → standardHandlebodyUnion genera) :
    S.carrier × openUnitInterval → standardHandlebodyUnion genera :=
  c ∘ Skein.reparam squeezeHeight squeezeHeight_mem

theorem reparam_squeezeHeight (q : S.carrier × openUnitInterval) :
    Skein.reparam squeezeHeight squeezeHeight_mem q = (q.1, height (-(q.2 : ℝ))) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  show Real.sigmoid (Real.sigmoid (Skein.lineHeight q.2)) = Real.sigmoid (- -(q.2 : ℝ))
  rw [neg_neg, ← Skein.coe_lineHeight_symm (Skein.lineHeight q.2),
    Skein.lineHeight.symm_apply_apply]

theorem squeeze_apply (q : S.carrier × openUnitInterval) :
    squeeze c q = c (q.1, height (-(q.2 : ℝ))) :=
  congrArg c (reparam_squeezeHeight q)

theorem height_neg_mem (h : openUnitInterval) :
    height (-(h : ℝ)) ∈ Ioo (height 0) (height (-1)) :=
  ⟨height_lt_iff.2 (neg_lt_zero.2 h.2.1), height_lt_iff.2 (neg_lt_neg h.2.2)⟩

theorem contMDiff_reparam_squeezeHeight :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (Skein.reparam squeezeHeight squeezeHeight_mem : S.carrier × openUnitInterval → _) :=
  (Skein.contMDiff_reparam (I := 𝓡 2) (F := S.carrier) (G := fun _ => squeezeHeight)
    (contDiff_squeezeHeight.comp contDiff_snd) fun _ => squeezeHeight_mem).comp
      (contMDiff_const (c := (0 : ℝ)) |>.prodMk contMDiff_id)

include hc in
theorem contMDiff_squeeze : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (squeeze c) :=
  hc.contMDiff.comp contMDiff_reparam_squeezeHeight

include hc in
theorem injective_squeeze : Injective (squeeze c) :=
  hc.injective.comp (Skein.injective_reparam squeezeHeight_mem
    (strictMono_of_deriv_pos deriv_squeezeHeight_pos).injective)

include hc in
theorem isOrientationPreserving_squeeze :
    IsOrientationPreserving (Skein.thickeningOrientation S.orientation)
      (standardHandlebodyOrientation genera) (squeeze c) :=
  hc.isOrientationPreserving.comp (Skein.isOrientationPreserving_reparam _
      contDiff_squeezeHeight squeezeHeight_mem deriv_squeezeHeight_pos)
    (hc.contMDiff.mdifferentiable (by simp))
    (contMDiff_reparam_squeezeHeight.mdifferentiable (by simp))

include hc in
theorem isOrientationPreserving_val_squeeze :
    IsOrientationPreserving (Skein.thickeningOrientation S.orientation) (standardOrientation 3)
      (Subtype.val ∘ squeeze c) :=
  (isOrientationPreserving_standardHandlebodyOrientation genera).comp
    (isOrientationPreserving_squeeze hc)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))
    ((contMDiff_squeeze hc).mdifferentiable (by simp))

/-- The middle height moved one unit up. -/
theorem lineHeight_symm_height_zero_add :
    Skein.lineHeight.symm (Skein.lineHeight (height 0) + 1) = height (-1) := by
  rw [show height 0 = Skein.lineHeight.symm (-0) from rfl, Skein.lineHeight.apply_symm_apply,
    show height (-1) = Skein.lineHeight.symm (- -1) from rfl]
  norm_num

/-- What lies below the translate. -/
theorem lowerPart_shiftCollar :
    IsBoundaryCollar.lowerPart (shiftCollar c) (height 0) =
      IsBoundaryCollar.lowerPart c (height (-1)) := by
  rw [IsBoundaryCollar.lowerPart, IsBoundaryCollar.lowerPart, image_shiftCollar_Ioi,
    lineHeight_symm_height_zero_add]

theorem lowerPart_subset_shift :
    IsBoundaryCollar.lowerPart c (height 0) ⊆
      IsBoundaryCollar.lowerPart (shiftCollar c) (height 0) := by
  rw [lowerPart_shiftCollar]
  exact image_mono (compl_subset_compl.2 (image_mono (prod_mono Subset.rfl
    (Ioi_subset_Ioi (height_le_iff.2 (by norm_num))))))

include hc in
theorem range_val_squeeze_subset :
    range (Subtype.val ∘ squeeze c) ⊆ IsBoundaryCollar.lowerPart (shiftCollar c) (height 0) := by
  rw [lowerPart_shiftCollar]
  rintro _ ⟨q, rfl⟩
  refine ⟨squeeze c q, ?_, rfl⟩
  rw [squeeze_apply, mem_compl_iff, hc.injective.mem_set_image]
  exact fun h => lt_irrefl _ (h.2.trans (height_neg_mem q.2).2)

variable {R : Type*} [CommRing R] {A : Rˣ}

include hc in
/-- A skein squeezed between the two copies next to a link below the surface acts on the vector of
the link by the representation. -/
theorem mk_unionMap_squeeze (K : FramedLink (𝓡 3) (standardHandlebodyUnion genera))
    (hK : Disjoint K.image (c '' (univ ×ˢ Ici (height 0)))) (x : SkeinAlgebra S.orientation R A)
    {hKj : Disjoint K.image (range (squeeze c))} :
    (Submodule.Quotient.mk (SkeinModule.unionMap R A (contMDiff_squeeze hc) (injective_squeeze hc)
        (isOrientationPreserving_squeeze hc) K hKj x) : bhmvStateSpace R A genera) =
      bhmvRepresentation R A hc x (bhmvStateSpace.vector R A K) := by
  refine LinearMap.congr_fun
    (SkeinModule.hom_ext (o := Skein.thickeningOrientation S.orientation)
      (g := (Submodule.mkQ _).comp (SkeinModule.unionMap R A (contMDiff_squeeze hc)
        (injective_squeeze hc) (isOrientationPreserving_squeeze hc) K hKj))
      (h := (LinearMap.applyₗ (bhmvStateSpace.vector R A K)).comp
        (bhmvRepresentation R A hc).toLinearMap) fun L => ?_) x
  show Submodule.Quotient.mk (SkeinModule.unionMap R A _ _ _ K hKj (SkeinModule.mk _ R A L)) =
    bhmvRepresentation R A hc (SkeinAlgebra.mk S.orientation R A L)
      (bhmvStateSpace.vector R A K)
  let rp : S.carrier × openUnitInterval → S.carrier × openUnitInterval :=
    Skein.reparam squeezeHeight squeezeHeight_mem
  have hrp : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ rp := contMDiff_reparam_squeezeHeight
  have hrpo := Skein.isOrientationPreserving_reparam S.orientation contDiff_squeezeHeight
    squeezeHeight_mem deriv_squeezeHeight_pos
  have hrpi : Injective rp := Skein.injective_reparam squeezeHeight_mem
    (strictMono_of_deriv_pos deriv_squeezeHeight_pos).injective
  have hmk : SkeinAlgebra.mk S.orientation R A (L.map hrp hrpi hrpo.injective_mfderiv) =
      SkeinAlgebra.mk S.orientation R A L := by
    refine (SkeinModule.map_mk (R := R) (A := A) hrp hrpi hrpo L).symm.trans
      ((LinearMap.congr_fun (Skein.map_comp_reparam (R := R) (A := A) contDiff_squeezeHeight
        squeezeHeight_mem deriv_squeezeHeight_pos contMDiff_id injective_id
        (isOrientationPreserving_id (Skein.thickeningOrientation S.orientation))
        (isOrientationPreserving_id (Skein.thickeningOrientation S.orientation)).injective_mfderiv
        hrp hrpi hrpo) _).trans ?_)
    rw [SkeinModule.map_mk]
    exact SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq
      (by rw [FramedLink.support_map, tangentMap_id, image_id]))
  have h1 : (L.map hrp hrpi hrpo.injective_mfderiv).image ⊆ univ ×ˢ Ioi (height 0) := by
    rw [FramedLink.image_map]
    rintro _ ⟨q, -, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    rw [show rp q = _ from reparam_squeezeHeight q]
    exact (height_neg_mem q.2).1
  have h3 : Disjoint ((L.map hrp hrpi hrpo.injective_mfderiv).map hc.contMDiff hc.injective
      hc.injective_mfderiv).image K.image := by
    rw [FramedLink.image_map]
    exact hK.symm.mono_left (image_mono (h1.trans (prod_mono Subset.rfl Ioi_subset_Ici_self)))
  rw [← hmk, isTQFTOperator_bhmvRepresentation R A hc _ _ K h1 hK h3, SkeinModule.unionMap_mk]
  refine congrArg Submodule.Quotient.mk
    (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_))
  simp only [FramedLink.support_map, FramedLink.support_union]
  rw [image_image_tangentMap (fun v _ => hrp.mdifferentiable (by simp) _)
    (fun v _ => hc.contMDiff.mdifferentiable (by simp) _)]
  rfl

include hc in
/-- A skein killed by the representation, squeezed between the two copies of the surface, pairs to
zero with a link below the surface and a link of space above the translate. -/
theorem unionMap_squeeze_eq_zero [Nonempty S.carrier] {x : SkeinAlgebra S.orientation R A}
    (hx : bhmvRepresentation R A hc x = 0)
    (K : FramedLink (𝓡 3) (standardHandlebodyUnion genera))
    (hK : Disjoint K.image (c '' (univ ×ˢ Ici (height 0))))
    (F : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hF : Disjoint F.image (IsBoundaryCollar.lowerPart (shiftCollar c) (height 0)))
    (hd : Disjoint (K.map contMDiff_subtype_val Subtype.val_injective
      (isOrientationPreserving_standardHandlebodyOrientation genera).injective_mfderiv).image
        F.image)
    (hj : Disjoint ((K.map contMDiff_subtype_val Subtype.val_injective
      (isOrientationPreserving_standardHandlebodyOrientation genera).injective_mfderiv).union F
        hd).image (range (Subtype.val ∘ squeeze c))) :
    SkeinModule.unionMap R A (contMDiff_subtype_val.comp (contMDiff_squeeze hc))
      (Subtype.val_injective.comp (injective_squeeze hc)) (isOrientationPreserving_val_squeeze hc)
      _ hj x = 0 := by
  let V : TopologicalSpace.Opens (standardHandlebodyUnion genera) :=
    ⟨(c '' (univ ×ˢ Ici (height (-1))))ᶜ, (hc.isClosed_image_Ici _).isOpen_compl⟩
  let oV := (standardHandlebodyOrientation genera).restrict V
  have hVo : IsOrientationPreserving oV (standardHandlebodyOrientation genera) Subtype.val :=
    ManifoldOrientation.isOrientationPreserving_restrict _ _
  have hsq : ∀ q, squeeze c q ∈ V := fun q => by
    show squeeze c q ∉ _
    rw [squeeze_apply, hc.injective.mem_set_image]
    exact fun h => lt_irrefl _ ((height_neg_mem q.2).2.trans_le h.2)
  let jV : S.carrier × openUnitInterval → V := fun q => ⟨squeeze c q, hsq q⟩
  have hjV : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ jV :=
    (ContMDiff.subtypeVal_comp_iff V jV).1 (contMDiff_squeeze hc)
  have hjVi : Injective jV := fun q q' h => injective_squeeze hc (congrArg Subtype.val h)
  have hjVo : IsOrientationPreserving (Skein.thickeningOrientation S.orientation) oV jV :=
    fun q => PreservesOrientationAt.of_comp_left (g := Subtype.val) (hVo _)
      (isOrientationPreserving_squeeze hc q)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hjV.mdifferentiableAt (by simp))
  obtain ⟨KV, hKV⟩ := K.exists_map_subtypeVal_eq V fun z hz hz' =>
    disjoint_left.1 hK hz (image_mono (prod_mono Subset.rfl
      (Ici_subset_Ici.2 (height_le_iff.2 (by norm_num)))) hz')
  have hKVs : tangentMap (𝓡 3) (𝓡 3) (Subtype.val : V → _) '' KV.support = K.support := by
    conv_rhs => rw [← hKV Subtype.val_injective hVo.injective_mfderiv]
    rw [FramedLink.support_map]
  have hKVi : Disjoint KV.image (range jV) := disjoint_left.2 fun z hz ⟨q, hq⟩ => by
    refine disjoint_left.1 hK (?_ : z.1 ∈ K.image)
      ⟨(q.1, height (-(q.2 : ℝ))), ⟨mem_univ _, (height_neg_mem q.2).1.le⟩, ?_⟩
    · rw [← hKV Subtype.val_injective hVo.injective_mfderiv, FramedLink.image_map]
      exact ⟨z, hz, rfl⟩
    · exact (squeeze_apply q).symm.trans (congrArg Subtype.val hq)
  let U := SkeinModule.unionMap R A hjV hjVi hjVo KV hKVi
  let mV := SkeinModule.map R A contMDiff_subtype_val Subtype.val_injective hVo
  have hKj : Disjoint K.image (range (squeeze c)) := disjoint_left.2 fun z hz ⟨q, hq⟩ =>
    disjoint_left.1 hK hz
      ⟨(q.1, height (-(q.2 : ℝ))), ⟨mem_univ _, (height_neg_mem q.2).1.le⟩,
        (squeeze_apply q).symm.trans hq⟩
  have hjo := isOrientationPreserving_squeeze hc
  have key : ∀ L, mV (U (SkeinModule.mk _ R A L)) =
      SkeinModule.unionMap R A (contMDiff_squeeze hc) (injective_squeeze hc) hjo K hKj
        (SkeinModule.mk _ R A L) := fun L => by
    simp only [U, mV]
    rw [SkeinModule.unionMap_mk, SkeinModule.map_mk, SkeinModule.unionMap_mk]
    refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
    simp only [FramedLink.support_map, FramedLink.support_union, image_union]
    rw [image_image_tangentMap (fun v _ => hjV.mdifferentiable (by simp) _)
      (fun v _ => (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _), hKVs]
    rfl
  have hrad : mV (U x) ∈ pairingRadical R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera) := by
    rw [← Submodule.Quotient.mk_eq_zero, show mV (U x) = _ from
      LinearMap.congr_fun (SkeinModule.hom_ext (g := mV.comp U) key) x,
      mk_unionMap_squeeze hc K hK x, hx, LinearMap.zero_apply]
  have hve : IsOrientationPreserving oV (standardOrientation 3)
      ((Subtype.val : standardHandlebodyUnion genera → _) ∘ Subtype.val) := fun z =>
    PreservesOrientationAt.comp (g := (Subtype.val : standardHandlebodyUnion genera → _))
      (f := (Subtype.val : V → _))
      (isOrientationPreserving_standardHandlebodyOrientation genera _) (hVo z)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  have hlow : ∀ z : V, (z.1 : EuclideanSpace ℝ (Fin 3)) ∈
      IsBoundaryCollar.lowerPart (shiftCollar c) (height 0) := fun z => by
    rw [lowerPart_shiftCollar]
    exact ⟨z.1, fun h => z.2 (image_mono (prod_mono Subset.rfl Ioi_subset_Ici_self) h), rfl⟩
  have h0 := (isBoundaryCollar_shiftCollar hc).unionMap_eq_zero_of_mem_pairingRadical
    contMDiff_subtype_val Subtype.val_injective hVo hlow hrad F hF hve
    (hF.mono_right (range_subset_iff.2 hlow))
  refine Eq.trans (LinearMap.congr_fun (g := (SkeinModule.unionMap R A
    (contMDiff_subtype_val.comp contMDiff_subtype_val)
    (Subtype.val_injective.comp Subtype.val_injective) hve F
    (hF.mono_right (range_subset_iff.2 hlow))).comp U) (SkeinModule.hom_ext fun L => ?_) x) h0
  simp only [LinearMap.comp_apply, U]
  rw [SkeinModule.unionMap_mk, SkeinModule.unionMap_mk, SkeinModule.unionMap_mk]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  simp only [FramedLink.support_map, FramedLink.support_union, image_union]
  rw [image_image_tangentMap (fun v _ => hjV.mdifferentiable (by simp) _)
      (fun v _ => (contMDiff_subtype_val.comp contMDiff_subtype_val).mdifferentiable
        (n := ∞) (by simp) _), ← union_assoc, ← hKVs,
    image_image_tangentMap (fun v _ => (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
      (fun v _ => (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)]
  rfl

end Canon.StandardPair

end
