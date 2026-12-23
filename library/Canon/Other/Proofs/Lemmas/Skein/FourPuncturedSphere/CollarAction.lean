import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.UpperHandlebody
import Canon.Other.Proofs.Lemmas.Skein.MapIsotopy
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.TripleUnionIsotopy
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy
import Canon.Other.Proofs.Skein.SkeinAlgebra

/-!
# The action of plane skeins on the upper handlebody

A skein over the four-punctured plane, put at small heights below a skein of the upper handlebody
that was pushed off, acts on the skein module of the handlebody. The higher factor of a product
is the one further inside, so the action is one of the opposite algebra.

## Main definitions

* `Canon.PlatModel.collarAction`
-/

noncomputable section

open Set Function MulOpposite
open scoped Manifold ContDiff
open Canon.Skein (thickeningOrientation Subinterval)

namespace Canon.PlatModel

variable (R : Type*) [CommRing R] (A : Rˣ)

lemma isLayer_collar : IsLayer 0 (1 / 16) := ⟨by norm_num, le_rfl, by norm_num⟩

lemma disjoint_range_layerMap_heightMap {a w : ℝ} {g : ℝ → ℝ} (h : IsLayer a w)
    (hg : IsHeightMap g) (hle : ∀ z, 0 < z → a + w ≤ g z) :
    Disjoint (range (layerMap h)) (range (heightMap hg)) := by
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, e⟩
  have e' := congrArg (fun q : upperHandlebody => (q : EuclideanSpace ℝ (Fin 3)) 2) e
  simp only [layerMap_apply_two, heightMap_apply_two] at e'
  linarith [(h.height_mem x.2).2, hle _ y.2.1]

lemma disjoint_collar_push :
    Disjoint (range (layerMap isLayer_collar)) (range (heightMap isHeightMap_pushHeight)) :=
  disjoint_range_layerMap_heightMap _ _ fun z hz => by linarith [sixteenth_lt_pushHeight hz]

/-- The action of the skeins of the four-punctured plane on those of the upper handlebody, as a
bilinear map. -/
def collarUnion : SkeinAlgebra planarOrientation R A →ₗ[R]
    SkeinModule upperOrientation R A →ₗ[R] SkeinModule upperOrientation R A :=
  SkeinModule.union₂ R A (o := thickeningOrientation planarOrientation) (o₂ := upperOrientation)
    (contMDiff_layerMap isLayer_collar) (injective_layerMap _)
    (isOrientationPreserving_layerMap _) (contMDiff_heightMap isHeightMap_pushHeight)
    (injective_heightMap _) (isOrientationPreserving_heightMap _) disjoint_collar_push

lemma disjoint_image_collar_push
    (L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (fourPuncturedPlane × openUnitInterval))
    (M : FramedLink (𝓡 3) upperHandlebody) :
    Disjoint (L.map (contMDiff_layerMap isLayer_collar) (injective_layerMap _)
        (isOrientationPreserving_layerMap _).injective_mfderiv).image
      (M.map (contMDiff_heightMap isHeightMap_pushHeight) (injective_heightMap _)
        (isOrientationPreserving_heightMap _).injective_mfderiv).image := by
  rw [FramedLink.image_map, FramedLink.image_map]
  exact disjoint_collar_push.mono (image_subset_range _ _) (image_subset_range _ _)

lemma collarUnion_mk
    (L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (fourPuncturedPlane × openUnitInterval))
    (M : FramedLink (𝓡 3) upperHandlebody) :
    collarUnion R A (SkeinAlgebra.mk planarOrientation R A L)
        (SkeinModule.mk upperOrientation R A M) =
      SkeinModule.mk upperOrientation R A ((L.map (contMDiff_layerMap isLayer_collar)
        (injective_layerMap _) (isOrientationPreserving_layerMap _).injective_mfderiv).union
        (M.map (contMDiff_heightMap isHeightMap_pushHeight) (injective_heightMap _)
          (isOrientationPreserving_heightMap _).injective_mfderiv)
        (disjoint_image_collar_push L M)) :=
  SkeinModule.union₂_mk ..

lemma contMDiff_layerMap_family {a w : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hw : ContDiff ℝ ∞ w)
    (h : ∀ s, IsLayer (a s) (w s)) :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))) (𝓡 3) ∞
      fun p : ℝ × fourPuncturedPlane × openUnitInterval => layerMap (h p.1) p.2 := by
  refine contMDiff_upperHandlebody_iff.2 ?_
  show ContMDiff _ _ ∞ ((fun q : ℝ × (ℝ × ℝ) × ℝ => layerSpace (a q.1) (w q.1) q.2) ∘
    fun p : ℝ × fourPuncturedPlane × openUnitInterval => (p.1, planeCoordinates p.2))
  refine ContMDiff.comp (ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_))
    (contMDiff_fst.prodMk_space (contMDiff_planeCoordinates.comp contMDiff_snd))
  fin_cases i <;> simp [layerSpace] <;> fun_prop

lemma contMDiff_heightMap_family {g : ℝ → ℝ → ℝ} (hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 p.2)
    (h : ∀ s, IsHeightMap (g s)) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × upperHandlebody => heightMap (h p.1) p.2 := by
  refine contMDiff_upperHandlebody_iff.2 ?_
  show ContMDiff _ _ ∞ ((fun q : ℝ × EuclideanSpace ℝ (Fin 3) => heightShift (g q.1) q.2) ∘
    fun p : ℝ × upperHandlebody => (p.1, (p.2 : EuclideanSpace ℝ (Fin 3))))
  refine ContMDiff.comp (ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_))
    (contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd))
  fin_cases i <;> simp [heightShift]
  · fun_prop
  · fun_prop
  · exact hc.comp (contDiff_fst.prodMk ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp
      contDiff_snd))

/-- A product acts by its lower factor after its upper one: the upper factor is further inside. -/
theorem collarUnion_mul (u v : SkeinAlgebra planarOrientation R A)
    (x : SkeinModule upperOrientation R A) :
    collarUnion R A (u * v) x = collarUnion R A v (collarUnion R A u x) := by
  induction u using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp [add_mul, ha, hb]
  | hmk r L =>
  induction v using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [mul_add, map_add, LinearMap.add_apply, ha, hb]
  | hmk r' K =>
  induction x using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk r'' M =>
  simp only [smul_mul_assoc, mul_smul_comm, map_smul, LinearMap.smul_apply,
    SkeinAlgebra.mk_mul_mk]
  simp only [collarUnion_mk]
  rw [smul_comm r r']
  congr 3
  refine SkeinModule.mk_eq_mk_of_isIsotopic ?_
  set σ := Real.smoothTransition
  have hσ : ∀ s, 0 ≤ σ s ∧ σ s ≤ 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hσc : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hL : ∀ s, IsLayer (1 / 32 + σ s / 32) (1 / 32) := fun s =>
    ⟨by norm_num, by linarith [(hσ s).1], by linarith [(hσ s).2]⟩
  have hK : ∀ s, IsLayer 0 (1 / 32 + σ s / 32) := fun s =>
    ⟨by linarith [(hσ s).1], le_rfl, by linarith [(hσ s).2]⟩
  have hM : ∀ s, IsHeightMap fun z =>
      (1 - σ s) * pushHeight z + σ s * (pushHeight ∘ pushHeight) z := fun s =>
    isHeightMap_pushHeight.combine (isHeightMap_pushHeight.comp isHeightMap_pushHeight)
      (hσ s).1 (hσ s).2
  have hpush : ∀ z, 0 < z → 3 / 32 ≤ pushHeight (pushHeight z) := fun z hz => by
    rcases le_or_gt (pushHeight z) (1 / 8) with h | h
    · rw [pushHeight_of_le h]; linarith [sixteenth_lt_pushHeight hz]
    · exact (convex_Ici (3 / 32 : ℝ)) (show (3 / 32 : ℝ) ≤ pushHeight z by linarith)
        (show (3 / 32 : ℝ) ≤ pushHeight z / 2 + 1 / 16 by linarith)
        (Real.smoothTransition.nonneg _) (sub_nonneg.2 (Real.smoothTransition.le_one _))
        (add_sub_cancel _ _)
  have hMbound : ∀ s z, 0 < z → 1 / 16 + σ s / 32 ≤
      (1 - σ s) * pushHeight z + σ s * (pushHeight ∘ pushHeight) z := fun s z hz => by
    simp only [comp_apply]
    nlinarith [sixteenth_lt_pushHeight hz, hpush z hz, hσ s,
      mul_le_mul_of_nonneg_left (hpush z hz) (hσ s).1,
      mul_le_mul_of_nonneg_left (sixteenth_lt_pushHeight hz).le (sub_nonneg.2 (hσ s).2)]
  have hfst : ∀ {a w : ℝ} (h : IsLayer a w) (J : Subinterval),
      layerMap h ∘ J.vmap fourPuncturedPlane = layerMap (a := a + w * J.lo) (w := w * (J.hi - J.lo))
        ⟨mul_pos h.1 (sub_pos.2 J.lt), add_nonneg h.2.1 (mul_nonneg h.1.le J.zero_le), by
          nlinarith [h.1, h.2.2, J.le_one]⟩ := by
    intro a w h J
    funext p
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [layerMap, layerSpace, Subinterval.vmap, Subinterval.toFun]
    ring
  have hcomp : ∀ {a w a' w' : ℝ} (h : IsLayer a w) (h' : IsLayer a' w'), a = a' → w = w' →
      layerMap h = layerMap h' := by
    rintro a w a' w' h h' rfl rfl
    rfl
  let e : Fin (L.numComponents + K.numComponents + M.numComponents) ≃
      Fin (K.numComponents + (L.numComponents + M.numComponents)) :=
    finSumFinEquiv.symm.trans <| ((finSumFinEquiv.symm.trans
      (Equiv.sumComm _ _)).sumCongr (Equiv.refl _)).trans <| (Equiv.sumAssoc _ _ _).trans <|
        ((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv
  refine FramedLink.isIsotopic_union_union_families L K M
    (f := fun s => layerMap (hL s)) (g := fun s => layerMap (hK s))
    (k := fun s => heightMap (hM s))
    (contMDiff_layerMap_family (by fun_prop) contDiff_const hL)
    (contMDiff_layerMap_family contDiff_const (by fun_prop) hK)
    (contMDiff_heightMap_family (((contDiff_const.sub (hσc.comp contDiff_fst)).mul
      (isHeightMap_pushHeight.contDiff.comp contDiff_snd)).add ((hσc.comp contDiff_fst).mul
        ((isHeightMap_pushHeight.contDiff.comp isHeightMap_pushHeight.contDiff).comp
          contDiff_snd))) hM)
    (fun s => injective_layerMap _) (fun s => injective_layerMap _)
    (fun s => injective_heightMap _)
    (fun s => (isOrientationPreserving_layerMap _).injective_mfderiv)
    (fun s => (isOrientationPreserving_layerMap _).injective_mfderiv)
    (fun s => (isOrientationPreserving_heightMap _).injective_mfderiv)
    (fun s => (disjoint_range_layerMap (hK s) (hL s) (by linarith)).symm)
    (fun s => disjoint_range_layerMap_heightMap _ _ fun z hz => by
      linarith [hMbound s z hz])
    (fun s => disjoint_range_layerMap_heightMap _ _ fun z hz => by
      linarith [hMbound s z hz, (hσ s).1])
    (Equiv.refl _) ?_ e ?_
  · refine Fin.addCases (fun i => ?_) fun i => ?_
    · refine (Fin.append_left (m := L.numComponents + K.numComponents) _ _ i).trans
        (Eq.trans ?_ (Fin.append_left ..).symm)
      revert i
      refine Fin.addCases (fun i => ?_) fun i => ?_ <;> funext t <;>
        simp only [Fin.append_left, Fin.append_right]
      · refine (congrArg (tangentMap _ _ (layerMap isLayer_collar))
          (congrFun (Fin.append_left _ _ i) t)).trans ((tangentMap_comp_at _
            ((contMDiff_layerMap _).mdifferentiableAt (by simp))
            (Skein.contMDiff_raise.mdifferentiableAt (by simp))).symm.trans ?_)
        rw [Skein.raise_eq_vmap, hfst]
        refine congrArg (fun g => tangentMap _ (𝓡 3) g _) (hcomp _ _ ?_ ?_) <;>
          simp [Skein.upperHalf, σ, Real.smoothTransition.zero] <;> norm_num
      · refine (congrArg (tangentMap _ _ (layerMap isLayer_collar))
          (congrFun (Fin.append_right _ _ i) t)).trans ((tangentMap_comp_at _
            ((contMDiff_layerMap _).mdifferentiableAt (by simp))
            (Skein.contMDiff_lower.mdifferentiableAt (by simp))).symm.trans ?_)
        rw [Skein.lower_eq_vmap, hfst]
        refine congrArg (fun g => tangentMap _ (𝓡 3) g _) (hcomp _ _ ?_ ?_) <;>
          simp [Skein.lowerHalf, σ, Real.smoothTransition.zero]
        norm_num
    · refine (Fin.append_right (m := L.numComponents + K.numComponents) _ _ i).trans
        (Eq.trans ?_ (Fin.append_right ..).symm)
      funext t
      refine congrArg (fun g => tangentMap (𝓡 3) (𝓡 3) g (M.band i t)) (funext fun p =>
        Subtype.ext (PiLp.ext fun j => ?_))
      fin_cases j <;> simp [heightMap, heightShift, σ, Real.smoothTransition.zero]
  · have hpl : heightMap isHeightMap_pushHeight ∘ layerMap isLayer_collar =
        layerMap (hL 1) := by
      funext p
      have hp : (layerMap isLayer_collar p : EuclideanSpace ℝ (Fin 3)) 2 ≤ 1 / 8 := by
        rw [layerMap_apply_two]
        linarith [p.2.2.2, p.2.2.1]
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i <;>
        simp [heightMap, heightShift, layerMap, layerSpace, σ, Real.smoothTransition.one]
      rw [pushHeight_of_le (by simpa [layerMap, layerSpace] using hp)]
      ring
    have hpp : heightMap isHeightMap_pushHeight ∘ heightMap isHeightMap_pushHeight =
        heightMap (hM 1) := by
      funext p
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i <;> simp [heightMap, heightShift, σ, Real.smoothTransition.one]
    have hk : layerMap isLayer_collar = layerMap (hK 1) :=
      hcomp _ _ rfl (by simp [σ, Real.smoothTransition.one]; norm_num)
    have he₀ : ∀ i, e (Fin.castAdd _ (Fin.castAdd _ i)) = Fin.natAdd _ (Fin.castAdd _ i) :=
      fun i => by simp [e]
    have he₁ : ∀ i, e (Fin.castAdd _ (Fin.natAdd _ i)) = Fin.castAdd _ i := fun i => by simp [e]
    have he₂ : ∀ i, e (Fin.natAdd _ i) = Fin.natAdd _ (Fin.natAdd _ i) := fun i => by simp [e]
    refine Fin.addCases (fun i => ?_) fun i => ?_
    · rw [Fin.append_left]
      revert i
      refine Fin.addCases (fun i => ?_) fun i => ?_ <;> funext t <;>
        simp only [Fin.append_left, Fin.append_right]
      · refine (congrFun (congrArg _ (he₀ i)) t).trans ?_
        refine (congrFun (Fin.append_right (m := K.numComponents) _ _ _) t).trans ?_
        refine (congrArg (tangentMap _ _ (heightMap isHeightMap_pushHeight))
          (congrFun (Fin.append_left (m := L.numComponents) _ _ i) t)).trans ?_
        rw [← hpl]
        exact (tangentMap_comp_at _ ((contMDiff_heightMap _).mdifferentiableAt (by simp))
          ((contMDiff_layerMap _).mdifferentiableAt (by simp))).symm
      · refine (congrFun (congrArg _ (he₁ i)) t).trans ?_
        refine (congrFun (Fin.append_left (m := K.numComponents) _ _ _) t).trans ?_
        rw [← hk]
        rfl
    · funext t
      rw [Fin.append_right]
      refine (congrFun (congrArg _ (he₂ i)) t).trans ?_
      refine (congrFun (Fin.append_right (m := K.numComponents) _ _ _) t).trans ?_
      refine (congrArg (tangentMap _ _ (heightMap isHeightMap_pushHeight))
        (congrFun (Fin.append_right (m := L.numComponents) _ _ i) t)).trans ?_
      rw [← hpp]
      exact (tangentMap_comp_at _ ((contMDiff_heightMap _).mdifferentiableAt (by simp))
        ((contMDiff_heightMap _).mdifferentiableAt (by simp))).symm

/-- The empty skein of the plane acts as the identity. -/
theorem collarUnion_one (x : SkeinModule upperOrientation R A) : collarUnion R A 1 x = x := by
  induction x using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk r M =>
  rw [map_smul]
  congr 1
  rw [SkeinAlgebra.one_eq_mk, collarUnion_mk]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (.trans _ _ _
    (FramedLink.empty_union _ _ rfl _) ?_)
  set σ := Real.smoothTransition
  have hg : ∀ s, IsHeightMap fun z => (1 - σ s) * pushHeight z + σ s * id z := fun s =>
    isHeightMap_pushHeight.combine isHeightMap_id (Real.smoothTransition.nonneg s)
      (Real.smoothTransition.le_one s)
  have hsm := FramedLink.isSmoothFamily_map M (g := fun s => heightMap (hg s))
    (contMDiff_heightMap_family (((contDiff_const.sub
      (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
        (isHeightMap_pushHeight.contDiff.comp contDiff_snd)).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_snd)) hg)
    (fun s => injective_heightMap _)
    fun s => (isOrientationPreserving_heightMap _).injective_mfderiv
  have h0 : heightMap (hg 0) = heightMap isHeightMap_pushHeight := by
    funext p
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [heightMap, heightShift, σ, Real.smoothTransition.zero]
  have h1 : heightMap (hg 1) = id := by
    funext p
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [heightMap, heightShift, σ, Real.smoothTransition.one]
  refine .trans _ (hsm.member 0) _ (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => ?_)
    (.trans _ (hsm.member 1) _ hsm.isIsotopic
      (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => ?_))
  · funext t
    show tangentMap _ _ (heightMap (hg 0)) (M.band i t) = _
    rw [h0]
    rfl
  · funext t
    show M.band i t = tangentMap _ _ (heightMap (hg 1)) (M.band i t)
    rw [h1, tangentMap_id]
    rfl

/-- The action of the opposite skein algebra of the four-punctured plane on the skein module of
the upper handlebody. -/
def collarAction : (SkeinAlgebra planarOrientation R A)ᵐᵒᵖ →ₐ[R]
    Module.End R (SkeinModule upperOrientation R A) :=
  AlgHom.ofLinearMap ((collarUnion R A).comp (opLinearEquiv R).symm.toLinearMap)
    (LinearMap.ext (collarUnion_one R A))
    fun u v => LinearMap.ext (collarUnion_mul R A (unop v) (unop u))

lemma collarAction_apply (u : SkeinAlgebra planarOrientation R A)
    (x : SkeinModule upperOrientation R A) :
    collarAction R A (op u) x = collarUnion R A u x := rfl

end Canon.PlatModel

end
