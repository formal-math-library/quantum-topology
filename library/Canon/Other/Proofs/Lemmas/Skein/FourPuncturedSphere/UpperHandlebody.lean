import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatModel
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Skein.Torus.SpaceEmbedding
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.SpaceOrientation

/-!
# The upper handlebody of a plat and its collar

The points above the plane off the straightened circles form an open subset of space. Below the
height `1 / 4` the circles are the vertical lines over the four points, so the plane minus these
points times a small interval of heights is a layer of it, and a change of the heights above
`z = 0` that is the identity from `1 / 4` on keeps it.

## Main definitions

* `Canon.PlatModel.upperHandlebody`, `Canon.PlatModel.fourPuncturedPlane`
* `Canon.PlatModel.layerMap`, `Canon.PlatModel.heightMap`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff
open Canon.Skein (thickeningOrientation)
open Canon.Skein.TwicePuncturedDisc (spaceOrientation spaceModel)

namespace Canon.PlatModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The points above the plane off the straightened circles. -/
def upperHandlebody : TopologicalSpace.Opens E :=
  ⟨{q | 0 < q 2} ∩ (straighten '' cups)ᶜ,
    (isOpen_lt continuous_const (by fun_prop)).inter
      (straighten.toHomeomorph.isClosed_image.2 isClosed_cups).isOpen_compl⟩

/-- Space orients the upper handlebody. -/
def upperOrientation : ManifoldOrientation (𝓡 3) upperHandlebody :=
  (standardOrientation 3).restrict upperHandlebody

lemma finite_endPoints : endPoints.Finite := by
  refine (({1, -1} : Set ℝ).toFinite.prod ({1, -1} : Set ℝ).toFinite).subset fun p hp => ?_
  simpa [endPoints, sq_eq_one_iff] using hp

/-- The plane less the four points. -/
def fourPuncturedPlane : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨endPointsᶜ, finite_endPoints.isClosed.isOpen_compl⟩

/-- The plane orients the four-punctured plane. -/
def planarOrientation : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane :=
  Skein.Torus.planeManifoldOrientation.restrict fourPuncturedPlane

/-- At heights up to `1 / 4` the straightened circles are the lines over the four points. -/
lemma mem_straighten_cups_iff {q : E} (hq : |q 2| ≤ 1 / 4) :
    q ∈ straighten '' cups ↔ (q 0, q 1) ∈ endPoints := by
  obtain ⟨a, rfl⟩ : ∃ a, straighten a = q := straighten.surjective q
  rw [(show Function.Injective straighten from straighten.injective).mem_set_image]
  exact (straighten_mem_endPoints (by simpa using hq)).symm

lemma mem_upperHandlebody_of_le {q : E} (h0 : 0 < q 2) (h1 : q 2 ≤ 1 / 4)
    (h : (q 0, q 1) ∉ endPoints) : q ∈ upperHandlebody :=
  ⟨h0, fun hc => h ((mem_straighten_cups_iff (by rwa [abs_of_pos h0])).1 hc)⟩

lemma contMDiff_upperHandlebody_iff {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
    {f : M → upperHandlebody} :
    ContMDiff I (𝓡 3) ∞ f ↔ ContMDiff I (𝓡 3) ∞ fun x => (f x : E) :=
  (ContMDiff.subtypeVal_comp_iff upperHandlebody f).symm

/-- A map into the upper handlebody preserves orientations where it does as a map into space. -/
lemma preservesOrientationAt_upperHandlebody {E' H' M : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
    {o : ManifoldOrientation I M} {f : M → upperHandlebody} (hf : ContMDiff I (𝓡 3) ∞ f) (x : M)
    (h : PreservesOrientationAt o (standardOrientation 3) (fun y => (f y : E)) x) :
    PreservesOrientationAt o upperOrientation f x :=
  PreservesOrientationAt.of_comp_left (g := Subtype.val)
    (ManifoldOrientation.isOrientationPreserving_restrict _ _ _) h
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))

/-! ### Layers -/

/-- The heights `a + w t`, `0 < t < 1`, lie in the collar. -/
def IsLayer (a w : ℝ) : Prop := 0 < w ∧ 0 ≤ a ∧ a + w ≤ 1 / 4

variable {a w : ℝ}

lemma IsLayer.height_mem (h : IsLayer a w) (t : openUnitInterval) :
    a + w * t ∈ Ioo a (a + w) :=
  ⟨by nlinarith [h.1, t.2.1], by nlinarith [h.1, t.2.2]⟩

/-- The affine map of space coordinates onto a layer. -/
def layerSpace (a w : ℝ) (x : (ℝ × ℝ) × ℝ) : E := !₂[x.1.1, x.1.2, a + w * x.2]

/-- The layer of heights `a + w t` over the four-punctured plane. -/
def layerMap (h : IsLayer a w) (x : fourPuncturedPlane × openUnitInterval) : upperHandlebody :=
  ⟨layerSpace a w ((x.1 : ℝ × ℝ), (x.2 : ℝ)), by
    obtain ⟨h1, h2⟩ := h.height_mem x.2
    refine mem_upperHandlebody_of_le ?_ ?_ ?_
    · simpa [layerSpace] using lt_of_le_of_lt h.2.1 h1
    · simpa [layerSpace] using h2.le.trans h.2.2
    · exact fun hc => x.1.2 (show ((x.1 : ℝ × ℝ).1, (x.1 : ℝ × ℝ).2) ∈ endPoints by
        simpa [layerSpace] using hc)⟩

lemma layerMap_apply_two (h : IsLayer a w) (x : fourPuncturedPlane × openUnitInterval) :
    (layerMap h x : E) 2 = a + w * x.2 := by simp [layerMap, layerSpace]

/-- The coordinates of the thickened four-punctured plane. -/
def planeCoordinates (x : fourPuncturedPlane × openUnitInterval) : (ℝ × ℝ) × ℝ := (x.1, x.2)

lemma contMDiff_planeCoordinates :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) spaceModel ∞ planeCoordinates :=
  (contMDiff_subtype_val.comp contMDiff_fst).prodMk_space
    (contMDiff_subtype_val.comp contMDiff_snd)

lemma differential_planeCoordinates (x : fourPuncturedPlane × openUnitInterval) :
    differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) spaceModel planeCoordinates x =
      ContinuousLinearMap.id ℝ _ := by
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) spaceModel planeCoordinates x :=
    contMDiff_planeCoordinates.mdifferentiableAt (by simp)
  have e1 := mfderiv_comp x
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.hasMFDerivAt.mdifferentiableAt) hd
  have e2 := mfderiv_comp x
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.hasMFDerivAt.mdifferentiableAt) hd
  have f1 := mfderiv_comp x
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (mdifferentiableAt_fst (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ)))
    (g := (Subtype.val : fourPuncturedPlane → ℝ × ℝ))
  have f2 := mfderiv_comp x
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ)))
    (g := (Subtype.val : openUnitInterval → ℝ))
  rw [mfderiv_opens_val, mfderiv_fst] at f1
  rw [mfderiv_opens_val, mfderiv_snd] at f2
  rw [(ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.hasMFDerivAt.mfderiv] at e1
  rw [(ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.hasMFDerivAt.mfderiv] at e2
  refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
  · exact (DFunLike.congr_fun e1 v).symm.trans (DFunLike.congr_fun f1 v)
  · exact (DFunLike.congr_fun e2 v).symm.trans (DFunLike.congr_fun f2 v)

lemma contMDiff_layerMap (h : IsLayer a w) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) ∞ (layerMap h) :=
  contMDiff_upperHandlebody_iff.2 ((contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [layerSpace] <;> fun_prop : ContDiff ℝ ∞ (layerSpace a w)).contMDiff.comp
      contMDiff_planeCoordinates)

lemma injective_layerMap (h : IsLayer a w) : Injective (layerMap h) := fun x y e => by
  have e' := congrArg (fun q : upperHandlebody => (q : E)) e
  have h0 := congrArg (fun q : E => q 0) e'
  have h1 := congrArg (fun q : E => q 1) e'
  have h2 := congrArg (fun q : E => q 2) e'
  simp [layerMap, layerSpace, h.1.ne'] at h0 h1 h2
  exact Prod.ext (Subtype.ext (Prod.ext h0 h1)) h2

lemma disjoint_range_layerMap {a' w' : ℝ} (h : IsLayer a w) (h' : IsLayer a' w')
    (hle : a + w ≤ a') : Disjoint (range (layerMap h)) (range (layerMap h')) := by
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, e⟩
  have e' := congrArg (fun q : upperHandlebody => (q : E) 2) e
  simp only [layerMap_apply_two] at e'
  linarith [(h.height_mem x.2).2, (h'.height_mem y.2).1]

lemma isOrientationPreserving_layerMap (h : IsLayer a w) :
    IsOrientationPreserving (thickeningOrientation planarOrientation) upperOrientation
      (layerMap h) := fun x => by
  refine preservesOrientationAt_upperHandlebody (contMDiff_layerMap h) x ?_
  have hs : ContDiff ℝ ∞ (layerSpace a w) :=
    contDiff_euclidean.2 fun i => by fin_cases i <;> simp [layerSpace] <;> fun_prop
  show PreservesOrientationAt _ _ (layerSpace a w ∘ planeCoordinates) x
  unfold PreservesOrientationAt
  rw [differential_comp (hs.contMDiff.mdifferentiableAt (by simp))
    (contMDiff_planeCoordinates.mdifferentiableAt (by simp)), differential_planeCoordinates,
    ContinuousLinearMap.comp_id]
  rw [show (thickeningOrientation planarOrientation).orient x = spaceOrientation by
    show prodOrientation (planarOrientation.orient x.1) (Skein.heightOrientation.orient x.2) = _
    rw [Skein.TwicePuncturedDisc.heightOrientation_orient, spaceOrientation]
    congr 1
    exact ManifoldOrientation.restrict_ofVectorSpace_orient _ _ _]
  show PreservesOrientation (differential spaceModel (𝓡 3) (layerSpace a w) _).toLinearMap _
    (euclideanOrientation 3)
  rw [show differential spaceModel (𝓡 3) (layerSpace a w) (planeCoordinates x) =
    fderiv ℝ (layerSpace a w) (planeCoordinates x) from mfderiv_eq_fderiv]
  refine Skein.Torus.preservesOrientation_of_det _ ?_
  have key : ∀ (v : (ℝ × ℝ) × ℝ) (i : Fin 3),
      fderiv ℝ (layerSpace a w) (planeCoordinates x) v i = ![v.1.1, v.1.2, w * v.2] i := by
    intro v i
    have hd := (hs.differentiable (by simp) (planeCoordinates x)).hasFDerivAt
    have hi := (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (planeCoordinates x)
      hd)).fderiv
    have hi' := DFunLike.congr_fun hi v
    rw [ContinuousLinearMap.comp_apply] at hi'
    refine hi'.symm.trans ?_
    fin_cases i
    · exact DFunLike.congr_fun ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt.fderiv v
    · exact DFunLike.congr_fun ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt.fderiv v
    · exact DFunLike.congr_fun (((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt
        (x := planeCoordinates x)).const_mul w |>.const_add a).fderiv v
  simp only [ContinuousLinearMap.coe_coe, key]
  simp [Matrix.det_fin_three, h.1]

/-! ### Changes of height -/

/-- A change of the positive heights that is the identity from `1 / 4` on. -/
structure IsHeightMap (g : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  deriv_pos : ∀ z, 0 < z → 0 < deriv g z
  pos : ∀ z, 0 < z → 0 < g z
  eq_self : ∀ z, 1 / 4 ≤ z → g z = z

variable {g g' : ℝ → ℝ}

lemma IsHeightMap.strictMonoOn (h : IsHeightMap g) : StrictMonoOn g (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) h.contDiff.continuous.continuousOn
    fun z hz => h.deriv_pos z (by rwa [interior_Ioi] at hz)

lemma IsHeightMap.le_quarter (h : IsHeightMap g) {z : ℝ} (hz : 0 < z) (h4 : z ≤ 1 / 4) :
    g z ≤ 1 / 4 := by
  rw [← h.eq_self (1 / 4) le_rfl]
  exact h.strictMonoOn.monotoneOn hz (by norm_num : (0 : ℝ) < 1 / 4) h4

lemma isHeightMap_id : IsHeightMap id :=
  ⟨contDiff_id, fun _ _ => by simp, fun _ h => h, fun _ _ => rfl⟩

lemma IsHeightMap.comp (h : IsHeightMap g) (h' : IsHeightMap g') : IsHeightMap (g ∘ g') where
  contDiff := h.contDiff.comp h'.contDiff
  deriv_pos z hz := by
    rw [deriv_comp z (h.contDiff.differentiable (by simp) _)
      (h'.contDiff.differentiable (by simp) _)]
    exact mul_pos (h.deriv_pos _ (h'.pos z hz)) (h'.deriv_pos z hz)
  pos z hz := h.pos _ (h'.pos z hz)
  eq_self z hz := by rw [comp_apply, h'.eq_self z hz, h.eq_self z hz]

lemma IsHeightMap.combine (h : IsHeightMap g) (h' : IsHeightMap g') {c : ℝ} (h0 : 0 ≤ c)
    (h1 : c ≤ 1) : IsHeightMap fun z => (1 - c) * g z + c * g' z where
  contDiff := (contDiff_const.mul h.contDiff).add (contDiff_const.mul h'.contDiff)
  deriv_pos z hz := by
    have hd := ((h.contDiff.differentiable (by simp) z).hasDerivAt.const_mul (1 - c)).add
      ((h'.contDiff.differentiable (by simp) z).hasDerivAt.const_mul c)
    rw [show deriv (fun z => (1 - c) * g z + c * g' z) z = _ from hd.deriv]
    exact (convex_Ioi (0 : ℝ)) (h.deriv_pos z hz) (h'.deriv_pos z hz) (sub_nonneg.2 h1) h0 (by ring)
  pos z hz := (convex_Ioi (0 : ℝ)) (h.pos z hz) (h'.pos z hz) (sub_nonneg.2 h1) h0 (by ring)
  eq_self z hz := by rw [h.eq_self z hz, h'.eq_self z hz]; ring

/-- Space with its heights changed. -/
def heightShift (g : ℝ → ℝ) (q : E) : E := !₂[q 0, q 1, g (q 2)]

lemma contDiff_heightShift (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (heightShift g) :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> simp [heightShift] <;> fun_prop

/-- The upper handlebody with its heights changed. -/
def heightMap (h : IsHeightMap g) (x : upperHandlebody) : upperHandlebody :=
  ⟨heightShift g x, by
    refine ⟨by simpa [heightShift] using h.pos _ x.2.1, ?_⟩
    by_cases h4 : (x : E) 2 ≤ 1 / 4
    · intro hc
      have hx := x.2.1
      rw [mem_straighten_cups_iff (by
        simpa [heightShift, abs_of_pos (h.pos _ hx)] using h.le_quarter hx h4)] at hc
      exact x.2.2 ((mem_straighten_cups_iff (by rwa [abs_of_pos hx])).2
        (by simpa [heightShift] using hc))
    · rw [show heightShift g x = (x : E) by
        ext i; fin_cases i <;> simp [heightShift, h.eq_self _ (not_le.1 h4).le]]
      exact x.2.2⟩

lemma heightMap_apply_two (h : IsHeightMap g) (x : upperHandlebody) :
    (heightMap h x : E) 2 = g ((x : E) 2) := by simp [heightMap, heightShift]

lemma contMDiff_heightMap (h : IsHeightMap g) : ContMDiff (𝓡 3) (𝓡 3) ∞ (heightMap h) :=
  contMDiff_upperHandlebody_iff.2
    ((contDiff_heightShift h.contDiff).contMDiff.comp contMDiff_subtype_val)

lemma injective_heightMap (h : IsHeightMap g) : Injective (heightMap h) := fun x y e => by
  have e' := congrArg (fun q : upperHandlebody => (q : E)) e
  have h0 := congrArg (fun q : E => q 0) e'
  have h1 := congrArg (fun q : E => q 1) e'
  have h2 := congrArg (fun q : E => q 2) e'
  simp [heightMap, heightShift] at h0 h1 h2
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  exacts [h0, h1, h.strictMonoOn.injOn x.2.1 y.2.1 h2]

lemma isOrientationPreserving_heightMap (h : IsHeightMap g) :
    IsOrientationPreserving upperOrientation upperOrientation (heightMap h) := fun x => by
  refine preservesOrientationAt_upperHandlebody (contMDiff_heightMap h) x ?_
  have hs := contDiff_heightShift h.contDiff
  show PreservesOrientationAt _ _ (heightShift g ∘ Subtype.val) x
  refine PreservesOrientationAt.comp ?_
    (ManifoldOrientation.isOrientationPreserving_restrict _ _ x)
    (hs.contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  show PreservesOrientation (differential (𝓡 3) (𝓡 3) (heightShift g) _).toLinearMap
    (euclideanOrientation 3) (euclideanOrientation 3)
  rw [show differential (𝓡 3) (𝓡 3) (heightShift g) (x : E) =
    fderiv ℝ (heightShift g) (x : E) from mfderiv_eq_fderiv, preservesOrientation_self_iff_det_pos]
  have key : ∀ (v : E) (i : Fin 3),
      fderiv ℝ (heightShift g) (x : E) v i = ![v 0, v 1, deriv g ((x : E) 2) * v 2] i := by
    intro v i
    have hd := (hs.differentiable (by simp) (x : E)).hasFDerivAt
    have hi' := DFunLike.congr_fun
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (x : E) hd)).fderiv v
    rw [ContinuousLinearMap.comp_apply] at hi'
    refine hi'.symm.trans ?_
    fin_cases i
    · exact DFunLike.congr_fun (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.fderiv v
    · exact DFunLike.congr_fun (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.fderiv v
    · exact DFunLike.congr_fun ((h.contDiff.differentiable (by simp)
        ((x : E) 2)).hasDerivAt.comp_hasFDerivAt (x : E)
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt).fderiv v
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, key, h.deriv_pos _ x.2.1]

/-! ### The push off the collar -/

/-- The weight of the identity in the push: `0` up to `1 / 8` and `1` from `3 / 16` on. -/
def pushWeight (z : ℝ) : ℝ := Real.smoothTransition (16 * z - 2)

/-- The heights pushed above `1 / 16`: `z / 2 + 1 / 16` up to `1 / 8`, `z` from `3 / 16` on. -/
def pushHeight (z : ℝ) : ℝ := pushWeight z * z + (1 - pushWeight z) * (z / 2 + 1 / 16)

lemma pushHeight_of_le {z : ℝ} (hz : z ≤ 1 / 8) : pushHeight z = z / 2 + 1 / 16 := by
  rw [pushHeight, pushWeight, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

lemma isHeightMap_pushHeight : IsHeightMap pushHeight := by
  have hw : ContDiff ℝ ∞ pushWeight :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨(hw.mul contDiff_id).add ((contDiff_const.sub hw).mul
    ((contDiff_id.div_const _).add contDiff_const)), fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hd := (hw.differentiable (by simp) z).hasDerivAt
    have hl : HasDerivAt (fun y : ℝ => y / 2 + 1 / 16) (1 / 2) z :=
      ((hasDerivAt_id z).div_const 2).add_const _
    have h := (hd.mul (hasDerivAt_id z)).add ((hd.const_sub 1).mul hl)
    rw [show deriv pushHeight z = _ from h.deriv]
    have hmono : Monotone pushWeight := Real.smoothTransition.monotone.comp
      fun u v huv => by linarith
    have h0 : 0 ≤ deriv pushWeight z := hmono.deriv_nonneg
    have hp0 : 0 ≤ pushWeight z := Real.smoothTransition.nonneg _
    have hp1 : pushWeight z ≤ 1 := Real.smoothTransition.le_one _
    simp only [id]
    rcases le_or_gt z (1 / 8) with h8 | h8
    · have hz0 : deriv pushWeight z = 0 := by
        have hmin : IsLocalMin pushWeight z := Filter.Eventually.of_forall fun y => by
          show pushWeight z ≤ _
          rw [pushWeight, Real.smoothTransition.zero_of_nonpos (by linarith)]
          exact Real.smoothTransition.nonneg _
        exact hmin.deriv_eq_zero
      rw [hz0]; linarith
    · nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ z / 2 - 1 / 16)]
  · exact (convex_Ioi (0 : ℝ)) hz (by show (0 : ℝ) < z / 2 + 1 / 16; positivity)
      (Real.smoothTransition.nonneg _) (sub_nonneg.2 (Real.smoothTransition.le_one _))
          (add_sub_cancel _ _)
  · rw [pushHeight, pushWeight, Real.smoothTransition.one_of_one_le (by linarith)]
    ring

lemma sixteenth_lt_pushHeight {z : ℝ} (hz : 0 < z) : 1 / 16 < pushHeight z := by
  rcases le_or_gt z (1 / 8) with h | h
  · rw [pushHeight_of_le h]; linarith
  · exact (convex_Ioi (1 / 16 : ℝ)) (show (1 / 16 : ℝ) < z by linarith)
      (show (1 / 16 : ℝ) < z / 2 + 1 / 16 by linarith) (Real.smoothTransition.nonneg _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (add_sub_cancel _ _)

end Canon.PlatModel

end
