import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatEmbedding
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.UpperHandlebody
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.HeightFlip

/-!
# The thickened twice-punctured disc as the upper handlebody

The coordinates of the upper handlebody are a diffeomorphism from the thickened twice-punctured
disc. Its levels near `0` lie over the half plane `x < 0`, by a radial stretch and an exponential.
The half turn about the vertical axis turns the coordinates upside down and reflects the disc.

## Main definitions

* `Canon.PlatModel.handlebodyEmbedding`
* `Canon.PlatModel.halfPlaneMap`
* `Canon.PlatModel.handlebodyTurn`
-/

noncomputable section

open Set Function Module Real
open scoped Manifold ContDiff
open Canon.Skein (twicePuncturedDisc thickeningOrientation flipMap flipHeight)
open Canon.Skein.TwicePuncturedDisc (discModel discRegion discToSpace discToSpace_mem spaceModel
  isOpen_discRegion contMDiff_discToSpace differential_discToSpace discOrientation_orient)

namespace Canon.PlatModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The upper handlebody in coordinates of the thickened twice-punctured disc. -/
def handlebodyEmbedding (x : twicePuncturedDisc × openUnitInterval) : upperHandlebody :=
  ⟨handlebodyMap (discToSpace x), image_handlebodyMap.le (mem_image_of_mem _ (discToSpace_mem x))⟩

lemma contMDiff_handlebodyEmbedding : ContMDiff discModel (𝓡 3) ∞ handlebodyEmbedding :=
  contMDiff_upperHandlebody_iff.2 (contDiffOn_handlebodyMap.contMDiffOn.comp_contMDiff
    contMDiff_discToSpace discToSpace_mem)

lemma injective_handlebodyEmbedding : Injective handlebodyEmbedding := fun x y h => by
  have := injOn_handlebodyMap (discToSpace_mem x) (discToSpace_mem y) (congrArg Subtype.val h)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) (Subtype.ext (congrArg Prod.snd this))

lemma surjective_handlebodyEmbedding : Surjective handlebodyEmbedding := fun q => by
  obtain ⟨x, hx, e⟩ := image_handlebodyMap.ge (show (q : E) ∈ {p : E | _} from q.2)
  exact ⟨(⟨x.1, hx.1⟩, ⟨x.2, hx.2⟩), Subtype.ext e⟩

lemma isOrientationPreserving_handlebodyEmbedding :
    IsOrientationPreserving (thickeningOrientation Skein.TwicePuncturedDisc.orientation)
      upperOrientation handlebodyEmbedding := fun x => by
  refine preservesOrientationAt_upperHandlebody contMDiff_handlebodyEmbedding x ?_
  show PreservesOrientationAt _ _ (handlebodyMap ∘ discToSpace) x
  have hm : DifferentiableAt ℝ handlebodyMap (discToSpace x) :=
    (contDiffOn_handlebodyMap.contDiffAt
      (isOpen_discRegion.mem_nhds (discToSpace_mem x))).differentiableAt (by simp)
  unfold PreservesOrientationAt
  rw [discOrientation_orient, differential_comp hm.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    (contMDiff_discToSpace.mdifferentiableAt (by simp)), differential_discToSpace,
    ContinuousLinearMap.comp_id]
  show PreservesOrientation (differential spaceModel (𝓡 3) handlebodyMap _).toLinearMap _
    (euclideanOrientation 3)
  rw [show differential spaceModel (𝓡 3) handlebodyMap (discToSpace x) =
    fderiv ℝ handlebodyMap (discToSpace x) from mfderiv_eq_fderiv]
  exact preservesOrientation_fderiv_handlebodyMap (discToSpace_mem x)

/-- A map between open sets of the plane with positive Jacobian preserves the orientation of the
plane. -/
lemma preservesOrientationAt_plane {U V : TopologicalSpace.Opens (ℝ × ℝ)}
    {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ) U} {o' : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ) V}
    (ho : IsOrientationPreserving o Skein.Torus.planeManifoldOrientation Subtype.val)
    (ho' : IsOrientationPreserving o' Skein.Torus.planeManifoldOrientation Subtype.val)
    {f : U → V} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) {g : ℝ × ℝ → ℝ × ℝ}
    (hfg : ∀ y, (f y : ℝ × ℝ) = g y) (x : U) (hg : DifferentiableAt ℝ g x)
    (hdet : 0 < LinearMap.det (fderiv ℝ g x).toLinearMap) :
    PreservesOrientationAt o o' f x := by
  have hval := (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞)).mdifferentiableAt
    (x := x) (by simp)
  have hG : PreservesOrientationAt Skein.Torus.planeManifoldOrientation
      Skein.Torus.planeManifoldOrientation g (x : ℝ × ℝ) := by
    show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g x).toLinearMap _ _
    rw [show differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g (x : ℝ × ℝ) = fderiv ℝ g x from
      mfderiv_eq_fderiv]
    exact (preservesOrientation_self_iff_det_pos _ _).2 hdet
  refine PreservesOrientationAt.of_comp_left (g := Subtype.val) (ho' _) ?_
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  rw [show Subtype.val ∘ f = g ∘ Subtype.val from funext hfg]
  exact hG.comp (ho x) hg.hasFDerivAt.hasMFDerivAt.mdifferentiableAt hval

lemma isOrientationPreserving_planarOrientation_val :
    IsOrientationPreserving planarOrientation Skein.Torus.planeManifoldOrientation Subtype.val :=
  ManifoldOrientation.isOrientationPreserving_restrict _ _

/-- The half plane of the twice-punctured disc, at height `a` and distance `exp b` from the axis. -/
def halfPlaneCoordinates (p : ℝ × ℝ) : ℝ × ℝ := (-exp (discStretch p).2, (discStretch p).1)

/-- The twice-punctured disc as the half plane `x < 0` less two of the four points. -/
def halfPlaneMap (p : twicePuncturedDisc) : fourPuncturedPlane :=
  ⟨halfPlaneCoordinates p, fun h => by
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hlt, e, e'⟩ := Skein.mem_twicePuncturedDisc.1 p.2
    simp only [halfPlaneCoordinates, neg_sq] at h1 h2
    have h0 : (discStretch p).2 = 0 := by
      rcases sq_eq_one_iff.1 h1 with h | h
      · exact (exp_eq_one_iff _).1 h
      · linarith [exp_pos (discStretch (p : ℝ × ℝ)).2]
    exact ((discStretch_eq_iff hlt).1 ⟨h2, h0⟩).elim e e'⟩

lemma coe_halfPlaneMap (p : twicePuncturedDisc) :
    (halfPlaneMap p : ℝ × ℝ) = halfPlaneCoordinates p := rfl

lemma contDiffOn_halfPlaneCoordinates :
    ContDiffOn ℝ ∞ halfPlaneCoordinates {p | p.1 ^ 2 + p.2 ^ 2 < 16} :=
  (contDiffOn_discStretch.snd.exp.neg).prodMk contDiffOn_discStretch.fst

lemma contMDiff_halfPlaneMap :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ halfPlaneMap :=
  (ContMDiff.subtypeVal_comp_iff fourPuncturedPlane _).1
    (contDiffOn_halfPlaneCoordinates.contMDiffOn.comp_contMDiff contMDiff_subtype_val
      fun p => (Skein.mem_twicePuncturedDisc.1 p.2).1)

lemma injective_halfPlaneMap : Injective halfPlaneMap := fun p q h => by
  have h' : halfPlaneCoordinates p = halfPlaneCoordinates q := congrArg Subtype.val h
  simp only [halfPlaneCoordinates, Prod.mk.injEq, neg_inj] at h'
  refine Subtype.ext ?_
  rw [← discShrink_discStretch (Skein.mem_twicePuncturedDisc.1 p.2).1,
    ← discShrink_discStretch (Skein.mem_twicePuncturedDisc.1 q.2).1,
    show discStretch (p : ℝ × ℝ) = discStretch q from Prod.ext h'.2 (exp_injective h'.1)]

lemma isOrientationPreserving_halfPlaneMap :
    IsOrientationPreserving Skein.TwicePuncturedDisc.orientation planarOrientation
      halfPlaneMap := fun p => by
  have hp := (Skein.mem_twicePuncturedDisc.1 p.2).1
  have hw : 0 < 16 - ((p : ℝ × ℝ).1 ^ 2 + (p : ℝ × ℝ).2 ^ 2) := sub_pos.2 hp
  have hF : HasFDerivAt discStretch (fderiv ℝ discStretch p) (p : ℝ × ℝ) :=
    ((contDiffOn_discStretch.contDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
      hp)).differentiableAt (by simp)).hasFDerivAt
  have hh : HasFDerivAt halfPlaneCoordinates _ (p : ℝ × ℝ) := hF.snd.exp.neg.prodMk hF.fst
  refine preservesOrientationAt_plane
      (fun x => Skein.TwicePuncturedDisc.isOrientationPreserving_val x)
    isOrientationPreserving_planarOrientation_val contMDiff_halfPlaneMap coe_halfPlaneMap p
    hh.differentiableAt ?_
  rw [hh.fderiv, ← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, fderiv_discStretch_apply hp]
  set g := √3 / √(16 - ((p : ℝ × ℝ).1 ^ 2 + (p : ℝ × ℝ).2 ^ 2))
  refine sub_pos.1 (lt_of_lt_of_eq (show 0 < exp (discStretch (p : ℝ × ℝ)).2 * (g ^ 2 *
    (16 / (16 - ((p : ℝ × ℝ).1 ^ 2 + (p : ℝ × ℝ).2 ^ 2)))) from mul_pos (exp_pos _)
      (mul_pos (pow_pos (div_pos (Real.sqrt_pos.2 (by norm_num)) (Real.sqrt_pos.2 hw)) 2)
        (div_pos (by norm_num) hw))) ?_)
  field_simp
  ring

/-! ### The half turn about the vertical axis -/

/-- The half turn of space about the vertical axis. -/
def verticalTurn : E ≃L[ℝ] E :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[-q 0, -q 1, q 2]
      map_add' := fun q r => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c q => by ext i; fin_cases i <;> simp
      invFun := fun q => !₂[-q 0, -q 1, q 2]
      left_inv := fun q => by ext i; fin_cases i <;> simp
      right_inv := fun q => by ext i; fin_cases i <;> simp }

lemma verticalTurn_apply (q : E) : verticalTurn q = !₂[-q 0, -q 1, q 2] := rfl

lemma straighten_verticalTurn (q : E) : straighten (verticalTurn q) = verticalTurn (straighten q) :=
    by
  ext i; fin_cases i <;> simp [straighten_apply, verticalTurn_apply]

lemma verticalTurn_mem_cups {q : E} : verticalTurn q ∈ cups ↔ q ∈ cups := by
  simp [cups, verticalTurn_apply, neg_eq_iff_eq_neg, or_comm]

/-- The half turn of the upper handlebody. -/
def handlebodyTurn (x : upperHandlebody) : upperHandlebody :=
  ⟨verticalTurn x, by simpa [verticalTurn_apply] using x.2.1, by
    rintro ⟨a, ha, e⟩
    refine x.2.2 ⟨verticalTurn a, verticalTurn_mem_cups.2 ha, ?_⟩
    rw [straighten_verticalTurn, e]
    ext i; fin_cases i <;> simp [verticalTurn_apply]⟩

lemma contMDiff_handlebodyTurn : ContMDiff (𝓡 3) (𝓡 3) ∞ handlebodyTurn :=
  contMDiff_upperHandlebody_iff.2 (verticalTurn.contDiff.contMDiff.comp contMDiff_subtype_val)

lemma injective_handlebodyTurn : Injective handlebodyTurn := fun _ _ h =>
  Subtype.ext (verticalTurn.injective (congrArg Subtype.val h))

lemma isOrientationPreserving_handlebodyTurn :
    IsOrientationPreserving upperOrientation upperOrientation handlebodyTurn := fun x => by
  refine preservesOrientationAt_upperHandlebody contMDiff_handlebodyTurn x ?_
  show PreservesOrientationAt _ _ (verticalTurn ∘ Subtype.val) x
  refine PreservesOrientationAt.comp ?_
    (ManifoldOrientation.isOrientationPreserving_restrict _ _ x)
    (verticalTurn.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  show PreservesOrientation (differential (𝓡 3) (𝓡 3) verticalTurn _).toLinearMap
    (euclideanOrientation 3) (euclideanOrientation 3)
  rw [show differential (𝓡 3) (𝓡 3) verticalTurn (x : E) = fderiv ℝ verticalTurn (x : E) from
    mfderiv_eq_fderiv, verticalTurn.fderiv, preservesOrientation_self_iff_det_pos,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, verticalTurn_apply]

/-- The half turn of the four-punctured plane. -/
def planeTurn (p : fourPuncturedPlane) : fourPuncturedPlane :=
  ⟨-(p : ℝ × ℝ), fun h => p.2 (by simpa [endPoints, neg_eq_iff_eq_neg, or_comm] using h)⟩

lemma coe_planeTurn (p : fourPuncturedPlane) : (planeTurn p : ℝ × ℝ) = -(p : ℝ × ℝ) := rfl

lemma contMDiff_planeTurn : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ planeTurn :=
  (ContMDiff.subtypeVal_comp_iff fourPuncturedPlane _).1
    (contDiff_neg.contMDiff.comp contMDiff_subtype_val)

lemma injective_planeTurn : Injective planeTurn := fun _ _ h =>
  Subtype.ext (neg_injective (congrArg Subtype.val h))

lemma isOrientationPreserving_planeTurn :
    IsOrientationPreserving planarOrientation planarOrientation planeTurn := fun p => by
  refine preservesOrientationAt_plane isOrientationPreserving_planarOrientation_val
    isOrientationPreserving_planarOrientation_val contMDiff_planeTurn (g := fun v => -v)
    coe_planeTurn p differentiableAt_id.neg ?_
  rw [fderiv_fun_neg, fderiv_fun_id, ← LinearMap.det_toMatrix (Basis.finTwoProd ℝ),
      Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- The half turn moves a layer by the half turn of the plane. -/
lemma handlebodyTurn_layerMap {a w : ℝ} (h : IsLayer a w)
    (x : fourPuncturedPlane × openUnitInterval) :
    handlebodyTurn (layerMap h x) = layerMap h (planeTurn x.1, x.2) := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [handlebodyTurn, verticalTurn_apply, layerMap, layerSpace, planeTurn]

/-- The mirror image of the twice-punctured disc. -/
def discMirror (p : twicePuncturedDisc) : twicePuncturedDisc :=
  ⟨(-(p : ℝ × ℝ).1, (p : ℝ × ℝ).2), by
    obtain ⟨h, h1, h2⟩ := Skein.mem_twicePuncturedDisc.1 p.2
    refine Skein.mem_twicePuncturedDisc.2 ⟨by simpa using h, fun e => h2 ?_, fun e => h1 ?_⟩ <;>
      simp only [Prod.mk.injEq] at e <;> exact Prod.ext (by linarith [e.1]) e.2⟩

/-- The half turn turns the coordinates upside down and reflects the disc. -/
lemma handlebodyTurn_handlebodyEmbedding (x : twicePuncturedDisc × openUnitInterval) :
    handlebodyTurn (handlebodyEmbedding x) =
      handlebodyEmbedding (discMirror x.1, flipHeight x.2) := by
  refine Subtype.ext ?_
  show verticalTurn (straighten _) = straighten _
  rw [← straighten_verticalTurn]
  congr 1
  ext i
  fin_cases i <;> simp [verticalTurn_apply, halfSpacePoint, discStretch, discToSpace, discMirror,
    flipHeight, mul_sub]

end Canon.PlatModel

end
