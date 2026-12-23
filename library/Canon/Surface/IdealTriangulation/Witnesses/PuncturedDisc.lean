/-
The closed disc without its centre, with a marked point on its boundary, as a folded ideal
triangle.
-/
import Canon.Surface.IdealTriangulation.Witnesses.FoldedDisc

/-!
# The punctured disc with a marked point on its boundary is a folded triangle

Remove the centre from the closed unit disc and mark the point `(-1, 0)` of its boundary circle.
The complement of the marked point is the folded ideal triangle of
`Surface.FoldedDisc.triangulation`: the centre, the vertex `2` of the triangle, is now a puncture
of the surface and not one of its marked points.

## Main definitions and statements

* `Surface.FoldedDisc.punctured`: the closed disc without its centre, an open subset of the disc.
* `Surface.FoldedDisc.puncturedOpens`: the complement of the marked point in it.
* `Surface.FoldedDisc.puncturedTriangulation`: the ideal triangulation of `puncturedOpens` by one
  folded triangle.
* `Surface.FoldedDisc.contMDiffOn_puncturedPlaneFace`,
  `Surface.FoldedDisc.exists_basis_mfderivWithin_puncturedPlaneFace`: its face, read in the plane,
  is smooth, immersed and positively oriented for the standard orientation of the disc.
* `Surface.FoldedDisc.puncturedMark`, `Surface.FoldedDisc.compl_puncturedOpens`: the one marked
  point.
* `Surface.FoldedDisc.puncturedToComplex`: the punctured disc in the complex plane;
  `Surface.FoldedDisc.log_puncturedToComplex_faceMap`,
  `Surface.FoldedDisc.tendsto_log_puncturedToComplex_faceMap_zero`,
  `Surface.FoldedDisc.tendsto_log_puncturedToComplex_faceMap_one`: the principal logarithm of the
  image of a point of the open triangle, which tends to `-π i` towards the vertex `0` and to
  `π i` towards the vertex `1`.
-/

open scoped Manifold ContDiff Topology Real
open Manifold Module Set

noncomputable section

namespace Surface.FoldedDisc

/-- The closed disc without its centre, as an open subset of the closed disc. -/
def punctured : TopologicalSpace.Opens (ClosedBall 2) :=
  ⟨{y | ¬ (y.val 0 = 0 ∧ y.val 1 = 0)}, by
    have hc : ∀ i : Fin 2, Continuous fun y : ClosedBall 2 => y.val i := fun i =>
      (EuclideanSpace.proj i).continuous.comp ClosedBall.continuous_val
    exact ((isClosed_eq (hc 0) continuous_const).inter
      (isClosed_eq (hc 1) continuous_const)).isOpen_compl⟩

/-- The punctured disc without the marked point `(-1, 0)` of its boundary circle, as an open
subset of the punctured disc. -/
def puncturedOpens : TopologicalSpace.Opens punctured :=
  ⟨Subtype.val ⁻¹' (opens : Set (ClosedBall 2)), opens.isOpen.preimage continuous_subtype_val⟩

/-- A point of the punctured disc lies in `puncturedOpens` exactly when it is not the marked
point `(-1, 0)`. -/
theorem mem_puncturedOpens_iff (y : punctured) :
    y ∈ puncturedOpens ↔ ¬ (y.1.val 0 = -1 ∧ y.1.val 1 = 0) := by
  have hy : ¬ (y.1.val 0 = 0 ∧ y.1.val 1 = 0) := y.2
  change y.1 ∈ marksᶜ ↔ _
  simp only [marks, mem_compl_iff, Set.mem_ofPred_eq, not_or]
  exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩

/-- A point of the disc which is not marked is not the centre. -/
theorem mem_punctured_of_mem_opens {y : ClosedBall 2} (hy : y ∈ opens) : y ∈ punctured :=
  fun h => hy (Or.inl h)

/-- The disc without its two marked points is the punctured disc without its marked point. -/
def puncturedHomeomorph : opens ≃ₜ puncturedOpens where
  toFun y := ⟨⟨y.1, mem_punctured_of_mem_opens y.2⟩, y.2⟩
  invFun z := ⟨z.1.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
  continuous_invFun :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _

/-- The punctured disc minus the point `(-1, 0)` of its boundary, as one folded ideal triangle:
the sides `1` and `2` are glued along the radius and the side `0` is the boundary circle. -/
def puncturedTriangulation : Surface.IdealTriangulation puncturedOpens Unit (Fin 2) :=
  triangulation.congr puncturedHomeomorph

/-- The point of the disc under a point of the face of the folded triangulation of the punctured
disc. -/
theorem puncturedTriangulation_faceMap_coe (x : idealTriangle) :
    (((puncturedTriangulation.faceMap () x : puncturedOpens) : punctured) : ClosedBall 2) =
      (triangulation.faceMap () x : ClosedBall 2) :=
  rfl

/-- The face of the folded triangulation of the punctured disc, read in the plane through
`Surface.planeToTriangle`. -/
def puncturedPlaneFace (p : EuclideanSpace ℝ (Fin 2)) : puncturedOpens :=
  puncturedHomeomorph (planeFace p)

/-- The face map read in the plane, at a point of the plane triangle minus its vertices. -/
theorem puncturedPlaneFace_of_mem {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    puncturedPlaneFace p = puncturedTriangulation.faceMap () ⟨planeToTriangle p, hp⟩ := by
  rw [puncturedPlaneFace, planeFace_of_mem hp]
  rfl

/-- The face of the folded triangulation of the punctured disc, read in the plane, is smooth on
the plane triangle minus its vertices, sides included. -/
theorem contMDiffOn_puncturedPlaneFace :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ puncturedPlaneFace
      (planeToTriangle ⁻¹' idealTriangle) := by
  intro p hp
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff, ← ContMDiffWithinAt.subtypeVal_comp_iff]
  exact (ContMDiffWithinAt.subtypeVal_comp_iff opens planeFace _ _).2 (contMDiffOn_planeFace p hp)

/-- The inclusion of the punctured disc without its marked point into the plane is smooth. -/
theorem contMDiff_puncturedOpens_val :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun y : puncturedOpens => ((y : punctured) : ClosedBall 2).val) :=
  ClosedBall.contMDiff_val.comp (contMDiff_subtype_val.comp contMDiff_subtype_val)

/-- The inclusion of the punctured disc without its marked point into the plane preserves the
standard orientations. -/
theorem preserves_puncturedOpens_val :
    (((ClosedBall.orientation 2).restrictOpens punctured).restrictOpens puncturedOpens).Preserves
      (Orientation.euclidean 2)
      (fun y : puncturedOpens => ((y : punctured) : ClosedBall 2).val) := by
  intro y
  have h1 : ((ClosedBall.orientation 2).restrictOpens punctured).PreservesAt
      (Orientation.euclidean 2) (fun z : punctured => (z : ClosedBall 2).val) (y : punctured) :=
    (ClosedBall.preserves_val ((y : punctured) : ClosedBall 2)).comp
      ((ClosedBall.orientation 2).restrictOpens_preserves punctured (y : punctured))
      ((ClosedBall.contMDiff_val ((y : punctured) : ClosedBall 2)).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1) (y : punctured)).mdifferentiableAt one_ne_zero)
  exact h1.comp
    (((ClosedBall.orientation 2).restrictOpens punctured).restrictOpens_preserves puncturedOpens y)
    (((ClosedBall.contMDiff_val.comp contMDiff_subtype_val) (y : punctured)).mdifferentiableAt
      (by simp))
    ((contMDiff_subtype_val (n := 1) y).mdifferentiableAt one_ne_zero)

/-- The point of the plane under a point of the face read in the plane. -/
theorem puncturedPlaneFace_val {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    (((puncturedPlaneFace p : puncturedOpens) : punctured) : ClosedBall 2).val = planeMap p :=
  planeFace_val hp

/-- At every point of the plane triangle minus its vertices, the differential of the face of the
folded triangulation of the punctured disc, read in the plane, sends the standard basis of the
plane to a basis of the tangent space which defines the standard orientation of the disc: the
face is immersed and positively oriented. -/
theorem exists_basis_mfderivWithin_puncturedPlaneFace {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (puncturedPlaneFace p)),
      (∀ i : Fin 2, b i = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) puncturedPlaneFace
        (planeToTriangle ⁻¹' idealTriangle) p (EuclideanSpace.single i (1 : ℝ))) ∧
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation
        = (((ClosedBall.orientation 2).restrictOpens punctured).restrictOpens
            puncturedOpens).toFun (puncturedPlaneFace p) := by
  have hιd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y : puncturedOpens => ((y : punctured) : ClosedBall 2).val) (puncturedPlaneFace p) :=
    (contMDiff_puncturedOpens_val (puncturedPlaneFace p)).mdifferentiableAt (by simp)
  have hfd : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) puncturedPlaneFace
      (planeToTriangle ⁻¹' idealTriangle) p :=
    (contMDiffOn_puncturedPlaneFace p hp).mdifferentiableWithinAt (by simp)
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (planeToTriangle ⁻¹' idealTriangle) p :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp)
  have hchain := mfderiv_comp_mfderivWithin p hιd hfd huniq
  have hcomp : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((fun y : puncturedOpens => ((y : punctured) : ClosedBall 2).val) ∘ puncturedPlaneFace)
      (planeToTriangle ⁻¹' idealTriangle) p = fderiv ℝ planeMap p := by
    rw [mfderivWithin_eq_fderivWithin]
    have hdiff : DifferentiableAt ℝ planeMap p :=
      (contDiffAt_planeMap (one_sub_ne_zero hp)).differentiableAt (by simp)
    rw [← hdiff.fderivWithin (uniqueDiffOn_planeTriangle p hp)]
    exact fderivWithin_congr (fun q hq => puncturedPlaneFace_val hq) (puncturedPlaneFace_val hp)
  obtain ⟨A, hA, hAo⟩ := preserves_puncturedOpens_val (puncturedPlaneFace p)
  have hdet := det_fderiv_planeMap_pos (one_sub_ne_zero hp)
  have hAw : ∀ i : Fin 2, A (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
      puncturedPlaneFace (planeToTriangle ⁻¹' idealTriangle) p
      (EuclideanSpace.single i (1 : ℝ))) =
      fderiv ℝ planeMap p (EuclideanSpace.single i 1) := by
    intro i
    rw [hA, ← hcomp, hchain]
    rfl
  let e : Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((fun y : puncturedOpens => ((y : punctured) : ClosedBall 2).val)
        (puncturedPlaneFace p))) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  refine exists_basis_orientation_eq_of_det_pos
    (V := TangentSpace (𝓡∂ 2) (puncturedPlaneFace p))
    (W := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((fun y : puncturedOpens => ((y : punctured) : ClosedBall 2).val)
        (puncturedPlaneFace p)))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
    A.finrank_eq e A _ ?_ _ ?_
  · exact hAo.trans (Basis.orientation_reindex _ _).symm
  · exact lt_of_lt_of_eq hdet (congrArg e.det (funext fun i => (hAw i).symm))

/-! ### The marked point -/

/-- The marked point `(-1, 0)` of the punctured disc. -/
def puncturedMark : punctured :=
  ⟨ClosedBall.mk !₂[-1, 0] (MarkedDisc.norm_le_one_of_sq_add_sq_le (by norm_num)), fun h => by
    have h0 : (-1 : ℝ) = 0 := h.1
    norm_num at h0⟩

/-- The coordinates of the marked point. -/
theorem puncturedMark_val :
    (puncturedMark : ClosedBall 2).val 0 = -1 ∧ (puncturedMark : ClosedBall 2).val 1 = 0 :=
  ⟨rfl, rfl⟩

/-- The punctured disc has one marked point. -/
theorem compl_puncturedOpens : ((puncturedOpens : Set punctured)ᶜ) = {puncturedMark} := by
  ext y
  rw [mem_compl_iff, SetLike.mem_coe, mem_puncturedOpens_iff, not_not, mem_singleton_iff]
  constructor
  · intro h
    exact Subtype.ext (MarkedDisc.disc_ext (h.1.trans puncturedMark_val.1.symm)
      (h.2.trans puncturedMark_val.2.symm))
  · rintro rfl
    exact puncturedMark_val

/-- The marked point of the punctured disc is isolated in the set of marked points. -/
theorem connectedComponentIn_compl_puncturedOpens :
    connectedComponentIn ((puncturedOpens : Set punctured)ᶜ) puncturedMark = {puncturedMark} := by
  rw [compl_puncturedOpens]
  exact (connectedComponentIn_subset _ _).antisymm
    (singleton_subset_iff.2 (mem_connectedComponentIn (mem_singleton _)))

/-! ### The punctured disc in the complex plane -/

/-- A point of the punctured disc, as a complex number. -/
def puncturedToComplex (y : punctured) : ℂ :=
  ((y : ClosedBall 2).val 0 : ℂ) + ((y : ClosedBall 2).val 1 : ℂ) * Complex.I

/-- The inclusion of the punctured disc into the complex plane is continuous. -/
theorem continuous_puncturedToComplex : Continuous puncturedToComplex := by
  have hc : ∀ i : Fin 2, Continuous fun y : punctured => (y : ClosedBall 2).val i := fun i =>
    (EuclideanSpace.proj i).continuous.comp
      (ClosedBall.continuous_val.comp continuous_subtype_val)
  exact (Complex.continuous_ofReal.comp (hc 0)).add
    ((Complex.continuous_ofReal.comp (hc 1)).mul continuous_const)

/-- No point of the punctured disc is the centre. -/
theorem puncturedToComplex_ne_zero (y : punctured) : puncturedToComplex y ≠ 0 := by
  intro h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [puncturedToComplex, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.zero_re, Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at h0 h1
  exact y.2 ⟨h0, h1⟩

/-- The marked point of the punctured disc is the complex number `-1`. -/
theorem puncturedToComplex_of_not_mem {y : punctured} (hy : y ∉ puncturedOpens) :
    puncturedToComplex y = -1 := by
  have h := not_not.1 fun hne => hy ((mem_puncturedOpens_iff y).2 hne)
  rw [puncturedToComplex, h.1, h.2]
  simp

/-- In the complex plane the image of the point of the triangle with barycentric coordinates `x`
lies at the distance `x 0 + x 1` from the centre, in the direction of the angle `ang x`. -/
theorem puncturedToComplex_faceMap (x : idealTriangle) :
    puncturedToComplex (puncturedTriangulation.faceMap () x : puncturedOpens) =
      ((x.1 0 + x.1 1 : ℝ) : ℂ) * Complex.exp ((ang x.1 : ℝ) * Complex.I) := by
  have h0 : (((puncturedTriangulation.faceMap () x : puncturedOpens) : punctured) :
      ClosedBall 2).val 0 = foldX x.1 := by
    rw [puncturedTriangulation_faceMap_coe, faceMap_coe]
    rfl
  have h1 : (((puncturedTriangulation.faceMap () x : puncturedOpens) : punctured) :
      ClosedBall 2).val 1 = foldY x.1 := by
    rw [puncturedTriangulation_faceMap_coe, faceMap_coe]
    rfl
  rw [puncturedToComplex, h0, h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold foldX foldY
  push_cast
  ring

/-- At a point of the triangle off the sides `1` and `2`, the angle lies strictly between `-π`
and `π`. -/
theorem ang_mem_Ioo {x : Fin 3 → ℝ} (h0 : 0 < x 0) (h1 : 0 < x 1) : ang x ∈ Ioo (-π) π := by
  have hs0 : 0 < x 1 / (x 0 + x 1) := div_pos h1 (add_pos h0 h1)
  have hs1 : x 1 / (x 0 + x 1) < 1 := (div_lt_one (add_pos h0 h1)).2 (by linarith)
  have hπ := Real.pi_pos
  unfold ang
  constructor <;> nlinarith

/-- The principal logarithm of the image of a point of the triangle off the sides `1` and `2`:
its real part is the logarithm of the distance `x 0 + x 1` to the centre and its imaginary part
is the angle. -/
theorem log_puncturedToComplex_faceMap {x : idealTriangle} (h0 : 0 < (x : Fin 3 → ℝ) 0)
    (h1 : 0 < (x : Fin 3 → ℝ) 1) :
    Complex.log (puncturedToComplex (puncturedTriangulation.faceMap () x : puncturedOpens)) =
      (Real.log ((x : Fin 3 → ℝ) 0 + (x : Fin 3 → ℝ) 1) : ℂ) +
        (ang (x : Fin 3 → ℝ) : ℝ) * Complex.I := by
  have ha := ang_mem_Ioo h0 h1
  rw [puncturedToComplex_faceMap, Complex.log_ofReal_mul (add_pos h0 h1) (Complex.exp_ne_zero _),
    Complex.log_exp]
  · simpa using ha.1
  · simpa using ha.2.le

/-- The image of a point of the triangle off the sides `1` and `2` lies in the plane slit along
the negative real axis. -/
theorem puncturedToComplex_faceMap_mem_slitPlane {x : idealTriangle}
    (h0 : 0 < (x : Fin 3 → ℝ) 0) (h1 : 0 < (x : Fin 3 → ℝ) 1) :
    puncturedToComplex (puncturedTriangulation.faceMap () x : puncturedOpens) ∈
      Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun h => ?_, puncturedToComplex_ne_zero _⟩
  have h2 := congrArg Complex.im (log_puncturedToComplex_faceMap h0 h1)
  rw [Complex.log_im, h] at h2
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at h2
  exact (ang_mem_Ioo h0 h1).2.ne h2.symm

/-- Towards the vertex `0` of the triangle the logarithm of the image tends to `-π i`: the image
tends to the marked point `-1` from below the negative real axis. -/
theorem tendsto_log_puncturedToComplex_faceMap_zero {ι : Type*} {lf : Filter ι}
    {c : ι → idealTriangle} (hpos : ∀ᶠ t in lf, ∀ i, 0 < (c t : Fin 3 → ℝ) i)
    (h : Filter.Tendsto (fun t => (c t : Fin 3 → ℝ) 0) lf (𝓝 1)) :
    Filter.Tendsto (fun t => Complex.log
      (puncturedToComplex (puncturedTriangulation.faceMap () (c t) : puncturedOpens))) lf
      (𝓝 (-(π * Complex.I))) := by
  have hsum : ∀ t, (c t : Fin 3 → ℝ) 0 + (c t : Fin 3 → ℝ) 1 + (c t : Fin 3 → ℝ) 2 = 1 :=
    fun t => sum_three (c t).2.1
  have hnn : ∀ t i, 0 ≤ (c t : Fin 3 → ℝ) i := fun t i => (c t).2.1.1 i
  have hr : Filter.Tendsto (fun t => (c t : Fin 3 → ℝ) 0 + (c t : Fin 3 → ℝ) 1) lf (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun t => le_add_of_nonneg_right (hnn t 1))
      (fun t => by have := hsum t; have := hnn t 2; linarith)
  have h1 : Filter.Tendsto (fun t => (c t : Fin 3 → ℝ) 1) lf (𝓝 0) := by
    have h' : Filter.Tendsto (fun t => 1 - (c t : Fin 3 → ℝ) 0) lf (𝓝 0) := by
      simpa using h.const_sub 1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun t => hnn t 1)
      (fun t => by have := hsum t; have := hnn t 2; show (c t : Fin 3 → ℝ) 1 ≤ _; linarith)
  have hang : Filter.Tendsto (fun t => ang (c t : Fin 3 → ℝ)) lf (𝓝 (-π)) := by
    have hq := h1.div hr one_ne_zero
    have := ((hq.const_mul 2).sub_const 1).const_mul π
    simpa [ang] using this
  have hlog : Filter.Tendsto (fun t => Real.log ((c t : Fin 3 → ℝ) 0 + (c t : Fin 3 → ℝ) 1)) lf
      (𝓝 0) := by
    simpa using hr.log one_ne_zero
  have hlim : Filter.Tendsto (fun t =>
      (Real.log ((c t : Fin 3 → ℝ) 0 + (c t : Fin 3 → ℝ) 1) : ℂ) +
        (ang (c t : Fin 3 → ℝ) : ℝ) * Complex.I) lf (𝓝 (-(π * Complex.I))) := by
    have := ((Complex.continuous_ofReal.tendsto _).comp hlog).add
      (((Complex.continuous_ofReal.tendsto _).comp hang).mul_const Complex.I)
    simpa using this
  refine hlim.congr' ?_
  filter_upwards [hpos] with t ht
  exact (log_puncturedToComplex_faceMap (ht 0) (ht 1)).symm

/-- Towards the vertex `1` of the triangle the logarithm of the image tends to `π i`: the image
tends to the marked point `-1` from above the negative real axis. -/
theorem tendsto_log_puncturedToComplex_faceMap_one {ι : Type*} {lf : Filter ι}
    {c : ι → idealTriangle} (hpos : ∀ᶠ t in lf, ∀ i, 0 < (c t : Fin 3 → ℝ) i)
    (h : Filter.Tendsto (fun t => (c t : Fin 3 → ℝ) 1) lf (𝓝 1)) :
    Filter.Tendsto (fun t => Complex.log
      (puncturedToComplex (puncturedTriangulation.faceMap () (c t) : puncturedOpens))) lf
      (𝓝 (π * Complex.I)) := by
  have hsum : ∀ t, (c t : Fin 3 → ℝ) 0 + (c t : Fin 3 → ℝ) 1 + (c t : Fin 3 → ℝ) 2 = 1 :=
    fun t => sum_three (c t).2.1
  have hnn : ∀ t i, 0 ≤ (c t : Fin 3 → ℝ) i := fun t i => (c t).2.1.1 i
  have hr : Filter.Tendsto (fun t => (c t : Fin 3 → ℝ) 0 + (c t : Fin 3 → ℝ) 1) lf (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun t => le_add_of_nonneg_left (hnn t 0))
      (fun t => by have := hsum t; have := hnn t 2; linarith)
  have hang : Filter.Tendsto (fun t => ang (c t : Fin 3 → ℝ)) lf (𝓝 π) := by
    have hq := h.div hr one_ne_zero
    have := ((hq.const_mul 2).sub_const 1).const_mul π
    have e : π * (2 * (1 / 1) - 1) = π := by ring
    rw [e] at this
    exact this
  have hlog : Filter.Tendsto (fun t => Real.log ((c t : Fin 3 → ℝ) 0 + (c t : Fin 3 → ℝ) 1)) lf
      (𝓝 0) := by
    simpa using hr.log one_ne_zero
  have hlim : Filter.Tendsto (fun t =>
      (Real.log ((c t : Fin 3 → ℝ) 0 + (c t : Fin 3 → ℝ) 1) : ℂ) +
        (ang (c t : Fin 3 → ℝ) : ℝ) * Complex.I) lf (𝓝 (π * Complex.I)) := by
    have := ((Complex.continuous_ofReal.tendsto _).comp hlog).add
      (((Complex.continuous_ofReal.tendsto _).comp hang).mul_const Complex.I)
    simpa using this
  refine hlim.congr' ?_
  filter_upwards [hpos] with t ht
  exact (log_puncturedToComplex_faceMap (ht 0) (ht 1)).symm

end Surface.FoldedDisc
