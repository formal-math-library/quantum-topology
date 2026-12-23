/-
The closed annulus with one marked point on each boundary circle, cut into two triangles.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Skein.AnnulusTopCharts
import Canon.Lemmas.Skein.MullerSideArc
import Canon.Lemmas.Surface.IdealTriangulation.PositiveFace
import Canon.Surface.IdealTriangulation.Witnesses.Disc
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The marked annulus as two triangles

The closed annulus is the quotient of the strip `ℝ × [0, 1]` by the translations by integers.
Mark the images of `(0, 0)` and `(0, 1)`.  The unit square is cut along the diagonal from `(1, 0)`
to `(0, 1)` into two triangles, whose images triangulate the marked annulus: the two boundary
circles are the edges `2` and `3`, with both ends at one marked point, and the two arcs between
the marked points are the edges `0` and `1`.  The annulus is compact and every ideal vertex is a
marked point on its boundary.

The annulus is oriented so that its picture as the round annulus `(z, t) ↦ (2 - t) z` of the
plane is positive; then both triangles are positive.

## Main definitions and statements

* `Skein.AnnulusTriangles.point`: the covering map of the strip.
* `Skein.AnnulusTriangles.orientation`, `Skein.AnnulusTriangles.opens`,
  `Skein.AnnulusTriangles.triangulation`, `Skein.AnnulusTriangles.isSmooth_triangulation`.
* `Skein.AnnulusTriangles.isCornerPairChart_point`: each face is a chart of each pair of its
  corners.
-/

open scoped Manifold ContDiff Topology Real
open Manifold Module Set Filter

noncomputable section

namespace Skein.AnnulusTriangles

open Surface Surface.CutExamples

/-! ### The strip over the annulus and the round picture -/

/-- The point of the annulus under the point `q` of the strip. -/
def point (q : EuclideanSpace ℝ (Fin 2)) : Annulus :=
  ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _
    (Circle.exp (2 * π * q 0), projIcc 0 1 zero_le_one (q 1))

/-- The strip. -/
abbrev strip : Set (EuclideanSpace ℝ (Fin 2)) := {q | q 1 ∈ Icc (0 : ℝ) 1}

/-- The covering map is smooth on the strip. -/
theorem contMDiffOn_point :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ point strip := by
  refine (EuclideanProdOverHalfSpace.diffeomorph annulusCoords annulusCoords_inr
    (Circle × Icc (0 : ℝ) 1) ∞).contMDiff.comp_contMDiffOn ?_
  have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) => 2 * π * q 0 := by fun_prop
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) => q 1 := by fun_prop
  exact (contMDiff_circleExp.comp h0.contMDiff).contMDiffOn.prodMk
    ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)).comp h1.contMDiff.contMDiffOn fun _ hq => hq)

/-- The annulus as the round annulus between the radii `1` and `2`, in the complex plane. -/
def toComplex (p : Annulus) : ℂ :=
  ((2 - annulusHeight p : ℝ) : ℂ) *
    ((((ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _).symm p).1 : Circle) : ℂ)

/-- The round picture of the point under `q`. -/
theorem toComplex_point {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ strip) :
    toComplex (point q) =
      ((2 - q 1 : ℝ) : ℂ) * Complex.exp ((2 * π * q 0 : ℝ) * Complex.I) := by
  rw [toComplex, point, annulusHeight_equiv, Equiv.symm_apply_apply, projIcc_of_mem zero_le_one hq,
    Circle.coe_exp]

/-- The round picture is smooth. -/
theorem contMDiff_toComplex : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ toComplex := by
  have hc : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞
      fun p : Circle × Icc (0 : ℝ) 1 => ((p.1 : Circle) : ℂ) :=
    Manifold.contMDiff_circle_coe.comp contMDiff_fst
  have ht : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞
      fun p : Circle × Icc (0 : ℝ) 1 => ((2 - (p.2 : ℝ) : ℝ) : ℂ) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)).contMDiff).comp
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  exact ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp (ht.prodMk_space hc)).comp (EuclideanProdOverHalfSpace.diffeomorph annulusCoords annulusCoords_inr
    (Circle × Icc (0 : ℝ) 1) ∞).symm.contMDiff

/-- Every point of the annulus lies under the unit square, left of `u = 1`. -/
theorem exists_point_eq (p : Annulus) :
    ∃ q : EuclideanSpace ℝ (Fin 2), q 0 ∈ Ico (0 : ℝ) 1 ∧ q ∈ strip ∧ point q = p := by
  obtain ⟨⟨z, t⟩, rfl⟩ := (ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _).surjective p
  have hπ := Real.pi_pos
  set u := Int.fract (Complex.arg (z : ℂ) / (2 * π))
  refine ⟨!₂[u, (t : ℝ)], ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, t.2, ?_⟩
  have hu : Circle.exp (2 * π * u) = z := by
    conv_rhs => rw [← Circle.exp_arg z]
    refine Circle.exp_eq_exp.2 ⟨-⌊Complex.arg (z : ℂ) / (2 * π)⌋, ?_⟩
    simp only [u, Int.fract]
    push_cast
    field_simp
    ring
  simp [point, hu, projIcc_of_mem zero_le_one t.2]

/-- Two points of the strip less than a translation apart have one image only if they are
equal. -/
theorem eq_of_point_eq {q q' : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ strip) (hq' : q' ∈ strip)
    (h : point q = point q') :
    q 1 = q' 1 ∧ ∃ m : ℤ, q 0 = q' 0 + m := by
  have e := (ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _).injective h
  have e2 := congrArg Subtype.val (congrArg Prod.snd e)
  simp only [projIcc_of_mem zero_le_one hq, projIcc_of_mem zero_le_one hq'] at e2
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst e)
  refine ⟨e2, m, ?_⟩
  have : 2 * π * q 0 = 2 * π * (q' 0 + m) := by rw [hm]; ring
  exact mul_left_cancel₀ (by positivity) this

/-- Points of the unit square with one image are equal or on the two vertical sides. -/
theorem eq_or_of_point_eq {q q' : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ strip) (hq' : q' ∈ strip)
    (h0 : q 0 ∈ Icc (0 : ℝ) 1) (h0' : q' 0 ∈ Icc (0 : ℝ) 1) (h : point q = point q') :
    q 1 = q' 1 ∧ (q 0 = q' 0 ∨ q 0 = 0 ∧ q' 0 = 1 ∨ q 0 = 1 ∧ q' 0 = 0) := by
  obtain ⟨e, m, hm⟩ := eq_of_point_eq hq hq' h
  refine ⟨e, ?_⟩
  have a : (m : ℝ) ≤ 1 := by linarith [h0.2, h0'.1]
  have b : (-1 : ℝ) ≤ m := by linarith [h0.1, h0'.2]
  have a' : m ≤ 1 := by exact_mod_cast a
  have b' : -1 ≤ m := by exact_mod_cast b
  rcases (by omega : m = -1 ∨ m = 0 ∨ m = 1) with rfl | rfl | rfl <;> push_cast at hm
  · exact Or.inr (Or.inl ⟨by linarith [h0.1, h0'.2], by linarith [h0.1, h0'.2]⟩)
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inr ⟨by linarith [h0.2, h0'.1], by linarith [h0.2, h0'.1]⟩)

/-- The round picture of the strip, as a map of the plane. -/
def roundMap (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(2 - q 1) * Real.cos (2 * π * q 0), (2 - q 1) * Real.sin (2 * π * q 0)]

/-- The round picture of the annulus in the plane. -/
def toPlane (p : Annulus) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(toComplex p).re, (toComplex p).im]

/-- The round picture in the plane is smooth. -/
theorem contMDiff_toPlane :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ toPlane := by
  have h : ContDiff ℝ ∞ fun z : ℂ => (!₂[z.re, z.im] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact Complex.reCLM.contDiff
    · exact Complex.imCLM.contDiff
  exact h.contMDiff.comp contMDiff_toComplex

/-- The round picture of the point under `q`, in the plane. -/
theorem toPlane_point {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ strip) :
    toPlane (point q) = roundMap q := by
  rw [toPlane, toComplex_point hq]
  ext i
  fin_cases i
  · change ((((2 - q 1 : ℝ) : ℂ) * Complex.exp ((2 * π * q 0 : ℝ) * Complex.I)).re = _)
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    simp [roundMap]
  · change ((((2 - q 1 : ℝ) : ℂ) * Complex.exp ((2 * π * q 0 : ℝ) * Complex.I)).im = _)
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    simp [roundMap]

/-- The Jacobian of the round picture of the strip is positive below the line `y = 2`. -/
theorem exists_hasFDerivAt_roundMap {q : EuclideanSpace ℝ (Fin 2)} (hq : q 1 < 2) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivAt roundMap D q ∧
      0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det fun i =>
        D (EuclideanSpace.single i 1) := by
  have hs : ContDiff ℝ 1 roundMap := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> · simp [roundMap]; fun_prop
  have hD := (hs.differentiable one_ne_zero q).hasFDerivAt
  have h0 := Surface.DiscTriangle.hasFDerivAt_coord q 0
  have h1 := (Surface.DiscTriangle.hasFDerivAt_coord q 1).const_sub 2
  have hx := h1.mul (h0.const_mul (2 * π)).cos
  have hy := h1.mul (h0.const_mul (2 * π)).sin
  have key : ∀ (i : Fin 2) (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
      HasFDerivAt (fun p => roundMap p i) L q → ∀ v, fderiv ℝ roundMap q v i = L v := by
    intro i L hL v
    have h := (Surface.DiscTriangle.hasFDerivAt_coord (roundMap q) i).comp q hD
    exact congrArg (fun L' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L' v) (h.unique hL)
  have kx := key 0 _ (hx.congr_of_eventuallyEq (Eventually.of_forall fun p => by simp [roundMap]))
  have ky := key 1 _ (hy.congr_of_eventuallyEq (Eventually.of_forall fun p => by simp [roundMap]))
  refine ⟨_, hD, ?_⟩
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, kx, ky]
  simp
  have hπ := Real.pi_pos
  nlinarith [Real.sin_sq_add_cos_sq (2 * π * q 0), mul_pos hπ (sub_pos.2 hq)]

/-- The differential of the round picture of the annulus is bijective everywhere. -/
theorem bijective_mfderiv_toPlane (p : Annulus) :
    Function.Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) toPlane p) := by
  obtain ⟨q, -, hq, rfl⟩ := exists_point_eq p
  obtain ⟨D, hD, hdet⟩ := exists_hasFDerivAt_roundMap (q := q) (by linarith [hq.2])
  have hu : UniqueDiffWithinAt ℝ strip q := by
    refine uniqueDiffWithinAt_convex ?_ ?_ (subset_closure hq)
    · exact (convex_Icc (0 : ℝ) 1).linear_preimage
        ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    · refine ⟨!₂[0, 1 / 2], interior_maximal (s := strip) (t := (fun r : EuclideanSpace ℝ (Fin 2) => r 1) ⁻¹' Ioo (0 : ℝ) 1)
        (fun r (hr : r 1 ∈ Ioo (0 : ℝ) 1) => ⟨hr.1.le, hr.2.le⟩) (isOpen_Ioo.preimage (by fun_prop)) ?_⟩
      constructor <;> norm_num
  have hchain := mfderiv_comp_mfderivWithin q
    ((contMDiff_toPlane (point q)).mdifferentiableAt (by simp))
    ((contMDiffOn_point q hq).mdifferentiableWithinAt (by simp))
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)
  have hcomp : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (toPlane ∘ point) strip q = D := by
    rw [mfderivWithin_eq_fderivWithin, ← hD.hasFDerivWithinAt.fderivWithin hu]
    exact fderivWithin_congr (fun r hr => toPlane_point hr) (toPlane_point hq)
  have hDsurj : Function.Surjective D := by
    have hb := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.is_basis_iff_det.2
      (isUnit_iff_ne_zero.2 hdet.ne')
    change Function.Surjective (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hb.2, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_range_self _ _
  have hsurj : Function.Surjective
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) toPlane (point q)) := fun w => by
    obtain ⟨v, hv⟩ := hDsurj w
    exact ⟨_, (DFunLike.congr_fun hchain v).symm.trans
      ((DFunLike.congr_fun hcomp v).trans hv)⟩
  refine ⟨?_, hsurj⟩
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) toPlane (point q)).toLinearMap
  exact (LinearMap.injective_iff_surjective (f := L)).2 hsurj

/-- The orientation of the annulus for which its round picture is positively oriented. -/
def orientation : Manifold.Orientation (𝓡∂ 2) Annulus :=
  (Manifold.Orientation.euclidean 2).comap toPlane (contMDiff_toPlane.of_le (by simp))
    bijective_mfderiv_toPlane

/-- The round picture preserves the orientations. -/
theorem preserves_toPlane :
    orientation.Preserves (Manifold.Orientation.euclidean 2) toPlane :=
  Manifold.Orientation.preserves_comap _ _ _ _

/-! ### The marked points and the two triangles -/

/-- The marked point of the lower circle. -/
def lowMark : Annulus := point !₂[0, 0]

/-- The marked point of the upper circle. -/
def highMark : Annulus := point !₂[0, 1]

/-- The annulus without its two marked points. -/
def opens : TopologicalSpace.Opens Annulus :=
  ⟨({lowMark, highMark} : Set Annulus)ᶜ, (toFinite _).isClosed.isOpen_compl⟩

/-- The complement of `opens` is the pair of marked points. -/
theorem compl_opens : ((opens : Set Annulus)ᶜ) = {lowMark, highMark} :=
  compl_compl _

/-- The two marked points are different. -/
theorem lowMark_ne_highMark : lowMark ≠ highMark := fun h => by
  have := (eq_of_point_eq (q := !₂[0, 0]) (q' := !₂[0, 1]) (by simp [strip]) (by simp [strip]) h).1
  simp at this

/-- The point of the unit square over a point of the triangle `f`. -/
def squarePoint : Fin 2 → (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
  ![fun x => !₂[x 1, x 2], fun x => !₂[1 - x 2, x 1 + x 2]]

/-- The point of the strip over a point of the plane triangle `f`: an affine map. -/
def planePoint (f : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  squarePoint f (planeToTriangle p)

/-- The triangle in the square lies in the square. -/
theorem squarePoint_mem {f : Fin 2} {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    squarePoint f x 0 ∈ Icc (0 : ℝ) 1 ∧ squarePoint f x ∈ strip := by
  have h0 := hx.1 0
  have h1 := hx.1 1
  have h2 := hx.1 2
  have hs := hx.2
  rw [Fin.sum_univ_three] at hs
  fin_cases f <;> simp [squarePoint, strip, Set.mem_Icc] <;> constructor <;>
    (try constructor) <;> linarith

/-- The labels of the sides. -/
def side : Fin 2 → Fin 3 → Fin 4 :=
  ![![2, 0, 1], ![1, 3, 0]]

/-- The map of the closed triangle `f` into the annulus. -/
def closedFace (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) : Annulus :=
  point (squarePoint f x.1)

/-- The maps of the closed triangles are continuous. -/
theorem continuous_closedFace (f : Fin 2) : Continuous (closedFace f) := by
  refine contMDiffOn_point.continuousOn.comp_continuous ?_ fun x => (squarePoint_mem x.2).2
  have hc : ∀ i : Fin 3, Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  fin_cases f
  · exact (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> first | exact hc 1 | exact hc 2)
  · exact (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;>
        first | exact continuous_const.sub (hc 2) | exact (hc 1).add (hc 2))

/-- A point of the closed triangles goes to a marked point exactly when it is a vertex. -/
theorem closedFace_mem_marks_iff (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) :
    closedFace f x ∈ ({lowMark, highMark} : Set Annulus) ↔ ∃ i, x.1 i = 1 := by
  have hs := x.2.2
  rw [Fin.sum_univ_three] at hs
  have h0 := x.2.1 0
  have h1 := x.2.1 1
  have h2 := x.2.1 2
  obtain ⟨hu, hy⟩ := squarePoint_mem (f := f) x.2
  constructor
  · rintro (h | h) <;>
      obtain ⟨ey, eu⟩ := eq_or_of_point_eq hy (by simp [strip]) hu (by simp) h <;>
      fin_cases f <;> simp [squarePoint] at ey eu <;>
      rcases eu with eu | eu <;>
      first
        | exact ⟨0, by linarith⟩
        | exact ⟨1, by linarith⟩
        | exact ⟨2, by linarith⟩
  · rintro ⟨i, hi⟩
    have hz : ∀ j, j ≠ i → x.1 j = 0 := fun j hj => by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | (simp at hi ⊢; linarith)
    have e : ∀ u : ℝ, u = 0 ∨ u = 1 → Circle.exp (2 * π * u) = Circle.exp (2 * π * 0) := by
      rintro u (rfl | rfl)
      · rfl
      · simp
    have hl : ∀ u : ℝ, u = 0 ∨ u = 1 → point !₂[u, 0] = lowMark := fun u h => by
      simp only [lowMark, point]
      simp [e u h]
    have hh : ∀ u : ℝ, u = 0 ∨ u = 1 → point !₂[u, 1] = highMark := fun u h => by
      simp only [highMark, point]
      simp [e u h]
    have key : x.1 = fun j => if j = i then (1 : ℝ) else 0 := funext fun j => by
      split_ifs with hj
      · rw [hj, hi]
      · exact hz j hj
    rw [closedFace, key]
    fin_cases i <;> fin_cases f <;> simp [squarePoint, hl, hh]

/-- The two closed triangles cover the annulus. -/
theorem exists_closedFace_eq (p : Annulus) : ∃ f x, closedFace f x = p := by
  obtain ⟨q, hu, hy, rfl⟩ := exists_point_eq p
  rcases le_total (q 0 + q 1) 1 with h | h
  · refine ⟨0, ⟨![1 - q 0 - q 1, q 0, q 1], ⟨fun i => ?_, ?_⟩⟩, ?_⟩
    · fin_cases i <;> simp <;> linarith [hu.1, hy.1]
    · simp [Fin.sum_univ_three]; ring
    · refine congrArg point ?_
      ext i
      fin_cases i <;> simp [squarePoint]
  · refine ⟨1, ⟨![1 - q 1, q 0 + q 1 - 1, 1 - q 0], ⟨fun i => ?_, ?_⟩⟩, ?_⟩
    · fin_cases i <;> simp <;> linarith [hu.2, hy.2]
    · simp [Fin.sum_univ_three]
    · refine congrArg point ?_
      ext i
      fin_cases i <;> simp [squarePoint]

/-- Two points of the ideal triangles have one image exactly when they are equal or glued. -/
theorem closedFace_eq_iff (p q : (_ : Fin 2) × idealTriangle) :
    closedFace p.1 (toSimplex p.2) = closedFace q.1 (toSimplex q.2) ↔
      p = q ∨ SideGlued side p q := by
  obtain ⟨f, x⟩ := p
  obtain ⟨g, y⟩ := q
  have hsx := x.2.1.2
  have hsy := y.2.1.2
  rw [Fin.sum_univ_three] at hsx hsy
  have hx := x.2.1.1
  have hy := y.2.1.1
  constructor
  · intro h
    obtain ⟨hu, hv⟩ := squarePoint_mem (f := f) x.2.1
    obtain ⟨hu', hv'⟩ := squarePoint_mem (f := g) y.2.1
    obtain ⟨ey, eu⟩ := eq_or_of_point_eq hv hv' hu hu' h
    have hx1 := x.2.2
    have hy1 := y.2.2
    fin_cases f <;> fin_cases g <;> simp [squarePoint] at ey eu
    · rcases eu with eu | ⟨e, e'⟩ | ⟨e, e'⟩
      · left
        congr 1
        refine Subtype.ext (funext fun i => ?_)
        fin_cases i <;> simp <;> linarith
      · exact absurd e' (hy1 1)
      · exact absurd e (hx1 1)
    · rcases eu with eu | ⟨e, e'⟩ | ⟨e, e'⟩
      · exact Or.inr ⟨1, 2, by simp, rfl, by simp; linarith [hx 0, hy 1],
          by simp; linarith [hx 0, hy 1], by simp; linarith [hx 0, hy 1],
          by simp; linarith [hx 0, hy 1]⟩
      · exact Or.inr ⟨2, 0, by simp, rfl, by simp; linarith, by simp; linarith,
          by simp; linarith, by simp; linarith⟩
      · exact absurd e (hx1 1)
    · rcases eu with eu | ⟨e, e'⟩ | ⟨e, e'⟩
      · exact Or.inr ⟨2, 1, by simp, rfl, by simp; linarith [hy 0, hx 1],
          by simp; linarith [hy 0, hx 1], by simp; linarith [hy 0, hx 1],
          by simp; linarith [hy 0, hx 1]⟩
      · exact absurd e' (hy1 1)
      · exact Or.inr ⟨0, 2, by simp, rfl, by simp; linarith, by simp; linarith,
          by simp; linarith, by simp; linarith⟩
    · rcases eu with eu | ⟨e, e'⟩ | ⟨e, e'⟩
      · left
        congr 1
        refine Subtype.ext (funext fun i => ?_)
        fin_cases i <;> simp <;> linarith
      · exact absurd (by linarith : (x : Fin 3 → ℝ) 2 = 1) (hx1 2)
      · exact absurd (by linarith : (y : Fin 3 → ℝ) 2 = 1) (hy1 2)
  · rintro (h | ⟨k, l, hne, hs, h1, h2, h3, h4⟩)
    · rw [h]
    · have e : Circle.exp (2 * π * (1 : ℝ)) = Circle.exp (2 * π * (0 : ℝ)) := by simp
      fin_cases f <;> fin_cases g <;> fin_cases k <;> fin_cases l <;>
        simp [side] at hs hne h1 h2 h3 h4 <;>
        simp [closedFace, point, squarePoint, toSimplex, h1, h2, h3, h4] <;>
        (refine congrArg Circle.exp ?_; congr 1; linarith)

/-- Every edge is at most two sides. -/
theorem sideLeTwo_side : SideLeTwo side := by
  unfold SideLeTwo side
  decide

/-- **The triangulation of the marked annulus by two triangles.** -/
def triangulation : Surface.IdealTriangulation opens (Fin 2) (Fin 4) :=
  IdealTriangulation.ofClosed {lowMark, highMark} side (by decide) sideLeTwo_side closedFace
    continuous_closedFace (fun _ _ => exists_closedFace_eq _) closedFace_mem_marks_iff
    closedFace_eq_iff

/-- The face of the triangulation. -/
theorem faceMap_coe (f : Fin 2) (x : idealTriangle) :
    ((triangulation.faceMap f x : opens) : Annulus) = point (squarePoint f x.1) :=
  IdealTriangulation.ofClosed_faceMap_coe _ _ _ _ _ _ _ _ _ f x

/-! ### Smoothness -/

/-- The affine map over the triangle `f` maps the closed plane triangle into the strip. -/
theorem planePoint_mem {f : Fin 2} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ i, 0 ≤ planeToTriangle p i) : planePoint f p ∈ strip :=
  (squarePoint_mem ⟨hp, by
    rw [Fin.sum_univ_three]
    have := planeToTriangle_sum p
    linarith⟩).2

/-- The affine map over the triangle `f` is smooth. -/
theorem contDiff_planePoint (f : Fin 2) : ContDiff ℝ ∞ (planePoint f) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases f <;> fin_cases i <;> simp [planePoint, squarePoint, planeToTriangle] <;> fun_prop

/-- The affine map over the triangle `f` has determinant `1`. -/
theorem fderiv_planePoint (f : Fin 2) (p : EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (planePoint f) p v 0 = ![v 0, -v 1] f ∧
      fderiv ℝ (planePoint f) p v 1 = ![v 1, v 0 + v 1] f := by
  have h0 := Surface.DiscTriangle.hasFDerivAt_coord p 0
  have h1 := Surface.DiscTriangle.hasFDerivAt_coord p 1
  have hd := ((contDiff_planePoint f).differentiable (by simp) p).hasFDerivAt
  have key : ∀ (i : Fin 2) (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
      HasFDerivAt (fun r => planePoint f r i) L p → fderiv ℝ (planePoint f) p v i = L v :=
    fun i L hL => congrArg (fun L' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L' v)
      (((Surface.DiscTriangle.hasFDerivAt_coord (planePoint f p) i).comp p hd).unique hL)
  fin_cases f
  · refine ⟨(key 0 _ (h0.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_))).trans ?_,
      (key 1 _ (h1.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_))).trans ?_⟩ <;>
      simp [planePoint, squarePoint, planeToTriangle]
  · refine ⟨(key 0 _ ((h1.const_sub 1).congr_of_eventuallyEq
      (Eventually.of_forall fun r => ?_))).trans ?_,
      (key 1 _ ((h0.add h1).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_))).trans ?_⟩ <;>
      simp [planePoint, squarePoint, planeToTriangle]

/-- **The two triangles are smooth and positively oriented.** -/
theorem isSmooth_triangulation :
    triangulation.IsSmooth (𝓡∂ 2) (orientation.restrictOpens opens) := by
  refine ⟨finrank_euclideanSpace_fin, fun f => ?_⟩
  refine IsPositiveFace.of_subtypeVal (h := finrank_euclideanSpace_fin)
    (φ₀ := triangulation.faceMap f) ?_
  have hval : ∀ p : EuclideanSpace ℝ (Fin 2), planeToTriangle p ∈ idealTriangle →
      planePoint f p ∈ strip := fun p hp => (squarePoint_mem hp.1).2
  have hsm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞
      (fun p => point (planePoint f p)) (planeToTriangle ⁻¹' idealTriangle) :=
    contMDiffOn_point.comp (contDiff_planePoint f).contMDiff.contMDiffOn hval
  refine ⟨fun p => point (planePoint f p), fun p hp => (faceMap_coe f ⟨_, hp⟩).symm, hsm,
    fun p hp => ?_⟩
  have huD : UniqueDiffWithinAt ℝ (planeToTriangle ⁻¹' idealTriangle) p :=
    uniqueDiffOn_planeTriangle p hp
  have hchain := mfderiv_comp_mfderivWithin p
    ((contMDiff_toPlane (point (planePoint f p))).mdifferentiableAt (by simp))
    ((hsm p hp).mdifferentiableWithinAt (by simp))
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 huD)
  obtain ⟨D, hD, hdet⟩ := exists_hasFDerivAt_roundMap (q := planePoint f p)
    (by linarith [(hval p hp).2])
  have hcomp : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (toPlane ∘ fun r => point (planePoint f r)) (planeToTriangle ⁻¹' idealTriangle) p =
      D.comp (fderiv ℝ (planePoint f) p) := by
    rw [mfderivWithin_eq_fderivWithin, ← (hD.comp p ((contDiff_planePoint f).differentiable
      (by simp) p).hasFDerivAt).hasFDerivWithinAt.fderivWithin huD]
    exact fderivWithin_congr (fun r hr => toPlane_point (hval r hr)) (toPlane_point (hval p hp))
  obtain ⟨A, hA, hAo⟩ := preserves_toPlane (point (planePoint f p))
  let e : Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (toPlane (point (planePoint f p)))) := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  refine exists_basis_orientation_eq_of_det_pos
    (V := TangentSpace (𝓡∂ 2) (point (planePoint f p)))
    (W := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (toPlane (point (planePoint f p))))
    finrank_euclideanSpace_fin finrank_euclideanSpace_fin A.finrank_eq e A _ ?_ _ ?_
  · exact hAo.trans (Basis.orientation_reindex _ _).symm
  · have hAw : ∀ i : Fin 2, A (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
        (fun r => point (planePoint f r)) (planeToTriangle ⁻¹' idealTriangle) p
        (EuclideanSpace.single i (1 : ℝ))) =
        D (fderiv ℝ (planePoint f) p (EuclideanSpace.single i 1)) := fun i => by
      rw [hA]
      exact (DFunLike.congr_fun hchain _).symm.trans (DFunLike.congr_fun hcomp _)
    refine lt_of_lt_of_eq ?_ (congrArg e.det (funext fun i => (hAw i).symm))
    have hlin : ∀ i : Fin 2, fderiv ℝ (planePoint f) p (EuclideanSpace.single i 1) =
        (![EuclideanSpace.single i (1 : ℝ) 0, -(EuclideanSpace.single i (1 : ℝ) 1)] f) •
            EuclideanSpace.single 0 1 +
          (![EuclideanSpace.single i (1 : ℝ) 1,
            EuclideanSpace.single i (1 : ℝ) 0 + EuclideanSpace.single i (1 : ℝ) 1] f) •
              EuclideanSpace.single 1 1 := fun i => by
      rw [← (fderiv_planePoint f p _).1, ← (fderiv_planePoint f p _).2]
      ext j
      fin_cases j <;> simp
    change 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det fun i =>
      D (fderiv ℝ (planePoint f) p (EuclideanSpace.single i 1))
    rw [show (fun i => D (fderiv ℝ (planePoint f) p (EuclideanSpace.single i 1))) = fun i =>
      D _ from funext fun i => congrArg D (hlin i)]
    rw [Module.Basis.det_apply, Matrix.det_fin_two] at hdet ⊢
    simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr] at hdet ⊢
    fin_cases f <;> simp at hdet ⊢ <;> nlinarith

/-! ### The corners -/

/-- The image of a vertex of the triangle `f` is a marked point. -/
theorem point_planeVertex_notMem (f : Fin 2) (k : Fin 3) :
    point (planePoint f (planeVertex k)) ∉ opens := by
  have hm : (fun i => if i = k then (1 : ℝ) else 0) ∈ stdSimplex ℝ (Fin 3) :=
    ⟨fun i => by dsimp only; split_ifs <;> norm_num, by simp⟩
  have e : planeToTriangle (planeVertex k) = fun i => if i = k then (1 : ℝ) else 0 :=
    funext (planeToTriangle_planeVertex k)
  rw [planePoint, e]
  clear e
  exact not_not.2 ((closedFace_mem_marks_iff f ⟨_, hm⟩).2 ⟨k, by simp⟩)

/-- The marked points lie on the boundary. -/
theorem compl_opens_subset_boundary : ((opens : Set Annulus)ᶜ) ⊆ (𝓡∂ 2).boundary Annulus := by
  rw [compl_opens]
  rintro _ (rfl | rfl)
  · convert annulusPt_mem_boundary 0 using 1
    simp [lowMark, point, annulusPt, projIcc_left]
    rfl
  · rw [boundary_annulus_eq]
    exact Or.inr ⟨0, by simp [highMark, point, annulusTopPt]; rfl⟩

/-- Each face is a chart of each pair of its corners. -/
theorem isCornerPairChart_point (f : Fin 2) (k : Fin 3) :
    IsCornerPairChart (fun p => point (planePoint f p)) openPlaneTriangle (planeVertex k)
      (planeVertex (k + 1)) := by
  have hnn : ∀ p ∈ insert (planeVertex k) (insert (planeVertex (k + 1)) openPlaneTriangle),
      ∀ i, 0 ≤ planeToTriangle p i := by
    rintro p (rfl | rfl | hp) i
    · rw [planeToTriangle_planeVertex]; split_ifs <;> norm_num
    · rw [planeToTriangle_planeVertex]; split_ifs <;> norm_num
    · exact (hp i).le
  have hin : ∀ p ∈ openPlaneTriangle, planePoint f p 0 ∈ Ioo (0 : ℝ) 1 ∧
      planePoint f p 1 ∈ Ioo (0 : ℝ) 1 := by
    intro p hp
    have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
    simp [planeToTriangle] at h0 h1 h2
    fin_cases f <;> simp [planePoint, squarePoint, planeToTriangle] <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  refine ⟨contMDiffOn_point.comp (contDiff_planePoint f).contMDiff.contMDiffOn
    fun p hp => planePoint_mem (hnn p hp), fun x hx => ?_, fun p hp q hq e => ?_,
    fun p hp hb => ?_, compl_opens_subset_boundary (point_planeVertex_notMem f k),
    compl_opens_subset_boundary (point_planeVertex_notMem f (k + 1)), planeVertex_notMem k,
    planeVertex_notMem (k + 1)⟩
  · set u₀ := planePoint f x 0
    set c : ℂ := Complex.exp ((-(2 * π * u₀) : ℝ) * Complex.I)
    set back : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      ![id, fun r : EuclideanSpace ℝ (Fin 2) => !₂[r 0 + r 1 - 1, 1 - r 0]] f with hback
    have hbs : ContDiff ℝ ∞ back := by
      rw [hback]
      fin_cases f
      · exact contDiff_id
      · rw [contDiff_euclidean]
        intro i
        fin_cases i <;> simp <;> fun_prop
    have hbp : ∀ r, back (planePoint f r) = r := fun r => by
      rw [hback]
      fin_cases f <;>
        (ext i; fin_cases i <;> simp [planePoint, squarePoint, planeToTriangle])
    set g : ℂ → EuclideanSpace ℝ (Fin 2) :=
      fun w => !₂[u₀ + Complex.arg (w * c) / (2 * π), 2 - ‖w‖] with hg
    have hprod : ∀ r, planePoint f r ∈ strip → toComplex (point (planePoint f r)) * c =
        ((2 - planePoint f r 1 : ℝ) : ℂ) *
          (Complex.cos ((2 * π * (planePoint f r 0 - u₀) : ℝ) : ℂ) +
            Complex.sin ((2 * π * (planePoint f r 0 - u₀) : ℝ) : ℂ) * Complex.I) := by
      intro r hr
      rw [toComplex_point hr, mul_assoc, ← Complex.exp_add, ← Complex.exp_mul_I]
      congr 2
      push_cast
      ring
    have hxs := planePoint_mem (f := f) (hnn x hx)
    have hz : toComplex (point (planePoint f x)) * c ∈ Complex.slitPlane := by
      rw [hprod x hxs, sub_self, mul_zero, Complex.mem_slitPlane_iff]
      left
      simp
      linarith [hxs.2]
    have hne : toComplex (point (planePoint f x)) ≠ 0 := fun h => by
      rw [h, zero_mul] at hz
      exact Complex.slitPlane_ne_zero hz rfl
    have hgs : ContDiffAt ℝ ∞ g (toComplex (point (planePoint f x))) := by
      rw [contDiffAt_euclidean]
      intro i
      fin_cases i
      · exact contDiffAt_const.add (((Manifold.contDiffAt_arg hz).comp
          (toComplex (point (planePoint f x))) (contDiffAt_id.mul contDiffAt_const)).div_const _)
      · exact contDiffAt_const.sub (contDiffAt_norm ℝ hne)
    refine ⟨fun y => back (g (toComplex y)),
      (hbs.contDiffAt.comp _ hgs).comp_contMDiffAt (contMDiff_toComplex _), ?_⟩
    have hev : ∀ᶠ r in 𝓝 x, |2 * π * (planePoint f r 0 - u₀)| < π := by
      have hc : Continuous fun r => |2 * π * (planePoint f r 0 - u₀)| := by
        have := (contDiff_planePoint f).continuous
        fun_prop
      exact hc.continuousAt.eventually_lt continuousAt_const (by simp [u₀, Real.pi_pos])
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with r hr hrs
    have hrS := planePoint_mem (f := f) (hnn r hrs)
    have harg : Complex.arg (toComplex (point (planePoint f r)) * c) =
        2 * π * (planePoint f r 0 - u₀) := by
      rw [hprod r hrS]
      exact Complex.arg_mul_cos_add_sin_mul_I (by linarith [hrS.2])
        ⟨by linarith [(abs_lt.1 hr).1], by linarith [(abs_lt.1 hr).2]⟩
    have hnorm : ‖toComplex (point (planePoint f r))‖ = 2 - planePoint f r 1 := by
      rw [toComplex_point hrS, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
        mul_one, Real.norm_of_nonneg (by linarith [hrS.2])]
    have hπ := Real.pi_ne_zero
    conv_rhs => rw [← hbp r]
    refine congrArg back ?_
    simp only [hg, harg, hnorm]
    ext i
    fin_cases i <;> simp
  · obtain ⟨a, b⟩ := hin p hp
    obtain ⟨a', b'⟩ := hin q hq
    obtain ⟨ey, eu | ⟨eu, -⟩ | ⟨eu, -⟩⟩ := eq_or_of_point_eq (Ioo_subset_Icc_self b)
      (Ioo_subset_Icc_self b') (Ioo_subset_Icc_self a) (Ioo_subset_Icc_self a') e
    · fin_cases f <;> simp [planePoint, squarePoint, planeToTriangle] at ey eu <;>
        (ext i; fin_cases i <;> simp <;> linarith)
    · exact absurd eu a.1.ne'
    · exact absurd eu a.2.ne
  · obtain ⟨-, b⟩ := hin p hp
    have h := annulusHeight_eq_of_mem_boundary hb
    rw [point, annulusHeight_equiv, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self b)] at h
    rcases h with h | h
    · exact b.1.ne' h
    · exact b.2.ne h

end Skein.AnnulusTriangles
