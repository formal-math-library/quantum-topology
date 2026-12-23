/-
The folded triangle of the punctured disc as a chart of its two corners at the marked point.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Skein.MullerSideArc
import Canon.Surface.IdealTriangulation.Witnesses.PuncturedDisc

/-!
# The two corners of the folded triangle at the marked point

The face of the folded triangulation of the punctured disc, read in the plane, extends to the two
vertices `0` and `1`, which both go to the marked point.  The extension is smooth there and has a
smooth left inverse near each of the two corners: the angle around the puncture, taken near `-π`
at the vertex `0` and near `π` at the vertex `1`, and the distance to the puncture.  So it is a
chart of a pair of corners in the sense of `Skein.IsCornerPairChart`, with one image for both
corners.

## Main definitions and statements

* `Skein.PuncturedLoop.cornerMap`: the extended face.
* `Skein.PuncturedLoop.isCornerPairChart_cornerMap`, `Skein.PuncturedLoop.cornerMap_eq_faceMap`.
-/

open scoped Manifold ContDiff Topology Real
open Manifold Set

noncomputable section

namespace Skein.PuncturedLoop

open Surface Surface.FoldedDisc

open Classical in
/-- The face of the folded triangulation of the punctured disc read in the plane, on the whole
strip where its formula gives a point of the punctured disc; elsewhere the marked point. -/
def cornerMap (p : EuclideanSpace ℝ (Fin 2)) : punctured :=
  if h : ‖planeMap p‖ ≤ 1 ∧ ¬(planeMap p 0 = 0 ∧ planeMap p 1 = 0) then
    ⟨ClosedBall.mk (planeMap p) h.1, h.2⟩
  else puncturedMark

/-- The plane triangle with the two corners adjoined. -/
abbrev cornerSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  insert (planeVertex 0) (insert (planeVertex 1) openPlaneTriangle)

/-- The plane coordinates of a point of the triangle with the two corners adjoined. -/
theorem coord_bounds {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ cornerSet) :
    0 < 1 - p 1 ∧ 1 - p 1 ≤ 1 ∧ 0 ≤ p 0 ∧ p 0 ≤ 1 - p 1 := by
  have e : planeToTriangle p 0 = 1 - p 0 - p 1 ∧ planeToTriangle p 1 = p 0 ∧
      planeToTriangle p 2 = p 1 := by
    simp [planeToTriangle]
  rcases hp with rfl | rfl | hp
  · have h1 := e.2.1.symm.trans (planeToTriangle_planeVertex 0 1)
    have h2 := e.2.2.symm.trans (planeToTriangle_planeVertex 0 2)
    rw [if_neg (by decide)] at h1 h2
    rw [h1, h2]
    norm_num
  · have h1 := e.2.1.symm.trans (planeToTriangle_planeVertex 1 1)
    have h2 := e.2.2.symm.trans (planeToTriangle_planeVertex 1 2)
    rw [if_pos rfl] at h1
    rw [if_neg (by decide)] at h2
    rw [h1, h2]
    norm_num
  · have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    rw [e.1] at h0
    rw [e.2.1] at h1
    rw [e.2.2] at h2
    exact ⟨by linarith, by linarith, h1.le, by linarith⟩

/-- The angle of a point of the triangle with the two corners adjoined. -/
theorem planeAng_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ cornerSet) :
    planeAng p ∈ Icc (-π) π := by
  obtain ⟨h1, -, h0, h0'⟩ := coord_bounds hp
  have a : 0 ≤ p 0 / (1 - p 1) := div_nonneg h0 h1.le
  have b : p 0 / (1 - p 1) ≤ 1 := (div_le_one h1).2 h0'
  have := Real.pi_pos
  unfold planeAng
  constructor <;> nlinarith

/-- The squared distance of the image to the centre. -/
theorem planeMap_sq (p : EuclideanSpace ℝ (Fin 2)) :
    planeMap p 0 ^ 2 + planeMap p 1 ^ 2 = (1 - p 1) ^ 2 := by
  rw [planeMap_apply_zero, planeMap_apply_one]
  linear_combination (1 - p 1) ^ 2 * Real.cos_sq_add_sin_sq (planeAng p)

/-- The point under the extended face, on the triangle with the two corners adjoined. -/
theorem cornerMap_val {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ cornerSet) :
    (cornerMap p : ClosedBall 2).val = planeMap p := by
  obtain ⟨h1, h1', -, -⟩ := coord_bounds hp
  have hn : ‖planeMap p‖ ≤ 1 := by
    have h := MarkedDisc.norm_sq_eq (planeMap p)
    rw [planeMap_sq] at h
    nlinarith [norm_nonneg (planeMap p)]
  have hne : ¬(planeMap p 0 = 0 ∧ planeMap p 1 = 0) := fun h => by
    have hs := planeMap_sq p
    rw [h.1, h.2] at hs
    nlinarith
  rw [cornerMap, dif_pos ⟨hn, hne⟩]
  rfl

/-- The extended face agrees with the face on the open triangle. -/
theorem cornerMap_eq_faceMap (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ openPlaneTriangle) :
    cornerMap p = puncturedTriangulation.faceMap ()
      ⟨planeToTriangle p, planeToTriangle_mem_of_pos hp⟩ := by
  refine Subtype.ext (ClosedBall.ext ?_)
  rw [cornerMap_val (mem_insert_of_mem _ (mem_insert_of_mem _ hp)),
    ← puncturedPlaneFace_val (planeToTriangle_mem_of_pos hp),
    puncturedPlaneFace_of_mem (planeToTriangle_mem_of_pos hp)]

/-- Both corners go to the marked point. -/
theorem cornerMap_planeVertex :
    cornerMap (planeVertex 0) = puncturedMark ∧ cornerMap (planeVertex 1) = puncturedMark := by
  have key : ∀ k : Fin 3, planeVertex k ∈ cornerSet →
      (planeVertex k) 1 = 0 → (planeAng (planeVertex k) = -π ∨ planeAng (planeVertex k) = π) →
        cornerMap (planeVertex k) = puncturedMark := by
    intro k hk h1 ha
    have hc : Real.cos (planeAng (planeVertex k)) = -1 ∧
        Real.sin (planeAng (planeVertex k)) = 0 := by
      rcases ha with e | e <;> rw [e] <;> simp
    refine Subtype.ext (MarkedDisc.disc_ext ?_ ?_)
    · rw [cornerMap_val hk, planeMap_apply_zero, h1, hc.1, puncturedMark_val.1]
      ring
    · rw [cornerMap_val hk, planeMap_apply_one, hc.2, puncturedMark_val.2]
      ring
  have e : ∀ k : Fin 3, (planeVertex k) 0 = (if (1 : Fin 3) = k then 1 else 0) ∧
      (planeVertex k) 1 = (if (2 : Fin 3) = k then 1 else 0) := fun k => by
    refine ⟨?_, ?_⟩
    · rw [← planeToTriangle_planeVertex k 1]
      simp [planeToTriangle]
    · rw [← planeToTriangle_planeVertex k 2]
      simp [planeToTriangle]
  refine ⟨key 0 (mem_insert _ _) ?_ (Or.inl ?_),
    key 1 (mem_insert_of_mem _ (mem_insert _ _)) ?_ (Or.inr ?_)⟩
  · rw [(e 0).2, if_neg (by decide)]
  · rw [planeAng, (e 0).1, if_neg (by decide), (e 0).2, if_neg (by decide)]
    ring
  · rw [(e 1).2, if_neg (by decide)]
  · rw [planeAng, (e 1).1, if_pos rfl, (e 1).2, if_neg (by decide)]
    ring

/-- The marked point lies on the boundary circle. -/
theorem puncturedMark_mem_boundary : puncturedMark ∈ (𝓡∂ 2).boundary punctured := by
  have hb : (𝓡∂ 2).IsBoundaryPoint (puncturedMark : ClosedBall 2) := by
    rw [ClosedBall.isBoundaryPoint_iff]
    have h := MarkedDisc.norm_sq_eq (puncturedMark : ClosedBall 2).val
    rw [puncturedMark_val.1, puncturedMark_val.2] at h
    nlinarith [norm_nonneg (puncturedMark : ClosedBall 2).val]
  change (𝓡∂ 2).IsBoundaryPoint puncturedMark
  rw [ModelWithCorners.isBoundaryPoint_iff] at hb ⊢
  exact hb

/-- The inclusion of the punctured disc into the complex plane is smooth. -/
theorem contMDiff_puncturedToComplex :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ puncturedToComplex := by
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => (v 0 : ℂ) + (v 1 : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (0 : Fin 2)).contDiff).add
      ((Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (1 : Fin 2)).contDiff).mul
        contDiff_const)
  exact h.contMDiff.comp (ClosedBall.contMDiff_val.comp contMDiff_subtype_val)

/-- The complex number under the extended face, in polar form. -/
theorem puncturedToComplex_cornerMap {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ cornerSet) :
    puncturedToComplex (cornerMap p) =
      ((1 - p 1 : ℝ) : ℂ) * Complex.exp ((planeAng p : ℝ) * Complex.I) := by
  rw [puncturedToComplex, cornerMap_val hp, planeMap_apply_zero, planeMap_apply_one,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

/-- Near each point of the triangle with the two corners adjoined the extended face has a smooth
left inverse: the angle near the angle of the point, and the distance to the puncture. -/
theorem exists_leftInverse_cornerMap {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ cornerSet) :
    ∃ ψ : punctured → EuclideanSpace ℝ (Fin 2),
      ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ψ (cornerMap x) ∧
        ∀ᶠ y in 𝓝[cornerSet] x, ψ (cornerMap y) = y := by
  obtain ⟨h1, -, -, -⟩ := coord_bounds hx
  set θ₀ := planeAng x with hθ₀
  set c : ℂ := Complex.exp ((-θ₀ : ℝ) * Complex.I) with hc
  set g : ℂ → EuclideanSpace ℝ (Fin 2) :=
    fun z => !₂[((θ₀ + Complex.arg (z * c)) / π + 1) / 2 * ‖z‖, 1 - ‖z‖] with hg
  have hprod : ∀ p ∈ cornerSet, puncturedToComplex (cornerMap p) * c =
      ((1 - p 1 : ℝ) : ℂ) * (Complex.cos ((planeAng p - θ₀ : ℝ) : ℂ) +
        Complex.sin ((planeAng p - θ₀ : ℝ) : ℂ) * Complex.I) := by
    intro p hp
    rw [puncturedToComplex_cornerMap hp, hc, mul_assoc, ← Complex.exp_add, ← Complex.exp_mul_I]
    congr 2
    push_cast
    ring
  have hz : puncturedToComplex (cornerMap x) * c ∈ Complex.slitPlane := by
    rw [hprod x hx, hθ₀, sub_self, Complex.mem_slitPlane_iff]
    left
    simpa using h1
  have hgs : ContDiffAt ℝ ∞ g (puncturedToComplex (cornerMap x)) := by
    have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) (puncturedToComplex (cornerMap x)) :=
      contDiffAt_norm ℝ (puncturedToComplex_ne_zero _)
    have ha : ContDiffAt ℝ ∞ (fun z : ℂ => Complex.arg (z * c))
        (puncturedToComplex (cornerMap x)) :=
      (Manifold.contDiffAt_arg hz).comp (puncturedToComplex (cornerMap x))
        (contDiffAt_id.mul contDiffAt_const)
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact ((((contDiffAt_const.add ha).div_const π).add contDiffAt_const).div_const 2).mul hn
    · exact contDiffAt_const.sub hn
  refine ⟨fun y => g (puncturedToComplex y),
    hgs.comp_contMDiffAt (contMDiff_puncturedToComplex (cornerMap x)), ?_⟩
  have hang : ContinuousAt planeAng x := by
    obtain ⟨D, hD, -⟩ := exists_hasFDerivAt_planeAng h1.ne'
    exact hD.continuousAt
  have hev : ∀ᶠ p in 𝓝[cornerSet] x, |planeAng p - θ₀| < π := by
    refine nhdsWithin_le_nhds ?_
    have := (hang.sub continuousAt_const (g := fun _ => θ₀)).abs
    exact this.eventually_lt continuousAt_const (by simp [hθ₀, Real.pi_pos])
  filter_upwards [hev, self_mem_nhdsWithin] with p hp hps
  obtain ⟨hp1, -, -, -⟩ := coord_bounds hps
  have harg : Complex.arg (puncturedToComplex (cornerMap p) * c) = planeAng p - θ₀ := by
    rw [hprod p hps]
    exact Complex.arg_mul_cos_add_sin_mul_I hp1 ⟨by linarith [(abs_lt.1 hp).1],
      by linarith [(abs_lt.1 hp).2]⟩
  have hnorm : ‖puncturedToComplex (cornerMap p)‖ = 1 - p 1 := by
    rw [puncturedToComplex_cornerMap hps, norm_mul, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hp1.le]
  have hπ := Real.pi_ne_zero
  simp only [hg, harg, hnorm]
  ext i
  fin_cases i
  · simp [planeAng]
    field_simp
  · simp

/-- **The folded triangle is a chart of its two corners at the marked point.** -/
theorem isCornerPairChart_cornerMap :
    IsCornerPairChart cornerMap openPlaneTriangle (planeVertex 0) (planeVertex 1) where
  contMDiffOn := by
    intro p hp
    rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
    refine ClosedBall.contMDiffWithinAt_of_val ?_
    have h1 : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ planeMap cornerSet p :=
      (contDiffAt_planeMap (coord_bounds hp).1.ne').contMDiffAt.contMDiffWithinAt
    exact h1.congr_of_eventuallyEq_of_mem
      (eventually_nhdsWithin_of_forall fun q hq => cornerMap_val hq) hp
  exists_leftInverse _ hx := exists_leftInverse_cornerMap hx
  injOn := by
    intro p hp q hq e
    have hm : planeMap p = planeMap q := by
      rw [← cornerMap_val (mem_insert_of_mem _ (mem_insert_of_mem _ hp)), e,
        cornerMap_val (mem_insert_of_mem _ (mem_insert_of_mem _ hq))]
    rw [planeMap_eq, planeMap_eq] at hm
    have hfold : foldX (planeToTriangle p) = foldX (planeToTriangle q) ∧
        foldY (planeToTriangle p) = foldY (planeToTriangle q) :=
      ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hm,
        by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hm⟩
    rcases (fold_eq_iff (planeToTriangle_mem_of_pos hp) (planeToTriangle_mem_of_pos hq)).1 hfold
      with h | ⟨h, -⟩ | ⟨h, -⟩
    · rw [← triangleToPlane_planeToTriangle p, h, triangleToPlane_planeToTriangle]
    · exact absurd h (hp 0).ne'
    · exact absurd h (hp 1).ne'
  notMem_boundary := by
    intro p hp hb
    change (𝓡∂ 2).IsBoundaryPoint (cornerMap p) at hb
    have hb' : (𝓡∂ 2).IsBoundaryPoint (cornerMap p : ClosedBall 2) := by
      rw [ModelWithCorners.isBoundaryPoint_iff] at hb ⊢
      exact hb
    rw [ClosedBall.isBoundaryPoint_iff,
      cornerMap_val (mem_insert_of_mem _ (mem_insert_of_mem _ hp))] at hb'
    have hs := planeMap_sq p
    rw [← MarkedDisc.norm_sq_eq, hb'] at hs
    have h2 : 0 < p 1 := by simpa [planeToTriangle] using hp 2
    have h0 : 0 < 1 - p 1 :=
      (coord_bounds (mem_insert_of_mem _ (mem_insert_of_mem _ hp))).1
    nlinarith
  mem_boundary_left := by
    rw [cornerMap_planeVertex.1]
    exact puncturedMark_mem_boundary
  mem_boundary_right := by
    rw [cornerMap_planeVertex.2]
    exact puncturedMark_mem_boundary
  notMem_left := planeVertex_notMem 0
  notMem_right := planeVertex_notMem 1

end Skein.PuncturedLoop
