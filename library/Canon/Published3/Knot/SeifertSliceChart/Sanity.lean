/-
Tests for the slice charts of an oriented Seifert surface.
-/
import Canon.Lemmas.Knot.SurfaceAtlas
import Canon.Lemmas.Links3.Knot.CyclicChart
import Canon.Published3.Knot.SeifertSliceChart

/-!
# Tests for the slice charts of an oriented Seifert surface

* The map `(x, y, z) ↦ (z, x + 1, y)` is a slice chart of the flat unit disc around its centre.
* Around every point of a Seifert surface there is a slice chart.  The points of the link go to the
  edge of the half-plane, all others to its interior.
* A slice chart is none any more after the half turn that exchanges the two sides of the half-plane,
  or after a reflection that keeps the half-plane.
-/

namespace Published3.SeifertSurface

open Set
open scoped Manifold ContDiff

noncomputable section

attribute [local instance 2000] chartedSpaceSelf

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Example.  The map `(x, y, z) ↦ (z, x + 1, y)`, for `|x| < 1/2` and `|y| < 1/2`, is a slice chart
of the flat unit disc with the upward normal. -/
theorem exists_isSliceChart_disc : ∃ S : SeifertSurface Knot.unknot,
    (∀ p, S.normal p = EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∧ 0 ∈ S.carrier ∧
      ∃ φ, S.IsSliceChart φ ∧ 0 ∈ φ.source ∧ ∀ p, φ p = !₂[p 2, p 0 + 1, p 1] := by
  refine ⟨⟨Knot.planeDisc, fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ), _,
    SeifertImage.isOrientedSurface_planeDisc, fun _ => rfl⟩, fun _ => rfl, Knot.zero_mem_planeDisc,
    CyclicChart.chart, ⟨⟨CyclicChart.chart_mem_maximalAtlas, by simp, fun p hp => ?_⟩,
      fun p _ => ?_, fun p _ => ?_⟩,
    CyclicChart.mem_source.2 (by simp), fun _ => rfl⟩
  · obtain ⟨h0, h1⟩ := CyclicChart.mem_source.1 hp
    have h2 : 0 ≤ p 0 + 1 := by linarith [(abs_lt.1 h0).1]
    have h3 : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by nlinarith [abs_lt.1 h0, abs_lt.1 h1]
    change p 2 = 0 ∧ p 0 ^ 2 + p 1 ^ 2 ≤ 1 ↔ 0 ≤ p 0 + 1 ∧
      ∀ i ∈ ({0} : Set (Fin 3)), (!₂[p 2, p 0 + 1, p 1] : EuclideanSpace ℝ (Fin 3)) i = 0
    simp [h2, h3]
  · exact (CyclicChart.det_fderiv_homeo p).symm ▸ one_pos
  · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0)
      (CyclicChart.fderiv_homeo p (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))).symm ▸ (by simp)

/-- The linear map `(x, y, z) ↦ (a x, y, b z)` for two numbers `a`, `b` of square one. -/
def signMap (a b : ℝ) (ha : a * a = 1) (hb : b * b = 1) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun v := !₂[a * v 0, v 1, b * v 2]
      invFun v := !₂[a * v 0, v 1, b * v 2]
      map_add' v w := by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' c v := by
        ext i
        fin_cases i <;> simp <;> ring
      left_inv v := by
        ext i
        fin_cases i <;> simp [← mul_assoc, ha, hb]
      right_inv v := by
        ext i
        fin_cases i <;> simp [← mul_assoc, ha, hb] }

/-- The determinant of `(x, y, z) ↦ (a x, y, b z)` is `a b`. -/
theorem det_signMap {a b : ℝ} (ha : a * a = 1) (hb : b * b = 1) :
    (signMap a b ha hb : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det = a * b := by
  have h := Knot.det_rows_map
    (signMap a b ha hb : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    !₂[1, 0, 0] !₂[0, 1, 0] !₂[0, 0, 1]
  simpa [signMap, Matrix.det_fin_three] using h.symm

/-- Around every point of a Seifert surface there is a slice chart, and the point goes to the edge
of the half-plane exactly if it is a point of the link. -/
theorem exists_isSliceChart (S : SeifertSurface L) (p : S.carrier) :
    ∃ φ, S.IsSliceChart φ ∧ (p : EuclideanSpace ℝ (Fin 3)) ∈ φ.source ∧
      (φ p 1 = 0 ↔ (p : EuclideanSpace ℝ (Fin 3)) ∈ L.carrier) := by
  obtain ⟨ν, ⟨-, hint, hedge, hν, h1, ho⟩, hνN⟩ := S.isOrientedSurface
  obtain ⟨d, hd⟩ := Knot.exists_halfPlaneChart hint hedge p
  let φ := d.toFlat
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) := by
    refine StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ ?_
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    exact ⟨by simpa [contDiffPregroupoid] using d.contDiffOn,
      by simpa [contDiffPregroupoid] using d.contDiffOn_symm⟩
  -- the first coordinate changes along the normal
  have hy : φ p 0 = 0 ∧ 0 ≤ φ p 1 := d.apply_mem p.2 d.mem_source
  have hn : (fderiv ℝ φ p (ν p)) 0 ≠ 0 := fun h0 => by
    have h := Knot.inner_eq_mul_of_surface_chart hφ d.image_eq d.mem_source
      (fun s hs => ?_) (fun s hs => ?_) (a := ν p) (fun γ w hγ h0 hw => ?_) (ν p)
    · rw [h0, zero_mul, real_inner_self_eq_norm_sq, h1 p p.2] at h
      norm_num at h
    · simpa [hy.1] using add_nonneg hy.2 hs
    · simpa [hy.1] using hy.2
    · rw [← h0]
      exact (ho γ w hγ hw).1
  have hD : (fderiv ℝ φ p).det ≠ 0 := by
    have h : (fderiv ℝ φ.symm (φ p) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
        (fderiv ℝ φ p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = LinearMap.id :=
      LinearMap.ext (Knot.fderiv_chart_symm_comp hφ d.mem_source)
    have h2 := congrArg LinearMap.det h
    rw [LinearMap.det_comp, LinearMap.det_id] at h2
    exact right_ne_zero_of_mul_eq_one h2
  -- the signs that make both quantities positive
  obtain ⟨a, ha, hap⟩ : ∃ a : ℝ, a * a = 1 ∧ 0 < a * (fderiv ℝ φ p (ν p)) 0 := by
    rcases hn.lt_or_gt with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  obtain ⟨b, hb, hbp⟩ : ∃ b : ℝ, b * b = 1 ∧ 0 < a * b * (fderiv ℝ φ p).det := by
    have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one ha
    rcases (mul_ne_zero ha0 hD).lt_or_gt with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  have hc : ContinuousOn (fderiv ℝ φ) φ.source :=
    d.contDiffOn.continuousOn_fderiv_of_isOpen φ.open_source (by simp)
  set W : Set (EuclideanSpace ℝ (Fin 3)) := φ.source ∩
    {q | 0 < a * b * (fderiv ℝ φ q).det ∧ 0 < a * (fderiv ℝ φ q (ν q)) 0} with hWdef
  have hW : IsOpen W := by
    have hcd : ContinuousOn (fun q => a * b * (fderiv ℝ φ q).det) φ.source :=
      continuousOn_const.mul (ContinuousLinearMap.continuous_det.comp_continuousOn hc)
    have hcn : ContinuousOn (fun q => a * (fderiv ℝ φ q (ν q)) 0) φ.source :=
      continuousOn_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
          (hc.clm_apply hν.continuous.continuousOn))
    exact (hcd.prodMk hcn).isOpen_inter_preimage φ.open_source (isOpen_Ioi.prod isOpen_Ioi)
  let ψ := (φ.transHomeomorph (signMap a b ha hb).toHomeomorph).restrOpen W hW
  have hψs : ψ.source = W := inter_eq_right.2 inter_subset_left
  have hψ : ∀ q, ψ q = signMap a b ha hb (φ q) := fun q => rfl
  have hfd : ∀ q ∈ φ.source, fderiv ℝ ψ q =
      (signMap a b ha hb : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        (fderiv ℝ φ q) := fun q hq =>
    ((signMap a b ha hb).hasFDerivAt.comp q (Knot.differentiableAt_chart hφ hq).hasFDerivAt).fderiv
  refine ⟨ψ, ⟨⟨?_, by simp, fun q hq => ?_⟩, fun q hq => ?_, fun q hq => ?_⟩, ?_, ?_⟩
  · refine StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ ?_
    have h1 : ContDiffOn ℝ ∞ ψ ψ.source :=
      (signMap a b ha hb).contDiff.comp_contDiffOn (d.contDiffOn.mono inter_subset_left)
    have h2 : ContDiffOn ℝ ∞ ψ.symm ψ.target :=
      d.contDiffOn_symm.comp (signMap a b ha hb).symm.contDiff.contDiffOn fun y hy => hy.1
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    exact ⟨by simpa [contDiffPregroupoid] using h1, by simpa [contDiffPregroupoid] using h2⟩
  · rw [hψs] at hq
    refine (OpenPartialHomeomorph.IsImage.of_image_eq d.image_eq hq.1).symm.trans ?_
    have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one ha
    simp [hψ, signMap, ha0, and_comm]
    exact Iff.rfl
  · rw [hψs] at hq
    rw [hfd _ hq.1]
    have h := hq.2.1
    rw [← det_signMap ha hb] at h
    exact h.trans_eq (LinearMap.det_comp _ _).symm
  · rw [hψs] at hq
    rw [hfd _ hq.1, ← hνN]
    exact hq.2.2
  · rw [hψs]
    exact ⟨d.mem_source, hbp, hap⟩
  · exact hd

/-- Neither the side of the normal nor the orientation is free: a slice chart that is defined at a
point of the surface is none any more after the half turn `(x, y, z) ↦ (-x, y, -z)`, which exchanges
the two sides of the half-plane, or the reflection `(x, y, z) ↦ (x, y, -z)`. -/
theorem not_isSliceChart_trans {S : SeifertSurface L}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : S.IsSliceChart φ) {p : S.carrier} (hp : (p : EuclideanSpace ℝ (Fin 3)) ∈ φ.source) :
    ¬ S.IsSliceChart (φ.transHomeomorph
        (signMap (-1) (-1) (by norm_num) (by norm_num)).toHomeomorph) ∧
      ¬ S.IsSliceChart (φ.transHomeomorph
        (signMap 1 (-1) (by norm_num) (by norm_num)).toHomeomorph) := by
  have hfd : ∀ A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (φ.transHomeomorph A.toHomeomorph) p =
        (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp (fderiv ℝ φ p) :=
    fun A => (A.hasFDerivAt.comp (p : EuclideanSpace ℝ (Fin 3))
      (Knot.differentiableAt_chart h.1.1 hp).hasFDerivAt).fderiv
  constructor
  · intro h'
    have h1 := h'.2.2 p hp
    rw [hfd] at h1
    have h2 : 0 < (-1 : ℝ) * (fderiv ℝ φ p (S.normal p)) 0 := h1
    linarith [h.2.2 p hp]
  · intro h'
    have h1 := h'.2.1 p hp
    rw [hfd] at h1
    have h2 := h1.trans_eq (LinearMap.det_comp _ _)
    have h3 := h2.trans_eq (congrArg (· * (fderiv ℝ φ p).det)
      (det_signMap (a := 1) (b := -1) (by norm_num) (by norm_num)))
    linarith [h.2.1 p hp]

end

end Published3.SeifertSurface
