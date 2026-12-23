import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Skein.BandModel.LayoutLink
import Canon.Other.Proofs.Lemmas.Skein.BandModel.PlaneChart
import Canon.Other.Proofs.Lemmas.Skein.BandModel.Vertex
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A chart beside the middle line of a band

A point a quarter of the half width to one side of the middle line of a band, away from its ends,
is the middle of a plane chart inside the band, in which the horizontal axis runs along the band.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon.Skein.BandModel

/-- The height across a band of the side chosen by a truth value. -/
def sideHeight (above : Bool) : ℝ := bif above then 1 / 4 else -(1 / 4)

namespace BandData

variable {F : Type*} (G : BandData F)

/-- The point of a band at the place `q` along it, beside its middle line. -/
def sidePoint (e : Fin G.numEdges) (q : ℝ) (above : Bool) : F :=
  G.band e !₂[q, sideHeight above]

end BandData

/-- The small square around a point beside the middle line. -/
def sideRegion (q : ℝ) (above : Bool) : Set Plane :=
  {p | |p 0 - q| < 1 / 8 ∧ |p 1 - sideHeight above| < 1 / 8}

/-- The plane squeezed into the small region. -/
def sideMap (q : ℝ) (above : Bool) (v : Plane) : Plane :=
  !₂[q, sideHeight above] + (1 / 8 : ℝ) • (√(1 + ‖v‖ ^ 2))⁻¹ • v

/-- The squeezed plane lies in the small region. -/
lemma sideMap_mem (q : ℝ) (above : Bool) (v : Plane) :
    sideMap q above v ∈ sideRegion q above := by
  set u : Plane := (√(1 + ‖v‖ ^ 2))⁻¹ • v with hu
  have hlt : ‖u‖ < 1 := by
    have hs : ‖v‖ < √(1 + ‖v‖ ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
    rw [hu, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_mul_lt_iff₀ (lt_of_le_of_lt (norm_nonneg v) hs)]
    simpa using hs
  have hi : ∀ i, |u i| < 1 := fun i => (PiLp.norm_apply_le (p := 2) u i).trans_lt hlt
  constructor
  · simp only [sideMap, ← hu, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [Matrix.cons_val_zero, add_sub_cancel_left, abs_mul]
    norm_num
    linarith [hi 0]
  · simp only [sideMap, ← hu, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, add_sub_cancel_left, abs_mul]
    norm_num
    linarith [hi 1]

/-- The squeeze is smooth. -/
lemma contDiff_sideMap (q : ℝ) (above : Bool) :
    ContDiff ℝ ∞ (sideMap q above) :=
  contDiff_const.add ((contDiff_const (c := (1 / 8 : ℝ))).smul
    ((((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun v => by positivity).inv fun v => by
      positivity).smul contDiff_id))

/-- The squeeze is injective. -/
lemma injective_sideMap (q : ℝ) (above : Bool) :
    Injective (sideMap q above) := fun v v' h => by
  have hu := smul_right_injective Plane (show (1 / 8 : ℝ) ≠ 0 by norm_num) (add_left_cancel h)
  exact OpenPartialHomeomorph.univUnitBall.injOn (mem_univ v) (mem_univ v')
    (by simpa [OpenPartialHomeomorph.univUnitBall] using hu)

/-- The squeeze keeps the orientation. -/
lemma det_fderiv_sideMap_pos (q : ℝ) (above : Bool) (v : Plane) :
    0 < LinearMap.det (fderiv ℝ (sideMap q above) v).toLinearMap := by
  set d : Plane → ℝ := fun v => LinearMap.det (fderiv ℝ (sideMap q above) v).toLinearMap with hd
  have hcont : Continuous d :=
    ContinuousLinearMap.continuous_det.comp ((contDiff_sideMap q above).continuous_fderiv (by simp))
  have hne : ∀ v, d v ≠ 0 := by
    intro v
    -- the inverse of the unit ball inverts the squeeze
    let g : Plane → Plane := fun p => OpenPartialHomeomorph.univUnitBall.symm
      ((8 : ℝ) • (p - !₂[q, sideHeight above]))
    have heq : ∀ v, (8 : ℝ) • (sideMap q above v - !₂[q, sideHeight above]) =
        (√(1 + ‖v‖ ^ 2))⁻¹ • v := fun v => by
      simp only [sideMap, add_sub_cancel_left, smul_smul]
      rw [← mul_assoc]
      norm_num
    have hgv : g ∘ sideMap q above = id := funext fun v => by
      simp only [comp_apply, g, heq, id]
      exact OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ v)
    have hball : (8 : ℝ) • (sideMap q above v - !₂[q, sideHeight above]) ∈
        Metric.ball (0 : Plane) 1 := by
      rw [heq]
      exact OpenPartialHomeomorph.univUnitBall.map_source (mem_univ v)
    have hgd : DifferentiableAt ℝ g (sideMap q above v) :=
      DifferentiableAt.comp (g := OpenPartialHomeomorph.univUnitBall.symm)
        (f := fun p : Plane => (8 : ℝ) • (p - !₂[q, sideHeight above])) _
        (((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := (⊤ : ℕ∞))).differentiableOn
          (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hball)) (by fun_prop)
    have hcomp := fderiv_comp v hgd ((contDiff_sideMap q above).differentiable (by simp) v)
    rw [hgv, fderiv_id] at hcomp
    have h := congrArg (fun A : Plane →L[ℝ] Plane => LinearMap.det A.toLinearMap) hcomp
    have h' : LinearMap.det ((fderiv ℝ g (sideMap q above v)).toLinearMap ∘ₗ
        (fderiv ℝ (sideMap q above) v).toLinearMap) = 1 := h.symm.trans LinearMap.det_id
    rw [LinearMap.det_comp] at h'
    exact fun h0 => one_ne_zero (h'.symm.trans (mul_eq_zero_of_right _ h0))
  have h0 : 0 < d 0 := by
    have hderiv : HasFDerivAt (sideMap q above)
        ((1 / 8 : ℝ) • ContinuousLinearMap.id ℝ Plane) 0 := by
      have hsq : HasFDerivAt (fun v : Plane => ‖v‖ ^ 2) (0 : Plane →L[ℝ] ℝ) 0 := by
        simpa using (hasFDerivAt_id (0 : Plane)).norm_sq
      have h1 : HasFDerivAt (fun v : Plane => (√(1 + ‖v‖ ^ 2))⁻¹) (0 : Plane →L[ℝ] ℝ) 0 := by
        have := (hasDerivAt_inv (show √(1 + ‖(0 : Plane)‖ ^ 2) ≠ 0 by simp)).comp_hasFDerivAt
          (0 : Plane) ((hsq.const_add 1).sqrt (by simp))
        simpa [Function.comp_def] using this
      have h2 := ((h1.fun_smul (hasFDerivAt_id (0 : Plane))).fun_const_smul (1 / 8 : ℝ)).const_add
        (!₂[q, sideHeight above] : Plane)
      unfold sideMap
      simpa using h2
    show 0 < LinearMap.det (fderiv ℝ (sideMap q above) 0).toLinearMap
    rw [hderiv.fderiv]
    simp [LinearMap.det_smul]
  by_contra hle
  push Not at hle
  obtain ⟨x, -, hx⟩ := isPreconnected_univ.intermediate_value (mem_univ v) (mem_univ (0 : Plane))
    hcont.continuousOn (show (0 : ℝ) ∈ Icc (d v) (d 0) from ⟨hle, h0.le⟩)
  exact hne x hx


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {G : BandData F}

omit [TopologicalSpace F] in
/-- The small region lies in the band, off the ends and off the middle line. -/
lemma sideRegion_subset_bandBox {e : Fin G.numEdges} {q : ℝ}
    (hq : q ∈ Icc (1 / 8) (G.length e - 1 / 8)) (above : Bool) :
    sideRegion q above ⊆ {p | 0 < p 0 ∧ p 0 < G.length e ∧ 1 / 8 < |p 1| ∧ |p 1| < 1} := by
  rintro p ⟨h0, h1⟩
  obtain ⟨a, b⟩ := abs_lt.1 h0
  obtain ⟨c, d⟩ := abs_lt.1 h1
  refine ⟨by linarith [hq.1], by linarith [hq.2], ?_, ?_⟩
  · cases above <;> simp only [sideHeight, cond_true, cond_false] at c d <;>
      [exact lt_abs.2 (.inr (by linarith)); exact lt_abs.2 (.inl (by linarith))]
  · cases above <;> simp only [sideHeight, cond_true, cond_false] at c d <;>
      exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- A point beside the middle line of a band is the middle of a plane chart inside the band along
whose first axis the band runs. -/
theorem exists_besideChart (hG : IsBandGraph o G) (e : Fin G.numEdges) {q : ℝ}
    (hq : q ∈ Icc (1 / 8) (G.length e - 1 / 8)) (above : Bool) :
    ∃ φ : OpenPartialHomeomorph Plane F, IsPlaneChart o φ ∧ φ.source = univ ∧
      φ 0 = G.sidePoint e q above ∧
      (∀ t : ℝ, φ (t • axisVec) =
        G.band e !₂[q + 1 / 8 * (√(1 + t ^ 2))⁻¹ * t, sideHeight above]) ∧
      φ.target ⊆ G.band e '' sideRegion q above := by
  classical
  have hbox : sideRegion q above ⊆ bandBox (G.length e) := fun p hp => by
    obtain ⟨a, b, -, d⟩ := sideRegion_subset_bandBox hq above hp
    exact ⟨by linarith, by linarith, d⟩
  have hmaps : MapsTo (sideMap q above) univ (bandBox (G.length e)) := fun v _ =>
    hbox (sideMap_mem q above v)
  set f : Plane → F := G.band e ∘ sideMap q above with hf
  have hfs : ContMDiff (𝓡 2) I ∞ f := contMDiffOn_univ.1
    ((hG.band_patch e).smooth.comp (contDiff_sideMap q above).contMDiff.contMDiffOn hmaps)
  have hfinj : InjOn f univ :=
    ((hG.band_patch e).injOn.comp (injective_sideMap q above).injOn hmaps)
  have hpatch : IsPositivePatch o univ f := (hG.band_patch e).comp (isOpen_bandBox _) isOpen_univ
    (contDiff_sideMap q above).contDiffOn hmaps (injective_sideMap q above).injOn
    fun v _ => det_fderiv_sideMap_pos q above v
  have hbij : ∀ v, Bijective (mfderiv (𝓡 2) I f v) := fun v =>
    (hpatch.positive v (mem_univ v)).bijective
  have : Nonempty Plane := ⟨0⟩
  have hloc := fun v : Plane => map_nhds_and_contMDiffAt_invFunOn (x := v) isOpen_univ
    hfs.contMDiffOn hfinj (mem_univ v) (hbij v)
  let φ : OpenPartialHomeomorph Plane F :=
    { toPartialEquiv := hfinj.toPartialEquiv f univ
      open_source := isOpen_univ
      open_target := isOpen_iff_mem_nhds.2 (by
        rintro _ ⟨v, -, rfl⟩
        rw [← (hloc v).1]
        exact Filter.image_mem_map Filter.univ_mem)
      continuousOn_toFun := hfs.continuous.continuousOn
      continuousOn_invFun := by
        rintro _ ⟨v, -, rfl⟩
        exact (hloc v).2.continuousAt.continuousWithinAt }
  refine ⟨φ, ⟨convex_univ, hfs.contMDiffOn, ?_, ?_, fun v _ => ?_⟩, rfl, ?_, fun t => ?_, ?_⟩
  · rintro _ ⟨v, -, rfl⟩
    exact (hloc v).2.contMDiffWithinAt
  · rintro _ ⟨v, -, rfl⟩
    exact (hG.band_patch e).mapsTo (hmaps (mem_univ v))
  · exact hpatch.positive v (mem_univ v)
  · show G.band e (sideMap q above 0) = _
    simp [sideMap, BandData.sidePoint]
  · show G.band e (sideMap q above (t • axisVec)) = _
    congr 1
    ext i
    fin_cases i <;> simp [sideMap, axisVec, norm_smul]; ring
  · rintro _ ⟨v, -, rfl⟩
    exact mem_image_of_mem _ (sideMap_mem q above v)

end Canon.Skein.BandModel
