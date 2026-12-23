import Canon.Other.Proofs.Lemmas.Skein.Splitting.Slot
import Canon.Other.Proofs.Lemmas.Skein.Stated.Insertion

/-!
# Framed points over the half plane given by coordinates

A point of the plane with non-negative first coordinate, a height and a vector give a framed point
over the half plane, smoothly and with the velocity of the coordinates.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The framed point over the half plane with coordinates `q`, height `z` and vector `w`. -/
def halfPlaneFrame (q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) (w : EuclideanSpace ℝ (Fin 2) × ℝ) :
    FramedPoint (EuclideanHalfSpace 2) :=
  ⟨(planeCoords (q 0) (q 1), z), w⟩

lemma val_planeCoords_of_nonneg {q : EuclideanSpace ℝ (Fin 2)} (h : 0 ≤ q 0) :
    (planeCoords (q 0) (q 1)).1 = q := by
  rw [planeCoords, val_halfPlanePoint (by simpa using h)]
  ext i
  fin_cases i <;> simp

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {q : P → EuclideanSpace ℝ (Fin 2)}
  {z : P → ℝ} {w : P → EuclideanSpace ℝ (Fin 2) × ℝ} {s : Set P}

/-- Smooth coordinates give smooth framed points. -/
lemma contMDiffOn_halfPlaneFrame (hq : ContDiffOn ℝ ∞ q s) (hz : ContDiffOn ℝ ∞ z s)
    (hw : ContDiffOn ℝ ∞ w s) (h0 : ∀ u ∈ s, 0 ≤ q u 0) :
    ContMDiffOn 𝓘(ℝ, P) thickeningModel.tangent ∞ (fun u => halfPlaneFrame (q u) (z u) (w u)) s :=
        by
  have hv : ∀ u ∈ s, (planeCoords (q u 0) (q u 1)).1 = q u := fun u hu =>
    val_planeCoords_of_nonneg (h0 u hu)
  have hp : ContMDiffOn 𝓘(ℝ, P) (𝓡∂ 2) ∞ (fun u => planeCoords (q u 0) (q u 1)) s := by
    refine contMDiffOn_iff.2 ⟨?_, fun a b => ?_⟩
    · exact Topology.IsInducing.subtypeVal.continuousOn_iff.2 (hq.continuousOn.congr hv)
    · simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, mfld_simps]
      exact (hq.congr hv).mono (by simp)
  have h1 : ContMDiffOn 𝓘(ℝ, P) (𝓡∂ 2).tangent ∞ (fun t =>
      (⟨planeCoords (q t 0) (q t 1), (w t).1⟩ :
        TangentBundle (𝓡∂ 2) (EuclideanHalfSpace 2))) s :=
    fun t ht => Bundle.contMDiffWithinAt_totalSpace.2
      ⟨hp t ht, by simpa using (hw.fst t ht).contMDiffWithinAt⟩
  have h2 : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, ℝ).tangent ∞
      (fun t => (⟨z t, (w t).2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) s :=
    fun t ht => Bundle.contMDiffWithinAt_totalSpace.2
      ⟨hz.contMDiffOn t ht, by simpa using (hw.snd t ht).contMDiffWithinAt⟩
  exact (contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓡∂ 2) (M := EuclideanHalfSpace 2)
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)).comp_contMDiffOn (h1.prodMk h2)

/-- The velocity of a curve given by coordinates. -/
lemma hasMFDerivWithinAt_halfPlaneFrame {q : ℝ → EuclideanSpace ℝ (Fin 2)} {z : ℝ → ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} {q' : EuclideanSpace ℝ (Fin 2)} {z' : ℝ} {J : Set ℝ}
    {t : ℝ} (ht : t ∈ J) (h0 : ∀ u ∈ J, 0 ≤ q u 0) (hq : HasDerivWithinAt q q' J t)
    (hz : HasDerivWithinAt z z' J t) :
    HasMFDerivWithinAt 𝓘(ℝ) thickeningModel (fun u => (halfPlaneFrame (q u) (z u) (w u)).proj) J t
      ((ContinuousLinearMap.toSpanSingleton ℝ q').prod
        (ContinuousLinearMap.toSpanSingleton ℝ z')) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.toSpanSingleton ℝ q'
  have hv : HasFDerivWithinAt (fun u => (planeCoords (q u 0) (q u 1)).1) L J t :=
    hq.hasFDerivWithinAt.congr' (fun u hu => val_planeCoords_of_nonneg (h0 u hu)) ht
  have hp : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (fun u => planeCoords (q u 0) (q u 1)) J t L := by
    refine ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 hv.continuousWithinAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
      mfld_simps]
    exact hv
  exact hp.prodMk hz.hasFDerivWithinAt.hasMFDerivWithinAt

/-- A vector whose first horizontal and vertical parts are independent of those of another is
independent of it. -/
lemma linearIndependent_of_det {v w : EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : v.1 0 * w.2 - v.2 * w.1 0 ≠ 0) : LinearIndependent ℝ ![v, w] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h1 : a * v.1 0 + b * w.1 0 = 0 := by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) × ℝ => x.1 0) hab
  have h2 : a * v.2 + b * w.2 = 0 := by simpa using congrArg Prod.snd hab
  exact ⟨(mul_eq_zero.1 (show a * (v.1 0 * w.2 - v.2 * w.1 0) = 0 by
      linear_combination w.2 * h1 - w.1 0 * h2)).resolve_right h,
    (mul_eq_zero.1 (show b * (v.1 0 * w.2 - v.2 * w.1 0) = 0 by
      linear_combination v.1 0 * h2 - v.2 * h1)).resolve_right h⟩

end Canon.Skein
