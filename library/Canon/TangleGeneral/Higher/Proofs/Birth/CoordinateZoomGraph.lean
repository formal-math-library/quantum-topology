import Canon.TangleGeneral.Higher.Proofs.Birth.CoordinateZoom
import Canon.TangleGeneral.Higher.Proofs.Birth.PlaneGraphZoom
import Canon.TangleGeneral.Higher.Proofs.Meets.LinearMove

/-!
# Points and labels of scaled families

A family with coordinates multiplied by factors has the intervals times the factors, the points
whose coordinates over the factors are points of the family, the marks changed by the scales and
the planes of the paths carried by diagonal maps which run from the factors to ones.  So scaled
graphs over planes are zoomed graphs.

## Main definitions

* `TangleGeneral.Higher.backFactor c`: the factors left to run along the labels.

## Main results

* `TangleGeneral.Higher.exists_label_coordinateZoom`: **the marks and paths of planes.**
* `TangleGeneral.Higher.toSubmodule_path_eq_of_range`: the planes of paths given by maps.
-/

open Set HigherBord HigherTangle
open TangleGeneral.Generation (AmbientMove positionCoords)
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open TangleGeneral.Continuous
open scoped ContDiff unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

/-- **The planes of paths given by maps** are carried to those of the composites. -/
theorem toSubmodule_path_eq_of_range {d e : ℕ}
    {A : (Fin e → ℝ) →L[ℝ] (Fin d → ℝ)} (B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    {U U₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 0 ⊕ Fin d))}
    (hU : U = (U₀ᗮ.map (timesEuclid B).toLinearMap)ᗮ)
    (h₀ : U₀ = (LinearMap.range ((euclidVectorL d).comp A).toLinearMap)ᗮ) :
    U = (LinearMap.range ((euclidVectorL d).comp (B.comp A)).toLinearMap)ᗮ := by
  subst hU h₀
  rw [Submodule.orthogonal_orthogonal, ← LinearMap.range_comp]
  rfl

variable {k n l : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K : Fin (k + (n + 1)) → ℕ}
  {c : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}

/-- **The factors left to run** along the labels: the factors at the start, one at the end. -/
def backFactor (c : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ) (w : Fin (l + 1) → ℝ) (τ : I)
    (i : Fin (k + (n + 1))) : ℝ :=
  (stageScale (fun w ↦ (c w i)⁻¹) (w, 1 - (τ : ℝ)))⁻¹

variable (hc : ContDiff ℝ ∞ c) (hpos : ∀ w i, 0 < c w i)
  (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l)

/-- **The intervals are those times the factors.** -/
theorem coordinateZoom_intervals (i : Fin (k + (n + 1))) (j : Fin (K i + 1)) (s : ExtSimplex l) :
    ((coordinateZoom hc hpos ρ).I i).a j s = c s.1 i * (ρ.I i).a j s ∧
      ((coordinateZoom hc hpos ρ).I i).b j s = c s.1 i * (ρ.I i).b j s := by
  obtain ⟨ea, eb⟩ := zoomIntervals_eq (b := fun _ ↦ 0) (a := fun w ↦ (c w)⁻¹) contDiff_const
    (contDiff_pi.2 fun i ↦ (contDiff_pi.1 hc i).inv fun w ↦ (hpos w i).ne')
    (fun w i ↦ inv_pos.2 (hpos w i)) ρ.I i j s
  exact ⟨ea.trans (by simp [mul_comm]), eb.trans (by simp [mul_comm])⟩

/-- The pullback divides by the factors. -/
private theorem pullback_eq (x : Total 0 (k + (n + 1)) l) :
    (zoomMove (b := fun _ ↦ (0 : Fin (k + (n + 1)) → ℝ)) (a := fun w ↦ (c w)⁻¹) contDiff_const
      (contDiff_pi.2 fun i ↦ (contDiff_pi.1 hc i).inv fun w ↦ (hpos w i).ne')
      fun w i ↦ inv_pos.2 (hpos w i)).pullback x =
      (x.1, (fun i ↦ x.2.1 i / c x.2.2.1 i), x.2.2) := by
  rw [pullback_zoomMove]
  refine Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) rfl)
  simp [boxZoom, Generation.BoxMove.pullback, Generation.BoxMove.zoom, div_eq_inv_mul]

/-- **The points**: those of the boxes whose coordinates over the factors are points. -/
theorem mem_coordinateZoom_iff (x : Total 0 (k + (n + 1)) l) :
    x ∈ (coordinateZoom hc hpos ρ).M ↔ x.2 ∈ boxFamily (coordinateZoom hc hpos ρ).I ∧
      ((x.1, (fun i ↦ x.2.1 i / c x.2.2.1 i), x.2.2) : Total 0 (k + (n + 1)) l) ∈ ρ.M := by
  rw [← pullback_eq hc hpos x]
  exact and_comm

/-- **The marks and paths of planes**: at the point over the factors, the marks changed by the
scales and the planes carried by the factors left to run. -/
theorem exists_label_coordinateZoom (q : points (coordinateZoom hc hpos ρ).M) :
    ∃ q₀ : points ρ.M, q₀.1.2 = q.1.2 ∧
      (∀ i, q₀.1.1 (Sum.inr i) = q.1.1 (Sum.inr i) / c q.1.2.1 i) ∧
      ((coordinateZoom hc hpos ρ).label q).1.1.2 = (ρ.label q₀).1.1.2.scale (c q.1.2.1) ∧
      ∀ τ : I, (((coordinateZoom hc hpos ρ).label q).1.2 τ).toSubmodule =
        (((ρ.label q₀).1.2 τ).toSubmoduleᗮ.map
          (timesEuclid (scaleCoords (backFactor c q.1.2.1 τ))).toLinearMap)ᗮ := by
  let Φ := zoomMove (b := fun _ ↦ (0 : Fin (k + (n + 1)) → ℝ)) (a := fun w ↦ (c w)⁻¹)
    contDiff_const (contDiff_pi.2 fun i ↦ (contDiff_pi.1 hc i).inv fun w ↦ (hpos w i).ne')
    fun w i ↦ inv_pos.2 (hpos w i)
  have hback : ∀ (τ : I), Φ.backMaps q.1.2 q.1.1 τ =
      timesEuclid (scaleCoords (backFactor c q.1.2.1 τ)) := fun τ ↦ by
    have e : Φ.invFun q.1.2 (1 - (τ : ℝ)) =
        timesEuclid (scaleCoords (backFactor c q.1.2.1 τ)) := funext fun v ↦ by
      ext (i | i)
      · exact i.elim0
      · show (v (Sum.inr i) - Real.smoothTransition (1 - (τ : ℝ)) * 0) /
          stageScale (fun w ↦ (c w i)⁻¹) (q.1.2.1, 1 - (τ : ℝ)) =
            (stageScale (fun w ↦ (c w i)⁻¹) (q.1.2.1, 1 - (τ : ℝ)))⁻¹ * v (Sum.inr i)
        ring
    show fderiv ℝ (Φ.invFun q.1.2 (1 - τ)) _ = _
    rw [e, ContinuousLinearMap.fderiv]
  refine ⟨⟨(Φ.toFun q.1.2 1 q.1.1, q.1.2), Φ.mem_fibre_of_pullback q.2.1⟩, rfl, fun i ↦ ?_,
    rfl, fun τ ↦ ?_⟩
  · show Real.smoothTransition 1 * 0 +
      stageScale (fun w ↦ (c w i)⁻¹) (q.1.2.1, 1) * q.1.1 (Sum.inr i) = _
    simp [stageScale, Real.smoothTransition.one, div_eq_inv_mul]
  · rw [← hback τ]
    exact toSubmodule_pushPlane _ fun v _ ↦ Φ.eq_zero_of_backMaps_eq_zero _ _ τ v

end TangleGeneral.Higher

end
