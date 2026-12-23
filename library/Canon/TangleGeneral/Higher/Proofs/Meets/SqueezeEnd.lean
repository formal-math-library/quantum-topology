import Canon.TangleGeneral.Higher.Proofs.Meets.TailZooms

/-!
# Graphs which the factors of the squeeze take to starts of long boxes

A graph over the planes of the frames through the origin, over the intervals of a start divided by
the factors of the squeeze, with the height of the start read at the coordinates times these
factors on the planes and with the sheared marks of natural marks carried by the map, becomes on
scaling by the factors a family with the intervals, points and marks of the start.

## Main results

* `TangleGeneral.Higher.meetStartHeight_mul`: **the height at the coordinates times the factors.**
* `TangleGeneral.Higher.coordinateZoom_isStart`: **the scaled graph is a start but for its paths.**
-/

open CategoryTheory Simplicial Opposite Set Matrix HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  (hp : (p : ℕ) ≤ m) (hone : ∃ a, g a = 1) {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (m + 2))} {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

include hp in
/-- **The height of the start at the coordinates times the factors** is the model of the end in the
coordinates. -/
theorem meetStartHeight_mul (z : (meetFrameSet p g : SSet.{0}).obj L) (s : ExtSimplex L.unop.len)
    (y : Fin (k + (m + 1)) → ℝ) :
    let D := startDir (smoothPoint z s).1
    let S := squeezeScale p (meetMap p hone D)
    let P := meetEndFraming D (meetFraming (p := p) hone D)
    let B := dualRows (slopeMatrix p 1) P
    let w := y - (P * B).mulVec y
    meetStartHeight hone z ((fun r ↦ S r * y r), s.1) =
      pairAxisProfile true (fun _ ↦ 0) (S (Fin.last (k + m)) * y (Fin.last (k + m)), s.1) +
      6 * ((m : ℝ) + 2) / 2 *
        (w ⬝ᵥ (meetEndProduct D (meetFraming (p := p) hone D) (meetMapFactor p hone D)).mulVec w -
          (3 * ((m : ℝ) + 2))⁻¹ * (B.mulVec y ⬝ᵥ B.mulVec y -
            B.mulVec y (Fin.last (p : ℕ)) * B.mulVec y (Fin.last (p : ℕ)))) := by
  intro D S P B w
  have e : (fun r ↦ S r * y r / squeezeScale p (meetMap p hone (startDir (smoothPoint z s).1)) r) =
      y := funext fun r ↦ mul_div_cancel_left₀ _ (by
    show squeezeScale p (meetMap p hone (startDir (smoothPoint z s).1)) r ≠ 0
    rw [← meetValue_eq hone z s]
    exact ((exists_isRowPositive_meetValue hone z s.1).choose_spec.squeezeScale_pos r).ne')
  have h := meetStartHeight_eq hp hone z s (fun r ↦ S r * y r)
  simp only [e] at h
  exact h

/-- **The marks carried by the map are squeezed by the scaling.** -/
theorem coordinateZoom_squeezeMark (z : (meetFrameSet p g : SSet.{0}).obj L)
    (v : ExtSimplex L.unop.len → Mark k (m + 1))
    (σ : LabelledSimplex (r := 0) (e := k) (n := m + 2) (pathStart (markProj π (Mark k (m + 1))))
      (fun i ↦ (K.unop i).len) L.unop.len)
    (hmark : ∀ q, (σ.label q).1.1.2 = (markTwistAction k (m + 1)).act
      (timesEuclid (horizontalLift
        ((meetValue hone z q.1.2.1).comp (axisShift (meetValue hone z q.1.2.1)))))
      (shearRowMark p (meetValue hone z q.1.2.1) (v q.1.2))) (q) :
    ((coordinateZoom (contDiff_meetEndSizes hone z) (meetEndSizes_pos hone z) σ).label
        q).1.1.2 = squeezeMark p (meetMap p hone (startDir (smoothPoint z q.1.2).1)) (v q.1.2) := by
  obtain ⟨q₀, hq₀, -, hval, -⟩ :=
    exists_label_coordinateZoom (contDiff_meetEndSizes hone z) (meetEndSizes_pos hone z) σ q
  have key : ∀ (s t : ExtSimplex L.unop.len), s = t →
      ((markTwistAction k (m + 1)).act (timesEuclid (horizontalLift
        ((meetValue hone z s.1).comp (axisShift (meetValue hone z s.1)))))
        (shearRowMark p (meetValue hone z s.1) (v s))).scale (meetEndSizes hone z t.1) =
      squeezeMark p (meetMap p hone (startDir (smoothPoint z t).1)) (v t) := fun s t e ↦ by
    subst e
    exact (scale_shearRowMark_eq_squeezeMark hone z s.1 (v s)).trans
      (congrArg (squeezeMark p · (v s)) (meetValue_eq hone z s))
  exact hval.trans ((congrArg
    (fun w : Mark k (m + 1) ↦ w.scale (meetEndSizes hone z q.1.2.1)) (hmark q₀)).trans
      (key q₀.1.2 q.1.2 hq₀))

/-- **The scaled graph has the intervals, the points and the marks of the start.** -/
theorem coordinateZoom_isStart (z : (meetFrameSet p g : SSet.{0}).obj L)
    (c : K.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2)))
    (v : ExtSimplex L.unop.len → Mark k (m + 1))
    (σ : LabelledSimplex (r := 0) (e := k) (n := m + 2) (pathStart (markProj π (Mark k (m + 1))))
      (fun i ↦ (K.unop i).len) L.unop.len)
    {P : (Fin (L.unop.len + 1) → ℝ) →
      (Fin (k + (m + 1)) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ)}
    {h : (Fin (k + (m + 1)) → ℝ) × (Fin (L.unop.len + 1) → ℝ) → ℝ}
    (hI : σ.I = meetEndIntervals hone z c) (hM : σ.M = planeGraphSet (fun _ ↦ 0) P h σ.I)
    (hP : ∀ (s : ExtSimplex L.unop.len) y,
      P s.1 y = y ↔ y ∈ LinearMap.range (startDir (smoothPoint z s).1).toLinearMap)
    (hh : ∀ (s : ExtSimplex L.unop.len) y, P s.1 y = y → h (y, s.1) = meetStartHeight hone z
      ((fun r ↦ squeezeScale p (meetMap p hone (startDir (smoothPoint z s).1)) r * y r), s.1))
    (hmark : ∀ q, (σ.label q).1.1.2 = (markTwistAction k (m + 1)).act
      (timesEuclid (horizontalLift
        ((meetValue hone z q.1.2.1).comp (axisShift (meetValue hone z q.1.2.1)))))
      (shearRowMark p (meetValue hone z q.1.2.1) (v q.1.2))) :
    let τ := coordinateZoom (contDiff_meetEndSizes hone z) (meetEndSizes_pos hone z) σ
    τ.I = startIntervals c ∧
      (∀ x : Total 0 (k + (m + 2)) L.unop.len, x ∈ τ.M ↔ x.2 ∈ boxFamily τ.I ∧
        (fun r ↦ horizontal k (m + 1) x.2.1 r /
            squeezeScale p (meetMap p hone (startDir (smoothPoint z x.2.2).1)) r) ∈
          LinearMap.range (startDir (smoothPoint z x.2.2).1).toLinearMap ∧
        x.2.1 (Fin.last (k + (m + 1))) =
          meetStartHeight hone z (horizontal k (m + 1) x.2.1, x.2.2.1)) ∧
      ∀ q, (τ.label q).1.1.2 =
        squeezeMark p (meetMap p hone (startDir (smoothPoint z q.1.2).1)) (v q.1.2) := by
  intro τ
  have hI' : τ.I = startIntervals c := funext fun i ↦ IntSimplex.ext
    (funext₂ fun j s ↦ by
      rw [(coordinateZoom_intervals _ _ σ i j s).1, hI,
        (meetEndSizes_mul_meetEndIntervals hone z c s i j).1])
    (funext₂ fun j s ↦ by
      rw [(coordinateZoom_intervals _ _ σ i j s).2, hI,
        (meetEndSizes_mul_meetEndIntervals hone z c s i j).2])
  have hS : ∀ (s : ExtSimplex L.unop.len) (r : Fin (k + (m + 1))),
      meetEndSizes hone z s.1 r.castSucc =
        squeezeScale p (meetMap p hone (startDir (smoothPoint z s).1)) r := fun s r ↦ by
    rw [meetEndSizes, Fin.snoc_castSucc, meetValue_eq]
  refine ⟨hI', fun x ↦ ?_, fun q ↦ ?_⟩
  · rw [mem_coordinateZoom_iff]
    refine and_congr_right fun hx ↦ ?_
    set x' : Total 0 (k + (m + 2)) L.unop.len :=
      (x.1, (fun i ↦ x.2.1 i / meetEndSizes hone z x.2.2.1 i), x.2.2)
    have ey : horizontal k (m + 1) x'.2.1 = fun r ↦ horizontal k (m + 1) x.2.1 r /
        squeezeScale p (meetMap p hone (startDir (smoothPoint z x.2.2).1)) r := funext fun r ↦ by
      show x.2.1 r.castSucc / _ = x.2.1 r.castSucc / _
      rw [hS]
    have elast : x'.2.1 (Fin.last (k + (m + 1))) = x.2.1 (Fin.last (k + (m + 1))) := by
      simp [x', meetEndSizes]
    have eh : P x.2.2.1 (horizontal k (m + 1) x'.2.1) = horizontal k (m + 1) x'.2.1 →
        h (horizontal k (m + 1) x'.2.1, x.2.2.1) =
          meetStartHeight hone z (horizontal k (m + 1) x.2.1, x.2.2.1) := fun hy ↦ by
      rw [hh x.2.2 _ hy, ey]
      refine congrArg (fun y ↦ meetStartHeight hone z (y, x.2.2.1)) (funext fun r ↦ ?_)
      exact mul_div_cancel₀ _ ((hS x.2.2 r).symm.trans_ne
        (meetEndSizes_pos hone z x.2.2.1 r.castSucc).ne')
    have hbox : x'.2 ∈ boxFamily σ.I ↔ x.2 ∈ boxFamily τ.I := by
      refine Iff.symm ((mem_boxFamily_zoomIntervals (b := fun _ ↦ 0)
        (a := fun w ↦ (meetEndSizes hone z w)⁻¹) contDiff_const
        (contDiff_pi.2 fun i ↦ (contDiff_pi.1 (contDiff_meetEndSizes hone z) i).inv fun w ↦
          (meetEndSizes_pos hone z w i).ne')
        (fun w i ↦ inv_pos.2 (meetEndSizes_pos hone z w i)) σ.I x).trans ?_)
      rw [pullback_zoomMove]
      refine iff_of_eq (congrArg (· ∈ boxFamily σ.I) (Prod.ext (funext fun i ↦ ?_) rfl))
      simp [x', boxZoom, Generation.BoxMove.pullback, Generation.BoxMove.zoom, div_eq_inv_mul]
    rw [hM]
    show x'.2 ∈ _ ∧ P x.2.2.1 (horizontal k (m + 1) x'.2.1 - 0) =
      horizontal k (m + 1) x'.2.1 - 0 ∧ _ = _ ↔ _
    rw [sub_zero, and_iff_right (hbox.2 hx), hP, ey, elast]
    refine and_congr_right fun hy ↦ ?_
    rw [← ey] at hy
    rw [← ey, eh ((hP _ _).2 hy)]
  · exact coordinateZoom_squeezeMark hone z v σ hmark q

end TangleGeneral.Higher

end
