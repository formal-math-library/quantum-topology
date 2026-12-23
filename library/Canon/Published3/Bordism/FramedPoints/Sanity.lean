/-
Tests for framed manifolds of dimension zero.
-/
import Canon.CobordismLow.Framed.Bordism
import Canon.Published3.Bordism.FramedPoints
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests for framed points

* The frames are bases, and every finite set of points has every family of bases as a framing.
* Those of rank zero are the finite sets of points.
* Those of rank two are the framed manifolds of dimension zero of the library's bordism bicategory,
  which lie in a Hilbert space.
-/

namespace Published3.FramedPointsSanity

variable {n : ℕ}

/-- Property. The vectors at a point form a basis. -/
theorem det_frame_ne_zero (X : FramedPoints n) (x : X.points) : Matrix.det (X.frame x) ≠ 0 :=
  Matrix.linearIndependent_rows_iff_isUnit.1 (X.linearIndependent x) |> fun h =>
    ((Matrix.isUnit_iff_isUnit_det _).1 h).ne_zero

/-- Example. A finite set of points with a given invertible matrix at each point. -/
theorem exists_frame_eq (S : Finset RealInfty) (A : RealInfty → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ x, (A x).det ≠ 0) : ∃ X : FramedPoints n, X.points = S ∧ ∀ x, X.frame x = A x :=
  ⟨⟨S, fun x => A x, fun x => Matrix.linearIndependent_rows_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (hA x).isUnit)⟩, rfl, fun _ => rfl⟩

/-- Value. A framing of rank zero is no structure. -/
theorem eq_of_points_eq {X Y : FramedPoints 0} (h : X.points = Y.points) : X = Y := by
  obtain ⟨S, f, hf⟩ := X
  obtain ⟨T, g, hg⟩ := Y
  obtain rfl : S = T := h
  obtain rfl : f = g := Subsingleton.elim _ _
  rfl

/-- Link. Every framed manifold of rank two is one of the library's. -/
theorem exists_cobordismLow (X : FramedPoints 2) : ∃ (Y : CobordismLow.FramedPoints)
    (e : X.points ≃ Y.carrier), ∀ x i, Y.frame (e x) i = (X.frame x i 0, X.frame x i 1) := by
  classical
  have h1 : (lp.single 2 0 1 : CobordismLow.Ambient) ≠ 0 := fun h => by
    simpa using congrArg (fun v : CobordismLow.Ambient => v 0) h
  have := Infinite.of_injective _ (smul_left_injective ℝ h1)
  obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq CobordismLow.Ambient X.points.card
  let e := Finset.equivOfCardEq hT.symm
  refine ⟨⟨T, fun y i => if h : y ∈ T then
    (X.frame (e.symm ⟨y, h⟩) i 0, X.frame (e.symm ⟨y, h⟩) i 1) else 0, fun y hy => ?_,
    fun y hy => funext fun i => dif_neg hy⟩, e, fun x i => ?_⟩
  · simp only [hy, dite_true]
    exact (X.linearIndependent _).map' (LinearEquiv.finTwoArrow ℝ ℝ).toLinearMap
      (LinearEquiv.finTwoArrow ℝ ℝ).ker
  · simp

/-- Link. Each of the library's framed manifolds is one of rank two. -/
theorem exists_framedPoints (Y : CobordismLow.FramedPoints) : ∃ (X : FramedPoints 2)
    (e : X.points ≃ Y.carrier), ∀ x i, Y.frame (e x) i = (X.frame x i 0, X.frame x i 1) := by
  have : Infinite RealInfty :=
    Infinite.of_injective _ (Finsupp.single_left_injective (α := ℕ) (one_ne_zero (α := ℝ)))
  obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq RealInfty Y.carrier.card
  let e := Finset.equivOfCardEq hT
  refine ⟨⟨T, fun x i => ![(Y.frame (e x) i).1, (Y.frame (e x) i).2], fun x => ?_⟩, e,
    fun x i => ?_⟩
  · exact (Y.linearIndependent _ (e x).2).map' (LinearEquiv.finTwoArrow ℝ ℝ).symm.toLinearMap
      (LinearEquiv.finTwoArrow ℝ ℝ).symm.ker
  · simp

end Published3.FramedPointsSanity
