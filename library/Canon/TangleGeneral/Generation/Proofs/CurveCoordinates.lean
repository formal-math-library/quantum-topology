import Canon.Lemmas.Bordism.Higher.Parametrization
import Canon.Lemmas.Tangle.Higher.FramedCircle
import Canon.Lemmas.TangleGeneral.PlaneTopology
import Canon.Tangle.Higher.Tang

/-!
# Coordinates for families of curves

The Euclidean vector with given box coordinates, affine coordinates on the extended simplex for
the charts of families of curves, and the hyperplanes orthogonal to nonzero vectors by which
such families are framed.

## Main definitions

* `TangleGeneral.Generation.boxVector`, `boxVectorL`: vectors from box coordinates.
* `TangleGeneral.Generation.Curve.affineChart`: the coordinates of the simplex.
* `TangleGeneral.Generation.Curve.normalPlane`: the orthogonal hyperplane.
* `TangleGeneral.Generation.OpenCurve.simplexPoint`: the point with given last coordinates.
-/

open Set Function HigherBord HigherTangle Module
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ}

/-- The Euclidean vector with given box coordinates. -/
def boxVector (w : Fin (k + 1) → ℝ) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) :=
  WithLp.toLp 2 (Sum.elim Fin.elim0 w)

/-- The box coordinates of a vector. -/
theorem boxVector_inr (w : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    boxVector w (Sum.inr i) = w i :=
  rfl

/-- A vector is given by its box coordinates. -/
theorem boxVector_eq (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) :
    boxVector (fun i ↦ v (Sum.inr i)) = v := by
  ext (i | i)
  · exact i.elim0
  · rfl

/-- The inclusion of the box coordinates as a linear map. -/
def boxVectorL (k : ℕ) : (Fin (k + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := boxVector
      map_add' := fun v w ↦ by ext (i | i) <;> [exact i.elim0; rfl]
      map_smul' := fun c v ↦ by ext (i | i) <;> [exact i.elim0; rfl] }

/-- Its value. -/
@[simp]
theorem boxVectorL_apply (w : Fin (k + 1) → ℝ) : boxVectorL k w = boxVector w :=
  rfl

namespace Curve

/-- The vertices of the simplex coordinates: the missing coordinate makes the sum one. -/
def affineChart (σ : Fin l → ℝ) : Fin (l + 1) → ℝ :=
  Fin.cons (1 - ∑ i, σ i) σ

/-- They lie on the extended simplex. -/
theorem sum_affineChart (σ : Fin l → ℝ) : ∑ i, affineChart σ i = 1 := by
  simp [affineChart, Fin.sum_univ_succ]

/-- The chart of a point of the extended simplex. -/
theorem affineChart_succ (s : ExtSimplex l) : affineChart (fun i ↦ s.1 i.succ) = s.1 := by
  funext i
  cases i using Fin.cases with
  | zero =>
    have h := s.2
    rw [Fin.sum_univ_succ] at h
    simp only [affineChart, Fin.cons_zero]
    linarith
  | succ i => rfl

/-- The hyperplane orthogonal to a nonzero vector. -/
def normalPlane {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))} (hv : v ≠ 0) :
    RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) :=
  ⟨(ℝ ∙ v)ᗮ.starProjection, isStarProjection_starProjection, by
    rw [Submodule.range_starProjection, zero_add]
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) = k + 1) := ⟨by simp⟩
    exact Submodule.finrank_orthogonal_span_singleton hv⟩

/-- Its subspace. -/
theorem toSubmodule_normalPlane {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))} (hv : v ≠ 0) :
    (normalPlane hv).toSubmodule = (ℝ ∙ v)ᗮ :=
  Submodule.range_starProjection _

/-- It depends on the vector alone. -/
theorem normalPlane_congr {v w : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))} {hv : v ≠ 0}
    {hw : w ≠ 0} (h : v = w) : normalPlane hv = normalPlane hw := by
  subst h
  rfl

/-- It moves continuously with the vector. -/
theorem continuous_normalPlane {Z : Type*} [TopologicalSpace Z]
    {f : Z → EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))} (hf : Continuous f) (h0 : ∀ z, f z ≠ 0) :
    Continuous fun z ↦ normalPlane (h0 z) :=
  Continuous.subtype_mk (((continuous_const (y :=
    (1 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))))).sub
      (continuous_spanProj hf h0)).congr fun z ↦ by
    change 1 - spanProj (f z) = _
    rw [spanProj_eq, Submodule.starProjection_orthogonal']) _

end Curve

namespace OpenCurve

/-- The point of the extended simplex with the last coordinates of a vector. -/
def simplexPoint (w : Fin (l + 1) → ℝ) : ExtSimplex l :=
  ⟨Curve.affineChart fun i ↦ w i.succ, Curve.sum_affineChart _⟩

/-- A point of the extended simplex is that with its last coordinates. -/
theorem simplexPoint_val (s : ExtSimplex l) : simplexPoint s.1 = s :=
  Subtype.ext (Curve.affineChart_succ s)

/-- It moves continuously. -/
theorem continuous_simplexPoint : Continuous (simplexPoint (l := l)) := by
  refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
  cases i using Fin.cases with
  | zero => simp only [Curve.affineChart, Fin.cons_zero]; fun_prop
  | succ i => simp only [Curve.affineChart, Fin.cons_succ]; fun_prop

/-- It moves smoothly. -/
theorem contDiff_simplexPoint_val :
    ContDiff ℝ ∞ fun w : Fin (l + 1) → ℝ ↦ (simplexPoint w).1 := by
  refine contDiff_pi.2 fun i ↦ ?_
  cases i using Fin.cases with
  | zero => simp only [simplexPoint, Curve.affineChart, Fin.cons_zero]; fun_prop
  | succ i => simp only [simplexPoint, Curve.affineChart, Fin.cons_succ]; fun_prop

end OpenCurve

end TangleGeneral.Generation
