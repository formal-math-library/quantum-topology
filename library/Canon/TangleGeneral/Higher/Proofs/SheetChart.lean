import Canon.Lemmas.TangleGeneral.PlanePush
import Canon.Lemmas.Tangle.Higher.Point
import Canon.Lemmas.Bordism.Higher.Parametrization
import Canon.Lemmas.Tangle.Higher.FramedCircle
import Canon.Tangle.Higher.Tang

/-!
# Coordinates and normal planes for families of sheets

The Euclidean vector with given box coordinates, the planes orthogonal to the images of injective
linear maps of `ℝ^n` by which families of sheets are framed, and the chart of the parameters of a
sheet and of the extended simplex by which they are parametrised.

## Main definitions

* `TangleGeneral.Higher.euclidVectorL`: vectors from box coordinates.
* `TangleGeneral.Higher.normalPlaneOf L`: the plane orthogonal to the image of `L`.
* `TangleGeneral.Higher.Sheet.sheetChartL`: the linear part of the chart.
-/

open Set Function HigherBord HigherTangle Module

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- The Euclidean vector with given box coordinates, linearly. -/
def euclidVectorL (d : ℕ) : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 (Sum.elim Fin.elim0 w)
      map_add' := fun v w ↦ by ext (i | i) <;> [exact i.elim0; rfl]
      map_smul' := fun c v ↦ by ext (i | i) <;> [exact i.elim0; rfl] }

/-- Its box coordinates. -/
@[simp]
theorem euclidVectorL_inr {d : ℕ} (w : Fin d → ℝ) (i : Fin d) :
    euclidVectorL d w (Sum.inr i) = w i :=
  rfl

/-- A vector is given by its box coordinates. -/
theorem euclidVectorL_eq {d : ℕ} (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin d)) :
    euclidVectorL d (fun i ↦ v (Sum.inr i)) = v := by
  ext (i | i)
  · exact i.elim0
  · rfl

/-- The vectors are as distinct as their coordinates. -/
theorem euclidVectorL_injective (d : ℕ) : Injective (euclidVectorL d) := fun v w h ↦
  funext fun i ↦ by simpa using congrArg (fun u ↦ u (Sum.inr i)) h

/-- The last `n` coordinates of a vector. -/
def timesPart (k n : ℕ) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ EuclideanSpace.proj (Sum.inr (Fin.natAdd k j))

/-- The base plane as a point of the Grassmannian. -/
def baseGrass (k n : ℕ) :
    RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) :=
  ⟨(basePlane 0 k n).starProjection, isStarProjection_starProjection, by
    rw [Submodule.range_starProjection, finrank_basePlane]⟩

/-- Its subspace. -/
theorem toSubmodule_baseGrass : (baseGrass k n).toSubmodule = basePlane 0 k n :=
  Submodule.range_starProjection _

/-- The orthogonal complement of the base plane: the vectors without coordinates of space. -/
theorem mem_orthogonal_basePlane {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))} :
    v ∈ (basePlane 0 k n)ᗮ ↔ ∀ i : Fin k, v (Sum.inr (Fin.castAdd n i)) = 0 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ (Submodule.mem_orthogonal _ _).2 fun w hw ↦ ?_⟩
  · have hm : EuclideanSpace.single (Sum.inr (Fin.castAdd n i)) (1 : ℝ) ∈ basePlane 0 k n :=
      fun j ↦ by
        have : Fin.natAdd k j ≠ Fin.castAdd n i := Fin.ne_of_val_ne (by simp; omega)
        simp [this]
    simpa [EuclideanSpace.inner_single_left] using (Submodule.mem_orthogonal _ _).1 h _ hm
  · rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rcases x with i | i
    · exact i.elim0
    · induction i using Fin.addCases with
      | left i => simp [h i]
      | right j => simp [hw j]

/-- A vector killed by the projection to the base plane is given by its last coordinates. -/
theorem eq_zero_of_timesPart {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))}
    (hv : (baseGrass k n).1 v = 0) (h : timesPart k n v = 0) : v = 0 := by
  have hv' := mem_orthogonal_basePlane.1 ((Submodule.starProjection_apply_eq_zero_iff _).1 hv)
  ext (i | i)
  · exact i.elim0
  · induction i using Fin.addCases with
    | left i => exact hv' i
    | right j => exact congrFun h j

/-- The linear map pushing the base plane to the normal plane of an image. -/
def pushMap (L : (Fin n → ℝ) →L[ℝ] Fin (k + n) → ℝ) :
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) :=
  (euclidVectorL (k + n)).comp (L.comp (timesPart k n))

/-- It is injective on the vectors orthogonal to the base plane. -/
theorem pushMap_injective {L : (Fin n → ℝ) →L[ℝ] Fin (k + n) → ℝ} (hL : Injective L)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) (hv : (baseGrass k n).1 v = 0)
    (h : pushMap L v = 0) : v = 0 := by
  refine eq_zero_of_timesPart hv (hL ?_)
  rw [map_zero]
  exact euclidVectorL_injective _ (h.trans (map_zero _).symm)

/-- The plane orthogonal to the image of an injective linear map of `ℝ^n`. -/
def normalPlaneOf {L : (Fin n → ℝ) →L[ℝ] Fin (k + n) → ℝ} (hL : Injective L) :
    RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) :=
  pushPlane (pushMap L) (baseGrass k n) (pushMap_injective hL)

/-- Its subspace. -/
theorem toSubmodule_normalPlaneOf {L : (Fin n → ℝ) →L[ℝ] Fin (k + n) → ℝ} (hL : Injective L) :
    (normalPlaneOf hL).toSubmodule =
      (LinearMap.range ((euclidVectorL (k + n)).comp L).toLinearMap)ᗮ := by
  rw [normalPlaneOf, toSubmodule_pushPlane, toSubmodule_baseGrass]
  congr 1
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, -, rfl⟩
    exact ⟨timesPart k n v, rfl⟩
  · rintro _ ⟨w, rfl⟩
    refine ⟨euclidVectorL (k + n) (Fin.append 0 w), mem_orthogonal_basePlane.2 fun i ↦ by simp, ?_⟩
    show euclidVectorL (k + n) (L _) = euclidVectorL (k + n) (L w)
    congr 2
    funext j
    simp [timesPart]

/-- It depends on the map alone. -/
theorem normalPlaneOf_congr {L L' : (Fin n → ℝ) →L[ℝ] Fin (k + n) → ℝ} {hL : Injective L}
    {hL' : Injective L'} (h : L = L') : normalPlaneOf hL = normalPlaneOf hL' := by
  subst h
  rfl

/-- It moves continuously with the map. -/
theorem continuous_normalPlaneOf {Z : Type*} [TopologicalSpace Z]
    {f : Z → (Fin n → ℝ) →L[ℝ] Fin (k + n) → ℝ} (hf : Continuous f) (hi : ∀ z, Injective (f z)) :
    Continuous fun z ↦ normalPlaneOf (hi z) :=
  continuous_pushPlane (L := fun z ↦ pushMap (f z)) (P := fun _ ↦ baseGrass k n)
    (continuous_const.clm_comp (hf.clm_comp continuous_const)) continuous_const
    fun z ↦ pushMap_injective (hi z)

namespace Sheet

/-- The linear part of the chart of the parameters of a sheet and of the simplex. -/
def sheetChartL (n l : ℕ) : (Fin (n + l) → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin (l + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ (fun i ↦ a (Fin.castAdd l i),
        Fin.cons (-∑ i, a (Fin.natAdd n i)) fun i ↦ a (Fin.natAdd n i))
      map_add' := fun a b ↦ Prod.ext rfl (funext fun i ↦ by
        cases i using Fin.cases with
        | zero => simp [Finset.sum_add_distrib]; ring
        | succ i => simp)
      map_smul' := fun c a ↦ Prod.ext rfl (funext fun i ↦ by
        cases i using Fin.cases with
        | zero => simp [Finset.mul_sum]
        | succ i => simp) }

/-- The chart at the coordinates of a point. -/
theorem chart_append (τ : Fin n → ℝ) (s : ExtSimplex l) :
    ((0, Pi.single 0 1) + sheetChartL n l (Fin.append τ fun i ↦ s.1 i.succ)) = (τ, s.1) := by
  refine Prod.ext (funext fun i ↦ by simp [sheetChartL]) (funext fun i ↦ ?_)
  cases i using Fin.cases with
  | zero =>
    have h := s.2
    rw [Fin.sum_univ_succ] at h
    simp [sheetChartL]
    linarith
  | succ i => simp [sheetChartL]

/-- The values of the chart lie over the extended simplex. -/
theorem sum_chart (a : Fin (n + l) → ℝ) :
    ∑ i, ((0, Pi.single 0 1) + sheetChartL n l a : (Fin n → ℝ) × (Fin (l + 1) → ℝ)).2 i = 1 := by
  simp [sheetChartL, Fin.sum_univ_succ, Finset.sum_add_distrib]

/-- The last coordinates of the chart are a direction of the simplex. -/
theorem snd_sheetChartL_mem (δ : Fin (n + l) → ℝ) :
    (sheetChartL n l δ).2 ∈ simplexDirection l := by
  rw [mem_simplexDirection]
  simp [sheetChartL, Fin.sum_univ_succ]

/-- A direction of the simplex is that of a vector of the chart. -/
theorem sheetChartL_append {w : Fin (l + 1) → ℝ} (hw : w ∈ simplexDirection l) (v : Fin n → ℝ) :
    sheetChartL n l (Fin.append v fun i ↦ w i.succ) = (v, w) := by
  rw [mem_simplexDirection, Fin.sum_univ_succ] at hw
  refine Prod.ext (funext fun i ↦ by simp [sheetChartL]) (funext fun i ↦ ?_)
  cases i using Fin.cases with
  | zero => simp [sheetChartL]; linarith
  | succ i => simp [sheetChartL]

end Sheet

end TangleGeneral.Higher
