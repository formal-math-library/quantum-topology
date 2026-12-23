import Canon.Lemmas.TangleGeneral.OrthogonalLift
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentFields
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimesAsCoordinates
import Canon.TangleGeneral.Continuous.Proofs.Follow

/-!
# The frame of a path of planes

A path of `k`-planes of `ℝ^k × ℝ^n` which ends at the base plane carries the last `n` basis
vectors back to an orthonormal basis of the complement of its first plane.  Read in `ℝ^∞ × ℝ^n`,
with the first `k` coordinates among the heights, this is a frame of the tangent space when the
path is admissible for it, continuous in the path.

## Main definitions

* `TangleGeneral.FramedFunctions.pathFrame`: the frame of a path.

## Main results

* `TangleGeneral.FramedFunctions.continuous_pathFrame`: it is continuous in the path.
* `TangleGeneral.FramedFunctions.isAdmissible_pathFrame`: it frames the tangent space of an
  admissible path.
* `TangleGeneral.FramedFunctions.pathFrame_fst_eq_zero`: it has no heights from `k` on.
-/

open Canon.Bordism HigherTangle Set
open TangleGeneral.Continuous (PlanePath IsPlanePath toEuclid ofEuclid toEuclid_ofEuclid)
open scoped unitInterval RealInnerProductSpace

noncomputable section

namespace TangleGeneral.FramedFunctions

variable {k n : ℕ}

/-- The standard basis of the coordinates, indexed by the times. -/
def timeBasis (d : ℕ) : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin 0 ⊕ Fin d)) :=
  (EuclideanSpace.basisFun (Fin 0 ⊕ Fin d) ℝ).reindex (Equiv.emptySum (Fin 0) (Fin d))

/-- The coordinates of the standard basis. -/
theorem timeBasis_apply {d : ℕ} (i j : Fin d) :
    timeBasis d i (Sum.inr j) = if j = i then 1 else 0 := by
  simp [timeBasis]

/-- The lift of the last basis vectors along a path to its start. -/
def liftedFrame (γ : PlanePath k n) (j : Fin n) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) :=
  orthLift (fun t ↦ (γ t).1) (timeBasis (k + n)) 0 (timeBasis (k + n) (Fin.natAdd k j))

/-- **The frame of a path of planes**, in coordinates with the times last. -/
def pathFrame (γ : PlanePath k n) (j : Fin n) : Canon.Bordism.Ambient n :=
  prependTimesEquiv k n (ofEuclid (k + n) (liftedFrame γ j))

/-- The projections of a path are continuous in the time. -/
theorem continuous_pathProj (γ : PlanePath k n) : Continuous fun t : I ↦ (γ t).1 :=
  continuous_subtype_val.comp γ.continuous

/-- The lift to the start of a vector is continuous in a parameter of the path. -/
theorem continuous_orthLift_start {X : Type} [TopologicalSpace X] {d : ℕ}
    (Γ : X → I → EuclideanSpace ℝ (Fin 0 ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin d))
    (hΓ : Continuous ↿Γ) (hP : ∀ x t, IsStarProjection (Γ x t))
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin d)) :
    Continuous fun x ↦ orthLift (Γ x) (timeBasis d) 0 v :=
  (Continuous.comp (g := fun p : X × I ↦ orthLift (Γ p.1) (timeBasis d) p.2)
    (f := fun x : X ↦ ((x, (0 : I)) : X × I)) (continuous_orthLift (timeBasis d) hΓ hP)
    (continuous_id.prodMk continuous_const)).clm_apply continuous_const

/-- The projections of a path are continuous in the path and the time. -/
theorem continuous_evalProj : Continuous fun p : PlanePath k n × I ↦ (p.1 p.2).1 :=
  Continuous.comp (g := Subtype.val) continuous_subtype_val continuous_eval

/-- **The frame is continuous in the path.** -/
theorem continuous_pathFrame : Continuous (pathFrame (k := k) (n := n)) :=
  continuous_pi fun j ↦ (prependTimesEquiv k n).continuous.comp
    ((ofEuclid (k + n)).continuous.comp
      (continuous_orthLift_start (fun (γ : PlanePath k n) t ↦ (γ t).1) continuous_evalProj
        (fun γ t ↦ (γ t).2.1) (timeBasis (k + n) (Fin.natAdd k j))))

/-- The frame has no heights from `k` on. -/
theorem pathFrame_fst_eq_zero (γ : PlanePath k n) (j : Fin n) {i : ℕ} (hi : k ≤ i) :
    (pathFrame γ j).1 i = 0 := by
  rw [pathFrame, prependTimesEquiv_fst, dif_neg (by omega)]
  simp [ofEuclid, inclLinear]

section Admissible

variable {γ : PlanePath k n} (hγ : (γ 1).toSubmodule = basePlane 0 k n)
include hγ

/-- The last plane fixes the first basis vectors and kills the last. -/
theorem apply_timeBasis (i : Fin (k + n)) :
    ((i : ℕ) < k → (γ 1).1 (timeBasis (k + n) i) = timeBasis (k + n) i) ∧
      (k ≤ (i : ℕ) → (γ 1).1 (timeBasis (k + n) i) = 0) := by
  obtain ⟨K, hK, hP⟩ := isStarProjection_iff_eq_starProjection.1 (γ 1).2.1
  obtain rfl : K = basePlane 0 k n := by
    rw [← hγ, RealGrassmannian.toSubmodule, hP, Submodule.range_starProjection]
  rw [hP]
  refine ⟨fun h ↦ Submodule.starProjection_eq_self_iff.2 fun j ↦ ?_,
    fun h ↦ (Submodule.starProjection_apply_eq_zero_iff _).2 ?_⟩
  · rw [timeBasis_apply, if_neg (Fin.ne_of_val_ne (by simp only [Fin.val_natAdd]; omega))]
  · rw [Submodule.mem_orthogonal]
    intro u hu
    simp only [PiLp.inner_apply, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty,
      zero_add, RCLike.inner_apply, conj_trivial, timeBasis_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    obtain ⟨j, rfl⟩ : ∃ j : Fin n, Fin.natAdd k j = i :=
      ⟨⟨i - k, by omega⟩, Fin.ext (by simp only [Fin.val_natAdd]; omega)⟩
    exact hu j

omit hγ in
/-- The lifted vectors are orthonormal. -/
theorem orthonormal_liftedFrame : Orthonormal ℝ (liftedFrame γ) := by
  have ho := (timeBasis (k + n)).orthonormal.comp (Fin.natAdd k) (Fin.natAdd_injective n k)
  rw [orthonormal_iff_ite] at ho ⊢
  exact fun a b ↦ (inner_orthLift _ (continuous_pathProj γ) (fun t ↦ (γ t).2.1) 0 _ _).trans
    (ho a b)

/-- The first plane kills the lifted vectors. -/
theorem start_apply_liftedFrame (j : Fin n) : (γ 0).1 (liftedFrame γ j) = 0 := by
  have hb : ∀ i, (γ 1).1 (timeBasis (k + n) i) = timeBasis (k + n) i ∨
      (γ 1).1 (timeBasis (k + n) i) = 0 := fun i ↦
    (lt_or_ge (i : ℕ) k).imp (apply_timeBasis hγ i).1 (apply_timeBasis hγ i).2
  refine (DFunLike.congr_fun (orthLift_comp (timeBasis (k + n)) (continuous_pathProj γ)
    (fun t ↦ (γ t).2.1) hb 0) _).symm.trans ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [(apply_timeBasis hγ _).2 (by simp), map_zero]

/-- The frame lies in a tangent space without heights for which the path is admissible. -/
theorem pathFrame_mem {W : Submodule ℝ (Canon.Bordism.Ambient (k + n))} (h : IsPlanePath W γ)
    (h0 : ∀ w ∈ W, w.1 = 0) (j : Fin n) :
    pathFrame γ j ∈ W.map (prependTimesEquiv k n).toLinearMap := by
  obtain ⟨w, hw, he⟩ := h.start_apply_eq_zero.1 (start_apply_liftedFrame hγ j)
  refine ⟨w, hw, ?_⟩
  have hwe : ofEuclid (k + n) (toEuclid (k + n) w) = w := by
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · simp [ofEuclid, inclLinear, h0 w hw]
    · simp [ofEuclid, toEuclid, inclLinear, projLinear]
  change prependTimesEquiv k n w = _
  rw [pathFrame, ← he]
  exact congrArg _ hwe.symm

/-- **The frame of an admissible path frames the tangent space.** -/
theorem isAdmissible_pathFrame {W : Submodule ℝ (Canon.Bordism.Ambient (k + n))}
    (h : IsPlanePath W γ) (h0 : ∀ w ∈ W, w.1 = 0) :
    (frameType n n).IsAdmissible (W.map (prependTimesEquiv k n).toLinearMap) (pathFrame γ) := by
  refine ⟨?_, pathFrame_mem hγ h h0⟩
  have hinj : Function.Injective fun v ↦ prependTimesEquiv k n (ofEuclid (k + n) v) :=
    (prependTimesEquiv k n).injective.comp
      (Function.LeftInverse.injective fun v ↦ toEuclid_ofEuclid v)
  exact (orthonormal_liftedFrame (γ := γ)).linearIndependent.map'
    ((prependTimesEquiv k n).toContinuousLinearMap.comp (ofEuclid (k + n))).toLinearMap
    (LinearMap.ker_eq_bot.2 hinj)

end Admissible

end TangleGeneral.FramedFunctions
