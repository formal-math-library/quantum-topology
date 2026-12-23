import Canon.TangleGeneral.Generation.Proofs.CurveFamily
import Canon.TangleGeneral.Generation.Proofs.Turn
import Canon.TangleGeneral.Slices.Proofs.Setting

/-!
# The labels at the two ends of a minimum

A minimum with the turn `γ` has two vertical ends, one on the side of the start of `γ` and one on
the other.  Its framing at an end turns the velocity, upwards on the first side and downwards on
the second, to the start of `γ` and then follows `γ`.  These are labels of slices in the last
time: the two ends are the suspension of two points with these labels.

## Main definitions

* `TangleGeneral.DimensionOne.endLine`: the turning vectors at an end.
* `TangleGeneral.DimensionOne.endLabel`: the labels of the ends, continuous in the turn.
-/

open HigherTangle HigherBord Metric unitInterval
open TangleGeneral.Generation (Turn upward toSubmodule_orthHyperplane_upward)
open TangleGeneral.Generation.Curve (normalPlane toSubmodule_normalPlane continuous_normalPlane)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ}

/-- The upward vector for the end on the side of the start, the downward one for the other. -/
def endSign (b : Bool) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) :=
  if b then (upward 0 k).1 else -(upward 0 k).1

/-- The turning vectors at an end: from the vertical velocity to the start of the turn, then along
the turn. -/
def endLine (q : (Turn 0 k × Bool) × I) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) :=
  if (q.2 : ℝ) ≤ 1 / 2 then
    (1 - 2 * (q.2 : ℝ)) • endSign q.1.2 + (2 * (q.2 : ℝ)) • (q.1.1.1 0).1
  else (q.1.1.1 (Set.projIcc 0 1 zero_le_one (2 * (q.2 : ℝ) - 1))).1

/-- The turning vectors at an end are continuous. -/
theorem continuous_endLine : Continuous (endLine (k := k)) := by
  have ht : Continuous fun q : (Turn 0 k × Bool) × I ↦ (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hγ : Continuous fun q : (Turn 0 k × Bool) × I ↦ q.1.1.1 :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  refine Continuous.if_le
    (((continuous_const.sub (continuous_const.mul ht)).smul
      ((continuous_of_discreteTopology (f := endSign (k := k))).comp
        (continuous_snd.comp continuous_fst))).add
      ((continuous_const.mul ht).smul
        (continuous_subtype_val.comp (hγ.eval continuous_const))))
    (continuous_subtype_val.comp (hγ.eval (continuous_projIcc.comp
      ((continuous_const.mul ht).sub continuous_const)))) ht continuous_const fun q hq ↦ ?_
  change (1 - 2 * (q.2 : ℝ)) • endSign q.1.2 + (2 * (q.2 : ℝ)) • (q.1.1.1 0).1 =
    (q.1.1.1 (Set.projIcc 0 1 zero_le_one (2 * (q.2 : ℝ) - 1))).1
  rw [hq]
  norm_num

/-- The turning vectors at an end do not vanish. -/
theorem endLine_ne_zero (q : (Turn 0 k × Bool) × I) : endLine q ≠ 0 := by
  unfold endLine
  split_ifs with ht
  · intro e
    have h := congrArg
      (fun v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) ↦ v (Sum.inr (Fin.last k))) e
    have hs : endSign (k := k) q.1.2 (Sum.inr (Fin.last k)) ≠ 0 := by
      cases q.1.2 <;> simp [endSign, upward]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q.1.1.2.1, mul_zero, add_zero,
      PiLp.zero_apply, mul_eq_zero, hs, or_false] at h
    rw [h, show 2 * (q.2 : ℝ) = 1 by linarith, zero_smul, one_smul, zero_add] at e
    exact ne_of_mem_sphere (q.1.1.1 0).2 one_ne_zero e
  · exact ne_of_mem_sphere (q.1.1.1 _).2 one_ne_zero

/-- The turning vector starts vertical. -/
theorem endLine_zero (p : Turn 0 k × Bool) : endLine (p, 0) = endSign p.2 := by
  simp [endLine]

/-- The turning vector ends upward. -/
theorem endLine_one (p : Turn 0 k × Bool) : endLine (p, 1) = (upward 0 k).1 := by
  have h : ¬((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
  refine (if_neg h).trans ?_
  norm_num [p.1.2.2]

/-- The hyperplanes of the turning vectors at an end. -/
def endPlanes : C((Turn 0 k × Bool) × I,
    RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)))) :=
  ⟨fun q ↦ normalPlane (endLine_ne_zero q),
    continuous_normalPlane continuous_endLine endLine_ne_zero⟩

/-- The hyperplane orthogonal to a vertical vector is the base plane. -/
theorem normalPlane_eq_basePoint {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))} (hv : v ≠ 0)
    (h : v = (upward 0 k).1 ∨ v = -(upward 0 k).1) : normalPlane hv = basePoint 0 k 1 := by
  have hs : (ℝ ∙ v) = ℝ ∙ (upward 0 k).1 := by
    rcases h with rfl | rfl
    · rfl
    · rw [← Set.neg_singleton, Submodule.span_neg]
  refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff (normalPlane hv).2.1
    (basePoint 0 k 1).2.1).2 ?_)
  change (normalPlane hv).toSubmodule = (basePlane 0 k 1).starProjection.range
  rw [Submodule.range_starProjection, toSubmodule_normalPlane, hs,
    ← toSubmodule_orthHyperplane_upward, toSubmodule_orthHyperplane]

/-- **The label of an end of a minimum**: the base plane of the space of the slice with the path
of hyperplanes of the turning vectors. -/
def endLabel : C(Turn 0 k × Bool, Slices.SlicedLabel 0 k 0) where
  toFun p := ⟨(basePoint 0 k 0, endPlanes.curry p), by
      refine (normalPlane_eq_basePoint (endLine_ne_zero (p, 0)) ?_).trans
        Slices.includePlane_basePoint.symm
      rw [endLine_zero]
      cases p.2 <;> simp [endSign],
    normalPlane_eq_basePoint (endLine_ne_zero (p, 1)) (Or.inl (endLine_one p))⟩
  continuous_toFun :=
    ((continuous_const (y := basePoint 0 k 0)).prodMk endPlanes.curry.continuous).subtype_mk _

/-- The path of a label of an end. -/
theorem endLabel_path (p : Turn 0 k × Bool) (t : I) :
    (endLabel p).1.2 t = normalPlane (endLine_ne_zero (p, t)) :=
  rfl

end TangleGeneral.DimensionOne
