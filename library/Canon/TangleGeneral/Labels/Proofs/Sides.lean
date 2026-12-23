import Canon.TangleGeneral.Labels.Proofs.StartRetraction
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Ball.Action

/-!
# The two sides of a pole on the sphere

The unit sphere is covered by the complements of the two poles `v` and `-v`. Each of them deforms
into the opposite pole, and their intersection deforms along the meridians into the equator. So
the paths to `e` starting off `-v` are those starting at `v` up to homotopy, those starting off both
poles are those starting on the equator.

## Main definitions

* `TangleGeneral.Sides.offPole v`, `TangleGeneral.Sides.equator v`.

## Main results

* `TangleGeneral.Sides.isWeakEquivalence_pole`: the paths starting at a pole.
* `TangleGeneral.Sides.isWeakEquivalence_equator`: the paths starting on the equator.
-/

open CategoryTheory HigherCat CobordismLow Metric unitInterval
open scoped RealInnerProductSpace

noncomputable section

namespace TangleGeneral.Sides

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {B : Set (sphere (0 : V) 1)}

/-- The segment from a point of the sphere to `q`, pushed back to the sphere. -/
def segmentTrack (q : C(B, V))
    (h : ∀ (t : I) (x : B), (1 - (t : ℝ)) • (x.1 : V) + (t : ℝ) • q x ≠ 0) :
    PathsTo.StartTrack B :=
  ⟨⟨fun w => ⟨‖(1 - (w.1 : ℝ)) • (w.2.1 : V) + (w.1 : ℝ) • q w.2‖⁻¹ •
      ((1 - (w.1 : ℝ)) • (w.2.1 : V) + (w.1 : ℝ) • q w.2),
        mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (h w.1 w.2))⟩, by
    have hc : Continuous fun w : I × B => (1 - (w.1 : ℝ)) • (w.2.1 : V) + (w.1 : ℝ) • q w.2 := by
      fun_prop
    exact ((hc.norm.inv₀ fun w => norm_ne_zero_iff.2 (h w.1 w.2)).smul hc).subtype_mk _⟩,
    fun x => Subtype.ext (by simp)⟩

/-- The value of the track. -/
theorem segmentTrack_apply (q : C(B, V))
    (h : ∀ (t : I) (x : B), (1 - (t : ℝ)) • (x.1 : V) + (t : ℝ) • q x ≠ 0) (t : I) (x : B) :
    ((segmentTrack q h).1 (t, x) : V) = ‖(1 - (t : ℝ)) • (x.1 : V) + (t : ℝ) • q x‖⁻¹ •
      ((1 - (t : ℝ)) • (x.1 : V) + (t : ℝ) • q x) :=
  rfl

variable (v : sphere (0 : V) 1)

/-- The complement of the pole opposite to `v`. -/
def offPole : Set (sphere (0 : V) 1) := {x | x ≠ -v}

/-- The unit vectors orthogonal to `v`. -/
def equator : Set (sphere (0 : V) 1) := {x | ⟪(v : V), (x : V)⟫ = 0}

omit [InnerProductSpace ℝ V] in
/-- The complement of a pole is open. -/
theorem isOpen_offPole : IsOpen (offPole v) := isOpen_ne

/-- The two complements cover the sphere. -/
theorem offPole_union : offPole v ∪ offPole (-v) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  by_cases h : x = -v
  · refine Or.inr fun hx => ne_neg_of_mem_unit_sphere ℝ v ?_
    rw [neg_neg] at hx
    exact hx.symm.trans h
  · exact Or.inl h

/-- A unit vector off the poles is no multiple of `v`. -/
theorem ne_smul_of_mem {x : sphere (0 : V) 1} (hx : x ∈ offPole v ∩ offPole (-v)) (a : ℝ) :
    (x : V) ≠ a • (v : V) := by
  intro h
  have ha : |a| = 1 := by
    simpa [norm_smul, norm_eq_of_mem_sphere] using (congrArg norm h).symm
  rcases (abs_eq zero_le_one).1 ha with rfl | rfl
  · exact hx.2 (Subtype.ext (by simpa using h))
  · exact hx.1 (Subtype.ext (by simpa using h))

/-- The equator is off both poles. -/
theorem equator_subset : equator v ⊆ offPole v ∩ offPole (-v) := by
  refine fun x hx => ⟨fun h => ?_, fun h => ?_⟩ <;>
    simp [equator, h, norm_eq_of_mem_sphere] at hx

/-- The pole lies off the opposite one. -/
theorem singleton_subset : {v} ⊆ offPole v :=
  Set.singleton_subset_iff.2 (ne_neg_of_mem_unit_sphere ℝ v)

/-- **Paths starting off `-v` are paths starting at `v`** up to weak equivalence. -/
theorem isWeakEquivalence_pole {e : sphere (0 : V) 1} :
    HigherCat.IsWeakEquivalence
      (extSing.map (PathsTo.startsAtIncl (e := e) (singleton_subset v))) := by
  have h : ∀ (t : I) (x : offPole v), (1 - (t : ℝ)) • (x.1 : V) +
      (t : ℝ) • ContinuousMap.const (offPole v) (v : V) x ≠ 0 := by
    intro t x h
    rw [ContinuousMap.const_apply] at h
    have hn := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [t.2.2]),
      Real.norm_of_nonneg t.2.1, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere] at hn
    have ht : (1 - (t : ℝ)) = t := by simpa using hn
    rw [ht, ← smul_add, smul_eq_zero] at h
    exact x.2 (Subtype.ext (eq_neg_of_add_eq_zero_left (h.resolve_left (by linarith))))
  refine PathsTo.isWeakEquivalence_startsAtIncl _
    (segmentTrack (ContinuousMap.const _ (v : V)) h) (fun t x hx => ?_) (fun x => ?_) ?_
  · have h1 := congrArg (fun y : sphere (0 : V) 1 => (y : V)) hx
    simp only [segmentTrack_apply, ContinuousMap.const_apply, coe_neg_sphere] at h1
    have hc : 0 < ‖(1 - (t : ℝ)) • (x.1 : V) + (t : ℝ) • (v : V)‖⁻¹ :=
      inv_pos.2 (norm_pos_iff.2 (h t x))
    generalize ‖(1 - (t : ℝ)) • (x.1 : V) + (t : ℝ) • (v : V)‖⁻¹ = c at hc h1
    have h2 : (c * (1 - (t : ℝ))) • (x.1 : V) = (-(1 + c * t)) • (v : V) := by
      rw [smul_add, smul_smul, smul_smul] at h1
      rw [eq_sub_of_add_eq h1]
      module
    have h3 := congrArg norm h2
    rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
      Real.norm_of_nonneg (mul_nonneg hc.le (by linarith [t.2.2])), norm_neg,
      Real.norm_of_nonneg (by nlinarith [mul_nonneg hc.le t.2.1])] at h3
    rw [h3, neg_smul, ← smul_neg] at h2
    exact x.2 (Subtype.ext (smul_right_injective V (by nlinarith [mul_nonneg hc.le t.2.1]) h2))
  · exact Subtype.ext (by
      rw [segmentTrack_apply, ContinuousMap.const_apply, Set.Icc.coe_one, sub_self, zero_smul,
        zero_add, one_smul, norm_eq_of_mem_sphere, inv_one, one_smul])
  · intro t x hx
    have hxv : x.1 = v := hx
    exact Subtype.ext (by
      rw [segmentTrack_apply, hxv, ContinuousMap.const_apply, ← add_smul, sub_add_cancel,
        one_smul, norm_eq_of_mem_sphere, inv_one, one_smul])

/-- **Paths starting off both poles are paths starting on the equator** up to weak equivalence. -/
theorem isWeakEquivalence_equator {e : sphere (0 : V) 1} :
    HigherCat.IsWeakEquivalence
      (extSing.map (PathsTo.startsAtIncl (e := e) (equator_subset v))) := by
  let q : C(↥(offPole v ∩ offPole (-v)), V) :=
    ⟨fun x => (x.1 : V) - ⟪(v : V), (x.1 : V)⟫ • (v : V), by fun_prop⟩
  have key : ∀ (t : ℝ) (x : ↥(offPole v ∩ offPole (-v))),
      (1 - t) • (x.1 : V) + t • q x = (x.1 : V) - (t * ⟪(v : V), (x.1 : V)⟫) • (v : V) := by
    intro t x
    simp only [q, ContinuousMap.coe_mk, smul_sub, mul_smul, sub_smul, one_smul]
    abel
  have h : ∀ (t : I) (x : ↥(offPole v ∩ offPole (-v))),
      (1 - (t : ℝ)) • (x.1 : V) + (t : ℝ) • q x ≠ 0 := by
    intro t x h
    rw [key, sub_eq_zero] at h
    exact ne_smul_of_mem v x.2 _ h
  have hin : ∀ (t : I) x, ⟪(v : V), ((segmentTrack q h).1 (t, x) : V)⟫ =
      ‖(1 - (t : ℝ)) • (x.1 : V) + (t : ℝ) • q x‖⁻¹ * ((1 - (t : ℝ)) * ⟪(v : V), (x.1 : V)⟫) := by
    intro t x
    rw [segmentTrack_apply, real_inner_smul_right, key, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    ring
  refine PathsTo.isWeakEquivalence_startsAtIncl _ (segmentTrack q h) (fun t x => ?_) (fun x => ?_)
    fun t x hx => ?_
  · have hm : ∀ a : ℝ, ((segmentTrack q h).1 (t, x) : V) ≠ a • (v : V) := by
      intro a ha
      rw [segmentTrack_apply, key, inv_smul_eq_iff₀, smul_smul, sub_eq_iff_eq_add, ← add_smul] at ha
      · exact ne_smul_of_mem v x.2 _ ha
      · rw [← key]
        exact norm_ne_zero_iff.2 (h t x)
    exact ⟨fun h' => hm (-1) (by simp [h']), fun h' => hm 1 (by simp [h'])⟩
  · exact (hin 1 x).trans (by simp)
  · exact (hin t x).trans (by rw [show ⟪(v : V), (x.1 : V)⟫ = 0 from hx]; simp)

end TangleGeneral.Sides
