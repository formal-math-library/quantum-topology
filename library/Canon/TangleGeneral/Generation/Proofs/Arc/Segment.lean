import Canon.TangleGeneral.Generation.Proofs.CurveFamily
import Canon.TangleGeneral.Generation.Proofs.Turn

/-!
# Turning vectors after a segment

A continuous family of paths of unit vectors can wait at its start. Preceded by the segment from
vectors which have in no coordinate the opposite sign, it is a continuous family of paths of unit
vectors from the directions of these vectors with the same ends.

## Main definitions

* `TangleGeneral.Generation.waitPath`: paths which wait at their start.
* `TangleGeneral.Generation.segmentPath`: paths preceded by a segment.

## Main results

* `TangleGeneral.Generation.segmentPath_eq_waitPath`: a segment along one direction is waiting.
-/

open Metric Set Function unitInterval

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {Q : Type*} [TopologicalSpace Q]

/-- The time of a path which waits for the share `a / (1 + a)` of the time. -/
def waitTime (a t : ℝ) : I :=
  projIcc 0 1 zero_le_one ((1 + a) * t - a)

/-- The waiting times are continuous. -/
theorem continuous_waitTime : Continuous fun p : ℝ × ℝ => waitTime p.1 p.2 :=
  continuous_projIcc.comp (((continuous_const.add continuous_fst).mul continuous_snd).sub
    continuous_fst)

/-- Waiting starts at the start. -/
theorem waitTime_zero {a : ℝ} (ha : 0 ≤ a) : waitTime a 0 = 0 :=
  projIcc_of_le_left _ (by linarith)

/-- Waiting ends at the end. -/
theorem waitTime_one (a : ℝ) : waitTime a 1 = 1 :=
  projIcc_of_right_le _ (by linarith)

/-- Without waiting nothing changes. -/
theorem waitTime_of_zero (t : I) : waitTime 0 t = t := by
  simp [waitTime, projIcc_val]

/-- A path which has waited for half of the time is at the start before. -/
theorem waitTime_one_of_le {t : ℝ} (ht : t ≤ 1 / 2) : waitTime 1 t = 0 :=
  projIcc_of_le_left _ (by linarith)

/-- A path which waits. -/
def waitPath {X : Type*} [TopologicalSpace X] (a : C(Q, ℝ)) (L : C(Q × I, X)) : C(Q × I, X) :=
  ⟨fun p => L (p.1, waitTime (a p.1) p.2), L.continuous.comp (continuous_fst.prodMk
    (continuous_waitTime.comp ((a.continuous.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))))⟩

/-- Its values. -/
@[simp]
theorem waitPath_apply {X : Type*} [TopologicalSpace X] (a : C(Q, ℝ)) (L : C(Q × I, X))
    (p : Q × I) : waitPath a L p = L (p.1, waitTime (a p.1) p.2) :=
  rfl

/-- The share of the segment at a time. -/
def segmentShare (t : ℝ) : ℝ :=
  max 0 (1 - 2 * t)

/-- The share is at most one from the time zero. -/
theorem segmentShare_le {t : ℝ} (ht : 0 ≤ t) : segmentShare t ≤ 1 :=
  max_le zero_le_one (by linarith)

variable (w : Q → Fin (k + 1) → ℝ)
  (L : C(Q × I, sphere (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) 1))

/-- The segment followed by the path, before normalisation. -/
def segmentVector (p : Q × I) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) :=
  segmentShare p.2 • boxVector (w p.1) + (1 - segmentShare p.2) •
    (L (p.1, waitTime 1 p.2) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)))

variable {w} (hw0 : ∀ q, w q ≠ 0)
  (hsign : ∀ q i, 0 ≤ w q i *
    (L (q, 0) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i))

include hw0 hsign in
/-- Before normalisation the vectors do not vanish. -/
theorem segmentVector_ne_zero (p : Q × I) : segmentVector w L p ≠ 0 := by
  intro e
  have ha : 0 ≤ segmentShare p.2 := le_max_left _ _
  have ha' := segmentShare_le p.2.2.1
  rcases ha.eq_or_lt with h | h
  · simp only [segmentVector, ← h, zero_smul, zero_add, sub_zero, one_smul] at e
    exact ne_of_mem_sphere (L _).2 one_ne_zero e
  · have ht : (p.2 : ℝ) ≤ 1 / 2 := by
      unfold segmentShare at h
      rcases lt_max_iff.1 h with h' | h' <;> linarith
    rw [segmentVector, waitTime_one_of_le ht] at e
    refine hw0 p.1 (funext fun i => ?_)
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) =>
      w p.1 i * u (Sum.inr i)) e
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, boxVector_inr, PiLp.zero_apply,
      mul_zero] at h1
    have h2 := mul_nonneg (sub_nonneg.2 ha') (hsign p.1 i)
    exact mul_self_eq_zero.1 (le_antisymm (by nlinarith) (mul_self_nonneg _))

/-- **A path preceded by the segment from given vectors to its start**, normalised. -/
def segmentPath (hw : Continuous w) :
    C(Q × I, sphere (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) 1) :=
  ⟨fun p => ⟨‖segmentVector w L p‖⁻¹ • segmentVector w L p, mem_sphere_zero_iff_norm.2
    (norm_smul_inv_norm (𝕜 := ℝ) (segmentVector_ne_zero L hw0 hsign p))⟩, by
    have hs : Continuous fun p : Q × I => segmentShare p.2 :=
      continuous_const.max (continuous_const.sub
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
    have hc : Continuous (segmentVector w L) :=
      (hs.smul ((boxVectorL k).continuous.comp (hw.comp continuous_fst))).add
        ((continuous_const.sub hs).smul (continuous_subtype_val.comp
          (L.continuous.comp (continuous_fst.prodMk (continuous_waitTime.comp
            (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)))))))
    exact ((hc.norm.inv₀ fun p => norm_ne_zero_iff.2
      (segmentVector_ne_zero L hw0 hsign p)).smul hc).subtype_mk _⟩

/-- The values, before the type of the sphere. -/
theorem coe_segmentPath (hw : Continuous w) (p : Q × I) :
    (segmentPath L hw0 hsign hw p : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) =
      ‖segmentVector w L p‖⁻¹ • segmentVector w L p :=
  rfl

/-- It starts in the direction of the vectors. -/
theorem norm_smul_segmentPath_zero (hw : Continuous w) (q : Q) :
    boxVector (w q) = ‖boxVector (w q)‖ •
      (segmentPath L hw0 hsign hw (q, 0) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) := by
  have e : segmentVector w L (q, 0) = boxVector (w q) := by
    simp [segmentVector, segmentShare]
  rw [coe_segmentPath, e, smul_inv_smul₀]
  exact norm_ne_zero_iff.2 (e ▸ segmentVector_ne_zero L hw0 hsign (q, 0))

/-- It ends at the end of the path. -/
theorem segmentPath_one (hw : Continuous w) (q : Q) :
    segmentPath L hw0 hsign hw (q, 1) = L (q, 1) := by
  refine Subtype.ext ?_
  have e : segmentVector w L (q, 1) = L (q, 1) := by
    norm_num [segmentVector, segmentShare, waitTime_one]
  rw [coe_segmentPath, e, norm_eq_of_mem_sphere (L (q, 1)), inv_one, one_smul]

/-- **A segment along the starting direction is waiting.** -/
theorem segmentPath_eq_waitPath (hw : Continuous w) {q : Q} {r : ℝ} (hr : 0 < r)
    (h : boxVector (w q) = r • (L (q, 0) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)))) (t : I) :
    segmentPath L hw0 hsign hw (q, t) = L (q, waitTime 1 t) := by
  refine Subtype.ext ?_
  have ha : 0 ≤ segmentShare t := le_max_left _ _
  obtain ⟨a, hpos, e⟩ : ∃ a : ℝ, 0 < a ∧ segmentVector w L (q, t) =
      a • (L (q, waitTime 1 t) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) := by
    rcases ha.eq_or_lt with h0 | h0
    · exact ⟨1, one_pos, by simp [segmentVector, ← h0]⟩
    · have ht : (t : ℝ) ≤ 1 / 2 := by
        unfold segmentShare at h0
        rcases lt_max_iff.1 h0 with h' | h' <;> linarith
      refine ⟨segmentShare t * r + (1 - segmentShare t), ?_, ?_⟩
      · have := segmentShare_le t.2.1
        nlinarith
      · simp only [segmentVector, waitTime_one_of_le ht, h, smul_smul, ← add_smul]
  rw [coe_segmentPath, e, norm_smul, norm_eq_of_mem_sphere (L _), mul_one,
    Real.norm_of_nonneg hpos.le, inv_smul_smul₀ hpos.ne']

end TangleGeneral.Generation
