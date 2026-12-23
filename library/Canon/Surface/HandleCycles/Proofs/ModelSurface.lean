import Canon.DGGPR.Proofs.StateSpace.Cylinder.JoiningCurves
import Canon.Lemmas.FurtherTheory.HandleCycles.Double
import Canon.Lemmas.FurtherTheory.HandleCycles.Existence

/-!
# The cycles of the handles of the smooth standard surface

The smooth standard surface is the double of a disc with a row of holes.  So the curves across the
holes, the rims and the ovals over the gaps are its cycles of the handles.

## Main results

* `FurtherTheory.HandleCycles.exists_isHandleCycles_arcCurve`
-/

open Set Canon.StandardSurface Canon.HandlebodyProfile Canon.RegularFunction

noncomputable section

namespace FurtherTheory.HandleCycles

variable {g : ℕ}

/-- The profile of the surface as a function of the plane. -/
def planeProfile (g : ℕ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ := profile g !₂[w 0, w 1, 0]

/-- The surface is a double. -/
def modelHomeomorph (g : ℕ) :
    Canon.HandlebodyProfile.Surface g ≃ₜ Surface.doubleSet (planeProfile g) where
  toFun p := ⟨incl p, by
    have h : profile g (incl p) - incl p 2 ^ 2 = 0 := p.2
    exact (sub_eq_zero.1 h).symm.trans (profile_congr rfl rfl)⟩
  invFun q := ⟨q.1, by
    have h : q.1 2 ^ 2 = profile g !₂[q.1 0, q.1 1, 0] := q.2
    exact sub_eq_zero.2 (h.trans (profile_congr (q' := q.1) rfl rfl)).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := isEmbedding_incl.continuous.subtype_mk _
  continuous_invFun := isEmbedding_incl.continuous_iff.2 continuous_subtype_val

/-- The factors over a point of the plane. -/
theorem forall_factor (w : EuclideanSpace ℝ (Fin 2)) (P : ℝ → Prop) :
    (∀ k, P (factor g k !₂[w 0, w 1, 0])) ↔
      P ((3 * (g : ℝ) + 2) ^ 2 - (w 0 ^ 2 + w 1 ^ 2)) ∧
        ∀ k : Fin g, P ((w 0 - holeAbscissa k) ^ 2 + w 1 ^ 2 - 1) :=
  Option.forall

/-- The disc has its holes in a row. -/
theorem isHoleRow_model (g : ℕ) :
    IsHoleRow (3 * (g : ℝ) + 2) 1 fun k : Fin g => holeAbscissa k where
  radius_pos := one_pos
  outer_pos := by positivity
  lt i j hij := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    simp only [holeAbscissa]
    linarith
  inner i := by
    have : (i : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    have := (i : ℕ).cast_nonneg (α := ℝ)
    constructor <;> simp only [holeAbscissa] <;> linarith

/-- The surface is the double of the holed disc. -/
theorem nonneg_planeProfile (g : ℕ) : {w | 0 ≤ planeProfile g w} =
    holedDisc (3 * (g : ℝ) + 2) 1 fun k : Fin g => holeAbscissa k := by
  ext w
  refine Iff.trans ⟨factor_nonneg, profile_nonneg_of_factor_nonneg⟩
    ((forall_factor w (0 ≤ ·)).trans ?_)
  simp only [sub_nonneg, holedDisc, one_pow, mem_ofPred_eq]

/-- The profile vanishes on the circles. -/
theorem planeProfile_eq_zero_iff {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ holedDisc (3 * (g : ℝ) + 2) 1 fun k : Fin g => holeAbscissa k) :
    planeProfile g w = 0 ↔ w 0 ^ 2 + w 1 ^ 2 = (3 * (g : ℝ) + 2) ^ 2 ∨
      ∃ k : Fin g, (w 0 - holeAbscissa k) ^ 2 + w 1 ^ 2 = 1 ^ 2 := by
  have h1 : planeProfile g w = 0 ↔ ¬ 0 < planeProfile g w := by
    rw [not_lt]
    exact ⟨fun h => h.le, fun h => h.antisymm ((nonneg_planeProfile g).ge hw)⟩
  rw [h1, planeProfile, profile_pos_iff, forall_factor w (0 < ·), not_and_or]
  push Not
  refine or_congr ?_ (exists_congr fun k => ?_)
  · have := hw.1
    constructor <;> intro h <;> linarith
  · have := hw.2 k
    constructor <;> intro h <;> linarith

/-- The rim of a hole in coordinates. -/
theorem mem_rimCircle_iff (k : Fin g) {p : Canon.HandlebodyProfile.Surface g} :
    p ∈ rimCircle g k ↔ (incl p 0 - holeAbscissa k) ^ 2 + incl p 1 ^ 2 = 1 ^ 2 := by
  have hk : factor g (holeAt g k) (incl p) =
      (incl p 0 - holeAbscissa k) ^ 2 + incl p 1 ^ 2 - 1 := by
    rw [holeAt, dif_pos k.2]
    rfl
  refine ⟨fun hp => by linarith [hk.symm.trans hp.2], fun hp => ?_⟩
  have h2 : factor g (holeAt g k) (incl p) = 0 := by rw [hk]; linarith
  have h3 : profile g (incl p) - incl p 2 ^ 2 = 0 := p.2
  have h4 : ¬ 0 < profile g (incl p) := fun h => (profile_pos_iff.1 h _).ne' h2
  exact ⟨(pow_eq_zero_iff two_ne_zero).1 (by nlinarith [sq_nonneg (incl p 2)]), h2⟩

/-- The oval over the gap before a hole in coordinates. -/
theorem mem_gapOval_iff {k : Fin g} (hk : (k : ℕ) ≠ 0) {p : Canon.HandlebodyProfile.Surface g} :
    p ∈ gapOval g k ↔
      incl p 1 = 0 ∧ (∀ i < k, holeAbscissa i < incl p 0) ∧ incl p 0 < holeAbscissa k := by
  refine ⟨fun hp => ⟨hp.2, fun i hi => ?_, ?_⟩, fun hp => ⟨⟨?_, fun _ => ?_, fun _ => ?_⟩, hp.1⟩⟩
  · have h2 : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    exact lt_of_le_of_lt (by rw [holeAbscissa]; linarith) (hp.1.2.1 hk)
  · exact (hp.1.2.2 k.2).trans_eq (by rw [holeAbscissa]; ring)
  · rw [hp.1]
    norm_num
  · obtain ⟨l, hl⟩ : ∃ l : Fin g, (l : ℕ) + 1 = k := ⟨⟨k - 1, by omega⟩, by simp; omega⟩
    refine lt_of_eq_of_lt ?_ (hp.2.1 l (Fin.lt_def.2 (by omega)))
    rw [holeAbscissa, ← hl]
    push_cast
    ring
  · exact hp.2.2.trans_eq (by rw [holeAbscissa]; ring)

/-- The curves across a hole in coordinates. -/
theorem range_arcCurve (k : Fin g) :
    (arcCurve g true k.2).range = {p | incl p 0 = holeAbscissa k ∧ 0 < incl p 1} ∧
      (arcCurve g false k.2).range = {p | incl p 0 = holeAbscissa k ∧ incl p 1 < 0} := by
  constructor <;> ext p <;> rw [mem_range_arcCurve_iff] <;> simp [sign]

variable (g) in
/-- **The cycles of the handles of the smooth standard surface.** -/
theorem exists_isHandleCycles_arcCurve :
    ∃ U : Set (Canon.HandlebodyProfile.Surface (g + 1)), IsHandleCycles U
      (fun k => if k = 0 then (arcCurve (g + 1) true k.2).range else gapOval (g + 1) k)
      (fun k => rimCircle (g + 1) k) (fun k => (arcCurve (g + 1) true k.2).range)
      (fun k => (arcCurve (g + 1) (decide (k = 0)) k.2).range) := by
  have hc : Continuous (planeProfile (g + 1)) :=
    (contDiff_profile (g + 1)).continuous.comp (by fun_prop)
  obtain ⟨U, hU⟩ := (isHoleRow_model (g + 1)).exists_isHandleCycles g.succ_pos hc
    (nonneg_planeProfile (g + 1)) fun w hw => planeProfile_eq_zero_iff hw
  refine ⟨modelHomeomorph (g + 1) ⁻¹' U, ?_⟩
  have h0 (k : Fin (g + 1)) : (k : ℕ) = 0 ↔ k = 0 := Fin.val_eq_zero_iff
  convert hU.preimage (modelHomeomorph (g + 1)) using 1
  · ext1 k
    by_cases hk : k = 0
    · rw [if_pos hk, if_pos ((h0 k).2 hk)]
      exact (range_arcCurve k).1
    · rw [if_neg hk, if_neg ((h0 k).not.2 hk)]
      exact ext fun p => mem_gapOval_iff ((h0 k).not.2 hk)
  · exact funext fun k => ext fun p => mem_rimCircle_iff k
  · exact funext fun k => (range_arcCurve k).1
  · ext1 k
    by_cases hk : k = 0
    · rw [decide_eq_true hk, if_pos ((h0 k).2 hk)]
      exact (range_arcCurve k).1
    · rw [decide_eq_false hk, if_neg ((h0 k).not.2 hk)]
      exact (range_arcCurve k).2

end FurtherTheory.HandleCycles

end
