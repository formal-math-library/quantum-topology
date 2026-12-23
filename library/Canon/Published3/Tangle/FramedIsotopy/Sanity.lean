/-
Checks for isotopies of framed tangles.
-/
import Canon.Published3.Tangle.FramedIsotopy
import Canon.Lemmas.Links3.Tangle.StandardEnds

/-!
# Isotopies of framed tangles: checks

A framed tangle at rest is an isotopy, and so is a strand at rest whose framing moves smoothly.  It
is not an isotopy if an end point slides along the boundary, or if the framing jumps.  Two framed
tangles are isotopic with fixed end points, in the sense of the library, exactly when an isotopy
leads from a parametrisation of the first to a parametrisation of the second.
-/

namespace Published3.FramedTangle.FramedIsotopySanity

open Set
open scoped ContDiff

/-- A framed tangle at rest is an isotopy. -/
theorem isIsotopy_const {a c : ℕ} (T : FramedTangleB a c) : IsIsotopy fun _ => T :=
  ⟨⟨⟨fun _ => rfl, fun _ => rfl, fun i => (T.arc_contDiff i).comp contDiff_snd,
      fun j => (T.circle_contDiff j).comp contDiff_snd⟩,
    fun i => (T.arcFrame_contDiff i).comp contDiff_snd,
    fun j => (T.circleFrame_contDiff j).comp contDiff_snd⟩, fun _ _ => ⟨rfl, rfl⟩⟩

/-- A vertical strand at rest whose framing vector is `(s t (1 - t), -1, 0)` at the time `s` is an
isotopy. -/
theorem isIsotopy_framing : IsIsotopy fun s => StandardEnds.segment 0 1 ⟨le_rfl, zero_le_one⟩
    one_pos (fun t => s * (t * (1 - t))) (by fun_prop) (by norm_num) (by norm_num) := by
  refine ⟨⟨⟨fun _ => rfl, fun _ => rfl, fun i => ?_, fun j => j.elim0⟩, fun i => ?_,
    fun j => j.elim0⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  · change ContDiff ℝ ∞ fun p : ℝ × ℝ => ((1 / 2 + 0 * p.2, 0, 1 * p.2) : ℝ × ℝ × ℝ)
    fun_prop
  · change ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.1 * (p.2 * (1 - p.2)), -1, 0) : ℝ × ℝ × ℝ)
    fun_prop

/-- It is not an isotopy if the upper end point of a strand slides along the boundary line. -/
theorem not_isIsotopy_sliding : ¬ IsIsotopy fun s => StandardEnds.segment (Real.sin s ^ 2) 1
    ⟨sq_nonneg _, Real.sin_sq_le_one s⟩ one_pos (fun _ => 0) contDiff_const rfl rfl := by
  intro h
  have h1 := congrArg Prod.fst (h.2 (Real.pi / 2) 0).2
  change (1 / 2 + Real.sin (Real.pi / 2) ^ 2 * 1 : ℝ) = 1 / 2 + Real.sin 0 ^ 2 * 1 at h1
  norm_num at h1

/-- It is not an isotopy if the strand is at rest and its framing jumps at the time `1`, from
`(0, -1, 0)` to `(t (1 - t), -1, 0)`. -/
theorem not_isIsotopy_jump : ¬ IsIsotopy fun s => StandardEnds.segment 0 1 ⟨le_rfl, zero_le_one⟩
    one_pos (fun t => (if s < 1 then 0 else 1) * (t * (1 - t))) (by fun_prop) (by norm_num)
    (by norm_num) := by
  intro h
  have h1 : Continuous fun s : ℝ => (if s < 1 then (0 : ℝ) else 1) * (1 / 2 * (1 - 1 / 2)) :=
    (h.1.2.1 0).continuous.fst.comp (by fun_prop : Continuous fun s : ℝ => (s, (1 / 2 : ℝ)))
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 from zero_le_one) h1.continuousOn
    (show (1 / 8 : ℝ) ∈ _ by norm_num)
  dsimp only at hs
  split_ifs at hs <;> norm_num at hs

/-- Two framed tangles are isotopic with fixed end points exactly when an isotopy leads from one to
the other, up to the choice of their parametrisations. -/
theorem fixedEndIsotopic_iff {a c : ℕ} (T T' : FramedTangleB a c) :
    T.FixedEndIsotopic T' ↔
      ∃ F : ℝ → FramedTangleB a c, IsIsotopy F ∧ T.IsReparam (F 0) ∧ (F 1).IsReparam T' :=
  ⟨fun ⟨F, h1, h2, h3, h4⟩ => ⟨F, ⟨h1, h2⟩, h3, h4⟩,
    fun ⟨F, ⟨h1, h2⟩, h3, h4⟩ => ⟨F, h1, h2, h3, h4⟩⟩

end Published3.FramedTangle.FramedIsotopySanity
