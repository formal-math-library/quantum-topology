/-
Tests of `Published3.IsTangleIsotopy`: a humped strand that is pulled straight; a strand whose end
slides and a strand that jumps, which are no isotopies; the relation of fixed-end isotopy; changes
of the time; a Hopf link in a box cannot be pulled apart.
-/
import Canon.Published3.Tangle.Isotopy
import Canon.Lemmas.Tangle.IsotopyExtension
import Canon.Lemmas.Tangle.StrandFamilies
import Canon.Lemmas.Tangle.Linking
import Canon.Lemmas.Tangle.CircleExamples
import Canon.Lemmas.Tangle.HopfLinking

namespace Published3.TangleIsotopySanity

open Set
open scoped ContDiff

variable {a c : ℕ}

/-! ### Examples -/

/-- The size of the hump at the time `s`: it shrinks smoothly from `1` at the time `0` to `0` at the
time `1`. -/
theorem hump_mem (s : ℝ) : 1 - Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [Real.smoothTransition.le_one s], by linarith [Real.smoothTransition.nonneg s]⟩

/-- Example. A strand with an S-shaped hump, whose height is not monotone, is pulled straight: the
strands `(1/2 + l/4 sin 2πt, 0, h (1 - t) - l h/2 sin 2πt)`, where `l` decreases smoothly from `1`
at the time `0` to `0` at the time `1`, are an isotopy. -/
theorem isTangleIsotopy_humpedStrand (h : ℝ) (hh : 0 < h) :
    IsTangleIsotopy (fun s => TangleB.humpedStrand h hh (1 - Real.smoothTransition s) (hump_mem s)) ∧
    (∀ t, (TangleB.humpedStrand h hh (1 - Real.smoothTransition 0) (hump_mem 0)).arc 0 t =
      (1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * t), 0,
        h * (1 - t) - h / 2 * Real.sin (2 * Real.pi * t))) ∧
    ∀ t, (TangleB.humpedStrand h hh (1 - Real.smoothTransition 1) (hump_mem 1)).arc 0 t =
      (1 / 2, 0, h * (1 - t)) := by
  refine ⟨⟨⟨fun s => rfl, fun s => rfl, fun i => ?_, fun j => j.elim0⟩, fun s i => ?_⟩, fun t => ?_,
    fun t => ?_⟩
  · have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    simp only [TangleB.humpedStrand_arc]
    fun_prop
  · simp [TangleB.humpedStrand_arc]
  · simp [TangleB.humpedStrand_arc]
  · simp [TangleB.humpedStrand_arc]

/-- Non-example.  Straight strands whose upper end slides from `1/4` to `3/4` on the top line while
the lower end rests form a smooth family in one box, but no isotopy with fixed ends. -/
theorem not_isTangleIsotopy_slidingStrand
    (hm : ∀ s, 1 / 4 + 1 / 2 * Real.smoothTransition s ∈ Ioo (0 : ℝ) 1) :
    TangleB.IsSmoothFamily (fun s => TangleB.slantedStrand 1 1 one_pos one_pos
      (1 / 4 + 1 / 2 * Real.smoothTransition s) (1 / 2) (hm s) ⟨one_half_pos, one_half_lt_one⟩) ∧
    ¬ IsTangleIsotopy fun s => TangleB.slantedStrand 1 1 one_pos one_pos
      (1 / 4 + 1 / 2 * Real.smoothTransition s) (1 / 2) (hm s) ⟨one_half_pos, one_half_lt_one⟩ := by
  refine ⟨⟨fun s => rfl, fun s => rfl, fun i => ?_, fun j => j.elim0⟩, fun h => ?_⟩
  · have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    show ContDiff ℝ ∞ fun p : ℝ × ℝ => ((1 / 4 + 1 / 2 * Real.smoothTransition p.1) +
      (1 / 2 - (1 / 4 + 1 / 2 * Real.smoothTransition p.1)) * p.2, (0 : ℝ), 1 * (1 - p.2))
    fun_prop
  · have h1 := congrArg Prod.fst (h.hasFixedEnds 1 0).1
    simp [TangleB.slantedStrand_arc] at h1

/-- Non-example.  A strand that has a hump until the time `0` and is straight afterwards is no
isotopy, though its ends are fixed and every member is a tangle in the same box. -/
theorem not_isTangleIsotopy_jump :
    ¬ IsTangleIsotopy fun s : ℝ => if s ≤ 0
      then TangleB.humpedStrand 1 one_pos 1 (right_mem_Icc.2 zero_le_one)
      else TangleB.humpedStrand 1 one_pos 0 (left_mem_Icc.2 zero_le_one) := by
  intro h
  have h1 : Continuous fun s : ℝ => ((if s ≤ 0
      then TangleB.humpedStrand 1 one_pos 1 (right_mem_Icc.2 zero_le_one)
      else TangleB.humpedStrand 1 one_pos 0 (left_mem_Icc.2 zero_le_one)).arc 0 (1 / 4)).1 :=
    continuous_fst.comp ((h.isSmoothFamily.2.2.1 0).continuous.comp
      (continuous_id.prodMk continuous_const))
  have h2 : (fun s : ℝ => ((if s ≤ 0
      then TangleB.humpedStrand 1 one_pos 1 (right_mem_Icc.2 zero_le_one)
      else TangleB.humpedStrand 1 one_pos 0 (left_mem_Icc.2 zero_le_one)).arc 0 (1 / 4)).1) =
      fun s : ℝ => if s ≤ 0 then (3 / 4 : ℝ) else 1 / 2 := by
    have e : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
    funext s
    split_ifs
    · rw [TangleB.humpedStrand_arc, e, Real.sin_pi_div_two]
      norm_num
    · rw [TangleB.humpedStrand_arc, e, Real.sin_pi_div_two]
      norm_num
  rw [h2] at h1
  have h3 : Filter.Tendsto (fun s : ℝ => if s ≤ 0 then (3 / 4 : ℝ) else 1 / 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (3 / 4)) := by
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  have h4 : Filter.Tendsto (fun s : ℝ => if s ≤ 0 then (3 / 4 : ℝ) else 1 / 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (1 / 2)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs =>
      (if_neg (not_le.2 hs)).symm)
  have h5 := tendsto_nhds_unique h3 h4
  norm_num at h5

/-! ### First properties -/

/-- The source's relation. Two tangles are fixed-end isotopic exactly when, up to changes of
parametrisation, an isotopy with fixed ends leads from the first at the time `0` to the second at
the time `1`. -/
theorem fixedEndIsotopic_iff (T T' : TangleB a c) :
    T.FixedEndIsotopic T' ↔
      ∃ F : ℝ → TangleB a c, IsTangleIsotopy F ∧ T.IsReparam (F 0) ∧ (F 1).IsReparam T' :=
  ⟨fun ⟨F, h₁, h₂, h₃, h₄⟩ => ⟨F, ⟨h₁, h₂⟩, h₃, h₄⟩, fun ⟨F, h, h₃, h₄⟩ => ⟨F, h.1, h.2, h₃, h₄⟩⟩

/-- An isotopy stays one after a smooth change of the time; in particular it may be run
backwards. -/
theorem isTangleIsotopy_comp (F : ℝ → TangleB a c) (hF : IsTangleIsotopy F) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) : IsTangleIsotopy fun s => F (φ s) :=
  ⟨⟨fun _ => (hF.1.1 _).trans (hF.1.1 _).symm, fun _ => (hF.1.2.1 _).trans (hF.1.2.1 _).symm,
    fun i => (hF.1.2.2.1 i).comp ((hφ.comp contDiff_fst).prodMk contDiff_snd),
    fun j => (hF.1.2.2.2 j).comp ((hφ.comp contDiff_fst).prodMk contDiff_snd)⟩,
    fun _ i => ⟨(hF.2 _ i).1.trans (hF.2 _ i).1.symm, (hF.2 _ i).2.trans (hF.2 _ i).2.symm⟩⟩

/-- The end points of the arcs are the same at all times. -/
theorem arc_end_eq (F : ℝ → TangleB a c) (hF : IsTangleIsotopy F) (s s' : ℝ) (i : Fin a) :
    (F s).arc i 0 = (F s').arc i 0 ∧ (F s).arc i 1 = (F s').arc i 1 :=
  ⟨(hF.2 s i).1.trans (hF.2 s' i).1.symm, (hF.2 s i).2.trans (hF.2 s' i).2.symm⟩

/-- No isotopy leads from a Hopf link in a box to two circles lying side by side. -/
theorem not_exists_isTangleIsotopy_hopfCircles :
    ¬ ∃ F : ℝ → TangleB 0 2, IsTangleIsotopy F ∧ F 0 = TangleB.hopfCircles ∧
      F 1 = TangleB.splitCircles := by
  rintro ⟨F, hF, h0, h1⟩
  have h := TangleB.gaussLinking_eq_of_contDiff_family F hF.1.2.2.2 (j := 0) (k := 1)
    (by decide) 0 1
  rw [h0, h1, TangleB.splitCircles_circle, TangleB.gaussLinking_splitCircle,
    TangleB.hopfCircles_circle] at h
  exact TangleB.gaussLinking_hopfCircle_neg.ne h

end Published3.TangleIsotopySanity
