import Canon.Other.Proofs.Lemmas.Skein.Encircling.TurnWindow

/-!
# Strands whose framing turns

A strand of a box that is a graph over the height may be framed by an angle in the plane of the
other two coordinates. Angles with the same values near the faces give isotopic links, and one
more turn multiplies the class by `-A³`.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Encircling

open LineKink (Space axis oneTurn)

/-- The framing at the angle `θ`, measured from the vertical. -/
def angleFrame (θ : ℝ → ℝ) (y : ℝ) : ℝ × ℝ := (sin (θ y), cos (θ y))

/-- An angle that makes `k` turns between the two faces. -/
structure IsTurning (θ : ℝ → ℝ) (k : ℤ) : Prop where
  smooth : ContDiff ℝ ∞ θ
  low : ∀ y, y ≤ -(1 / 2) → θ y = 0
  high : ∀ y, 1 / 2 ≤ y → θ y = k * (2 * π)

lemma angleFrame_of_int {θ : ℝ → ℝ} {y : ℝ} {k : ℤ} (h : θ y = k * (2 * π)) :
    angleFrame θ y = (0, 1) := by
  refine Prod.ext ?_ ?_
  · simpa [angleFrame, h] using sin_add_int_mul_two_pi 0 k
  · simp [angleFrame, h, cos_int_mul_two_pi]

lemma angleFrame_ne_zero (θ : ℝ → ℝ) (y : ℝ) : angleFrame θ y ≠ 0 := fun h => by
  have h1 : sin (θ y) = 0 := congrArg Prod.fst h
  have h2 : cos (θ y) = 0 := congrArg Prod.snd h
  simpa [h1, h2] using sin_sq_add_cos_sq (θ y)

lemma IsTurning.isFrame {θ : ℝ → ℝ} {k : ℤ} (h : IsTurning θ k) : IsFrame (angleFrame θ) where
  smooth := h.smooth.sin.prodMk h.smooth.cos
  eq_vertical y hy := by
    rcases le_abs.1 hy with h1 | h1
    · exact angleFrame_of_int (h.high y h1)
    · exact angleFrame_of_int (k := 0) (by rw [h.low y (by linarith)]; simp)

lemma isTurning_zero : IsTurning (fun _ => 0) 0 := ⟨contDiff_const, by simp, by simp⟩

lemma angleFrame_zero : angleFrame (fun _ => 0) = fun _ => ((0 : ℝ), (1 : ℝ)) :=
  funext fun y => angleFrame_of_int (k := 0) (by simp)

/-- An angle that makes `k` turns close to the height `c`. -/
def stepAngle (k : ℤ) (c y : ℝ) : ℝ := k * oneTurn (8 * (y - c))

lemma isTurning_stepAngle (k : ℤ) {c : ℝ} (hc : |c| ≤ 7 / 16) : IsTurning (stepAngle k c) k where
  smooth := contDiff_const.mul
    (LineKink.contDiff_oneTurn.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  low y hy := by
    rw [stepAngle, LineKink.oneTurn_of_le (by linarith [(abs_le.1 hc).1]), mul_zero]
  high y hy := by rw [stepAngle, LineKink.oneTurn_of_ge (by linarith [(abs_le.1 hc).2])]

lemma stepAngle_of_ge (k : ℤ) {c y : ℝ} (h : c + 1 / 16 ≤ y) :
    stepAngle k c y = k * (2 * π) := by
  rw [stepAngle, LineKink.oneTurn_of_ge (by linarith)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {φ : Space → M} {C : Set (TangentBundle I M)}
  {Q : Set (Space × Space)} {L L₀ L₁ : FramedLink I M} {P : ℝ → ℝ × ℝ}

/-- Angles with the same number of turns give isotopic links. -/
lemma IsStrand.isIsotopic_angles (hS : IsStrand φ C Q L) (hP : IsPath P) {θ₀ θ₁ : ℝ → ℝ} {k : ℤ}
    (h₀ : IsTurning θ₀ k) (h₁ : IsTurning θ₁ k) (hav : ∀ y, graphPt (P y) y ∉ Prod.fst '' Q)
    (hL₀ : HoldsInBox φ C (framedGraph P (angleFrame θ₀) ∪ Q) L₀)
    (hL₁ : HoldsInBox φ C (framedGraph P (angleFrame θ₁) ∪ Q) L₁) : L₀.IsIsotopic L₁ := by
  set θ : ℝ × ℝ → ℝ := fun p =>
    (1 - smoothTransition p.1) * θ₀ p.2 + smoothTransition p.1 * θ₁ p.2
  have hθ : ContDiff ℝ ∞ θ := LineKink.contDiff_mixed (h₀.smooth.comp contDiff_snd)
    (h₁.smooth.comp contDiff_snd)
  have hfam : LineKink.IsLocalFamily
      (graphCurve (fun p : ℝ × ℝ => P p.2) fun p => (sin (θ p), cos (θ p))) := by
    refine isLocalFamily_graphCurve (hP.smooth.comp contDiff_snd) (hθ.sin.prodMk hθ.cos)
      (fun _ y h => hP.eq_zero y h) (fun s y h => ?_) (fun _ y => hP.mem_box y)
      fun s y => angleFrame_ne_zero (fun y => θ (s, y)) y
    rcases le_abs.1 h with h | h
    · refine angleFrame_of_int (θ := fun y => θ (s, y)) (k := k) ?_
      simp only [θ, h₀.high y h, h₁.high y h]; ring
    · refine angleFrame_of_int (θ := fun y => θ (s, y)) (k := 0) ?_
      simp only [θ, h₀.low y (by linarith), h₁.low y (by linarith)]; simp
  refine hS.isIsotopic hfam (fun s y _ => hav y) ?_ ?_
  · simpa [memberSet_graphCurve, θ, angleFrame] using! hL₀
  · simpa [memberSet_graphCurve, θ, angleFrame] using! hL₁

variable [FiniteDimensional ℝ E] {o : ManifoldOrientation I M} {R : Type*} [CommRing R]

/-- **One more turn.** Beside straight strands to its left, a strand that is straight near its
upper end and has one turn more of its framing has `-A³` times the class. -/
theorem mk_one_more_turn (hφ : IsPositiveEmbedding o φ) (A : Rˣ) {X : Finset ℝ}
    (hX : ∀ x ∈ X, x < 0) (hS : IsStrand φ C (lineSet X) L) (hP : IsPath P)
    (hstraight : ∀ y, 5 / 16 ≤ y → P y = 0) (hav : ∀ y, graphPt (P y) y ∉ Prod.fst '' lineSet X)
    {θ θ' : ℝ → ℝ} {k : ℤ} (hθ : IsTurning θ k) (hθ' : IsTurning θ' (k + 1))
    (hL₀ : HoldsInBox φ C (framedGraph P (angleFrame θ) ∪ lineSet X) L₀)
    (hL₁ : HoldsInBox φ C (framedGraph P (angleFrame θ') ∪ lineSet X) L₁) :
    SkeinModule.mk o R A L₁ = (-(A : R) ^ 3) • SkeinModule.mk o R A L₀ := by
  -- the turns made near the lower end
  have hc : |(-3 / 8 : ℝ)| ≤ 7 / 16 := by norm_num [abs_div]
  set θ₀ := stepAngle k (-3 / 8)
  have hθ₀ : IsTurning θ₀ k := isTurning_stepAngle k hc
  obtain ⟨Lb, hLb⟩ := hS.exists_holds_path hP hθ₀.isFrame (angleFrame_ne_zero θ₀) hav
  rw [SkeinModule.mk_eq_mk_of_isIsotopic (hS.isIsotopic_angles hP hθ hθ₀ hav hL₀ hLb)]
  have hwin : ∀ y, 5 / 16 ≤ y →
      (graphPt (P y) y, graphPt (angleFrame θ₀ y) 0) = (axis y, vertical) := fun y hy => by
    rw [hstraight y hy, graphPt_zero_eq_axis,
      angleFrame_of_int (stepAngle_of_ge k (by linarith : -3 / 8 + 1 / 16 ≤ y)),
      graphPt_frame_vertical]
  -- room beside the strand
  obtain ⟨w₀, hw₀, hw₁, hfar⟩ : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 ∧ ∀ x ∈ X, x ≤ -w₀ := by
    have : ∀ᶠ w in 𝓝[>] (0 : ℝ), w < 1 ∧ ∀ x ∈ X, x ≤ -w :=
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos)).and
        ((Finset.eventually_all X).2 fun x hx => eventually_nhdsWithin_of_eventually_nhds
          ((eventually_lt_nhds (neg_pos.2 (hX x hx))).mono fun w hw => by linarith))
    obtain ⟨w, hw, h⟩ := (eventually_mem_nhdsWithin.and this).exists
    exact ⟨w, hw, h.1, h.2⟩
  obtain ⟨L', T, w, hw, -, hT, hTlo, hThi, hL', hmk⟩ := exists_turn_in_window hφ A
    (y₀ := 3 / 8) (η := 1 / 16) hw₀ hw₁ (by norm_num) (by norm_num [abs_div]) hLb
    (fun q hq h0 h1 => by
      rcases hq.1 with ⟨y, rfl⟩ | h
      · simp only [graphPt_one] at h1
        exact ⟨y, hwin y (by linarith [(abs_lt.1 h1).1])⟩
      · exact absurd (hfar _ h.1) (by linarith [(abs_lt.1 h0).1]))
    (fun y hy => .inl ⟨y, hwin y (by linarith [(abs_lt.1 hy).1])⟩)
  rw [← hmk]
  -- the turned link as a framed graph
  set V : ℝ → ℝ × ℝ := fun y => (sin (θ₀ y) + w * sin (T y), cos (θ₀ y) + cos (T y) - 1)
  have hcase : ∀ y, (y ≤ 5 / 16 ∧ V y = angleFrame θ₀ y ∧ T y = 0) ∨
      (5 / 16 ≤ y ∧ V y = (w * sin (T y), cos (T y)) ∧ θ₀ y = k * (2 * π)) := fun y => by
    rcases le_or_gt y (5 / 16) with h | h
    · have := hTlo y (by linarith)
      exact .inl ⟨h, by simp [V, angleFrame, this], this⟩
    · have h' := stepAngle_of_ge k (show -3 / 8 + 1 / 16 ≤ y by linarith)
      have e := angleFrame_of_int (θ := θ₀) h'
      simp only [angleFrame, Prod.mk.injEq] at e
      exact .inr ⟨h.le, by simp [V, e.1, e.2], h'⟩
  have hV : IsFrame V := by
    refine ⟨(hθ₀.smooth.sin.add (contDiff_const.mul hT.sin)).prodMk
      ((hθ₀.smooth.cos.add hT.cos).sub contDiff_const), fun y hy => ?_⟩
    rcases hcase y with ⟨-, e, -⟩ | ⟨h1, e, -⟩
    · rw [e]; exact hθ₀.isFrame.eq_vertical y hy
    · rw [abs_of_pos (by linarith)] at hy
      rw [e, hThi y (by linarith)]
      simp
  have hgraph : HoldsInBox φ C (framedGraph P V ∪ lineSet X) L' := by
    refine hL'.congr (ext fun q => and_congr_left fun hb => ⟨?_, ?_⟩)
    · rintro (⟨hq, hout⟩ | ⟨y, hy, rfl⟩)
      · rcases hq with ⟨y, rfl⟩ | hq
        · refine .inl ⟨y, Prod.ext rfl (congrArg (fun v => graphPt v 0) ?_)⟩
          rcases hcase y with ⟨-, e, -⟩ | ⟨h, e, h'⟩
          · exact e
          · have hT' : T y = 0 ∨ T y = 2 * π := by
              rcases le_or_gt y (5 / 16) with h5 | h5
              · exact .inl (hTlo y (by linarith))
              · refine .inr (hThi y ?_)
                by_contra hcon
                exact hout ⟨by simp [hstraight y h], by simp [hstraight y h],
                  abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩⟩
            rw [e, angleFrame_of_int h']
            rcases hT' with h1 | h1 <;> rw [h1] <;> simp
        · exact .inr hq
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
        refine .inl ⟨y, Prod.ext ?_ (congrArg (fun v => graphPt v 0) ?_)⟩
        · show graphPt (P y) y = axis y
          rw [hstraight y (by linarith), graphPt_zero_eq_axis]
        · rcases hcase y with ⟨h, -, -⟩ | ⟨-, e, -⟩
          · linarith
          · exact e
    · rintro (⟨y, rfl⟩ | hq)
      · by_cases hy : |y - 3 / 8| < 1 / 16
        · refine .inr ⟨y, by simpa [Metric.mem_ball, Real.dist_eq] using hy, ?_⟩
          have h5 : 5 / 16 < y := by linarith [(abs_lt.1 hy).1]
          rcases hcase y with ⟨h, -, -⟩ | ⟨-, e, -⟩
          · linarith
          · exact Prod.ext (by simp [hstraight y h5.le, graphPt_zero_eq_axis])
              (congrArg (fun v => graphPt v 0) e.symm)
        · refine .inl ⟨.inl ⟨y, Prod.ext rfl (congrArg (fun v => graphPt v 0) ?_)⟩,
            fun h => hy h.2.2⟩
          rcases hcase y with ⟨-, e, -⟩ | ⟨h, e, h'⟩
          · exact e.symm
          · have : T y = 0 ∨ T y = 2 * π := by
              rcases le_abs.1 (not_lt.1 hy) with h1 | h1
              · exact .inr (hThi y (by linarith))
              · exact .inl (hTlo y (by linarith))
            rw [e, angleFrame_of_int h']
            rcases this with h1 | h1 <;> rw [h1] <;> simp
      · exact .inl ⟨.inr hq, fun h => by
          linarith [hfar _ hq.1, h.1]⟩
  -- and as a turning angle
  have hsum : IsTurning (fun y => θ₀ y + T y) (k + 1) := by
    refine ⟨hθ₀.smooth.add hT, fun y hy => ?_, fun y hy => ?_⟩
    · rw [hθ₀.low y hy, hTlo y (by linarith), add_zero]
    · rw [hθ₀.high y hy, hThi y (by linarith)]; push_cast; ring
  obtain ⟨Ls, hLs⟩ := hS.exists_holds_path hP hsum.isFrame
    (angleFrame_ne_zero fun y => θ₀ y + T y) hav
  have hne : ∀ s y, blend s (V y) (angleFrame (fun y => θ₀ y + T y) y) ≠ 0 := fun s y => by
    rcases hcase y with ⟨-, e, h⟩ | ⟨-, e, h⟩
    · rw [e, show angleFrame (fun y => θ₀ y + T y) y = angleFrame θ₀ y by simp [angleFrame, h],
        blend_self]
      exact angleFrame_ne_zero θ₀ y
    · intro hz
      have h0 : sin (θ₀ y) = 0 ∧ cos (θ₀ y) = 1 :=
        Prod.ext_iff.1 (angleFrame_of_int (θ := θ₀) h)
      have hs : ((1 - smoothTransition s) * w + smoothTransition s * 1) * sin (T y) = 0 := by
        have := congrArg Prod.fst hz
        simp [blend, e, angleFrame, sin_add, h0.1, h0.2] at this
        linear_combination this
      have hc' : cos (T y) = 0 := by
        have := congrArg Prod.snd hz
        simp [blend, e, angleFrame, cos_add, h0.1, h0.2] at this
        linear_combination this
      have hpos : 0 < (1 - smoothTransition s) * w + smoothTransition s * 1 := by
        obtain ⟨t0, t1⟩ := LineKink.smoothTransition_mem s
        rcases t0.eq_or_lt with h0' | h0'
        · simp [← h0', hw]
        · nlinarith [mul_nonneg (sub_nonneg.2 t1) hw.le]
      simpa [(mul_eq_zero.1 hs).resolve_left hpos.ne', hc'] using sin_sq_add_cos_sq (T y)
  have hiso : L'.IsIsotopic Ls := hS.isIsotopic_paths hP hP hV hsum.isFrame hne
    (fun s y _ => by rw [blend_self]; exact hav y) hgraph hLs
  exact (SkeinModule.mk_eq_mk_of_isIsotopic
    (hS.isIsotopic_angles hP hθ' hsum hav hL₁ hLs)).trans
      (SkeinModule.mk_eq_mk_of_isIsotopic hiso).symm

end Canon.Skein.Encircling
