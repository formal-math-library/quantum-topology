import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.Chain
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.Smoothings

/-!
# The two crossingless states of four strands and their closures

Four vertical strands at the abscissae `-1`, `0`, `1`, `2` are joined above either in two
neighbouring pairs or in two nested pairs by caps. A state above and a state below close up to a
system of loops of the picture, straight in the middle.

## Main definitions

* `Canon.Skein.PlanePicture.upperState`: the two states, in coordinates centred at the crossing;
* `Canon.Skein.PlanePicture.closedState`: their closures.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.Skein.PlanePicture

/-- One on `[-1,1]`, zero beyond `3/2`. -/
def plateau (u : ℝ) : ℝ := Real.smoothTransition ((9 / 4 - u ^ 2) * (4 / 5))

lemma plateau_of_le {u : ℝ} (h : |u| ≤ 1) : plateau u = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [← sq_abs]; nlinarith [abs_nonneg u])

lemma plateau_of_ge {u : ℝ} (h : 3 / 2 ≤ |u|) : plateau u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rw [← sq_abs]; nlinarith)

lemma contDiff_plateau : ContDiff ℝ ∞ plateau :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).mul contDiff_const)

lemma plateau_le_plateau {u v : ℝ} (h : |u| ≤ |v|) : plateau v ≤ plateau u :=
  Real.smoothTransition.monotone (by nlinarith [sq_abs u, sq_abs v, abs_nonneg u])

lemma arch_neg (u : ℝ) : arch (-u) = arch u := by simp [arch]

lemma plateau_neg (u : ℝ) : plateau (-u) = plateau u := by simp [plateau]

/-- A cap of height `h` over the two abscissae `c ± k/2`, running down straight outside. -/
def cap (c k h u : ℝ) : ℂ := ⟨c + k * shoulder u, h * plateau u - arch u⟩

lemma contDiff_cap (c k h : ℝ) : ContDiff ℝ ∞ (cap c k h) :=
  contDiff_mk (contDiff_const.add (contDiff_const.mul contDiff_shoulder))
    ((contDiff_const.mul contDiff_plateau).sub contDiff_arch)

variable {c k h u v : ℝ}

lemma cap_re_of_le (hu : u ≤ -(1 / 2)) : (cap c k h u).re = c - k / 2 := by
  simp [cap, shoulder_of_le hu]; ring

lemma cap_re_of_ge (hu : 1 / 2 ≤ u) : (cap c k h u).re = c + k / 2 := by
  simp [cap, shoulder_of_ge hu]; ring

lemma cap_core (hk : 0 < k) (hu : |u| < 1 / 2) :
    |(cap c k h u).re - c| < k / 2 ∧ h - 1 < (cap c k h u).im ∧ (cap c k h u).im < h := by
  have h1 := abs_shoulder_lt hu
  have h2 := arch_lt_one hu
  have h3 := arch_pos u
  refine ⟨?_, ?_, ?_⟩
  · simp [cap, abs_mul, abs_of_pos hk]; nlinarith
  all_goals
    simp [cap, plateau_of_le (hu.le.trans (by norm_num))]
    linarith

lemma cap_side (hu : 1 / 2 ≤ |u|) :
    |(cap c k h u).re - c| = |k| / 2 ∧ (cap c k h u).im = h * plateau u - |u| := by
  refine ⟨?_, by simp [cap, arch_of_le hu]⟩
  rcases le_abs'.1 hu with h' | h'
  · simp [cap, shoulder_of_le h', abs_mul, div_eq_mul_inv]
  · simp [cap, shoulder_of_ge h', abs_mul, div_eq_mul_inv]

lemma cap_side_im_lt (hh : 0 ≤ h) (hu : 1 / 2 ≤ |u|) (huv : |u| < |v|) :
    (cap c k h v).im < (cap c k h u).im := by
  rw [(cap_side hu).2, (cap_side (hu.trans huv.le)).2]
  nlinarith [plateau_le_plateau huv.le]

lemma injective_cap (hk : 0 < k) (hh : 0 ≤ h) : Injective (cap c k h) := by
  intro u v e
  rcases lt_or_ge |u| (1 / 2) with hu | hu <;> rcases lt_or_ge |v| (1 / 2) with hv | hv
  · have h1 := congrArg Complex.re e
    simp only [cap, add_right_inj, mul_right_inj' hk.ne'] at h1
    exact strictMonoOn_shoulder.injOn ⟨(abs_lt.1 hu).1.le, (abs_lt.1 hu).2.le⟩
      ⟨(abs_lt.1 hv).1.le, (abs_lt.1 hv).2.le⟩ h1
  · have h1 := (cap_core (c := c) (h := h) hk hu).1
    rw [e, (cap_side hv).1, abs_of_pos hk] at h1
    exact absurd h1 (lt_irrefl _)
  · have h1 := (cap_core (c := c) (h := h) hk hv).1
    rw [← e, (cap_side hu).1, abs_of_pos hk] at h1
    exact absurd h1 (lt_irrefl _)
  · have habs : |u| = |v| := by
      rcases lt_trichotomy |u| |v| with hl | hl | hl
      · exact absurd (congrArg Complex.im e) (cap_side_im_lt hh hu hl).ne'
      · exact hl
      · exact absurd (congrArg Complex.im e) (cap_side_im_lt hh hv hl).ne
    have h1 := congrArg Complex.re e
    rcases abs_eq_abs.1 habs with h2 | h2
    · exact h2
    · rcases le_abs'.1 hv with h3 | h3
      · rw [cap_re_of_le h3, cap_re_of_ge (by linarith)] at h1; linarith
      · rw [cap_re_of_ge h3, cap_re_of_le (by linarith)] at h1; linarith

lemma deriv_cap_ne (hk : 0 < k) (hh : 0 ≤ h) (u : ℝ) : deriv (cap c k h) u ≠ 0 := by
  intro h0
  have hP := (contDiff_plateau.differentiable (by simp) u).hasDerivAt
  have hA := (contDiff_arch.differentiable (by simp) u).hasDerivAt
  have hd : HasDerivAt (cap c k h) ⟨k * deriv shoulder u, h * deriv plateau u - deriv arch u⟩ u :=
    hasDerivAt_mk
        (((contDiff_shoulder.differentiable (by simp) u).hasDerivAt.const_mul k).const_add c)
      ((hP.const_mul h).sub hA)
  rw [hd.deriv] at h0
  obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h0
  simp at h1 h2
  rcases lt_or_ge |u| (1 / 2) with hu | hu
  · exact (deriv_shoulder_pos hu).ne' (h1.resolve_left hk.ne')
  · have hσ : deriv plateau u = deriv Real.smoothTransition ((9 / 4 - u ^ 2) * (4 / 5)) *
        (-(2 * u) * (4 / 5)) := by
      have hin : HasDerivAt (fun x : ℝ => (9 / 4 - x ^ 2) * (4 / 5)) (-(2 * u) * (4 / 5)) u := by
        simpa using (((hasDerivAt_id u).pow 2).const_sub (9 / 4)).mul_const (4 / 5 : ℝ)
      exact ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp u
        hin |>.deriv
    rw [hσ, deriv_arch hu, arch_of_le hu] at h2
    have hd0 : 0 ≤ deriv Real.smoothTransition ((9 / 4 - u ^ 2) * (4 / 5)) :=
      Real.smoothTransition.monotone.deriv_nonneg
    rcases le_abs'.1 hu with h' | h'
    · rw [abs_of_neg (by linarith), div_neg, div_self (by linarith)] at h2
      nlinarith [mul_nonneg hh hd0]
    · rw [abs_of_pos (by linarith), div_self (by linarith)] at h2
      nlinarith [mul_nonneg hh hd0]

lemma exists_cap_side_im_eq (hh : 0 ≤ h) {z : ℝ} (hz : z ≤ h - 1 / 2) :
    ∃ u, 1 / 2 ≤ u ∧ (cap c k h u).im = z := by
  have hcont : ContinuousOn (fun u => (cap c k h u).im) (Icc (1 / 2) (h + |z| + 2)) :=
    (Complex.continuous_im.comp (contDiff_cap c k h).continuous).continuousOn
  have hT : 3 / 2 ≤ h + |z| + 2 := by linarith [abs_nonneg z]
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc' (by linarith) hcont (show z ∈ Icc
      (cap c k h (h + |z| + 2)).im (cap c k h (1 / 2)).im by
    constructor
    · rw [(cap_side (by rw [abs_of_nonneg] <;> linarith)).2, plateau_of_ge (by
        rw [abs_of_nonneg] <;> linarith), abs_of_nonneg (by linarith : 0 ≤ h + |z| + 2)]
      linarith [neg_abs_le z]
    · rw [(cap_side (by norm_num)).2, plateau_of_le (by norm_num)]
      norm_num
      linarith)
  exact ⟨u, hu.1, e⟩

/-- The points of a cap: those of its top and two half lines. -/
lemma mem_range_cap (hh : 0 ≤ h) {w : ℂ} :
    w ∈ range (cap c k h) ↔ w ∈ cap c k h '' Ioo (-(1 / 2)) (1 / 2) ∨
      ((w.re = c + k / 2 ∨ w.re = c - k / 2) ∧ w.im ≤ h - 1 / 2) := by
  constructor
  · rintro ⟨u, rfl⟩
    rcases lt_or_ge |u| (1 / 2) with hu | hu
    · exact .inl (mem_image_of_mem _ (abs_lt.1 hu))
    · refine .inr ⟨?_, ?_⟩
      · rcases le_abs'.1 hu with h' | h'
        exacts [.inr (cap_re_of_le h'), .inl (cap_re_of_ge h')]
      · rw [(cap_side hu).2]
        nlinarith [Real.smoothTransition.le_one ((9 / 4 - u ^ 2) * (4 / 5)),
          show plateau u = Real.smoothTransition ((9 / 4 - u ^ 2) * (4 / 5)) from rfl]
  · rintro (⟨u, -, rfl⟩ | ⟨hre, him⟩)
    · exact mem_range_self u
    · obtain ⟨u, hu, e⟩ := exists_cap_side_im_eq (c := c) (k := k) hh him
      rcases hre with hre | hre
      · exact ⟨u, Complex.ext ((cap_re_of_ge hu).trans hre.symm) e⟩
      · refine ⟨-u, Complex.ext ((cap_re_of_le (by linarith)).trans hre.symm) ?_⟩
        rw [← e]; simp [cap, arch_neg, plateau_neg]

/-- The centres of the caps of the two states. -/
def capCentre : Fin 2 → Fin 2 → ℝ := ![![-(1 / 2), 3 / 2], ![1 / 2, 1 / 2]]

/-- The widths of the caps of the two states. -/
def capWidth : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![1, 3]]

/-- The heights of the caps of the two states. -/
def capHeight : Fin 2 → Fin 2 → ℝ := ![![3, 3], ![3, 5]]

/-- A cap of a state, in coordinates centred at the crossing. -/
def stateCap (i b : Fin 2) : ℝ → ℂ := cap (capCentre i b) (capWidth i b) (capHeight i b)

lemma capWidth_pos (i b : Fin 2) : 0 < capWidth i b := by
  fin_cases i <;> fin_cases b <;> simp [capWidth]

lemma capHeight_nonneg (i b : Fin 2) : 0 ≤ capHeight i b := by
  fin_cases i <;> fin_cases b <;> simp [capHeight]

/-- The two crossingless states of four strands. -/
def upperState (i : Fin 2) : Set ℂ := ⋃ b, range (stateCap i b)

lemma stateCap_eq_stateCap {i b b' : Fin 2} {u v : ℝ} (h : stateCap i b u = stateCap i b' v) :
    b = b' ∧ u = v := by
  suffices b = b' by
    subst this
    exact ⟨rfl, injective_cap (capWidth_pos i b) (capHeight_nonneg i b) h⟩
  by_contra hne
  wlog hb : b = 0 generalizing b b' u v with H
  · exact H h.symm (Ne.symm hne) (by fin_cases b <;> fin_cases b' <;> simp at hne hb ⊢)
  obtain rfl : b' = 1 := by fin_cases b' <;> simp [hb] at hne ⊢
  subst hb
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  fin_cases i <;> simp [stateCap, capCentre, capWidth, capHeight] at h hre him
  · have := abs_le.1 (abs_shoulder_le u); have := abs_le.1 (abs_shoulder_le v)
    simp [cap] at hre
    linarith
  · rcases lt_or_ge |v| (1 / 2) with hv | hv
    · obtain ⟨-, h2, -⟩ := cap_core (c := 1 / 2) (h := 5) (k := 3) (by norm_num) hv
      rcases lt_or_ge |u| (1 / 2) with hu | hu
      · obtain ⟨-, -, h3⟩ := cap_core (c := 1 / 2) (h := 3) (k := 1) (by norm_num) hu
        norm_num at *
        linarith
      · have h3 := (cap_side (c := 1 / 2) (k := 1) (h := 3) hu).2
        have := Real.smoothTransition.le_one ((9 / 4 - u ^ 2) * (4 / 5))
        simp only [plateau] at h3
        norm_num at *
        linarith
    · have h3 := (cap_side (c := 1 / 2) (k := 3) (h := 5) hv).1
      norm_num [cap] at *
      have := abs_shoulder_le u
      rw [hre, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at this
      linarith

/-- The upper half of a closure, in coordinates centred in the middle. -/
def topPiece (i b : Fin 2) (u : ℝ) : ℂ := stateCap i b u + 4 * Complex.I

/-- The closure of a state above and a state below. -/
def closedState (i j : Fin 2) : Set ℂ :=
  (⋃ b, topPiece i b '' Icc (-4) 4) ∪ conj '' ⋃ b, topPiece j b '' Icc (-4) 4

lemma contDiff_topPiece (i b : Fin 2) : ContDiff ℝ ∞ (topPiece i b) :=
  (contDiff_cap _ _ _).add contDiff_const

lemma deriv_topPiece_ne (i b : Fin 2) (u : ℝ) : deriv (topPiece i b) u ≠ 0 := by
  rw [show topPiece i b = fun x => stateCap i b x + 4 * Complex.I from rfl, deriv_add_const']
  exact deriv_cap_ne (capWidth_pos i b) (capHeight_nonneg i b) u

lemma topPiece_injective {i b b' : Fin 2} {u v : ℝ} (h : topPiece i b u = topPiece i b' v) :
    b = b' ∧ u = v :=
  stateCap_eq_stateCap (add_right_cancel h)

lemma topPiece_far (i b : Fin 2) {u : ℝ} (h : 2 ≤ |u|) : topPiece i b u =
    ⟨capCentre i b + capWidth i b * (if 0 ≤ u then 1 / 2 else -(1 / 2)), 4 - |u|⟩ := by
  have h1 : 1 / 2 ≤ |u| := by linarith
  apply Complex.ext
  · split_ifs with h0
    · rw [abs_of_nonneg h0] at h1
      simp [topPiece, stateCap, cap, shoulder_of_ge h1]
    · rw [abs_of_neg (lt_of_not_ge h0)] at h1
      simp [topPiece, stateCap, cap, shoulder_of_le (by linarith : u ≤ -(1 / 2))]
  · simp [topPiece, stateCap, cap, plateau_of_ge (show 3 / 2 ≤ |u| by linarith), arch_of_le h1]
    ring

lemma topPiece_im_pos (i b : Fin 2) {u : ℝ} (h : |u| < 4) : 0 < (topPiece i b u).im := by
  rcases lt_or_ge |u| (1 / 2) with hu | hu
  · have := (cap_core (c := capCentre i b) (h := capHeight i b) (capWidth_pos i b) hu).2.1
    have := capHeight_nonneg i b
    simp [topPiece, stateCap]
    linarith
  · have := (cap_side (c := capCentre i b) (k := capWidth i b) (h := capHeight i b) hu).2
    have := mul_nonneg (capHeight_nonneg i b) (show 0 ≤ plateau u from
      Real.smoothTransition.nonneg _)
    simp [topPiece, stateCap]
    linarith

/-- Where the pieces of a closure come from: the state, the cap, whether below, and whether run
backwards. -/
def closurePiece (q : Fin 2 × Fin 2 × Bool × Bool) (u : ℝ) : ℂ :=
  let w := topPiece q.1 q.2.1 (cond q.2.2.2 (-u) u)
  cond q.2.2.1 (conj w) w

lemma contDiff_closurePiece (q : Fin 2 × Fin 2 × Bool × Bool) :
    ContDiff ℝ ∞ (closurePiece q) := by
  obtain ⟨i, b, low, rev⟩ := q
  have h : ContDiff ℝ ∞ fun u => topPiece i b (cond rev (-u) u) := by
    cases rev
    · exact contDiff_topPiece i b
    · exact (contDiff_topPiece i b).comp contDiff_id.neg
  cases low
  · exact h
  · exact Complex.conjCLE.contDiff.comp h

lemma deriv_closurePiece_ne (q : Fin 2 × Fin 2 × Bool × Bool) (u : ℝ) :
    deriv (closurePiece q) u ≠ 0 := by
  obtain ⟨i, b, low, rev⟩ := q
  have h : deriv (fun x => topPiece i b (cond rev (-x) x)) u ≠ 0 := by
    cases rev
    · exact deriv_topPiece_ne i b u
    · rw [show (fun x => topPiece i b (cond true (-x) x)) = fun x => topPiece i b (-x) from rfl,
        deriv_comp_neg, neg_ne_zero]
      exact deriv_topPiece_ne i b (-u)
  cases low
  · exact h
  · have hd : DifferentiableAt ℝ (fun x => topPiece i b (cond rev (-x) x)) u := by
      cases rev
      · exact (contDiff_topPiece i b).differentiable (by simp) u
      · exact ((contDiff_topPiece i b).comp contDiff_id.neg).differentiable (by simp) u
    have := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt u hd.hasDerivAt).deriv
    show deriv (fun x => conj (topPiece i b (cond rev (-x) x))) u ≠ 0
    exact this ▸ fun e => h (by simpa using e)

/-- A set of pieces of a closure above and below, glued in turn. -/
def IsClosureCycle {n : ℕ} (i j : Fin 2) (q : ZMod n → Fin 2 × Fin 2 × Bool × Bool) : Prop :=
  (∀ k, (q k).1 = cond (q k).2.2.1 j i) ∧ Injective (fun k => ((q k).2.1, (q k).2.2.1)) ∧
    ∀ k, (q (k + 1)).2.2.1 = !(q k).2.2.1 ∧
      capCentre (q k).1 (q k).2.1 +
          capWidth (q k).1 (q k).2.1 * cond (q k).2.2.2 (-(1 / 2)) (1 / 2) =
        capCentre (q (k + 1)).1 (q (k + 1)).2.1 +
          capWidth (q (k + 1)).1 (q (k + 1)).2.1 * cond (q (k + 1)).2.2.2 (1 / 2) (-(1 / 2))

lemma closurePiece_eq {i j : Fin 2} {q q' : Fin 2 × Fin 2 × Bool × Bool} {a a' : ℝ}
    (hq : q.1 = cond q.2.2.1 j i) (hq' : q'.1 = cond q'.2.2.1 j i) (ha : a ∈ Icc (-4 : ℝ) 4)
    (ha' : a' ∈ Icc (-4 : ℝ) 4) (h : closurePiece q a = closurePiece q' a') :
    (|a| = 4 ∧ |a'| = 4) ∨
      (q.2.1 = q'.2.1 ∧ q.2.2.1 = q'.2.2.1 ∧ cond q.2.2.2 (-a) a = cond q'.2.2.2 (-a') a') := by
  obtain ⟨i₁, b, low, rev⟩ := q
  obtain ⟨i₂, b', low', rev'⟩ := q'
  simp only at hq hq'
  subst hq hq'
  have hu : |cond rev (-a) a| = |a| := by cases rev <;> simp
  have hv : |cond rev' (-a') a'| = |a'| := by cases rev' <;> simp
  have hz : ∀ {m : Fin 2} {d : Fin 2} {x : ℝ}, |x| ≤ 4 → (topPiece m d x).im ≤ 0 → |x| = 4 :=
    fun hx h0 => le_antisymm hx (not_lt.1 fun hlt => absurd (topPiece_im_pos _ _ hlt) (not_lt.2 h0))
  have hnn : ∀ {m : Fin 2} {d : Fin 2} {x : ℝ}, |x| ≤ 4 → 0 ≤ (topPiece m d x).im := fun hx => by
    rcases eq_or_lt_of_le hx with e | hlt
    · rw [topPiece_far _ _ (by linarith)]; simp [e]
    · exact (topPiece_im_pos _ _ hlt).le
  have ha4 : |a| ≤ 4 := abs_le.2 ha
  have ha4' : |a'| ≤ 4 := abs_le.2 ha'
  have him := congrArg Complex.im h
  cases low <;> cases low' <;> simp [closurePiece] at h him
  · exact .inr ⟨(topPiece_injective h).1, rfl, (topPiece_injective h).2⟩
  · refine .inl ⟨hu ▸ hz (m := i) (d := b) (hu ▸ ha4) ?_,
      hv ▸ hz (m := j) (d := b') (hv ▸ ha4') ?_⟩
    · rw [him]; linarith [hnn (m := j) (d := b') (hv ▸ ha4' : |cond rev' (-a') a'| ≤ 4)]
    · linarith [hnn (m := i) (d := b) (hu ▸ ha4 : |cond rev (-a) a| ≤ 4)]
  · refine .inl ⟨hu ▸ hz (m := j) (d := b) (hu ▸ ha4) ?_,
      hv ▸ hz (m := i) (d := b') (hv ▸ ha4') ?_⟩
    · linarith [hnn (m := i) (d := b') (hv ▸ ha4' : |cond rev' (-a') a'| ≤ 4)]
    · rw [← him]; linarith [hnn (m := j) (d := b) (hu ▸ ha4 : |cond rev (-a) a| ≤ 4)]
  · have h' := topPiece_injective ((starRingEnd ℂ).injective h)
    exact .inr ⟨h'.1, rfl, h'.2⟩

lemma closurePiece_near_end (q : Fin 2 × Fin 2 × Bool × Bool) {s : ℝ} (hs : |s| < 2) :
    closurePiece q (4 + s) = ⟨capCentre q.1 q.2.1 + capWidth q.1 q.2.1 *
        cond q.2.2.2 (-(1 / 2)) (1 / 2), cond q.2.2.1 s (-s)⟩ ∧
      closurePiece q (-4 + s) = ⟨capCentre q.1 q.2.1 + capWidth q.1 q.2.1 *
        cond q.2.2.2 (1 / 2) (-(1 / 2)), cond q.2.2.1 (-s) s⟩ := by
  obtain ⟨i, b, low, rev⟩ := q
  obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
  have hp : |(4 : ℝ) + s| = 4 + s := abs_of_nonneg (by linarith)
  have hm : |(-4 : ℝ) + s| = 4 - s := by rw [abs_of_nonpos (by linarith)]; ring
  have hp' : 2 ≤ |(4 : ℝ) + s| := by linarith
  have hm' : 2 ≤ |(-4 : ℝ) + s| := by linarith
  constructor <;> cases rev <;> simp only [closurePiece, cond_true, cond_false]
  · rw [topPiece_far _ _ hp', if_pos (by linarith), hp]
    cases low <;> apply Complex.ext <;> simp
  · rw [topPiece_far _ _ (by rwa [abs_neg]), if_neg (by linarith), abs_neg, hp]
    cases low <;> apply Complex.ext <;> simp
  · rw [topPiece_far _ _ hm', if_neg (by linarith), hm]
    cases low <;> apply Complex.ext <;> simp
  · rw [topPiece_far _ _ (by rwa [abs_neg]), if_pos (by linarith), abs_neg, hm]
    cases low <;> apply Complex.ext <;> simp

lemma closurePiece_start_re (q : Fin 2 × Fin 2 × Bool × Bool) : (closurePiece q (-4)).re =
    capCentre q.1 q.2.1 + capWidth q.1 q.2.1 * cond q.2.2.2 (1 / 2) (-(1 / 2)) := by
  have h := (closurePiece_near_end q (s := 0) (by norm_num)).2
  rw [add_zero] at h
  rw [h]

lemma isChain_closurePiece {n : ℕ} [NeZero n] {i j : Fin 2}
    {q : ZMod n → Fin 2 × Fin 2 × Bool × Bool} (hq : IsClosureCycle i j q)
    (hends : ∀ k l, closurePiece (q k) (-4) = closurePiece (q l) (-4) → k = l) :
    IsChain fun k => closurePiece (q k) where
  contDiff k := contDiff_closurePiece _
  deriv_ne k u _ := deriv_closurePiece_ne _ u
  join k s hs := by
    replace hs : |s| < 2 := hs.trans (by norm_num)
    obtain ⟨hlow, hx⟩ := hq.2.2 k
    rw [(closurePiece_near_end _ hs).1, (closurePiece_near_end _ hs).2, hlow, hx]
    cases (q k).2.2.1 <;> rfl
  inj k l a b ha hb h := by
    rcases closurePiece_eq (hq.1 k) (hq.1 l) (Ico_subset_Icc_self ha) (Ico_subset_Icc_self hb) h
      with ⟨e, e'⟩ | ⟨e1, e2, e3⟩
    · obtain rfl : a = -4 := ((abs_eq (by norm_num)).1 e).resolve_left (by linarith [ha.2])
      obtain rfl : b = -4 := ((abs_eq (by norm_num)).1 e').resolve_left (by linarith [hb.2])
      exact ⟨hends k l h, rfl⟩
    · obtain rfl := hq.2.1 (Prod.ext e1 e2)
      refine ⟨rfl, ?_⟩
      cases h' : (q k).2.2.2 <;> simp [h'] at e3 <;> exact e3

/-- The pieces around the loops of a state closed by its mirror image. -/
def ovalCycle (i b : Fin 2) : ZMod 2 → Fin 2 × Fin 2 × Bool × Bool :=
  ![(i, b, false, false), (i, b, true, true)]

/-- The pieces around the single loop of the first state closed by the second one. -/
def mixedCycle : ZMod 4 → Fin 2 × Fin 2 × Bool × Bool :=
  ![(0, 0, false, false), (1, 0, true, false), (0, 1, false, false), (1, 1, true, true)]

lemma isClosureCycle_oval (i b : Fin 2) : IsClosureCycle i i (ovalCycle i b) ∧
    ∀ k l, closurePiece (ovalCycle i b k) (-4) = closurePiece (ovalCycle i b l) (-4) → k = l := by
  refine ⟨⟨fun k => by fin_cases k <;> rfl, fun k l h => ?_, fun k => by
    fin_cases k <;> exact ⟨rfl, rfl⟩⟩, fun k l h => ?_⟩
  · fin_cases k <;> fin_cases l <;> first | rfl | simp [ovalCycle] at h
  · have h' := congrArg Complex.re h
    rw [closurePiece_start_re, closurePiece_start_re] at h'
    fin_cases k <;> fin_cases l <;>
      first | rfl | (simp [ovalCycle] at h'; linarith [capWidth_pos i b])

lemma isClosureCycle_mixed : IsClosureCycle 0 1 mixedCycle ∧
    ∀ k l, closurePiece (mixedCycle k) (-4) = closurePiece (mixedCycle l) (-4) → k = l := by
  refine ⟨⟨fun k => by fin_cases k <;> rfl, fun k l h => ?_, fun k => ?_⟩, fun k l h => ?_⟩
  · fin_cases k <;> fin_cases l <;> first | rfl | simp [mixedCycle] at h
  · fin_cases k
    · exact ⟨rfl, show capCentre 0 0 + capWidth 0 0 * (1 / 2) =
        capCentre 1 0 + capWidth 1 0 * -(1 / 2) by norm_num [capCentre, capWidth]⟩
    · exact ⟨rfl, show capCentre 1 0 + capWidth 1 0 * (1 / 2) =
        capCentre 0 1 + capWidth 0 1 * -(1 / 2) by norm_num [capCentre, capWidth]⟩
    · exact ⟨rfl, show capCentre 0 1 + capWidth 0 1 * (1 / 2) =
        capCentre 1 1 + capWidth 1 1 * (1 / 2) by norm_num [capCentre, capWidth]⟩
    · exact ⟨rfl, show capCentre 1 1 + capWidth 1 1 * -(1 / 2) =
        capCentre 0 0 + capWidth 0 0 * -(1 / 2) by norm_num [capCentre, capWidth]⟩
  · have h' := congrArg Complex.re h
    rw [closurePiece_start_re, closurePiece_start_re] at h'
    fin_cases k <;> fin_cases l <;>
      first | rfl | (simp [mixedCycle, capCentre, capWidth] at h' <;> norm_num at h')

/-- The loops of a state closed by its mirror image. -/
theorem isCurveSystem_ovals (i : Fin 2) :
    IsCurveSystem (fun _ : Fin 2 => (1 : ℝ))
      fun b => chainLoop fun k => closurePiece (ovalCycle i b k) := by
  refine IsChain.isCurveSystem (fun b => isChain_closurePiece (isClosureCycle_oval i b).1
    (isClosureCycle_oval i b).2) fun b b' k l a a' ha ha' h => ?_
  have hb : ∀ d (m : ZMod 2), (ovalCycle i d m).2.1 = d := fun d m => by fin_cases m <;> rfl
  rcases closurePiece_eq (i := i) (j := i) (by fin_cases k <;> rfl) (by fin_cases l <;> rfl)
    (Ico_subset_Icc_self ha) (Ico_subset_Icc_self ha') h with ⟨e, e'⟩ | ⟨e1, -, -⟩
  · obtain rfl : a = -4 := ((abs_eq (by norm_num)).1 e).resolve_left (by linarith [ha.2])
    obtain rfl : a' = -4 := ((abs_eq (by norm_num)).1 e').resolve_left (by linarith [ha'.2])
    have h' := congrArg Complex.re h
    rw [closurePiece_start_re, closurePiece_start_re] at h'
    fin_cases k <;> fin_cases l <;> fin_cases b <;> fin_cases b' <;> fin_cases i <;>
      first | rfl | (simp [ovalCycle, capCentre, capWidth] at h' <;> norm_num at h')
  · rwa [hb, hb] at e1

/-- The loop of the first state closed by the second one. -/
theorem isCurveSystem_mixed :
    IsCurveSystem (fun _ : Fin 1 => (1 : ℝ))
      fun _ => chainLoop fun k => closurePiece (mixedCycle k) :=
  IsChain.isCurveSystem (fun _ => isChain_closurePiece isClosureCycle_mixed.1
    isClosureCycle_mixed.2) fun b b' _ _ _ _ _ _ _ => Subsingleton.elim b b'

lemma image_closurePiece (q : Fin 2 × Fin 2 × Bool × Bool) :
    closurePiece q '' Icc (-4) 4 =
      (fun w => cond q.2.2.1 (conj w) w) '' (topPiece q.1 q.2.1 '' Icc (-4) 4) := by
  obtain ⟨i, b, low, rev⟩ := q
  cases rev
  · rw [image_image]; rfl
  · have e : (fun u : ℝ => -u) '' Icc (-4) 4 = Icc (-4) 4 := by simp
    conv_rhs => rw [← e, image_image, image_image]
    rfl

lemma range_chainLoop_closure {n : ℕ} [NeZero n] {p : ZMod n → ℝ → ℂ} (hp : IsChain p) :
    range (chainLoop p) = ⋃ k, p k '' Icc (-4) 4 := by
  rw [range_chainLoop]
  refine Subset.antisymm (iUnion_mono fun k => image_mono Ico_subset_Icc_self)
    (iUnion_subset fun k => ?_)
  rintro _ ⟨a, ha, rfl⟩
  rcases eq_or_lt_of_le ha.2 with rfl | hlt
  · refine mem_iUnion.2 ⟨k + 1, -4, ⟨le_rfl, by norm_num⟩, ?_⟩
    have := hp.join k 0 (by norm_num)
    simpa using this.symm
  · exact mem_iUnion.2 ⟨k, a, ⟨ha.1, hlt⟩, rfl⟩

lemma image_conj_closedState (i j : Fin 2) : conj '' closedState i j = closedState j i := by
  rw [closedState, closedState, image_union, image_image]
  simp only [Complex.conj_conj, image_id']
  exact union_comm _ _

/-- The points of a loop of a state closed by its mirror image. -/
lemma range_oval (i b : Fin 2) : range (chainLoop fun k => closurePiece (ovalCycle i b k)) =
    topPiece i b '' Icc (-4) 4 ∪ conj '' (topPiece i b '' Icc (-4) 4) := by
  rw [range_chainLoop_closure (isChain_closurePiece (i := i) (j := i)
    (q := ovalCycle i b) ?_ ?_)]
  · refine Subset.antisymm (iUnion_subset fun k => ?_) (union_subset
      (subset_iUnion_of_subset (0 : ZMod 2) ?_) (subset_iUnion_of_subset (1 : ZMod 2) ?_))
    · fin_cases k <;> rw [image_closurePiece]
      · exact subset_union_of_subset_left (image_id' _).subset _
      · exact subset_union_right
    · rw [image_closurePiece]; exact (image_id' _).superset
    · rw [image_closurePiece]; exact subset_rfl
  · exact (isClosureCycle_oval i b).1
  · exact (isClosureCycle_oval i b).2

lemma iUnion_range_ovals (i : Fin 2) :
    ⋃ b, range (chainLoop fun k => closurePiece (ovalCycle i b k)) = closedState i i := by
  simp only [range_oval, closedState, image_iUnion, iUnion_union_distrib]

lemma iUnion_range_mixed :
    ⋃ _ : Fin 1, range (chainLoop fun k => closurePiece (mixedCycle k)) = closedState 0 1 := by
  rw [iUnion_const, range_chainLoop_closure (isChain_closurePiece (i := 0) (j := 1)
    (q := mixedCycle) isClosureCycle_mixed.1 isClosureCycle_mixed.2)]
  simp only [image_closurePiece, closedState, image_iUnion]
  have e : ∀ m b, (fun w => cond false (conj w) w) '' (topPiece m b '' Icc (-4) 4) =
      topPiece m b '' Icc (-4) 4 := fun m b => image_id' _
  refine Subset.antisymm (iUnion_subset fun k => ?_) (union_subset (iUnion_subset fun b => ?_)
    (iUnion_subset fun b => ?_))
  · fin_cases k
    · exact (e 0 0).subset.trans ((subset_iUnion (fun b => topPiece 0 b '' Icc (-4) 4) 0).trans
        subset_union_left)
    · exact (subset_iUnion (fun b => conj '' (topPiece 1 b '' Icc (-4) 4)) 0).trans
        subset_union_right
    · exact (e 0 1).subset.trans ((subset_iUnion (fun b => topPiece 0 b '' Icc (-4) 4) 1).trans
        subset_union_left)
    · exact (subset_iUnion (fun b => conj '' (topPiece 1 b '' Icc (-4) 4)) 1).trans
        subset_union_right
  · fin_cases b
    · exact subset_iUnion_of_subset (0 : ZMod 4) (e 0 0).superset
    · exact subset_iUnion_of_subset (2 : ZMod 4) (e 0 1).superset
  · fin_cases b
    · exact subset_iUnion_of_subset (1 : ZMod 4) subset_rfl
    · exact subset_iUnion_of_subset (3 : ZMod 4) subset_rfl

/-- Each closure carries a framed link, of one component if the states differ and of two
otherwise. -/
theorem exists_link_closedState (i j : Fin 2) :
    ∃ L : FramedLink (𝓡 3) FrameParity.E3,
      L.numComponents = (if i = j then 2 else 1) ∧
        L.support = framedPoint '' closedState i j := by
  have hmixed := isCurveSystem_mixed
  have hconj : IsCurveSystem (fun _ : Fin 1 => (1 : ℝ))
      fun _ t => conj (chainLoop (fun k => closurePiece (mixedCycle k)) t) :=
    { contDiff := fun k => Complex.conjCLE.contDiff.comp (hmixed.contDiff k)
      periodic := fun k t => congrArg conj (hmixed.periodic k t)
      deriv_ne := fun k t => by
        have h := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t
          ((hmixed.contDiff k).differentiable (by simp) t).hasDerivAt).deriv
        exact h ▸ fun e => hmixed.deriv_ne k t (by simpa using e)
      inj := fun k l s t h => hmixed.inj k l s t ((starRingEnd ℂ).injective h)
      proper := fun k C hC => by
        obtain ⟨S, hS, h⟩ := hmixed.proper k (conj '' C) (hC.image Complex.continuous_conj)
        exact ⟨S, hS, fun s hs => h s ⟨_, hs, Complex.conj_conj _⟩⟩ }
  fin_cases i <;> fin_cases j
  · obtain ⟨L, hn, hL⟩ := exists_link_of_curves (isCurveSystem_ovals 0)
    exact ⟨L, hn, hL.trans (congrArg _ (iUnion_range_ovals 0))⟩
  · obtain ⟨L, hn, hL⟩ := exists_link_of_curves hmixed
    exact ⟨L, hn, hL.trans (congrArg _ iUnion_range_mixed)⟩
  · obtain ⟨L, hn, hL⟩ := exists_link_of_curves hconj
    refine ⟨L, hn, hL.trans (congrArg _ ?_)⟩
    show _ = closedState 1 0
    rw [← image_conj_closedState, ← iUnion_range_mixed, image_iUnion]
    exact iUnion_congr fun _ => range_comp conj _
  · obtain ⟨L, hn, hL⟩ := exists_link_of_curves (isCurveSystem_ovals 1)
    exact ⟨L, hn, hL.trans (congrArg _ (iUnion_range_ovals 1))⟩

end Canon.Skein.PlanePicture

end
