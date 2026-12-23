import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.LoopRemoval
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.Resolved

/-!
# The free oval of a smoothed crossing

The oval between the upper arch of a smoothed crossing and the cap over the same pair of strands
is a loop of the picture in a rectangle above the crossing, so it is a factor.

## Main results

* `Canon.Skein.PlanePicture.exists_oval_removal`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.PlanePicture

open FrameParity PlaneCurves

/-- The four pieces of the oval: the arch, the right side, the cap and the left side. -/
def ovalPiece (c : ℝ) : ZMod 4 → ℝ → ℂ :=
  ![fun t => archPoint c 1 true (3 / 16 * t), fun t => ⟨c + 1 / 2, 3 / 2 + 3 / 16 * t⟩,
    fun t => cap c 1 3 (-(3 / 16 * t)), fun t => ⟨c - 1 / 2, 3 / 2 - 3 / 16 * t⟩]

lemma ovalPiece_zero (c t : ℝ) : ovalPiece c 0 t = ⟨c + shoulder (3 / 16 * t), arch (3 / 16 * t)⟩ :=
  archPoint_true_apply c _

lemma ovalPiece_one (c t : ℝ) : ovalPiece c 1 t = ⟨c + 1 / 2, 3 / 2 + 3 / 16 * t⟩ := rfl

lemma ovalPiece_two (c t : ℝ) : ovalPiece c 2 t = cap c 1 3 (-(3 / 16 * t)) := rfl

lemma ovalPiece_three (c t : ℝ) : ovalPiece c 3 t = ⟨c - 1 / 2, 3 / 2 - 3 / 16 * t⟩ := rfl

lemma cap_side_point (c : ℝ) {u : ℝ} (h : 1 / 2 ≤ |u|) (h' : |u| ≤ 1) :
    (cap c 1 3 u).re = (if 0 ≤ u then c + 1 / 2 else c - 1 / 2) ∧ (cap c 1 3 u).im = 3 - |u| := by
  refine ⟨?_, by rw [(cap_side h).2, plateau_of_le h', mul_one]⟩
  split_ifs with h0
  · exact cap_re_of_ge (by rwa [abs_of_nonneg h0] at h)
  · exact cap_re_of_le (by rw [abs_of_neg (not_le.1 h0)] at h; linarith)

/-- A point on the sides of the oval or in one of its two middles, but not in two places. -/
lemma ovalPiece_cases (c : ℝ) (k : ZMod 4) {a : ℝ} (ha : a ∈ Icc (-4 : ℝ) 4) :
    (k = 0 ∧ |a| < 8 / 3 ∧ ovalPiece c k a ∈ archTop c) ∨
    (k = 2 ∧ |a| < 8 / 3 ∧ ovalPiece c k a ∈ capTop c 1 3) ∨
    (((ovalPiece c k a).re = c + 1 / 2 ∨ (ovalPiece c k a).re = c - 1 / 2) ∧
      1 / 2 ≤ (ovalPiece c k a).im ∧ (ovalPiece c k a).im ≤ 5 / 2) := by
  obtain ⟨a1, a2⟩ := ha
  fin_cases k
  · rcases lt_or_ge |a| (8 / 3) with h | h
    · refine .inl ⟨rfl, h, ⟨3 / 16 * a, ?_, rfl⟩⟩
      obtain ⟨h1, h2⟩ := abs_lt.1 h
      constructor <;> linarith
    · refine .inr (.inr ?_)
      show (((ovalPiece c 0 a).re = c + 1 / 2 ∨ (ovalPiece c 0 a).re = c - 1 / 2) ∧
        1 / 2 ≤ (ovalPiece c 0 a).im ∧ (ovalPiece c 0 a).im ≤ 5 / 2)
      rw [ovalPiece_zero]
      rcases le_abs'.1 h with h' | h'
      · have e : shoulder (3 / 16 * a) = -(1 / 2) := shoulder_of_le (by linarith)
        have e' : arch (3 / 16 * a) = -(3 / 16 * a) := by
          rw [arch_of_le (le_abs'.2 (.inl (by linarith))), abs_of_neg (by linarith)]
        exact ⟨.inr (by simp only [e]; ring), by simp only [e']; linarith,
          by simp only [e']; linarith⟩
      · have e : shoulder (3 / 16 * a) = 1 / 2 := shoulder_of_ge (by linarith)
        have e' : arch (3 / 16 * a) = 3 / 16 * a := by
          rw [arch_of_le (le_abs'.2 (.inr (by linarith))), abs_of_pos (by linarith)]
        exact ⟨.inl (by simp only [e]), by simp only [e']; linarith,
          by simp only [e']; linarith⟩
  · exact .inr (.inr ⟨.inl rfl, show 1 / 2 ≤ 3 / 2 + 3 / 16 * a by linarith,
      show 3 / 2 + 3 / 16 * a ≤ 5 / 2 by linarith⟩)
  · rcases lt_or_ge |a| (8 / 3) with h | h
    · refine .inr (.inl ⟨rfl, h, ⟨-(3 / 16 * a), ?_, rfl⟩⟩)
      obtain ⟨h1, h2⟩ := abs_lt.1 h
      constructor <;> linarith
    · refine .inr (.inr ?_)
      show (((ovalPiece c 2 a).re = c + 1 / 2 ∨ (ovalPiece c 2 a).re = c - 1 / 2) ∧
        1 / 2 ≤ (ovalPiece c 2 a).im ∧ (ovalPiece c 2 a).im ≤ 5 / 2)
      have hu : |-(3 / 16 * a)| = 3 / 16 * |a| := by rw [abs_neg, abs_mul]; norm_num
      have ha4 : |a| ≤ 4 := abs_le.2 ⟨a1, a2⟩
      obtain ⟨e, e'⟩ := cap_side_point c (u := -(3 / 16 * a)) (by rw [hu]; linarith)
        (by rw [hu]; linarith)
      rw [hu] at e'
      rw [ovalPiece_two]
      refine ⟨?_, by rw [e']; linarith, by rw [e']; linarith⟩
      rw [e]
      split_ifs
      exacts [.inl rfl, .inr rfl]
  · exact .inr (.inr ⟨.inr rfl, show 1 / 2 ≤ 3 / 2 - 3 / 16 * a by linarith,
      show 3 / 2 - 3 / 16 * a ≤ 5 / 2 by linarith⟩)

/-- The piece and the time at which the oval passes a point on its sides. -/
def sidePlace (c : ℝ) (w : ℂ) : ZMod 4 × ℝ :=
  if w.re = c + 1 / 2 then
    if w.im < 3 / 4 then (0, 16 / 3 * w.im)
    else if w.im < 9 / 4 then (1, 16 / 3 * (w.im - 3 / 2)) else (2, -(16 / 3 * (3 - w.im)))
  else
    if w.im ≤ 3 / 4 then (0, -(16 / 3 * w.im))
    else if w.im ≤ 9 / 4 then (3, 16 / 3 * (3 / 2 - w.im)) else (2, 16 / 3 * (3 - w.im))

lemma sidePlace_right {c z : ℝ} :
    sidePlace c ⟨c + 1 / 2, z⟩ = if z < 3 / 4 then (0, 16 / 3 * z)
      else if z < 9 / 4 then (1, 16 / 3 * (z - 3 / 2)) else (2, -(16 / 3 * (3 - z))) :=
  if_pos rfl

lemma sidePlace_left {c z : ℝ} :
    sidePlace c ⟨c - 1 / 2, z⟩ = if z ≤ 3 / 4 then (0, -(16 / 3 * z))
      else if z ≤ 9 / 4 then (3, 16 / 3 * (3 / 2 - z)) else (2, 16 / 3 * (3 - z)) :=
  if_neg (show c - 1 / 2 ≠ c + 1 / 2 by linarith)

lemma sidePlace_ovalPiece (c : ℝ) (k : ZMod 4) {a : ℝ} (ha : a ∈ Ico (-4 : ℝ) 4)
    (hre : (ovalPiece c k a).re = c + 1 / 2 ∨ (ovalPiece c k a).re = c - 1 / 2) :
    sidePlace c (ovalPiece c k a) = (k, a) := by
  obtain ⟨a1, a2⟩ := ha
  fin_cases k
  · change (ovalPiece c 0 a).re = _ ∨ (ovalPiece c 0 a).re = _ at hre
    show sidePlace c (ovalPiece c 0 a) = (0, a)
    rw [ovalPiece_zero] at hre ⊢
    rcases lt_or_ge |3 / 16 * a| (1 / 2) with h | h
    · obtain ⟨h1, h2⟩ := abs_lt.1 (abs_shoulder_lt h)
      rcases hre with e | e <;> simp at e <;> linarith
    rw [arch_of_le h]
    rcases le_abs'.1 h with h' | h'
    · rw [shoulder_of_le h', ← sub_eq_add_neg, sidePlace_left, abs_of_neg (by linarith),
        if_pos (by linarith)]
      exact Prod.ext rfl (by ring)
    · rw [shoulder_of_ge h', sidePlace_right, abs_of_pos (by linarith), if_pos (by linarith)]
      exact Prod.ext rfl (by ring)
  · show sidePlace c ⟨c + 1 / 2, 3 / 2 + 3 / 16 * a⟩ = (1, a)
    rw [sidePlace_right, if_neg (by linarith), if_pos (by linarith)]
    exact Prod.ext rfl (by ring)
  · change (ovalPiece c 2 a).re = _ ∨ (ovalPiece c 2 a).re = _ at hre
    show sidePlace c (ovalPiece c 2 a) = (2, a)
    rw [ovalPiece_two] at hre ⊢
    rcases lt_or_ge |-(3 / 16 * a)| (1 / 2) with h | h
    · obtain ⟨h1, h2⟩ := abs_lt.1 (cap_core (c := c) (h := 3) one_pos h).1
      rcases hre with e | e <;> linarith
    obtain ⟨e, e'⟩ := cap_side_point c h (by rw [abs_le]; constructor <;> linarith)
    rcases le_abs'.1 h with h' | h'
    · rw [if_neg (by linarith)] at e
      rw [abs_of_neg (by linarith)] at e'
      rw [show cap c 1 3 (-(3 / 16 * a)) = ⟨c - 1 / 2, 3 - - -(3 / 16 * a)⟩ from
        Complex.ext e e', sidePlace_left, if_neg (by linarith), if_neg (by linarith)]
      exact Prod.ext rfl (by ring)
    · rw [if_pos (by linarith)] at e
      rw [abs_of_pos (by linarith)] at e'
      rw [show cap c 1 3 (-(3 / 16 * a)) = ⟨c + 1 / 2, 3 - -(3 / 16 * a)⟩ from
        Complex.ext e e', sidePlace_right, if_neg (by linarith), if_neg (by linarith)]
      exact Prod.ext rfl (by ring)
  · show sidePlace c ⟨c - 1 / 2, 3 / 2 - 3 / 16 * a⟩ = (3, a)
    rw [sidePlace_left, if_neg (by linarith), if_pos (by linarith)]
    exact Prod.ext rfl (by ring)

lemma isChain_ovalPiece (c : ℝ) : IsChain (ovalPiece c) where
  contDiff k := by
    have h : ContDiff ℝ ∞ fun t : ℝ => (3 / 16 : ℝ) * t := contDiff_const.mul contDiff_id
    fin_cases k
    · show ContDiff ℝ ∞ (ovalPiece c 0)
      simp only [funext (ovalPiece_zero c)]
      exact contDiff_mk (contDiff_const.add (contDiff_shoulder.comp h)) (contDiff_arch.comp h)
    · exact contDiff_mk contDiff_const (contDiff_const.add h)
    · exact (contDiff_cap c 1 3).comp h.neg
    · exact contDiff_mk contDiff_const (contDiff_const.sub h)
  join k s hs := by
    obtain ⟨s1, s2⟩ := abs_lt.1 hs
    have hp : |3 / 16 * (4 + s)| = 3 / 4 + 3 / 16 * s := by rw [abs_of_pos (by linarith)]; ring
    have hm : |3 / 16 * (-4 + s)| = 3 / 4 - 3 / 16 * s := by rw [abs_of_neg (by linarith)]; ring
    fin_cases k
    · show ovalPiece c 0 (4 + s) = ovalPiece c 1 (-4 + s)
      rw [ovalPiece_zero, ovalPiece_one, shoulder_of_ge (by linarith), arch_of_le (by linarith),
        hp]
      exact Complex.ext rfl (by ring)
    · show ovalPiece c 1 (4 + s) = ovalPiece c 2 (-4 + s)
      obtain ⟨e, e'⟩ := cap_side_point c (u := -(3 / 16 * (-4 + s))) (by rw [abs_neg, hm]; linarith)
        (by rw [abs_neg, hm]; linarith)
      rw [ovalPiece_one, ovalPiece_two]
      exact Complex.ext (by rw [e, if_pos (by linarith)]) (by rw [e', abs_neg, hm]; ring)
    · show ovalPiece c 2 (4 + s) = ovalPiece c 3 (-4 + s)
      obtain ⟨e, e'⟩ := cap_side_point c (u := -(3 / 16 * (4 + s))) (by rw [abs_neg, hp]; linarith)
        (by rw [abs_neg, hp]; linarith)
      rw [ovalPiece_two, ovalPiece_three]
      exact Complex.ext (by rw [e, if_neg (by linarith)]) (by rw [e', abs_neg, hp]; ring)
    · show ovalPiece c 3 (4 + s) = ovalPiece c 0 (-4 + s)
      rw [ovalPiece_three, ovalPiece_zero, shoulder_of_le (by linarith),
        arch_of_le (by linarith), hm]
      exact Complex.ext (by ring) (by ring)
  inj k l a b ha hb h := by
    rcases ovalPiece_cases c k (Ico_subset_Icc_self ha) with
      ⟨rfl, ka, hk⟩ | ⟨rfl, ka, hk⟩ | hk <;>
    rcases ovalPiece_cases c l (Ico_subset_Icc_self hb) with
      ⟨rfl, la, hl⟩ | ⟨rfl, la, hl⟩ | hl
    · rw [ovalPiece_zero, ovalPiece_zero, Complex.mk.injEq, add_right_inj] at h
      obtain ⟨a1, a2⟩ := abs_lt.1 ka
      obtain ⟨b1, b2⟩ := abs_lt.1 la
      have := strictMonoOn_shoulder.injOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h.1
      exact ⟨rfl, by linarith⟩
    · linarith [(archTop_bounds hk).2.2.2, (capTop_bounds one_pos hl).2.2.1,
        congrArg Complex.im h]
    · have := congrArg Complex.re h
      rcases hl.1 with e | e <;> linarith [(archTop_bounds hk).1, (archTop_bounds hk).2.1]
    · linarith [(archTop_bounds hl).2.2.2, (capTop_bounds one_pos hk).2.2.1,
        congrArg Complex.im h]
    · rw [ovalPiece_two, ovalPiece_two] at h
      have := injective_cap one_pos (by norm_num : (0 : ℝ) ≤ 3) h
      exact ⟨rfl, by linarith⟩
    · have := congrArg Complex.re h
      rcases hl.1 with e | e <;>
        linarith [(capTop_bounds one_pos hk).1, (capTop_bounds one_pos hk).2.1]
    · have := congrArg Complex.re h
      rcases hk.1 with e | e <;> linarith [(archTop_bounds hl).1, (archTop_bounds hl).2.1]
    · have := congrArg Complex.re h
      rcases hk.1 with e | e <;>
        linarith [(capTop_bounds one_pos hl).1, (capTop_bounds one_pos hl).2.1]
    · have e := sidePlace_ovalPiece c k ha hk.1
      rw [h, sidePlace_ovalPiece c l hb hl.1, Prod.ext_iff] at e
      exact ⟨e.1.symm, e.2.symm⟩
  deriv_ne k u hu := by
    have hd : HasDerivAt (fun t : ℝ => 3 / 16 * t) (3 / 16) u := by
      simpa using (hasDerivAt_id u).const_mul (3 / 16 : ℝ)
    fin_cases k
    · show deriv (fun t => archPoint c 1 true (3 / 16 * t)) u ≠ 0
      have h := (isCurveSystem_arches c ⟨zero_le_one, le_rfl⟩).deriv_ne true (3 / 16 * u)
      have hcd := ((contDiff_mk (contDiff_const.add contDiff_shoulder) contDiff_arch :
        ContDiff ℝ ∞ fun x => (⟨c + shoulder x, arch x⟩ : ℂ)).differentiable (by simp)
          (3 / 16 * u)).hasDerivAt
      simp only [← archPoint_true_apply] at hcd
      have e := (hcd.scomp u hd).deriv
      simp only [comp_def] at e
      rw [e]
      exact smul_ne_zero (by norm_num) h
    · show deriv (fun t => (⟨c + 1 / 2, 3 / 2 + 3 / 16 * t⟩ : ℂ)) u ≠ 0
      rw [(hasDerivAt_mk (hasDerivAt_const _ _) (hd.const_add _)).deriv]
      exact fun h => by simpa using congrArg Complex.im h
    · show deriv (fun t => cap c 1 3 (-(3 / 16 * t))) u ≠ 0
      have e := ((((contDiff_cap c 1 3).differentiable (by simp) _).hasDerivAt).scomp u
        (h := fun t : ℝ => -(3 / 16 * t)) hd.neg).deriv
      simp only [comp_def] at e
      rw [e]
      exact smul_ne_zero (by norm_num) (deriv_cap_ne one_pos (by norm_num) _)
    · show deriv (fun t => (⟨c - 1 / 2, 3 / 2 - 3 / 16 * t⟩ : ℂ)) u ≠ 0
      rw [(hasDerivAt_mk (hasDerivAt_const _ _) (hd.const_sub _)).deriv]
      exact fun h => by simpa using congrArg Complex.im h

lemma range_chainLoop_oval (c : ℝ) : range (chainLoop (ovalPiece c)) = oval c := by
  rw [range_chainLoop_closure (isChain_ovalPiece c)]
  refine Subset.antisymm (iUnion_subset fun k => ?_) ?_
  · rintro _ ⟨a, ha, rfl⟩
    rcases ovalPiece_cases c k ha with ⟨-, -, h⟩ | ⟨-, -, h⟩ | h
    exacts [.inl (.inl h), .inl (.inr h), .inr h]
  · rintro w ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨hre, h1, h2⟩)
    · exact mem_iUnion.2 ⟨0, 16 / 3 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        by rw [ovalPiece_zero, archPoint_true_apply]; ring_nf⟩
    · exact mem_iUnion.2 ⟨2, -(16 / 3 * t), ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        by rw [ovalPiece_two]; ring_nf⟩
    · -- the sides, below, in the middle and above
      rcases le_or_gt w.im (3 / 4) with hlo | hlo
      · have ha : |w.im| = w.im := abs_of_nonneg (by linarith)
        rcases hre with hre | hre
        · refine mem_iUnion.2 ⟨0, 16 / 3 * w.im, ⟨by linarith, by linarith⟩, ?_⟩
          rw [ovalPiece_zero, show 3 / 16 * (16 / 3 * w.im) = w.im by ring,
            shoulder_of_ge h1, arch_of_le (by rw [ha]; exact h1), ha]
          exact Complex.ext hre.symm rfl
        · refine mem_iUnion.2 ⟨0, -(16 / 3 * w.im), ⟨by linarith, by linarith⟩, ?_⟩
          rw [ovalPiece_zero, show 3 / 16 * -(16 / 3 * w.im) = -w.im by ring,
            shoulder_of_le (by linarith), arch_neg, arch_of_le (by rw [ha]; exact h1), ha]
          exact Complex.ext (by rw [hre]; ring) rfl
      rcases le_or_gt w.im (9 / 4) with hhi | hhi
      · rcases hre with hre | hre
        · exact mem_iUnion.2 ⟨1, 16 / 3 * (w.im - 3 / 2), ⟨by linarith, by linarith⟩, by
            rw [ovalPiece_one]; exact Complex.ext hre.symm (by ring)⟩
        · exact mem_iUnion.2 ⟨3, 16 / 3 * (3 / 2 - w.im), ⟨by linarith, by linarith⟩, by
            rw [ovalPiece_three]; exact Complex.ext hre.symm (by ring)⟩
      have hu : |3 - w.im| = 3 - w.im := abs_of_nonneg (by linarith)
      rcases hre with hre | hre
      · refine mem_iUnion.2 ⟨2, -(16 / 3 * (3 - w.im)), ⟨by linarith, by linarith⟩, ?_⟩
        rw [ovalPiece_two, show -(3 / 16 * -(16 / 3 * (3 - w.im))) = 3 - w.im by ring]
        obtain ⟨e, e'⟩ := cap_side_point c (u := 3 - w.im) (by linarith) (by linarith)
        exact Complex.ext (by rw [e, if_pos (by linarith), hre]) (by rw [e', hu]; ring)
      · refine mem_iUnion.2 ⟨2, 16 / 3 * (3 - w.im), ⟨by linarith, by linarith⟩, ?_⟩
        rw [ovalPiece_two, show -(3 / 16 * (16 / 3 * (3 - w.im))) = -(3 - w.im) by ring]
        obtain ⟨e, e'⟩ := cap_side_point c (u := -(3 - w.im)) (by rw [abs_neg]; linarith)
          (by rw [abs_neg]; linarith)
        exact Complex.ext (by rw [e, if_neg (by linarith), hre]) (by rw [e', abs_neg, hu]; ring)

lemma isLoop_oval (c : ℝ) : IsLoop (chainLoop (ovalPiece c)) := by
  have h := IsChain.isCurveSystem (ι := Unit) (p := fun _ => ovalPiece c)
    (fun _ => isChain_ovalPiece c) fun _ _ _ _ _ _ _ _ _ => rfl
  exact ⟨h.contDiff (), periodic_chainLoop _, fun s t e => by
    obtain ⟨-, m, hm⟩ := h.inj () () s t e
    exact ⟨m, by simpa using hm⟩, h.deriv_ne ()⟩

/-- **The oval of a smoothed crossing is a factor.** -/
theorem exists_oval_removal {R : Type*} [CommRing R] {A : Rˣ} (c : ℝ)
    {Q : Set (TangentBundle (𝓡 3) E3)}
    (hQ : ∀ p ∈ Q, shadow p.proj ∉ rectangle ⟨c, 7 / 4⟩ (3 / 4) (7 / 4))
    {L : FramedLink (𝓡 3) E3} (hL : L.support = Q ∪ framedPoint '' oval c) :
    ∃ L₀ : FramedLink (𝓡 3) E3, L₀.support = Q ∧
      SkeinModule.mk (standardOrientation 3) R A L =
        -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • SkeinModule.mk (standardOrientation 3) R A L₀ := by
  rw [← range_chainLoop_oval] at hL
  have hin : range (chainLoop (ovalPiece c)) ⊆ rectangle ⟨c, 7 / 4⟩ (3 / 4) (7 / 4) := by
    rw [range_chainLoop_oval]
    rintro w ((h | h) | ⟨h, h1, h2⟩)
    · obtain ⟨a, b, d, e⟩ := archTop_bounds h
      exact ⟨abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩,
        abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩⟩
    · obtain ⟨a, b, d, e⟩ := capTop_bounds one_pos h
      exact ⟨abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩,
        abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩⟩
    · refine ⟨?_, abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩⟩
      rcases h with h | h <;> norm_num [h]
  obtain ⟨L₀, hL₀⟩ := exists_rest_link (isLoop_oval c).contDiff.continuous
    (isLoop_oval c).periodic hin hQ hL
  exact ⟨L₀, hL₀, exists_loop_removal (isLoop_oval c) (by norm_num) (by norm_num) hin hQ hL₀ hL⟩

end Canon.Skein.PlanePicture

end
