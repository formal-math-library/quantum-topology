import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.EightIsotopy

/-!
# The plumbed stack of longitude and meridian

When the longitude and the meridian are pushed apart by the normal, the plumbing takes their
stack to two ovals around one puncture each, with disjoint projections. They are isotopic to the
stack of the two inner loops.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set

namespace Canon.Skein.TwicePuncturedDisc

open Skein.Torus

/-- The sides of the two ovals: `1` for the left one, `-1` for the right one. -/
def side : Fin 2 → ℝ := ![1, -1]

/-- The oval on side `i` at stage `u` of rounding. -/
def ovalShape (a d q : ℝ) (i : Fin 2) (u t : ℝ) : (ℝ × ℝ) × ℝ :=
  ((side i * (-(3 + u) / 2 + ((1 - u) * (3 / 2 + 2 * a * d * q) + u) * cos (2 * π * t)),
    side i * (((1 - u) * (3 / 2 + a * d * q) + u) * sin (2 * π * t))),
    (1 - u) * (1 / 2 + (a + 3 / 2 * d * q) * sin (2 * π * t)) + u * (1 / 2 + side i / 4))

/-- Its framing. -/
def ovalFrame (a d : ℝ) (i : Fin 2) (u t : ℝ) : (ℝ × ℝ) × ℝ :=
  (((1 - u) * d * a * cos (2 * π * t), (1 - u) * (d / 2) * a * sin (2 * π * t)),
    (1 - u) * (d / 2) * (side i * (3 / 2 * sin (2 * π * t))) + u / 2)

lemma contDiff_ovalShape (a d q : ℝ) (i : Fin 2) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => ovalShape a d q i (u p) p.2 := by
  unfold ovalShape
  fun_prop

lemma contDiff_ovalFrame (a d : ℝ) (i : Fin 2) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => ovalFrame a d i (u p) p.2 := by
  unfold ovalFrame
  fun_prop

/-- Bounds on the push. -/
lemma oval_bounds {a d q u : ℝ} (ha : a ^ 2 = 1 / 100) (hd : d ∈ Ioc (0 : ℝ) 1)
    (hq : q ^ 2 = 1 / 16) (haq : a * q < 0) (hu : u ∈ Icc (0 : ℝ) 1) :
    (a * d * q < 0 ∧ -(1 / 40) ≤ a * d * q ∧ |a + 3 / 2 * d * q| < 1 / 2) ∧
      (1 ≤ (1 - u) * (3 / 2 + 2 * a * d * q) + u ∧
        (1 - u) * (3 / 2 + 2 * a * d * q) + u < (3 + u) / 2 ∧
        (1 - u) * (3 / 2 + 2 * a * d * q) + u ≤ (3 - u) / 2) ∧
      (1 ≤ (1 - u) * (3 / 2 + a * d * q) + u ∧ (1 - u) * (3 / 2 + a * d * q) + u ≤ 3 / 2) := by
  have haq' : a * q = -(1 / 40) := by
    have h : (a * q) ^ 2 = (1 / 40) ^ 2 := by rw [mul_pow, ha, hq]; norm_num
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h <;> linarith
  have hp : a * d * q = -(1 / 40) * d := by rw [mul_right_comm, haq']
  have hp2 : 2 * a * d * q = -(1 / 20) * d := by linear_combination 2 * hp
  refine ⟨⟨by rw [hp]; linarith [hd.1], by rw [hp]; linarith [hd.2], ?_⟩, ?_, ?_⟩
  · rw [← sqrt_sq_eq_abs, sqrt_lt' (by norm_num)]
    have : (a + 3 / 2 * d * q) ^ 2 = 1 / 100 - 3 / 40 * d + 9 / 64 * d ^ 2 := by
      linear_combination ha + 3 * hp + 9 / 4 * d ^ 2 * hq
    rw [this]
    nlinarith [hd.1, hd.2]
  · rw [hp2]
    refine ⟨?_, ?_, ?_⟩ <;>
      nlinarith [hd.1, hd.2, hu.1, hu.2, mul_nonneg (sub_nonneg.2 hu.2) hd.1.le,
        mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hd.2)]
  · rw [hp]
    constructor <;>
      nlinarith [hd.1, hd.2, hu.1, hu.2, mul_nonneg (sub_nonneg.2 hu.2) hd.1.le,
        mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hd.2)]

lemma side_eq (i : Fin 2) : side i = 1 ∨ side i = -1 := by
  fin_cases i <;> simp [side]

/-- An oval of the family lies in the disc region. -/
lemma oval_mem_discRegion {s R Q u h C S : ℝ} (hs : s = 1 ∨ s = -1) (hR1 : 1 ≤ R)
    (hR2 : R < (3 + u) / 2) (hR3 : R ≤ (3 - u) / 2) (hQ1 : 1 ≤ Q) (hQ2 : Q ≤ 3 / 2)
    (hu : u ∈ Icc (0 : ℝ) 1) (e : S ^ 2 + C ^ 2 = 1) (hh : |h| < 1 / 2) :
    ((s * (-(3 + u) / 2 + R * C), s * (Q * S)), (1 - u) * (1 / 2 + h * S) + u * (1 / 2 + s / 4))
      ∈ discRegion := by
  have hC : |C| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hS : |S| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  rw [abs_le] at hC hS
  have hRC : R * C ≤ R := mul_le_of_le_one_right (by linarith) hC.2
  have hRC' : -R ≤ R * C := by nlinarith
  have hs2 : s ^ 2 = 1 := sq_eq_one_iff.2 hs
  refine ⟨mem_twicePuncturedDisc.2 ⟨?_, ?_, ?_⟩, ?_⟩
  · show (s * (-(3 + u) / 2 + R * C)) ^ 2 + (s * (Q * S)) ^ 2 < 16
    rw [mul_pow, mul_pow s, hs2, one_mul, one_mul]
    have b1 : (-(3 + u) / 2 + R * C) ^ 2 ≤ 3 ^ 2 :=
      sq_le_sq' (by linarith) (by linarith [hu.1])
    have b2 : (Q * S) ^ 2 ≤ (3 / 2) ^ 2 := sq_le_sq' (by nlinarith) (by nlinarith)
    linarith
  iterate 2
    intro h'
    simp only [Prod.mk.injEq] at h'
    obtain ⟨hx, hy⟩ := h'
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have h0 : S = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 hy).resolve_left hs0)).resolve_left (by linarith)
    rw [h0] at e
    rcases sq_eq_one_iff.1 (show C ^ 2 = 1 by linarith) with c | c <;> rw [c] at hx <;>
      rcases hs with rfl | rfl <;> linarith [hu.1, hu.2]
  have hhS : |h * S| < 1 / 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 hS)).trans_lt hh
  rw [abs_lt] at hhS
  show 0 < _ ∧ _ < 1
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · constructor <;> rcases hs with rfl | rfl <;> norm_num
  · constructor <;> rcases hs with rfl | rfl <;> nlinarith [hu.1]

/-- The velocity of an oval, together with its framing, is independent. -/
lemma oval_independent {a d q u : ℝ} (i : Fin 2) (ha : a ≠ 0) (hd : 0 < d) (hu : u ≤ 1)
    (hR : (1 - u) * (3 / 2 + 2 * a * d * q) + u ≠ 0)
    (hQ : 0 < (1 - u) * (3 / 2 + a * d * q) + u)
    (hRQ : 0 < (1 - u) * (3 / 2 + 2 * a * d * q) + u) (t : ℝ) :
    LinearIndependent ℝ ![deriv (ovalShape a d q i u) t, ovalFrame a d i u t] := by
  set R := (1 - u) * (3 / 2 + 2 * a * d * q) + u
  set Q := (1 - u) * (3 / 2 + a * d * q) + u
  have hs : side i ≠ 0 := by rcases side_eq i with h | h <;> simp [h]
  have hV : HasDerivAt (ovalShape a d q i u)
      ((side i * (R * (-(2 * π) * sin (2 * π * t))), side i * (Q * (2 * π * cos (2 * π * t)))),
        (1 - u) * ((a + 3 / 2 * d * q) * (2 * π * cos (2 * π * t)))) t :=
    ((((hasDerivAt_cos_two_pi_mul t).const_mul R).const_add (-(3 + u) / 2)).const_mul
        (side i)).prodMk (((hasDerivAt_sin_two_pi_mul t).const_mul Q).const_mul (side i))
      |>.prodMk ((((hasDerivAt_sin_two_pi_mul t).const_mul (a + 3 / 2 * d * q)).const_add
        (1 / 2)).const_mul (1 - u) |>.add_const (u * (1 / 2 + side i / 4)))
  rw [hV.deriv]
  have e := sin_sq_add_cos_sq (2 * π * t)
  set C := cos (2 * π * t) with hC
  set S := sin (2 * π * t) with hS
  have hpos : 0 < R * S ^ 2 + 2 * Q * C ^ 2 := by
    rcases eq_or_ne S 0 with h | h
    · rw [h] at e ⊢
      have : C ^ 2 = 1 := by linarith
      rw [this]; linarith
    · nlinarith [mul_pos hRQ (sq_pos_of_ne_zero h), mul_nonneg hQ.le (sq_nonneg C)]
  refine independent_of_cross (fun h => ?_) ?_
  · simp only [Prod.mk_eq_zero, mul_eq_zero, hs, false_or, neg_eq_zero, two_pi_pos.ne', hR,
      hQ.ne'] at h
    rw [h.1, h.2] at e
    norm_num at e
  · rcases eq_or_lt_of_le hu with rfl | hu1
    · exact .inr ⟨by simp [ovalFrame], by simp [ovalFrame]⟩
    · left
      have key : side i * (1 - u) * d * a * π * (R * S ^ 2 + 2 * Q * C ^ 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs
          (sub_pos.2 hu1).ne') hd.ne') ha) pi_ne_zero) hpos.ne'
      refine fun h => key ?_
      simp only [ovalFrame, ← hC, ← hS] at h
      linear_combination -h

lemma isDiscSpaceLink_oval {a d q u : ℝ} (ha : a ^ 2 = 1 / 100) (hd : d ∈ Ioc (0 : ℝ) 1)
    (hq : q ^ 2 = 1 / 16) (haq : a * q < 0) (hu : u ∈ Icc (0 : ℝ) 1) :
    IsDiscSpaceLink (fun i => ovalShape a d q i u) fun i => ovalFrame a d i u := by
  obtain ⟨⟨-, -, hh⟩, ⟨hR1, hR2, hR3⟩, hQ1, hQ2⟩ := oval_bounds ha hd hq haq hu
  have ha0 : a ≠ 0 := left_ne_zero_of_mul haq.ne
  refine ⟨fun i => ?_, fun i => ?_, fun i t => ?_, fun i t => ?_, fun i t => ?_,
    fun i j s t h => ?_, fun i t =>
      oval_independent i ha0 hd.1 hu.2 (by linarith) (by linarith) (by linarith) t⟩
  · unfold ovalShape; fun_prop
  · unfold ovalFrame; fun_prop
  · exact oval_mem_discRegion (side_eq i) hR1 hR2 hR3 hQ1 hQ2 hu
      (sin_sq_add_cos_sq (2 * π * t)) hh
  · simp only [ovalShape, sin_two_pi_mul_add_one, cos_two_pi_mul_add_one]
  · simp only [ovalFrame, sin_two_pi_mul_add_one, cos_two_pi_mul_add_one]
  · simp only [ovalShape, Prod.mk.injEq] at h
    obtain ⟨⟨hx, hy⟩, -⟩ := h
    have hneg : ∀ t, -(3 + u) / 2 +
        ((1 - u) * (3 / 2 + 2 * a * d * q) + u) * cos (2 * π * t) < 0 := fun t => by
      nlinarith [cos_le_one (2 * π * t)]
    have hij : i = j := by
      have hs := hneg s
      have ht := hneg t
      fin_cases i <;> fin_cases j <;> simp [side] at hx <;> first | rfl | linarith
    subst hij
    have hs : side i ≠ 0 := by rcases side_eq i with h | h <;> simp [h]
    have hC := mul_left_cancel₀ hs hx
    exact ⟨rfl, exists_int_of_cos_sin
      (mul_left_cancel₀
        (show (1 - u) * (3 / 2 + 2 * a * d * q) + u ≠ 0 by linarith) (by linarith))
      (mul_left_cancel₀ (show (1 - u) * (3 / 2 + a * d * q) + u ≠ 0 by linarith)
        (mul_left_cancel₀ hs hy))⟩

/-- The longitude and the meridian at the heights `1/2 ± q`. -/
lemma isAngleLink_pushedAxes {q : ℝ} (hq : q ^ 2 = 1 / 16) :
    IsAngleLink ![fun t => (2 * π * t, 0), fun t => (0, 2 * π * t)]
      ![fun _ => 1 / 2 + q, fun _ => 1 / 2 - q] := by
  have h := isAngleLink_crossing (u := 0) (by simp)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show q ^ 2 = (1 / 4) ^ 2 by rw [hq]; norm_num) with rfl | rfl
  · convert h using 2 <;> funext t <;> norm_num
  · refine ⟨h.smooth, Fin.forall_fin_two.2 ⟨contDiff_const, contDiff_const⟩,
      Fin.forall_fin_two.2 ⟨fun _ => by norm_num, fun _ => by norm_num⟩, h.periodic,
      Fin.forall_fin_two.2 ⟨fun _ => rfl, fun _ => rfl⟩, fun i j s t hv hz => ?_, h.immersion⟩
    refine h.injective i j s t hv ?_
    fin_cases i <;> fin_cases j <;> simp at hz ⊢ <;> norm_num at hz

/-- The longitude above the meridian is the link of the pushed axes. -/
lemma isIsotopic_pushedAxes_upper :
    (x₁.flatLift.stack x₂.flatLift).IsIsotopic
      (puncturedLink (1 / 2) (by norm_num) (isAngleLink_pushedAxes (q := 1 / 4) (by norm_num))
        fun i t => crossing_mem_punctured t i) := by
  refine FramedLink.isIsotopic_of_support_eq
      (injective_tangentMap_puncturedInclusion.image_injective
    (((image_support_stack (image_support_flatLift _ longitude_ne_puncture)
      (image_support_flatLift _ meridian_ne_puncture)).trans ?_).trans
        (image_support_puncturedLink _ _ _).symm))
  rw [flatLift_curve, flatLift_curve, support_stack_angleLink, support_angleLink]
  ext x
  simp only [mem_union, mem_range, mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num [mul_comm]

/-- The meridian above the longitude is the link of the oppositely pushed axes. -/
lemma isIsotopic_pushedAxes_lower :
    (x₂.flatLift.stack x₁.flatLift).IsIsotopic
      (puncturedLink (1 / 2) (by norm_num) (isAngleLink_pushedAxes (q := -(1 / 4)) (by norm_num))
        fun i t => crossing_mem_punctured t i) := by
  refine FramedLink.isIsotopic_of_support_eq
      (injective_tangentMap_puncturedInclusion.image_injective
    (((image_support_stack (image_support_flatLift _ meridian_ne_puncture)
      (image_support_flatLift _ longitude_ne_puncture)).trans ?_).trans
        (image_support_puncturedLink _ _ _).symm))
  rw [flatLift_curve, flatLift_curve, support_stack_angleLink, support_angleLink, union_comm]
  ext x
  simp only [mem_union, mem_range, mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num [mul_comm]

/-- The pushed axes stay over the core of the plumbing. -/
lemma pushedAxes_mem_plumbCore (i : Fin 2) (t : ℝ) :
    (⟨_, crossing_mem_punctured t i⟩ : punctured) ∈ plumbCore :=
  axes_subset_plumbCore (by fin_cases i <;> simp [Plumbing.axes, angleMap])

/-- The slid diagonals lie over the core of the plumbing. -/
lemma slidDiagonal_mem_plumbCore {e : ℝ} (he : e = 1 ∨ e = -1) (t : ℝ) :
    (⟨_, slidDiagonal_mem_punctured (u := 1 / 3) he (by norm_num) t⟩ : punctured) ∈ plumbCore := by
  have hu : |(1 / 3 : ℝ)| < 1 := by norm_num
  have hre : ∀ x : ℝ, ((Circle.exp x : Circle) : ℂ).re = cos x := fun x => by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hce : cos (π + e * (2 * π * t)) = -cos (2 * π * t) := by
    rcases he with rfl | rfl <;> simp [cos_add]
  have k1 := neg_one_le_cos (2 * π * t)
  have k2 := cos_le_one (2 * π * t)
  simp only [plumbCore, Set.mem_ofPred_eq, slidDiagonal, angleMap, Prod.fst_one, Prod.snd_one,
      one_mul, hre, cos_slide hu, hce]
  generalize cos (2 * π * t) = C at k1 k2 ⊢
  have hp : 5 + 3 * C ≠ 0 := by linarith
  have hm : 5 - 3 * C ≠ 0 := by linarith
  rw [show (C * (1 + (1 / 3) ^ 2) + 2 * (1 / 3)) / (1 + 2 * (1 / 3) * C + (1 / 3) ^ 2) =
      (5 * C + 3) / (5 + 3 * C) by rw [div_eq_div_iff (by linarith) hp]; ring,
    show (-C * (1 + (1 / 3) ^ 2) + 2 * (1 / 3)) / (1 + 2 * (1 / 3) * -C + (1 / 3) ^ 2) =
      (3 - 5 * C) / (5 - 3 * C) by rw [div_eq_div_iff (by linarith) hm]; ring,
    one_sub_div hp, one_sub_div hm, one_add_div hp, one_add_div hm, div_mul_div_comm,
    div_mul_div_comm, ← mul_div_assoc]
  refine le_of_eq (congrArg (· / _) ?_)
  ring

/-- The plumbed longitude and meridian in space coordinates. -/
lemma plumbAngle_pushedAxes (a d q : ℝ) (i : Fin 2) (t : ℝ) :
    plumbAngle a d (![fun t => (2 * π * t, 0), fun t => (0, 2 * π * t)] i t,
        ![fun _ => 1 / 2 + q, fun _ => 1 / 2 - q] i t) = ovalShape a d q i 0 t ∧
      (1 / 2 * d) • plumbNormalAngle a (![fun t => (2 * π * t, 0), fun t => (0, 2 * π * t)] i t) =
        ovalFrame a d i 0 t := by
  fin_cases i <;>
    simp [plumbAngle, plumbSurfaceAngle, plumbNormalAngle, plumbSurface, plumbNormal, ovalShape,
      ovalFrame, side] <;>
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> first | ring1 | exact Or.inl (by ring1)

/-- **The plumbed stack is the stack of the two inner loops.** -/
theorem isIsotopic_stack {a d q : ℝ} (ha : a ^ 2 = 1 / 100) (hd : d ∈ Ioc (0 : ℝ) 1)
    (hq : q ^ 2 = 1 / 16) (haq : a * q < 0)
    (h : IsDiscSpaceLink
      (fun i t => plumbAngle a d ((![fun t => (2 * π * t, 0), fun t => (0, 2 * π * t)] :
          Fin 2 → ℝ → ℝ × ℝ) i t, (![fun _ => 1 / 2 + q, fun _ => 1 / 2 - q] : Fin 2 → ℝ → ℝ) i t))
      fun i t => (1 / 2 * d) • plumbNormalAngle a
        ((![fun t => (2 * π * t, 0), fun t => (0, 2 * π * t)] : Fin 2 → ℝ → ℝ × ℝ) i t)) :
    h.link.IsIsotopic (loopLeft.flatLift.stack loopRight.flatLift) := by
  have hend := isDiscSpaceLink_oval ha hd hq haq (u := 1) (by simp)
  refine .trans _ hend.link _ (h.isIsotopic hend
    (fun i p => ovalShape a d q i (smoothTransition p.1) p.2)
    (fun i p => ovalFrame a d i (smoothTransition p.1) p.2)
    (fun i => contDiff_ovalShape a d q i
      ((smoothTransition.contDiff : ContDiff ℝ ∞ _).comp contDiff_fst))
    (fun i => contDiff_ovalFrame a d i
      ((smoothTransition.contDiff : ContDiff ℝ ∞ _).comp contDiff_fst))
    (fun u _ => isDiscSpaceLink_oval ha hd hq haq (smoothTransition_mem u))
    (fun i t => ?_) fun i t => by simp [smoothTransition.one])
    (FramedLink.isIsotopic_of_support_eq ?_)
  · obtain ⟨e1, e2⟩ := plumbAngle_pushedAxes a d q i t
    simp only [smoothTransition.zero, e1, e2, and_self]
  have hf : ∀ i t, spaceFramed (ovalShape a d q i 1 t) (ovalFrame a d i 1 t) =
      discPoint (1 / 2) (ovalShape a d q i 1 t).1 (1 / 2 + side i / 4) := fun i t => by
    rw [show ovalFrame a d i 1 t = (0, 1 / 2) by simp [ovalFrame],
      spaceFramed_vertical (hend.mem i t)]
    simp [ovalShape]
  have hL : ∀ t, (ovalShape a d q 0 1 t).1 = (loopLeft t : twicePuncturedDisc).1 := fun t => by
    show _ = circlePoint (-2) 1 t
    simp [ovalShape, circlePoint, side]
    norm_num
  have hR : ∀ t, (ovalShape a d q 1 1 t).1 =
      (loopRight (t + 1 / 2) : twicePuncturedDisc).1 := fun t => by
    show _ = circlePoint 2 1 (t + 1 / 2)
    simp only [ovalShape, circlePoint, side, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      show 2 * π * (t + 1 / 2) = 2 * π * t + π by ring, cos_add_pi, sin_add_pi]
    ext <;> simp; ring
  have e : ∀ (J : Subinterval) (c : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc) (t : ℝ),
      tangentMap discModel discModel (J.vmap twicePuncturedDisc) (c.flatBand t) =
        discPoint (J.hi - J.lo) (c t : twicePuncturedDisc).1
          (J.lo + (J.hi - J.lo) * (1 / 2)) := fun J c t => by
    rw [flatBand_eq, tangentMap_vmap_discPoint J _ _ (by norm_num), mul_one]
  rw [IsDiscSpaceLink.support_link, FramedLink.stack, FramedLink.support_union,
    FramedLink.support_map, FramedLink.support_map]
  ext x
  simp only [FramedLink.support, SimpleClosedCurve.flatLift, raise_eq_vmap, lower_eq_vmap,
    mem_iUnion, mem_union, mem_image, mem_range, Fin.exists_fin_two, hf]
  constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · refine .inl ⟨_, ⟨⟨0, Nat.one_pos⟩, t, rfl⟩, ?_⟩
      rw [e, ← hL]
      simp [side, upperHalf]; norm_num
    · refine .inr ⟨_, ⟨⟨0, Nat.one_pos⟩, t + 1 / 2, rfl⟩, ?_⟩
      rw [e, ← hR]
      simp [side, lowerHalf]; norm_num
  · rintro (⟨_, ⟨-, t, rfl⟩, rfl⟩ | ⟨_, ⟨-, t, rfl⟩, rfl⟩)
    · refine .inl ⟨t, ?_⟩
      rw [e, ← hL]
      simp [side, upperHalf]; norm_num
    · refine .inr ⟨t - 1 / 2, ?_⟩
      rw [e, show t = t - 1 / 2 + 1 / 2 by ring, ← hR]
      simp [side, lowerHalf]; norm_num

end Canon.Skein.TwicePuncturedDisc

end
