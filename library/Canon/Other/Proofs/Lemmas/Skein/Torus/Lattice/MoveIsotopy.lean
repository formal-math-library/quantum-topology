import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.WindowMove

/-!
# Moves of cycles are isotopies

A corner flipped across a square without the puncture, and a turn of one step round such a square
pulled straight, change the curve of a cycle only inside a window of time in which it runs forwards
along one axis near that square. So the flat lifts of the two curves are isotopic in the thickened
punctured torus.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set

namespace Canon.Skein.Torus

/-- Two polygons with the same vertices near a time agree there, where only the straight part next
to a differing neighbour is reached. -/
lemma cornerPath_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ → ℝ}
    (hr : IsRamp r) {P Q : ℤ → E} {t : ℝ} (m : ℤ)
    (h0 : Q (round t - m) = P (round t))
    (hprev : Q (round t - m - 1) = P (round t - 1) ∨ 1 / 4 ≤ t - round t)
    (hnext : Q (round t - m + 1) = P (round t + 1) ∨ t - round t ≤ -(1 / 4)) :
    cornerPath r Q (t - m) = cornerPath r P t := by
  simp only [cornerPath, round_sub_intCast, cornerPiece]
  push_cast
  rw [show t - (m : ℝ) - ((round t : ℝ) - m) = t - round t by ring]
  set k := round t
  set s := t - (k : ℝ)
  rcases hprev with hp | hp <;> rcases hnext with hq | hq
  · rw [h0, hp, hq]
  · rw [h0, hp, hr.of_le s hq]; simp
  · rw [h0, hq, hr.of_ge hp]; module
  · exfalso; linarith

namespace Lattice

open Mosaic (latticePoint scale)

/-- The linear form of a lattice vector at a lattice point. -/
lemma planeDot_latticePoint (e p : ℤ × ℤ) :
    planeDot e (latticePoint p) = ((e.1 * p.1 + e.2 * p.2 : ℤ) : ℝ) := by
  simp [planeDot, latticePoint]

/-- The weight of the outgoing edge is positive after the start of the corner. -/
lemma cornerWeight_pos {t : ℝ} (h : -(1 / 4) < t) : 0 < cornerWeight t :=
  Real.smoothTransition.pos_of_pos (by linarith)

/-- The weight of the outgoing edge is less than one before the end of the corner. -/
lemma cornerWeight_lt_one {t : ℝ} (h : t < 1 / 4) : cornerWeight t < 1 := by
  linarith [cornerWeight_add_neg t, cornerWeight_pos (t := -t) (by linarith)]

namespace Cycle

variable {n : ℕ} (C : Cycle (sidePeriods n)) {r : ℝ → ℝ}

/-- On a lattice of side at least three a cycle has at least three steps. -/
lemma three_le_length (hn : 3 ≤ n) : 3 ≤ C.length := by
  have hzero : ∀ a : ℤ, (n : ℤ) ∣ a → -2 ≤ a → a ≤ 2 → a = 0 := fun a ha h1 h2 =>
    Int.eq_zero_of_abs_lt_dvd ha (abs_lt.2 ⟨by omega, by omega⟩)
  obtain ⟨hc1, hc2⟩ := C.shift_cong
  simp only [sidePeriods, Prod.fst_zero, Prod.snd_zero, sub_zero] at hc1 hc2
  have hp := C.periodic 0
  have h1 := C.step 0
  have h2 := C.step 1
  have h3 := C.no_backtrack 0
  by_contra hlt
  have := C.length_pos
  rcases (show C.length = 1 ∨ C.length = 2 by omega) with hl | hl <;> rw [hl] at hp <;>
    norm_num at hp h1 h2 h3 <;>
    simp only [IsStep, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      at hp h1 h2 h3 <;>
    have z1 := hzero _ hc1 (by omega) (by omega) <;>
    have z2 := hzero _ hc2 (by omega) (by omega) <;> omega

/-- The velocity of the rounded curve near a vertex. -/
lemma deriv_rounded_edgeRamp {k : ℤ} {t : ℝ} (h : |t - k| < 3 / 4) :
    deriv (C.rounded edgeRamp) t =
      (1 - cornerWeight (t - k)) • latticePoint (C.point k - C.point (k - 1)) +
        cornerWeight (t - k) • latticePoint (C.point (k + 1) - C.point k) := by
  set P := latticePoint ∘ C.point
  have hs : HasDerivAt (fun u : ℝ => u - k) 1 t := (hasDerivAt_id t).sub_const _
  have he : C.rounded edgeRamp =ᶠ[𝓝 t] cornerPiece edgeRamp P k := by
    filter_upwards [(isOpen_lt (f := fun y : ℝ => |y - k|) (by fun_prop)
      continuous_const).mem_nhds h] with y hy
    exact cornerPath_eq isRamp_edgeRamp hy.le
  have hd : HasDerivAt (cornerPiece edgeRamp P k) ((1 - cornerWeight (t - k)) •
      (P k - P (k - 1)) + cornerWeight (t - k) • (P (k + 1) - P k)) t :=
    (((hs.smul_const (P k - P (k - 1))).const_add (P k)).add
      (((hasDerivAt_edgeRamp (t - k)).comp t hs).smul_const
        (P (k + 1) - P k - (P k - P (k - 1))))).congr_deriv (by module)
  rw [he.deriv_eq, hd.deriv, latticePoint_sub, latticePoint_sub]
  rfl

/-- A linear form on the velocity is a mean of its values on the two steps at the nearest
vertex. -/
lemma planeDot_deriv_rounded (e : ℤ × ℤ) (t : ℝ) :
    planeDot e (deriv (C.rounded edgeRamp) t) =
      (1 - cornerWeight (t - round t)) * planeDot e
          (latticePoint (C.point (round t) - C.point (round t - 1))) +
        cornerWeight (t - round t) * planeDot e
          (latticePoint (C.point (round t + 1) - C.point (round t))) := by
  rw [C.deriv_rounded_edgeRamp ((abs_sub_round t).trans_lt (by norm_num)), map_add, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul]

/-- The nearest vertex of a time in a window is one of the vertices of the window. -/
lemma round_mem {k₀ k₁ : ℤ} {t : ℝ} (h₀ : (k₀ : ℝ) - 1 / 2 ≤ t) (h₁ : t < k₁ + 1 / 2) :
    k₀ ≤ round t ∧ round t ≤ k₁ := by
  obtain ⟨a1, a2⟩ := sub_round_mem t
  have l : ((k₀ - 1 : ℤ) : ℝ) < round t := by push_cast; linarith
  have u : (round t : ℝ) < ((k₁ + 1 : ℤ) : ℝ) := by push_cast; linarith
  have l' : k₀ - 1 < round t := by exact_mod_cast l
  have u' : round t < k₁ + 1 := by exact_mod_cast u
  omega

/-- The part of the curve over vertices of one square stays less than a step from its centre. -/
lemma rounded_box (hr : IsRamp r) {k₀ k₁ : ℤ} {c : ℤ × ℤ}
    (hP : ∀ k, k₀ ≤ k → k ≤ k₁ →
      |2 * (C.point k).1 - c.1| ≤ 1 ∧ |2 * (C.point k).2 - c.2| ≤ 1)
    {t : ℝ} (h₀ : (k₀ : ℝ) - 1 / 2 < t) (h₁ : t < k₁ + 1 / 2) :
    |2 * (C.rounded r t).1 - c.1| < 2 ∧ |2 * (C.rounded r t).2 - c.2| < 2 := by
  obtain ⟨hk₀, hk₁⟩ := round_mem h₀.le h₁
  set k := round t with hk
  have hcast : ∀ a b : ℤ, |2 * a - b| ≤ 1 → |2 * (a : ℝ) - b| ≤ 1 := fun a b h => by
    exact_mod_cast h
  obtain ⟨p1, p2⟩ := hP k hk₀ hk₁
  have q1 := abs_le.1 (hcast _ _ p1)
  have q2 := abs_le.1 (hcast _ _ p2)
  rw [C.rounded_eq_round hr, ← hk]
  rcases (sub_round_mem t).1.eq_or_lt with hs | hs
  · rw [← hk] at hs
    have hk' : k₀ ≤ k - 1 := by
      have : (k₀ : ℝ) < k := by linarith
      have : k₀ < k := by exact_mod_cast this
      omega
    obtain ⟨p1', p2'⟩ := hP (k - 1) hk' (by omega)
    have q1' := abs_le.1 (hcast _ _ p1')
    have q2' := abs_le.1 (hcast _ _ p2')
    rw [← hs, tilePoint_start hr.isStrandRamp]
    simp only [Side.dir, C.vec_entry, latticePoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
    push_cast
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  · obtain ⟨T, hT, -⟩ := exists_partner_eq_some (C.entry_ne_leave k)
    obtain ⟨b1, b2⟩ := abs_tilePoint_lt hr.isStrandRamp hT ⟨hs, (sub_round_mem t).2⟩
    rw [abs_lt] at b1 b2
    simp only [latticePoint, Prod.fst_add, Prod.snd_add]
    constructor <;> rw [abs_lt] <;> constructor <;> linarith

/-- The curve of a cycle, run once in unit time. -/
def unitLift (r : ℝ → ℝ) (t : ℝ) : ℝ × ℝ := C.rounded r (C.length * t)

/-- The velocity of the curve run in unit time. -/
lemma deriv_unitLift (hr : IsRamp r) (t : ℝ) :
    deriv (C.unitLift r) t = (C.length : ℝ) • deriv (C.rounded r) (C.length * t) := by
  have h1 : HasDerivAt (fun x : ℝ => (C.length : ℝ) * x) C.length t := by
    simpa using (hasDerivAt_id t).const_mul (C.length : ℝ)
  exact (((contDiff_cornerPath_curve hr _).differentiable (by simp)
    ((C.length : ℝ) * t)).hasDerivAt.scomp t h1).deriv

/-- The curve run in unit time is a lift. -/
lemma isLift_unitLift (hr : IsRamp r) : IsLift n C.shift (C.unitLift r) := by
  refine ⟨(contDiff_cornerPath_curve hr _).comp (contDiff_const.mul contDiff_id), C.shift_cong,
    fun t => by rw [unitLift, mul_add, mul_one, C.rounded_add_length]; rfl, fun t => ?_⟩
  rw [C.deriv_unitLift hr]
  exact smul_ne_zero (Nat.cast_ne_zero.2 C.length_pos.ne') (C.deriv_rounded_ne_zero hr _)

end Cycle

variable {n : ℕ} {C C' : Cycle (sidePeriods n)}

/-- A flip keeps the flat lift of the curve up to isotopy. -/
theorem Flips.flatLift_isIsotopic (hn : Odd n) (hn3 : 3 ≤ n) (h : Flips {punctureCell n} C C') :
    (C.puncturedCurve hn isRamp_edgeRamp).flatLift.IsIsotopic
      (C'.puncturedCurve hn isRamp_edgeRamp).flatLift := by
  obtain ⟨i, hcorner, hfree, hhole, hlen, hshift, hnew, hsame⟩ := h
  have hL3 := C.three_le_length hn3
  obtain ⟨u, hu⟩ : ∃ u, C.point i - C.point (i - 1) = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, C.point (i + 1) - C.point i = v := ⟨_, rfl⟩
  have hsu : IsStep u := by
    have := C.step (i - 1); rwa [sub_add_cancel, hu] at this
  have hsv : IsStep v := hv ▸ C.step i
  have hbt : v ≠ -u := fun e => C.no_backtrack (i - 1) <| by
    rw [show i - 1 + 2 = i + 1 by ring, ← sub_eq_zero]
    have : C.point (i + 1) - C.point (i - 1) = v + u := by rw [← hu, ← hv]; abel
    rw [this, e, neg_add_cancel]
  have hne : v ≠ u := by rw [← hu, ← hv]; exact hcorner
  have hF : IsFrame u v := ⟨hsu, hsv, by
    rcases hsu with rfl | rfl | rfl | rfl <;> rcases hsv with rfl | rfl | rfl | rfl <;>
      simp at hne hbt ⊢⟩
  -- the steps before and after the corner
  have hw : C.point (i - 1) - C.point (i - 2) = u ∨ C.point (i - 1) - C.point (i - 2) = v := by
    have hs := C.step (i - 2)
    rw [show i - 2 + 1 = i - 1 by ring] at hs
    rcases hF.step_eq hs with e | e | e | e
    · exact .inl e
    · exfalso
      refine C.no_backtrack (i - 2) ?_
      rw [show i - 2 + 2 = i by ring, ← sub_eq_zero,
        show C.point i - C.point (i - 2) =
          (C.point i - C.point (i - 1)) + (C.point (i - 1) - C.point (i - 2)) by abel,
        hu, e, add_neg_cancel]
    · exact .inr e
    · exfalso
      refine hfree (i - 2) ?_
      rw [show C.point (i - 2) =
        C.point (i - 1) - (C.point (i - 1) - C.point (i - 2)) by abel, e, ← hv]
      convert Cong.refl (N := sidePeriods n) _ using 1
      abel
  have hz : C.point (i + 2) - C.point (i + 1) = u ∨ C.point (i + 2) - C.point (i + 1) = v := by
    have hs := C.step (i + 1)
    rw [show i + 1 + 1 = i + 2 by ring] at hs
    rcases hF.step_eq hs with e | e | e | e
    · exact .inl e
    · exfalso
      refine hfree (i + 2) ?_
      rw [show C.point (i + 2) =
        C.point (i + 1) + (C.point (i + 2) - C.point (i + 1)) by abel, e, ← hu]
      convert Cong.refl (N := sidePeriods n) _ using 1
      abel
    · exact .inr e
    · exfalso
      refine C.no_backtrack i ?_
      rw [← sub_eq_zero, show C.point (i + 2) - C.point i =
        (C.point (i + 2) - C.point (i + 1)) + (C.point (i + 1) - C.point i) by abel,
        hv, e, neg_add_cancel]
  -- the flipped vertices
  have hkeep : ∀ m : ℤ, m ≠ 0 → |m| < C.length → C'.point (i + m) = C.point (i + m) :=
    fun m hm hm' => hsame _ fun hd => hm <| by
      rw [add_sub_cancel_left] at hd
      exact Int.eq_zero_of_abs_lt_dvd hd hm'
  have k1 := hkeep 1 one_ne_zero (by simp; omega)
  have k2 := hkeep (-1) (by norm_num) (by simp; omega)
  have k3 := hkeep 2 two_ne_zero (by simp; omega)
  have k4 := hkeep (-2) (by norm_num) (by simp; omega)
  simp only [← sub_eq_add_neg] at k2 k4
  have hi := hnew i (by simp)
  have hsteps : ∀ k, i - 1 ≤ k → k ≤ i + 1 →
      (C.point k - C.point (k - 1) = u ∨ C.point k - C.point (k - 1) = v) ∧
      (C.point (k + 1) - C.point k = u ∨ C.point (k + 1) - C.point k = v) ∧
      (C'.point k - C'.point (k - 1) = u ∨ C'.point k - C'.point (k - 1) = v) ∧
      (C'.point (k + 1) - C'.point k = u ∨ C'.point (k + 1) - C'.point k = v) := fun k hk hk' => by
    have e2 : C'.point i - C'.point (i - 1) = v := by rw [hi, k2, ← hv]; abel
    have e3 : C'.point (i + 1) - C'.point i = u := by rw [hi, k1, ← hu]; abel
    rcases (show k = i - 1 ∨ k = i ∨ k = i + 1 by omega) with rfl | rfl | rfl
    · rw [show i - 1 - 1 = i - 2 by ring, sub_add_cancel]
      exact ⟨hw, .inl hu, by rw [k2, k4]; exact hw, .inr e2⟩
    · exact ⟨.inl hu, .inr hv, .inr e2, .inl e3⟩
    · rw [add_sub_cancel_right, show i + 1 + 1 = i + 2 by ring]
      exact ⟨.inr hv, hz, .inl e3, by rw [k1, k3]; exact hz⟩
  have hdot : ∀ p : ℤ × ℤ, p = u ∨ p = v → planeDot (u + v) (latticePoint p) = 1 := by
    intro p hp
    rw [planeDot_latticePoint]
    rcases hp with rfl | rfl <;> rcases hsu with rfl | rfl | rfl | rfl <;>
      rcases hsv with rfl | rfl | rfl | rfl <;> simp at hne hbt ⊢
  set c := C.point (i - 1) + C.point (i + 1) with hc
  have hcorner' : ∀ k, i - 1 ≤ k → k ≤ i + 1 →
      (|2 * (C.point k).1 - c.1| ≤ 1 ∧ |2 * (C.point k).2 - c.2| ≤ 1) ∧
      (|2 * (C'.point k).1 - c.1| ≤ 1 ∧ |2 * (C'.point k).2 - c.2| ≤ 1) := fun k hk hk' => by
    have e1 : C.point (i - 1) = C.point i - u := by rw [← hu]; abel
    have e2 : C.point (i + 1) = C.point i + v := by rw [← hv]; abel
    rcases (show k = i - 1 ∨ k = i ∨ k = i + 1 by omega) with rfl | rfl | rfl <;>
      simp only [hi, k1, k2, hc, e1, e2, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        abs_le] <;>
      rcases hsu with rfl | rfl | rfl | rfl <;> rcases hsv with rfl | rfl | rfl | rfl <;>
      simp at hne hbt ⊢ <;> omega
  have hcodd : Odd c.1 ∧ Odd c.2 := by
    simp only [hc, Int.odd_iff, Prod.fst_add, Prod.snd_add,
      show C.point (i - 1) = C.point i - u by rw [← hu]; abel,
      show C.point (i + 1) = C.point i + v by rw [← hv]; abel, Prod.fst_sub, Prod.snd_sub]
    rcases hsu with rfl | rfl | rfl | rfl <;> rcases hsv with rfl | rfl | rfl | rfl <;>
      simp at hne hbt ⊢ <;> omega
  have hL : (0 : ℝ) < C.length := Nat.cast_pos.2 C.length_pos
  have hLR : (3 : ℝ) ≤ C.length := by exact_mod_cast hL3
  have hwin : ∀ t ∈ Ioo (((i : ℝ) - 5 / 4) / C.length) (((i : ℝ) + 5 / 4) / C.length),
      (((i - 1 : ℤ) : ℝ) - 1 / 2 < C.length * t ∧ C.length * t < ((i + 1 : ℤ) : ℝ) + 1 / 2) :=
    fun t ht => by
      have h1 := (div_lt_iff₀ hL).1 ht.1
      have h2 := (lt_div_iff₀ hL).1 ht.2
      push_cast
      constructor <;> linarith
  have hforward : ∀ t ∈ Ioo (((i : ℝ) - 5 / 4) / C.length) (((i : ℝ) + 5 / 4) / C.length),
      planeDot (u + v) (deriv (C.unitLift edgeRamp) t) = C.length ∧
        planeDot (u + v) (deriv (C'.unitLift edgeRamp) t) = C.length := fun t ht => by
    obtain ⟨l, r⟩ := hwin t ht
    obtain ⟨a, b⟩ := Cycle.round_mem l.le r
    obtain ⟨s1, s2, s3, s4⟩ := hsteps _ a b
    rw [Cycle.deriv_unitLift _ isRamp_edgeRamp, Cycle.deriv_unitLift _ isRamp_edgeRamp, hlen,
      map_smul, map_smul, Cycle.planeDot_deriv_rounded, Cycle.planeDot_deriv_rounded, hdot _ s1,
      hdot _ s2, hdot _ s3, hdot _ s4]
    simp
  refine flatLift_isIsotopic_of_window hn hn3 _ _ (C.isLift_unitLift isRamp_edgeRamp)
    (hshift ▸ C'.isLift_unitLift isRamp_edgeRamp) (C.coe_puncturedCurve hn isRamp_edgeRamp)
    (C'.coe_puncturedCurve hn isRamp_edgeRamp) (a := ((i : ℝ) - 5 / 4) / C.length)
    (b := ((i : ℝ) + 5 / 4) / C.length) (e := u + v) (c := c)
    (div_lt_div_of_pos_right (by linarith) hL) ?_ ?_
    (fun t ht => (hforward t ht).1 ▸ hL.le) (fun t ht => (hforward t ht).2 ▸ hL) hcodd.1 hcodd.2
    (fun h' => hhole ⟨_, rfl, h'⟩)
    (fun t ht => C.rounded_box isRamp_edgeRamp (fun k a b => (hcorner' k a b).1) (hwin t ht).1
      (hwin t ht).2)
    (fun t ht => ?_)
  · rw [div_add_one hL.ne', div_lt_div_iff_of_pos_right hL]; linarith
  · intro t ht
    have h1 := (div_le_iff₀ hL).1 ht.1
    have h2 : t * C.length ≤ i - 5 / 4 + C.length := by
      have := ht.2
      rw [div_add_one hL.ne', le_div_iff₀ hL] at this
      exact this
    set x : ℝ := C.length * t with hx
    obtain ⟨a, b⟩ := Cycle.round_mem (k₀ := i + 1) (k₁ := i + C.length - 1) (t := x)
      (by push_cast; linarith) (by push_cast; linarith)
    have hcls : ∀ k, i < k → k < i + C.length → C'.point k = C.point k := fun k l u' => by
      have := hkeep (k - i) (by omega) (by rw [abs_of_pos (by omega)]; omega)
      rwa [add_sub_cancel] at this
    show C.rounded edgeRamp x = C'.rounded edgeRamp (C'.length * t)
    rw [hlen, ← hx]
    refine (cornerPath_congr (t := x) (P := latticePoint ∘ C.point) (Q := latticePoint ∘ C'.point)
      isRamp_edgeRamp 0 (congrArg latticePoint ?_) ?_ ?_).symm.trans ?_
    · simpa using hcls _ (by omega) (by omega)
    · rcases eq_or_ne (round x) (i + 1) with e | e
      · exact .inr (by rw [e]; push_cast; linarith)
      · exact .inl (congrArg latticePoint (by simpa using hcls _ (by omega) (by omega)))
    · rcases eq_or_ne (round x) (i + C.length - 1) with e | e
      · exact .inr (by rw [e]; push_cast; linarith)
      · exact .inl (congrArg latticePoint (by simpa using hcls _ (by omega) (by omega)))
    · simp [Cycle.rounded]
  · obtain ⟨l, r⟩ := hwin t ht
    show |2 * (C'.rounded edgeRamp (C'.length * t)).1 - c.1| < 2 ∧
      |2 * (C'.rounded edgeRamp (C'.length * t)).2 - c.2| < 2
    rw [hlen]
    exact C'.rounded_box isRamp_edgeRamp (fun k a b => (hcorner' k a b).2) l r

/-- The change of time of a reduction at the step `j`: the identity up to a shift before the turn
and after it, shorter by two in between. -/
def turnTime (j : ℤ) (x : ℝ) : ℝ :=
  x - j - 2 / 3 * (edgeRamp (x - j) - edgeRamp (x - j - 3))

/-- The change of time is smooth. -/
lemma contDiff_turnTime (j : ℤ) : ContDiff ℝ ∞ (turnTime j) :=
  (contDiff_id.sub contDiff_const).sub (contDiff_const.mul
    ((contDiff_edgeRamp.comp (contDiff_id.sub contDiff_const)).sub
      (contDiff_edgeRamp.comp ((contDiff_id.sub contDiff_const).sub contDiff_const))))

/-- The change of time runs forwards. -/
lemma hasDerivAt_turnTime (j : ℤ) (x : ℝ) :
    ∃ d, HasDerivAt (turnTime j) d x ∧ 0 < d := by
  have h1 : HasDerivAt (fun y : ℝ => y - j) 1 x := (hasDerivAt_id x).sub_const _
  have h2 : HasDerivAt (fun y : ℝ => y - j - 3) 1 x := h1.sub_const _
  refine ⟨_, h1.sub ((((hasDerivAt_edgeRamp _).comp x h1).sub
    ((hasDerivAt_edgeRamp _).comp x h2)).const_mul (2 / 3)), ?_⟩
  have := (cornerWeight_mem_Icc (x - j)).2
  have := (cornerWeight_mem_Icc (x - j - 3)).1
  linarith

/-- Before the turn the change of time only shifts. -/
lemma turnTime_of_le {j : ℤ} {x : ℝ} (h : x ≤ j - 1 / 4) : turnTime j x = x - j := by
  rw [turnTime, edgeRamp_of_le (by linarith), edgeRamp_of_le (by linarith)]; ring

/-- After the turn the change of time has lost two steps. -/
lemma turnTime_of_ge {j : ℤ} {x : ℝ} (h : j + 13 / 4 ≤ x) : turnTime j x = x - j - 2 := by
  rw [turnTime, edgeRamp_of_ge (by linarith), edgeRamp_of_ge (by linarith)]; ring

/-- The change of time is increasing. -/
lemma strictMono_turnTime (j : ℤ) : StrictMono (turnTime j) :=
  strictMono_of_deriv_pos fun x => by
    obtain ⟨d, hd, hpos⟩ := hasDerivAt_turnTime j x
    rwa [hd.deriv]

/-- The change of time of a reduction from `L` steps to `L - 2`, repeated periodically, in units
of one period. -/
def reducedTime (j : ℤ) {L : ℝ} (hL : 0 < L) (t : ℝ) : ℝ :=
  (L - 2) * t +
    periodize (j - 1 / 2) hL (fun x => turnTime j x - (L - 2) * (x / L)) (L * t)

/-- Near and inside one period the repeated change of time is that of the turn. -/
lemma reducedTime_of_mem {j : ℤ} {L : ℝ} (hL : 0 < L) {t : ℝ}
    (h : L * t ∈ Ico ((j : ℝ) - 1 / 2) (j - 1 / 2 + L)) :
    reducedTime j hL t = turnTime j (L * t) := by
  rw [reducedTime, periodize_of_mem _ hL _ h, mul_div_cancel_left₀ _ hL.ne']
  ring

/-- The repeated change of time gains `L - 2` in unit time. -/
lemma reducedTime_add_one (j : ℤ) {L : ℝ} (hL : 0 < L) (t : ℝ) :
    reducedTime j hL (t + 1) = reducedTime j hL t + (L - 2) := by
  rw [reducedTime, reducedTime, mul_add L, mul_one, periodic_periodize]
  ring

/-- The repeated change of time gains `m * (L - 2)` in time `m`. -/
lemma reducedTime_add_int (j : ℤ) {L : ℝ} (hL : 0 < L) (m : ℤ) (t : ℝ) :
    reducedTime j hL (t + m) = reducedTime j hL t + m * (L - 2) := by
  rw [reducedTime, reducedTime, mul_add L, mul_comm L (m : ℝ),
    (periodic_periodize _ hL _).int_mul m]
  ring

/-- The repeated change of time is smooth. -/
lemma contDiff_reducedTime (j : ℤ) {L : ℝ} (hL : 0 < L) (hL4 : 4 ≤ L) :
    ContDiff ℝ ∞ (reducedTime j hL) := by
  refine (contDiff_const.mul contDiff_id).add ((contDiff_periodize hL
    ((contDiff_turnTime j).sub (contDiff_const.mul (contDiff_id.div_const L))) ?_).comp
      (contDiff_const.mul contDiff_id))
  filter_upwards [Ioo_mem_nhds (show (j : ℝ) - 3 / 4 < j - 1 / 2 by linarith)
    (show (j : ℝ) - 1 / 2 < j - 1 / 4 by linarith)] with x hx
  rw [turnTime_of_le hx.2.le, turnTime_of_ge (by linarith [hx.1])]
  simp only [id]
  field_simp
  ring

/-- The repeated change of time runs forwards. -/
lemma deriv_reducedTime_pos (j : ℤ) {L : ℝ} (hL : 0 < L) (hL4 : 4 ≤ L) (t : ℝ) :
    0 < deriv (reducedTime j hL) t := by
  have hsm := contDiff_reducedTime j hL hL4
  obtain ⟨m, hm⟩ : ∃ m : ℤ, L * (t + m) ∈ Ico ((j : ℝ) - 1 / 2) (j - 1 / 2 + L) := by
    obtain ⟨a, b⟩ := toIcoMod_mem_Ico hL ((j : ℝ) - 1 / 2) (L * t)
    refine ⟨-toIcoDiv hL ((j : ℝ) - 1 / 2) (L * t), ?_⟩
    rw [toIcoMod, zsmul_eq_mul] at a b
    push_cast
    constructor <;> linarith
  have hshift : deriv (reducedTime j hL) t = deriv (reducedTime j hL) (t + m) := by
    rw [← deriv_comp_add_const, show (fun y : ℝ => reducedTime j hL (y + m)) =
      fun y => reducedTime j hL y + m * (L - 2) from funext (reducedTime_add_int j hL m),
      deriv_add_const]
  rw [hshift]
  set s := t + m
  have hev : reducedTime j hL =ᶠ[𝓝[≥] s] fun y => turnTime j (L * y) := by
    have hopen : {y : ℝ | L * y < j - 1 / 2 + L} ∈ 𝓝 s :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds hm.2
    filter_upwards [mem_nhdsWithin_of_mem_nhds hopen, self_mem_nhdsWithin] with y hy hy'
    exact reducedTime_of_mem hL ⟨hm.1.trans (mul_le_mul_of_nonneg_left hy' hL.le), hy⟩
  obtain ⟨d, hd, hpos⟩ := hasDerivAt_turnTime j (L * s)
  have h1 : HasDerivWithinAt (reducedTime j hL) (d * L) (Ici s) s := by
    refine HasDerivWithinAt.congr_of_eventuallyEq ?_ hev (reducedTime_of_mem hL hm)
    have := hd.comp s ((hasDerivAt_id s).const_mul L)
    simpa [Function.comp_def] using this.hasDerivWithinAt
  rw [(uniqueDiffWithinAt_Ici s).eq_deriv _
    (hsm.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt h1]
  positivity

/-- Pulling a unit turn straight keeps the flat lift of the curve up to isotopy. -/
theorem Reduces.flatLift_isIsotopic (hn : Odd n) (hn3 : 3 ≤ n)
    (h : Reduces {punctureCell n} C C') :
    (C.puncturedCurve hn isRamp_edgeRamp).flatLift.IsIsotopic
      (C'.puncturedCurve hn isRamp_edgeRamp).flatLift := by
  obtain ⟨j, e, f, hT, hhole, hlen, hshift, h0, hpt⟩ := h
  have hL'3 := C'.three_le_length hn3
  have hA1 : C.point (j + 1) = C.point j - f := by
    simpa using hT.base 0 (Nat.zero_le _)
  have hA2 : C.point (j + 2) = C.point j - f + e := by
    simpa [add_assoc] using hT.base 1 le_rfl
  have hA3 : C.point (j + 3) = C.point j + e := by simpa [add_assoc] using hT.last
  have hp : ∀ k : ℤ, 0 < k → k ≤ C'.length → C'.point k = C.point (j + k + 2) := fun k a b => by
    lift k to ℕ using a.le
    exact hpt k (by exact_mod_cast a) (by exact_mod_cast b)
  have hm1 : C'.point (-1) = C.point (j - 1) := by
    have a := C'.periodic (-1)
    have b := C.periodic (j - 1)
    rw [hp (-1 + C'.length) (by omega) (by omega), hshift] at a
    rw [show j - 1 + (C.length : ℤ) = j + (-1 + C'.length) + 2 by omega] at b
    exact add_right_cancel (a.symm.trans b)
  have hp1 : C'.point 1 = C.point j + e := by rw [hp 1 one_pos (by omega), ← hA3]; ring_nf
  have hp2 : C'.point 2 = C.point (j + 4) := by rw [hp 2 two_pos (by omega)]; ring_nf
  -- the steps into and out of the turn
  have hw : C.point j - C.point (j - 1) = e ∨ C.point j - C.point (j - 1) = -f := by
    have hs := C.step (j - 1)
    rw [sub_add_cancel] at hs
    rcases hT.frame.step_eq hs with q | q | q | q
    · exact .inl q
    · exfalso
      refine C'.no_backtrack (-1) ?_
      rw [show (-1 : ℤ) + 2 = 1 by norm_num, hp1, hm1,
        show C.point (j - 1) = C.point j - (C.point j - C.point (j - 1)) by abel, q]
      abel
    · exfalso
      refine C.no_backtrack (j - 1) ?_
      rw [show j - 1 + 2 = j + 1 by ring, hA1,
        show C.point (j - 1) = C.point j - (C.point j - C.point (j - 1)) by abel, q]
    · exact .inr q
  have hz : C.point (j + 4) - C.point (j + 3) = e ∨ C.point (j + 4) - C.point (j + 3) = f := by
    have hs := C.step (j + 3)
    rw [show j + 3 + 1 = j + 4 by ring] at hs
    rcases hT.frame.step_eq hs with q | q | q | q
    · exact .inl q
    · exfalso
      refine C'.no_backtrack 0 ?_
      rw [zero_add, hp2, h0,
        show C.point (j + 4) = C.point (j + 3) + (C.point (j + 4) - C.point (j + 3)) by abel, q,
        hA3]
      abel
    · exact .inr q
    · exfalso
      refine C.no_backtrack (j + 2) ?_
      rw [show j + 2 + 2 = j + 4 by ring,
        show C.point (j + 4) = C.point (j + 3) + (C.point (j + 4) - C.point (j + 3)) by abel, q,
        hA3, hA2]
      abel
  have hee : planeDot e (latticePoint e) = 1 := by
    rw [planeDot_latticePoint]
    rcases hT.frame.1 with rfl | rfl | rfl | rfl <;> simp
  have hef : planeDot e (latticePoint f) = 0 ∧ planeDot e (latticePoint (-f)) = 0 := by
    simp only [planeDot_latticePoint, Prod.fst_neg, Prod.snd_neg, mul_neg, hT.frame.2.2,
      show -(e.1 * f.1) + -(e.2 * f.2) = -(e.1 * f.1 + e.2 * f.2) by ring]
    simp
  have hsteps : ∀ k, j ≤ k → k ≤ j + 3 →
      0 ≤ planeDot e (latticePoint (C.point k - C.point (k - 1))) ∧
      0 ≤ planeDot e (latticePoint (C.point (k + 1) - C.point k)) := fun k a b => by
    have hw' : 0 ≤ planeDot e (latticePoint (C.point j - C.point (j - 1))) := by
      rcases hw with q | q <;> rw [q] <;> simp [hee, hef.2]
    have hz' : 0 ≤ planeDot e (latticePoint (C.point (j + 4) - C.point (j + 3))) := by
      rcases hz with q | q <;> rw [q] <;> simp [hee, hef.1]
    have e1 : C.point (j + 1) - C.point j = -f := by rw [hA1]; abel
    have e2 : C.point (j + 2) - C.point (j + 1) = e := by rw [hA2, hA1]; abel
    have e3 : C.point (j + 3) - C.point (j + 2) = f := by rw [hA3, hA2]; abel
    rcases (show k = j ∨ k = j + 1 ∨ k = j + 2 ∨ k = j + 3 by omega) with rfl | rfl | rfl | rfl
    · exact ⟨hw', by rw [e1, hef.2]⟩
    · rw [add_sub_cancel_right, show j + 1 + 1 = j + 2 by ring, e1, e2, hee, hef.2]; simp
    · rw [show j + 2 - 1 = j + 1 by ring, show j + 2 + 1 = j + 3 by ring, e2, e3, hee, hef.1]; simp
    · rw [show j + 3 - 1 = j + 2 by ring, show j + 3 + 1 = j + 4 by ring]
      exact ⟨by rw [e3, hef.1], hz'⟩
  set c := C.stripCentre j e f 0 with hc
  have hc' : c = C.point j + C.point j - f + e := by simp [hc, Cycle.stripCentre]
  have hcodd : Odd c.1 ∧ Odd c.2 := by
    simp only [hc', Int.odd_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    obtain ⟨he, hf, h'⟩ := hT.frame
    rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
      simp at h' ⊢ <;> omega
  have hsq : ∀ k, j ≤ k → k ≤ j + 3 →
      |2 * (C.point k).1 - c.1| ≤ 1 ∧ |2 * (C.point k).2 - c.2| ≤ 1 := fun k a b => by
    obtain ⟨he, hf, h'⟩ := hT.frame
    rcases (show k = j ∨ k = j + 1 ∨ k = j + 2 ∨ k = j + 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp only [hA1, hA2, hA3, hc', Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        abs_le] <;>
      rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
      simp at h' ⊢ <;> omega
  have hsq' : ∀ k, 0 ≤ k → k ≤ 1 →
      |2 * (C'.point k).1 - c.1| ≤ 1 ∧ |2 * (C'.point k).2 - c.2| ≤ 1 := fun k a b => by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [h0]; exact hsq j le_rfl (by omega)
    · rw [hp1, ← hA3]; exact hsq (j + 3) (by omega) le_rfl
  -- the shorter cycle, run with the changed time
  have hL : (0 : ℝ) < C.length := Nat.cast_pos.2 C.length_pos
  have hL' : (C'.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 C'.length_pos.ne'
  have hlen' : (C.length : ℝ) - 2 = C'.length := by
    rw [← hlen]; push_cast; ring
  have hL4 : (4 : ℝ) ≤ C.length := by
    rw [← hlen]; push_cast
    have : (3 : ℝ) ≤ C'.length := by exact_mod_cast hL'3
    linarith
  have hsm := contDiff_reducedTime j hL hL4
  have hu : SimpleClosedCurve.IsParameterChange fun t => reducedTime j hL t / C'.length := by
    refine ⟨hsm.div_const _, fun t => ?_, 1, .inl rfl, fun t => ?_⟩
    · rw [deriv_div_const]
      exact div_ne_zero (deriv_reducedTime_pos j hL hL4 t).ne' hL'
    · simp only [reducedTime_add_one, hlen', add_div, div_self hL', Int.cast_one]
  let δ := (C'.puncturedCurve hn isRamp_edgeRamp).reparam _ hu
  let X : ℝ → ℝ × ℝ := fun t => C'.rounded edgeRamp (reducedTime j hL t)
  have hXd : ∀ t, deriv X t =
      deriv (reducedTime j hL) t • deriv (C'.rounded edgeRamp) (reducedTime j hL t) := fun t =>
    (((contDiff_cornerPath_curve isRamp_edgeRamp _).differentiable (by simp)
      (reducedTime j hL t)).hasDerivAt.scomp t
        (hsm.differentiable (by simp) t).hasDerivAt).deriv
  have hX : IsLift n C.shift X := by
    refine ⟨(contDiff_cornerPath_curve isRamp_edgeRamp _).comp hsm, C.shift_cong, fun t => ?_,
      fun t => ?_⟩
    · show C'.rounded edgeRamp (reducedTime j hL (t + 1)) = _
      rw [reducedTime_add_one, hlen', C'.rounded_add_length, hshift]
    · rw [hXd]
      exact smul_ne_zero (deriv_reducedTime_pos j hL hL4 t).ne'
        (C'.deriv_rounded_ne_zero isRamp_edgeRamp _)
  set a : ℝ := ((j : ℝ) - 1 / 4) / C.length
  set b : ℝ := ((j : ℝ) + 13 / 4) / C.length
  have hwin : ∀ t ∈ Ioo a b, (C.length : ℝ) * t ∈ Ioo ((j : ℝ) - 1 / 4) (j + 13 / 4) ∧
      reducedTime j hL t ∈ Ioo (-(1 / 4) : ℝ) (5 / 4) := fun t ht => by
    have h1 := (div_lt_iff₀ hL).1 ht.1
    have h2 := (lt_div_iff₀ hL).1 ht.2
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [reducedTime_of_mem hL ⟨by linarith, by linarith⟩]
    have e1 := strictMono_turnTime j (show (j : ℝ) - 1 / 4 < C.length * t by linarith)
    have e2 := strictMono_turnTime j (show (C.length : ℝ) * t < j + 13 / 4 by linarith)
    rw [turnTime_of_le le_rfl] at e1
    rw [turnTime_of_ge le_rfl] at e2
    constructor <;> linarith
  refine Relation.EqvGen.trans _ _ _ ?_ (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq
    (SimpleClosedCurve.range_reparam _ hu))
  refine flatLift_isIsotopic_of_window hn hn3 _ _ (C.isLift_unitLift isRamp_edgeRamp) hX
    (C.coe_puncturedCurve hn isRamp_edgeRamp) (fun t => ?_) (a := a) (b := b) (e := e) (c := c)
    (div_lt_div_of_pos_right (by linarith) hL) ?_ ?_ (fun t ht => ?_) (fun t ht => ?_)
    hcodd.1 hcodd.2 (fun h' => hhole ⟨_, rfl, h'⟩)
    (fun t ht => C.rounded_box isRamp_edgeRamp (k₀ := j) (k₁ := j + 3) hsq
      (by linarith [(hwin t ht).1.1]) (by push_cast; linarith [(hwin t ht).1.2]))
    (fun t ht => C'.rounded_box isRamp_edgeRamp (k₀ := 0) (k₁ := 1) hsq'
      (by push_cast; linarith [(hwin t ht).2.1]) (by push_cast; linarith [(hwin t ht).2.2]))
  · refine (C'.coe_puncturedCurve hn isRamp_edgeRamp _).trans ?_
    simp only [Cycle.angles, X, mul_div_cancel₀ _ hL']
  · rw [div_add_one hL.ne', div_lt_div_iff_of_pos_right hL]; linarith
  · intro t ht
    have h1 := (div_le_iff₀ hL).1 ht.1
    have h2 : t * C.length ≤ j - 1 / 4 + C.length := by
      have := ht.2
      rw [div_add_one hL.ne', le_div_iff₀ hL] at this
      exact this
    set x : ℝ := C.length * t with hx
    have hτ : reducedTime j hL t = x - ((j + 2 : ℤ) : ℝ) := by
      push_cast
      rcases lt_or_ge x ((j : ℝ) - 1 / 2 + C.length) with h' | h'
      · rw [reducedTime_of_mem hL ⟨by linarith, h'⟩, turnTime_of_ge (by linarith)]; ring
      · have e := reducedTime_add_one j hL (t - 1)
        rw [sub_add_cancel] at e
        rw [e, reducedTime_of_mem hL ⟨by rw [mul_sub, mul_one, ← hx]; linarith,
          by rw [mul_sub, mul_one, ← hx]; linarith⟩,
          turnTime_of_le (by rw [mul_sub, mul_one, ← hx]; linarith), mul_sub, mul_one, ← hx]
        ring
    show C.rounded edgeRamp x = C'.rounded edgeRamp (reducedTime j hL t)
    rw [hτ]
    obtain ⟨ka, kb⟩ := Cycle.round_mem (k₀ := j + 3) (k₁ := j + C.length) (t := x)
      (by push_cast; linarith) (by push_cast; linarith)
    refine (cornerPath_congr isRamp_edgeRamp (j + 2) (congrArg latticePoint ?_) ?_ ?_).symm
    · rw [hp _ (by omega) (by omega)]; ring_nf
    · rcases eq_or_ne (round x) (j + 3) with q | q
      · exact .inr (by rw [q]; push_cast; linarith)
      · exact .inl (congrArg latticePoint (by rw [hp _ (by omega) (by omega)]; ring_nf))
    · rcases eq_or_ne (round x) (j + C.length) with q | q
      · exact .inr (by rw [q]; push_cast; linarith)
      · exact .inl (congrArg latticePoint (by rw [hp _ (by omega) (by omega)]; ring_nf))
  · obtain ⟨⟨l, r⟩, -⟩ := hwin t ht
    obtain ⟨ka, kb⟩ := Cycle.round_mem (k₀ := j) (k₁ := j + 3) (t := (C.length : ℝ) * t)
      (by linarith) (by push_cast; linarith)
    obtain ⟨s1, s2⟩ := hsteps _ ka kb
    rw [C.deriv_unitLift isRamp_edgeRamp, map_smul, C.planeDot_deriv_rounded, smul_eq_mul]
    obtain ⟨w0, w1⟩ := cornerWeight_mem_Icc ((C.length : ℝ) * t - round ((C.length : ℝ) * t))
    have := mul_nonneg (sub_nonneg.2 w1) s1
    have := mul_nonneg w0 s2
    positivity
  · obtain ⟨-, l, r⟩ := hwin t ht
    rw [hXd, map_smul, C'.planeDot_deriv_rounded, smul_eq_mul]
    refine mul_pos (deriv_reducedTime_pos j hL hL4 t) ?_
    set τ := reducedTime j hL t
    obtain ⟨ka, kb⟩ := Cycle.round_mem (k₀ := 0) (k₁ := 1) (t := τ)
      (by push_cast; linarith) (by push_cast; linarith)
    have e0 : C'.point 1 - C'.point 0 = e := by rw [hp1, h0]; abel
    obtain ⟨w0, w1⟩ := cornerWeight_mem_Icc (τ - round τ)
    rcases (show round τ = 0 ∨ round τ = 1 by omega) with q | q <;> rw [q] at w0 w1 ⊢ <;>
      push_cast at w0 w1 ⊢
    · rw [e0, hee, hm1, h0]
      have hp' : 0 ≤ planeDot e (latticePoint (C.point j - C.point (j - 1))) :=
        (hsteps j le_rfl (by omega)).1
      have := cornerWeight_pos (t := τ - 0) (by linarith)
      nlinarith [mul_nonneg (sub_nonneg.2 w1) hp']
    · rw [e0, hee, hp2, hp1, ← hA3]
      have hz' : 0 ≤ planeDot e (latticePoint (C.point (j + 4) - C.point (j + 3))) := by
        have := (hsteps (j + 3) (by omega) le_rfl).2
        rwa [show j + 3 + 1 = j + 4 by ring] at this
      have := cornerWeight_lt_one (t := τ - 1) (by linarith)
      nlinarith [mul_nonneg w0 hz']

/-- A move keeps the flat lift of the curve up to isotopy. -/
theorem Moves.flatLift_isIsotopic (hn : Odd n) (hn3 : 3 ≤ n)
    (h : Moves {punctureCell n} C C') :
    (C.puncturedCurve hn isRamp_edgeRamp).flatLift.IsIsotopic
      (C'.puncturedCurve hn isRamp_edgeRamp).flatLift :=
  h.elim (fun h => Flips.flatLift_isIsotopic hn hn3 h)
    fun h => Reduces.flatLift_isIsotopic hn hn3 h

/-- Cycles joined by moves have isotopic flat lifts. -/
theorem flatLift_isIsotopic_of_reflTransGen (hn : Odd n) (hn3 : 3 ≤ n)
    (h : Relation.ReflTransGen (Moves {punctureCell n}) C C') :
    (C.puncturedCurve hn isRamp_edgeRamp).flatLift.IsIsotopic
      (C'.puncturedCurve hn isRamp_edgeRamp).flatLift := by
  induction h with
  | refl => exact .refl _
  | tail _ h' ih => exact ih.trans _ _ _ (Moves.flatLift_isIsotopic hn hn3 h')

end Lattice

end Canon.Skein.Torus
