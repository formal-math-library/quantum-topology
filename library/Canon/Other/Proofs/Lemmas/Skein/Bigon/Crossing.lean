import Canon.Other.Proofs.Lemmas.Skein.Bigon.Models
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Window

/-!
# The crossing of two chords and the loop it can leave

The crossed pair and its two smoothings form a Kauffman triple, and a round oval next to a
turnback is that turnback with a trivial loop.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.Bigon

variable {bl bt : ℝ}

/-- The coordinates over the window at the crossing. -/
def crossPoint : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ :=
  windowPoint (1 / 4) 256 (-1) crossScale crossScale

/-- The lines that the crossing and both smoothings follow away from the crossing. -/
def crossLines (bl bt : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ (q.2.1 = crossY (crossParam q.1) ∨ q.2.1 = -crossY (crossParam q.1)) ∧
    q.2.2 = pairHeight bl bt q.1 q.2.1}

/-- The four ends of the pair. -/
def pairEnds (bl bt : ℝ) (η η' μ μ' : ℤˣ) : Set ((ℝ × ℝ × ℝ) × ℤˣ) :=
  {((0, -(1 / 4), 9 / 16), η'), ((0, 1 / 4, 7 / 16), η), ((1, -(1 / 4), bl), μ),
    ((1, 1 / 4, bt), μ')}

section Box

variable {p : EuclideanSpace ℝ (Fin 3)}

lemma abs_lt_of_modelBox (hp : p ∈ modelBox) :
    |p 0 - p 1| < 2 ∧ |p 0 + p 1| < 2 ∧ |p 2| < 1 := by
  obtain ⟨a0, a1⟩ := abs_lt.1 (hp 0)
  obtain ⟨b0, b1⟩ := abs_lt.1 (hp 1)
  exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩, hp 2⟩

lemma crossPoint_eq (hp : p ∈ modelBox) :
    crossPoint p =
      (1 / 4 + (p 0 - p 1) / 256, crossScale * (p 0 + p 1), 1 / 2 + 1 / 4 * p 2) := by
  rw [crossPoint, windowPoint_apply, neg_one_mul, ← sub_eq_add_neg, mul_add,
    wideRamp_of_abs_le (le_trans (abs_lt_of_modelBox hp).1.le (by norm_num))]

lemma crossParam_crossPoint (hp : p ∈ modelBox) : crossParam (crossPoint p).1 = p 0 - p 1 := by
  rw [crossPoint_eq hp, crossParam]; ring

lemma inWindow_crossPoint (hp : p ∈ modelBox) : InWindow (crossPoint p) := by
  obtain ⟨h1, -, h3⟩ := abs_lt_of_modelBox hp
  rw [crossPoint_eq hp]
  obtain ⟨a, b⟩ := abs_lt.1 h1
  obtain ⟨a', b'⟩ := abs_lt.1 h3
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma pairHeight_crossPoint (hp : p ∈ modelBox) (y : ℝ) :
    pairHeight bl bt (crossPoint p).1 y = 1 / 2 := by
  have h := crossParam_crossPoint hp
  obtain ⟨a, b⟩ := abs_lt.1 (abs_lt_of_modelBox hp).1
  rw [pairHeight, leftShift_eq_zero (by rw [h]; linarith),
    lateRamp_of_le (inWindow_crossPoint hp).1.2]
  ring

/-- In the box the ramped difference equals the sum only on the first axis. -/
lemma flatRamp_sub_eq_add {a b : ℝ} (ha : |a| < 1) :
    flatRamp (a - b) = a + b ↔ b = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, sub_zero, add_zero, flatRamp_of_abs_le ha.le]⟩
  obtain ⟨a0, a1⟩ := abs_lt.1 ha
  rcases le_or_gt |a - b| 1 with h' | h'
  · rw [flatRamp_of_abs_le h'] at h; linarith
  exfalso
  rcases abs_cases (a - b) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h'
  · have := monotone_flatRamp h'.le
    rw [flatRamp_of_abs_le (x := 1) (by norm_num), h] at this
    linarith
  · have := monotone_flatRamp (show a - b ≤ -1 by linarith)
    rw [flatRamp_of_abs_le (x := -1) (by norm_num), h] at this
    linarith

lemma crossY_eq_iff (hp : p ∈ modelBox) :
    (crossScale * (p 0 + p 1) = crossY (p 0 - p 1) ↔ p 1 = 0) ∧
      (crossScale * (p 0 + p 1) = -crossY (p 0 - p 1) ↔ p 0 = 0) := by
  constructor
  · rw [crossY, mul_left_cancel_iff_of_pos crossScale_pos, eq_comm]
    exact flatRamp_sub_eq_add (hp 0)
  · rw [← crossY_neg, crossY, mul_left_cancel_iff_of_pos crossScale_pos, eq_comm, neg_sub, add_comm]
    exact flatRamp_sub_eq_add (hp 1)

/-- A point near the crossing with given parameter, position and height is in the column. -/
lemma mem_image_crossPoint {t w z : ℝ} (h : |crossParam t + w| < 2) (h' : |w - crossParam t| < 2)
    (hz : |z - 1 / 2| < 1 / 4) :
    ((t, crossScale * w, z) : ℝ × ℝ × ℝ) ∈ crossPoint '' modelBox := by
  have hp : (!₂[(crossParam t + w) / 2, (w - crossParam t) / 2, 4 * (z - 1 / 2)] :
      EuclideanSpace ℝ (Fin 3)) ∈ modelBox := by
    intro i
    obtain ⟨a, b⟩ := abs_lt.1 h
    obtain ⟨a', b'⟩ := abs_lt.1 h'
    obtain ⟨a'', b''⟩ := abs_lt.1 hz
    fin_cases i <;> refine abs_lt.2 ?_ <;> simp <;> constructor <;> linarith
  refine ⟨_, hp, ?_⟩
  rw [crossPoint_eq hp]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [crossParam] <;> (try left) <;> ring

lemma mem_image_crossPoint_of_small {t w : ℝ} (hw : |w| < 1)
    (hu : |crossParam t| < 1) (e : ℝ) (he : |e| ≤ 1 / 16) :
    ((t, crossScale * w, pairHeight bl bt t (crossScale * w) + e / 4) : ℝ × ℝ × ℝ) ∈
      crossPoint '' modelBox := by
  obtain ⟨a, b⟩ := abs_lt.1 hu
  obtain ⟨a', b'⟩ := abs_lt.1 hw
  obtain ⟨a'', b''⟩ := abs_le.1 he
  have hh : pairHeight bl bt t (crossScale * w) = 1 / 2 := by
    rw [pairHeight, leftShift_eq_zero (by linarith), lateRamp_of_le (by
      rw [crossParam] at b; linarith)]
    ring
  rw [hh]
  refine mem_image_crossPoint (abs_lt.2 ⟨by linarith, by linarith⟩)
    (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)

end Box

lemma coordSet_crossing :
    coordSet (fun i : Fin 0 => i.elim0) (fun i => graphCurve (crossingPosition i)
      (crossingHeight bl bt i)) =
      crossLines bl bt \ crossPoint '' modelBox ∪ crossPoint '' (crossingModel ∩ modelBox) := by
  set T := coordSet (fun i : Fin 0 => i.elim0) fun i => graphCurve (crossingPosition i)
    (crossingHeight bl bt i)
  have hT : ∀ q : ℝ × ℝ × ℝ, q ∈ T ↔ q.1 ∈ Icc (0 : ℝ) 1 ∧
      ((q.2.1 = -crossY (crossParam q.1) ∧ q.2.2 = pairHeight bl bt q.1 q.2.1) ∨
        (q.2.1 = crossY (crossParam q.1) ∧
          q.2.2 = pairHeight bl bt q.1 q.2.1 + bend (crossParam q.1 ^ 2) / 4)) := fun q => by
    rw [mem_coordSet_arcs, Fin.exists_fin_two]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      exacts [⟨ht, .inl ⟨rfl, rfl⟩⟩, ⟨ht, .inr ⟨rfl, rfl⟩⟩]
    · rintro ⟨ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · refine .inl ⟨q.1, ht, ?_⟩
        rw [h1] at h2
        exact Prod.ext rfl (Prod.ext h1.symm h2.symm)
      · refine .inr ⟨q.1, ht, ?_⟩
        rw [h1] at h2
        exact Prod.ext rfl (Prod.ext h1.symm h2.symm)
  refine eq_diff_union_image (fun p hp => ?_) (fun q hq => ?_) fun q hq => ?_
  · rw [hT, pairHeight_crossPoint hp, crossParam_crossPoint hp]
    have hI : (crossPoint p).1 ∈ Icc (0 : ℝ) 1 :=
      ⟨(inWindow_crossPoint hp).1.1, (inWindow_crossPoint hp).1.2.trans (by norm_num)⟩
    rw [and_iff_right hI, crossPoint_eq hp]
    simp only [(crossY_eq_iff hp).1, (crossY_eq_iff hp).2, crossingModel, mem_union, mem_ofPred_eq]
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact .inr ⟨h, by linarith⟩
      · rw [h, sub_zero] at h'
        exact .inl ⟨h, by linarith⟩
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact .inr ⟨h, by rw [h, sub_zero, h']; ring⟩
      · exact .inl ⟨h, by rw [h']; ring⟩
  · obtain ⟨ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (hT q).1 hq
    · exact .inl ⟨ht, .inr h1, h2⟩
    · rcases le_or_gt (1 / 2) |crossParam q.1| with h | h
      · exact .inl ⟨ht, .inl h1, by rw [h2, bend_sq_eq_zero h, zero_div, add_zero]⟩
      · refine .inr ?_
        obtain ⟨x, y, z⟩ := q
        simp only at h1 h2 h ht
        rw [h2, h1, crossY_of_abs_le (by linarith)]
        exact mem_image_crossPoint_of_small (by linarith) (by linarith) _
          (by rw [abs_of_nonneg (bend_nonneg _)]; exact bend_le _)
  · obtain ⟨ht, h1, h2⟩ := hq
    rcases le_or_gt (1 / 2) |crossParam q.1| with h | h
    · refine .inl ((hT q).2 ⟨ht, ?_⟩)
      rcases h1 with h1 | h1
      · exact .inr ⟨h1, by rw [h2, bend_sq_eq_zero h, zero_div, add_zero]⟩
      · exact .inl ⟨h1, h2⟩
    · refine .inr ?_
      obtain ⟨x, y, z⟩ := q
      simp only at h1 h2 h ht
      have key := fun w hw => mem_image_crossPoint_of_small (bl := bl) (bt := bt) (w := w) hw
        (show |crossParam x| < 1 by linarith) 0 (by norm_num)
      simp only [zero_div, add_zero] at key
      rcases h1 with h1 | h1 <;> rw [h2, h1, crossY_of_abs_le (by linarith)]
      · exact key _ (by linarith)
      · rw [← mul_neg]
        exact key _ (by rw [abs_neg]; linarith)

lemma coordSet_split :
    coordSet (fun i : Fin 0 => i.elim0) (fun i => graphCurve (splitPosition i)
      (splitHeight bl bt i)) =
      crossLines bl bt \ crossPoint '' modelBox ∪ crossPoint '' (smoothingModelB ∩ modelBox) := by
  set T := coordSet (fun i : Fin 0 => i.elim0) fun i => graphCurve (splitPosition i)
    (splitHeight bl bt i)
  have hT : ∀ q : ℝ × ℝ × ℝ, q ∈ T ↔ q.1 ∈ Icc (0 : ℝ) 1 ∧
      (q.2.1 = -splitTop q.1 ∨ q.2.1 = splitTop q.1) ∧ q.2.2 = pairHeight bl bt q.1 q.2.1 :=
    fun q => by
      rw [mem_coordSet_arcs, Fin.exists_fin_two]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        exacts [⟨ht, .inl rfl, rfl⟩, ⟨ht, .inr rfl, rfl⟩]
      · rintro ⟨ht, h1 | h1, h2⟩ <;> rw [h1] at h2
        exacts [.inl ⟨q.1, ht, Prod.ext rfl (Prod.ext h1.symm h2.symm)⟩,
          .inr ⟨q.1, ht, Prod.ext rfl (Prod.ext h1.symm h2.symm)⟩]
  refine eq_diff_union_image (fun p hp => ?_) (fun q hq => ?_) fun q hq => ?_
  · rw [hT, pairHeight_crossPoint hp]
    have hI : (crossPoint p).1 ∈ Icc (0 : ℝ) 1 :=
      ⟨(inWindow_crossPoint hp).1.1, (inWindow_crossPoint hp).1.2.trans (by norm_num)⟩
    rw [and_iff_right hI, splitTop, crossParam_crossPoint hp, crossPoint_eq hp, ← mul_neg,
      mul_left_cancel_iff_of_pos crossScale_pos, mul_left_cancel_iff_of_pos crossScale_pos]
    simp only [smoothingModelB, mem_ofPred_eq]
    have hr := Real.sq_sqrt (add_nonneg (sq_nonneg (flatRamp (p 0 - p 1)))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (bend_nonneg ((p 0 - p 1) ^ 2))))
    have hor : (p 0 + p 1 = -√(flatRamp (p 0 - p 1) ^ 2 + 4 * bend ((p 0 - p 1) ^ 2)) ∨
        p 0 + p 1 = √(flatRamp (p 0 - p 1) ^ 2 + 4 * bend ((p 0 - p 1) ^ 2))) ↔
        (p 0 + p 1) ^ 2 = flatRamp (p 0 - p 1) ^ 2 + 4 * bend ((p 0 - p 1) ^ 2) := by
      rw [or_comm, ← sq_eq_sq_iff_eq_or_eq_neg, hr]
    rw [hor, and_congr_left_iff.2 (fun _ => ?_), and_congr_right_iff.2 (fun _ => ?_)]
    rotate_left
    · rw [iff_comm]
      rcases le_or_gt |p 0 - p 1| 1 with h | h
      · rw [flatRamp_of_abs_le h]
        constructor <;> intro h' <;> nlinarith
      · rw [bend_sq_eq_zero (by linarith)]
        refine ⟨fun h' => ?_, fun h' => ?_⟩
        · exfalso
          have := hp 0
          have := hp 1
          rcases mul_eq_zero.1 h' with h'' | h'' <;> rw [h''] at h <;> simp at h <;> linarith
        · exfalso
          have := (crossY_eq_iff hp)
          rw [mul_zero, add_zero, sq_eq_sq_iff_eq_or_eq_neg] at h'
          rcases h' with h' | h'
          · have h'' := this.1.1 (by rw [crossY, h'])
            have := hp 0
            rw [h''] at h; simp at h; linarith
          · have h'' := this.2.1 (by rw [crossY, h', mul_neg])
            have := hp 1
            rw [h''] at h; simp at h; linarith
    · exact ⟨fun h => by linarith, fun h => by rw [h]; ring⟩
  · obtain ⟨ht, h1, h2⟩ := (hT q).1 hq
    rcases le_or_gt (1 / 2) |crossParam q.1| with h | h
    · refine .inl ⟨ht, ?_, h2⟩
      rw [splitTop_eq h] at h1
      rcases abs_cases (crossY (crossParam q.1)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h1
      · exact h1.symm
      · exact h1.imp (fun h1 => by rw [h1, neg_neg]) id
    · refine .inr ?_
      obtain ⟨x, y, z⟩ := q
      simp only at h1 h2 h ht
      have hs : |√(flatRamp (crossParam x) ^ 2 + 4 * bend (crossParam x ^ 2))| < 1 := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' one_pos,
          flatRamp_of_abs_le (by linarith)]
        nlinarith [bend_le (crossParam x ^ 2), abs_lt.1 h]
      have key := fun w hw => mem_image_crossPoint_of_small (bl := bl) (bt := bt) (w := w) hw
        (show |crossParam x| < 1 by linarith) 0 (by norm_num)
      simp only [zero_div, add_zero] at key
      rcases h1 with h1 | h1 <;> rw [h2, h1, splitTop]
      · rw [← mul_neg]; exact key _ (by rwa [abs_neg])
      · exact key _ hs
  · obtain ⟨ht, h1, h2⟩ := hq
    rcases le_or_gt (1 / 2) |crossParam q.1| with h | h
    · refine .inl ((hT q).2 ⟨ht, ?_, h2⟩)
      rw [splitTop_eq h]
      rcases abs_cases (crossY (crossParam q.1)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
      · exact h1.symm
      · exact h1.imp (fun h1 => by rw [h1, neg_neg]) id
    · refine .inr ?_
      obtain ⟨x, y, z⟩ := q
      simp only at h1 h2 h ht
      have key := fun w hw => mem_image_crossPoint_of_small (bl := bl) (bt := bt) (w := w) hw
        (show |crossParam x| < 1 by linarith) 0 (by norm_num)
      simp only [zero_div, add_zero] at key
      rcases h1 with h1 | h1 <;> rw [h2, h1, crossY_of_abs_le (by linarith)]
      · exact key _ (by linarith)
      · rw [← mul_neg]
        exact key _ (by rw [abs_neg]; linarith)

/-- The cap and the turnback of the smoothing that turns back. -/
def turnedArcs (bl bt : ℝ) : Fin 2 → StripCurve :=
  ![uCurve capX capY fun s => pairHeight bl bt (capX s) (capY s),
    uCurve turnedX turnedY fun s => pairHeight bl bt (turnedX s) (turnedY s)]

lemma coordSet_turned :
    coordSet (fun i : Fin 0 => i.elim0) (turnedArcs bl bt) =
      crossLines bl bt \ crossPoint '' modelBox ∪ crossPoint '' (smoothingModelA ∩ modelBox) := by
  set T := coordSet (fun i : Fin 0 => i.elim0) (turnedArcs bl bt)
  have hT : ∀ q : ℝ × ℝ × ℝ, q ∈ T ↔ ∃ v : ℝ,
      ((|v| ≤ 64 ∧ q.1 = 1 / 4 - smoothingWidth v / 256) ∨
          (|v| ≤ 192 ∧ q.1 = 1 / 4 + smoothingWidth v / 256)) ∧
        q.2.1 = crossY v ∧ q.2.2 = pairHeight bl bt q.1 q.2.1 := fun q => by
    rw [mem_coordSet_arcs, Fin.exists_fin_two]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨64 * (2 * t - 1),
          .inl ⟨abs_mul_le_of_mem (by norm_num) (two_mul_sub_one_mem ht), rfl⟩, rfl, rfl⟩
      · exact ⟨192 * (2 * t - 1),
          .inr ⟨abs_mul_le_of_mem (by norm_num) (two_mul_sub_one_mem ht), rfl⟩, rfl, rfl⟩
    · rintro ⟨v, ⟨hv, h0⟩ | ⟨hv, h0⟩, h1, h2⟩
      all_goals obtain ⟨a, b⟩ := abs_le.1 hv
      · refine .inl ⟨(v / 64 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        have e : 64 * (2 * ((v / 64 + 1) / 2) - 1) = v := by ring
        simp only [turnedArcs, Matrix.cons_val_zero, StripCurve.coord, uCurve, capX, capY, e]
        rw [← h0, ← h1, ← h2]
      · refine .inr ⟨(v / 192 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        have e : 192 * (2 * ((v / 192 + 1) / 2) - 1) = v := by ring
        simp only [turnedArcs, Matrix.cons_val_one, Matrix.cons_val_fin_one, StripCurve.coord,
          uCurve, turnedX, turnedY, e]
        rw [← h0, ← h1, ← h2]
  refine eq_diff_union_image (fun p hp => ?_) (fun q hq => ?_) fun q hq => ?_
  · rw [hT]
    simp only [pairHeight_crossPoint hp]
    rw [crossPoint_eq hp]
    obtain ⟨hd, -, -⟩ := abs_lt_of_modelBox hp
    obtain ⟨d0, d1⟩ := abs_lt.1 hd
    simp only [smoothingModelA, mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, h1, h2⟩
      refine ⟨?_, by linarith⟩
      have hh : smoothingWidth v ^ 2 = (p 0 - p 1) ^ 2 ∧ |p 0 - p 1| = smoothingWidth v := by
        rcases hv with ⟨-, hv⟩ | ⟨-, hv⟩
        · rw [show p 0 - p 1 = -smoothingWidth v by linarith, neg_sq, abs_neg,
            abs_of_pos (smoothingWidth_pos v)]
          exact ⟨rfl, rfl⟩
        · rw [show p 0 - p 1 = smoothingWidth v by linarith, abs_of_pos (smoothingWidth_pos v)]
          exact ⟨rfl, rfl⟩
      rw [crossY, mul_left_cancel_iff_of_pos crossScale_pos] at h1
      rcases le_or_gt |v| 1 with h | h
      · rw [flatRamp_of_abs_le h] at h1
        have := Real.sq_sqrt (sq_add_bend_pos v).le
        rw [← smoothingWidth, hh.1, ← h1] at this
        nlinarith
      · exfalso
        have e : |p 0 - p 1| = |v| := by
          rw [hh.2, smoothingWidth_eq_abs (bend_sq_eq_zero (by linarith))]
        have := crossY_eq_iff hp
        rcases abs_eq_abs.1 e with e' | e'
        · have h'' := this.1.1 (by rw [crossY, h1, e'])
          rw [h'', sub_zero] at e'
          have := hp 0
          rw [e'] at this; linarith
        · have h'' := this.2.1 (by rw [← crossY_neg, e', neg_neg, crossY, h1])
          rw [h'', zero_sub, neg_inj] at e'
          have := hp 1
          rw [e'] at this; linarith
    · rintro ⟨h, h'⟩
      refine ⟨p 0 + p 1, ?_⟩
      have hw : |p 0 + p 1| < 1 := by
        rcases lt_or_ge |p 0 + p 1| (1 / 2) with h'' | h''
        · linarith
        · rw [bend_sq_eq_zero h'', neg_zero, mul_eq_zero] at h
          rcases h with e | e <;> rw [e]
          · simpa using hp 1
          · simpa using hp 0
      have e : (p 0 - p 1) ^ 2 = (p 0 + p 1) ^ 2 + 4 * bend ((p 0 + p 1) ^ 2) := by linarith
      have hh : |p 0 - p 1| = smoothingWidth (p 0 + p 1) := by
        rw [smoothingWidth, ← e, Real.sqrt_sq_eq_abs]
      refine ⟨?_, (crossY_of_abs_le hw.le).symm, by rw [h']; ring⟩
      rcases abs_cases (p 0 - p 1) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e'] at hh
      · exact .inr ⟨by linarith, by linarith⟩
      · exact .inl ⟨by linarith, by linarith⟩
  · obtain ⟨v, hv, h1, h2⟩ := (hT q).1 hq
    obtain ⟨x, y, z⟩ := q
    simp only at hv h1 h2
    have hu : |crossParam x| = smoothingWidth v := by
      rw [crossParam]
      rcases hv with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      · rw [show 256 * (1 / 4 - smoothingWidth v / 256 - 1 / 4) = -smoothingWidth v by ring,
          abs_neg,
          abs_of_pos (smoothingWidth_pos v)]
      · rw [show 256 * (1 / 4 + smoothingWidth v / 256 - 1 / 4) = smoothingWidth v by ring,
          abs_of_pos (smoothingWidth_pos v)]
    have hx : x ∈ Icc (0 : ℝ) 1 := by
      rcases hv with ⟨hv, e⟩ | ⟨hv, e⟩ <;> rcases le_or_gt (1 / 2) |v| with h | h
      all_goals (have := smoothingWidth_le v; have := smoothingWidth_pos v; constructor <;>
        first | linarith | (rw [smoothingWidth_eq_abs (bend_sq_eq_zero h)] at e; linarith))
    rcases le_or_gt (1 / 2) |v| with h | h
    · refine .inl ⟨hx, ?_, h2⟩
      rw [smoothingWidth_eq_abs (bend_sq_eq_zero h)] at hu
      show y = _ ∨ y = _
      rcases abs_eq_abs.1 hu with e | e
      · rw [h1, e]; exact .inl rfl
      · rw [h1, e, crossY_neg, neg_neg]; exact .inr rfl
    · refine .inr ?_
      rw [h2, h1, crossY_of_abs_le (by linarith)]
      have := mem_image_crossPoint_of_small (bl := bl) (bt := bt) (w := v) (t := x) (by linarith)
        (by rw [hu]; linarith [smoothingWidth_le v]) 0 (by norm_num)
      simpa using this
  · obtain ⟨x, y, z⟩ := q
    obtain ⟨ht, h1, h2⟩ := hq
    simp only at h1 h2 ht
    rcases le_or_gt (1 / 2) |crossParam x| with h | h
    · refine .inl ((hT _).2 ?_)
      obtain ⟨v, hv, hy⟩ : ∃ v : ℝ, |v| = |crossParam x| ∧ y = crossY v := by
        rcases h1 with h1 | h1
        exacts [⟨_, rfl, h1⟩, ⟨-crossParam x, abs_neg _, by rw [crossY_neg, h1]⟩]
      refine ⟨v, ?_, hy, h2⟩
      have hh : smoothingWidth v = |crossParam x| := by
        rw [smoothingWidth_eq_abs (bend_sq_eq_zero (by rw [hv]; exact h)), hv]
      simp only [hh, hv]
      simp only [crossParam] at h ⊢
      rcases abs_cases (256 * (x - 1 / 4)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
      · exact .inr ⟨by linarith [ht.2], by linarith⟩
      · exact .inl ⟨by linarith [ht.1], by linarith⟩
    · refine .inr ?_
      have key := fun w hw => mem_image_crossPoint_of_small (bl := bl) (bt := bt) (w := w) hw
        (show |crossParam x| < 1 by linarith) 0 (by norm_num)
      simp only [zero_div, add_zero] at key
      rcases h1 with h1 | h1 <;> rw [h2, h1, crossY_of_abs_le (by linarith)]
      · exact key _ (by linarith)
      · rw [← mul_neg]
        exact key _ (by rw [abs_neg]; linarith)

lemma isPairPart_turned (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt) :
    IsPairPart bl bt (fun i : Fin 0 => i.elim0) (turnedArcs bl bt) :=
  isPairPart_cap_turn isCap_smoothing (isTurn_smoothing hl ht) hne fun s _ => turned_ge s

namespace Bystanders

variable {k : ℕ} (K : Bystanders k bl bt) (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1)
  (hne : bl ≠ bt) (η η' μ μ' : ℤˣ)

/-- The crossed pair with its two smoothings. -/
theorem isStatedKauffmanTriple :
    IsStatedKauffmanTriple bigon.puncturedOrientation
      (K.stated ((isGraphPair_crossing hl ht).isPairPart hne) ![η, η'] ![μ, μ'])
      (K.stated (isPairPart_turned hl ht hne) ![η', μ] ![η, μ'])
      (K.stated ((isGraphPair_split hl ht).isPairPart hne) ![η', η] ![μ, μ']) := by
  refine ⟨windowChart (1 / 4) 256 (-1) crossScale crossScale, 1 / 2, 1 / 4,
    frameAt '' K.fixedCoords (crossLines bl bt \ crossPoint '' modelBox),
    Prod.map pointAt id '' K.fixedEnds (pairEnds bl bt η η' μ μ'),
    isPositivePlaneChart_windowChart (by norm_num) (by linarith [crossScale_pos]) (fun s => ?_),
    K.isColumn (fun p _ => column_windowChart p) (fun p hp => inWindow_crossPoint hp)
      (fun q hq => hq.1.1) (fun p hp hq => hq.2 ⟨p, hp, rfl⟩),
    K.agreesInColumn _ (fun p _ => column_windowChart p) (by simp) coordSet_crossing ?_,
    K.agreesInColumn _ (fun p _ => column_windowChart p) (by simp) coordSet_turned ?_,
    K.agreesInColumn _ (fun p _ => column_windowChart p) (by simp) coordSet_split ?_⟩
  · obtain ⟨a, b⟩ := abs_lt.1 (abs_wideRamp_lt s)
    constructor <;> linarith
  all_goals rw [image_empty, union_empty, endSet_two, pairEnds]
  · have e0 : crossY (crossParam 0) = -(1 / 4) := crossY_of_le_neg_two (by norm_num [crossParam])
    have e1 : crossY (crossParam 1) = 1 / 4 := crossY_of_two_le (by norm_num [crossParam])
    have b0 : bend (crossParam 0 ^ 2) = 0 := bend_sq_eq_zero (by norm_num [crossParam])
    have b1 : bend (crossParam 1 ^ 2) = 0 := bend_sq_eq_zero (by norm_num [crossParam])
    ext q
    norm_num [StripCurve.coord, graphCurve, crossingPosition, crossingHeight, pairHeight_zero,
      pairHeight_one, e0, e1, b0, b1, rightHeight_bot, rightHeight_top]
    tauto
  · have c0 : ∀ v : ℝ, |v| = 64 → smoothingWidth v = 64 :=
      fun v h => by rw [smoothingWidth_eq_abs (bend_sq_eq_zero (by linarith)), h]
    have c1 : ∀ v : ℝ, |v| = 192 → smoothingWidth v = 192 :=
        fun v h => by rw [smoothingWidth_eq_abs (bend_sq_eq_zero (by linarith)), h]
    have e0 : capX (-1) = 0 ∧ capX 1 = 0 := by
      constructor <;> rw [capX, c0 _ (by norm_num)] <;> norm_num
    have e1 : turnedX (-1) = 1 ∧ turnedX 1 = 1 := by
      constructor <;> rw [turnedX, c1 _ (by norm_num)] <;> norm_num
    have y0 : capY (-1) = -(1 / 4) ∧ capY 1 = 1 / 4 :=
      ⟨crossY_of_le_neg_two (by norm_num), crossY_of_two_le (by norm_num)⟩
    have y1 : turnedY (-1) = -(1 / 4) ∧ turnedY 1 = 1 / 4 :=
      ⟨crossY_of_le_neg_two (by norm_num), crossY_of_two_le (by norm_num)⟩
    ext q
    norm_num [StripCurve.coord, turnedArcs, uCurve, e0.1, e0.2, e1.1, e1.2, y0.1, y0.2, y1.1,
      y1.2, pairHeight_zero, pairHeight_one, rightHeight_bot, rightHeight_top]
  · have e0 : splitTop 0 = 1 / 4 := by
      rw [splitTop_eq (by norm_num [crossParam]), crossY_of_le_neg_two (by norm_num [crossParam])]
      norm_num
    have e1 : splitTop 1 = 1 / 4 := by
      rw [splitTop_eq (by norm_num [crossParam]), crossY_of_two_le (by norm_num [crossParam])]
      norm_num
    ext q
    norm_num [StripCurve.coord, graphCurve, splitPosition, splitHeight, pairHeight_zero,
      pairHeight_one, e0, e1, rightHeight_bot, rightHeight_top]
    tauto

end Bystanders

/-- The coordinates over the window at the loop. -/
def loopPoint : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ := windowPoint (1 / 256) 16384 0 0 (1 / 2)

lemma loopPoint_eq {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ modelBox) :
    loopPoint p = (1 / 256 + p 0 / 16384, p 1 / 2, 1 / 2 + 1 / 4 * p 2) := by
  rw [loopPoint, windowPoint_apply, zero_mul, add_zero,
    wideRamp_of_abs_le (le_trans (hp 0).le (by norm_num))]
  simp only [zero_mul, zero_add, one_div, inv_mul_eq_div]

/-- The round oval. -/
def roundOval : Fin 1 → StripCurve :=
  fun _ => ovalCurve (1 / 256) (1 / 32768) (fun s => s / 4) fun _ => 1 / 2

/-- The turnback of the smoothing that turns back, alone. -/
def turnedArc (bl bt : ℝ) : Fin 1 → StripCurve :=
  fun _ => uCurve turnedX turnedY fun s => pairHeight bl bt (turnedX s) (turnedY s)

lemma range_roundOval :
    range ((roundOval 0).coord) = loopPoint '' (unknotModel ∩ modelBox) := by
  ext q
  constructor
  · rintro ⟨t, rfl⟩
    set p : EuclideanSpace ℝ (Fin 3) :=
      !₂[-Real.cos (2 * Real.pi * t) / 2, Real.sin (2 * Real.pi * t) / 2, 0] with hp
    have hb : p ∈ modelBox := by
      intro i
      have := Real.abs_cos_le_one (2 * Real.pi * t)
      have := Real.abs_sin_le_one (2 * Real.pi * t)
      fin_cases i <;> simp [hp, abs_div] <;> linarith
    refine ⟨p, ⟨⟨?_, by simp [hp]⟩, hb⟩, ?_⟩
    · simp [hp]
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
    · rw [loopPoint_eq hb]
      simp [roundOval, StripCurve.coord, ovalCurve, hp]
      constructor <;> ring
  · rintro ⟨p, ⟨⟨h0, h1⟩, hp⟩, rfl⟩
    obtain ⟨θ, hc, hs⟩ : ∃ θ : ℝ, Real.cos θ = -(2 * p 0) ∧ Real.sin θ = 2 * p 1 := by
      have hm : -1 ≤ -(2 * p 0) ∧ -(2 * p 0) ≤ 1 := by constructor <;> nlinarith
      have hsq : √(1 - (-(2 * p 0)) ^ 2) = |2 * p 1| := by
        rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
      rcases le_total 0 (2 * p 1) with h | h
      · exact ⟨_, Real.cos_arccos hm.1 hm.2, by rw [Real.sin_arccos, hsq, abs_of_nonneg h]⟩
      · refine ⟨-Real.arccos (-(2 * p 0)), by rw [Real.cos_neg, Real.cos_arccos hm.1 hm.2], ?_⟩
        rw [Real.sin_neg, Real.sin_arccos, hsq, abs_of_nonpos h, neg_neg]
    refine ⟨θ / (2 * Real.pi), ?_⟩
    have e : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := mul_div_cancel₀ _ Real.two_pi_pos.ne'
    rw [loopPoint_eq hp]
    simp [roundOval, StripCurve.coord, ovalCurve, e, hc, hs, h1]
    constructor <;> ring

lemma isPairPart_roundOval (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt) :
    IsPairPart bl bt roundOval (turnedArc bl bt) :=
  isOval_round.isPairPart (isTurn_smoothing hl ht) hne fun s _ => turned_ge s

/-- A round oval next to a turnback is a trivial loop. -/
theorem Bystanders.isStatedTrivialLoop {k : ℕ} (K : Bystanders k bl bt)
    (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt) (ν μ : Fin 1 → ℤˣ) :
    IsStatedTrivialLoop bigon.puncturedOrientation
      (K.stated ((isTurn_smoothing hl ht).isPairPart hne) ν μ)
      (K.stated (isPairPart_roundOval hl ht hne) ν μ) := by
  set h' := (isTurn_smoothing hl ht).isPairPart hne
  have hK : (K.stated h' ν μ).support =
      frameAt '' K.fixedCoords (coordSet (fun i : Fin 0 => i.elim0) (turnedArc bl bt)) :=
    K.support_stated h' ν μ
  have hE : (K.stated h' ν μ).statedEnds =
      Prod.map pointAt id '' K.fixedEnds (endSet (turnedArc bl bt) ν μ) :=
    K.statedEnds_stated h' ν μ
  refine ⟨windowChart (1 / 256) 16384 0 0 (1 / 2), 1 / 2, 1 / 4,
    isPositivePlaneChart_windowChart (by norm_num) (by norm_num) (fun s => ?_), ?_, ?_⟩
  · obtain ⟨a, b⟩ := abs_lt.1 (abs_wideRamp_lt s)
    constructor <;> linarith
  · rw [hK]
    refine K.isColumn (G := loopPoint) (fun p _ => column_windowChart p) (fun p hp => ?_)
      (fun q hq => h'.isStripTangle.x_mem_of_mem_coordSet hq) fun p hp hq => ?_
    · rw [loopPoint_eq hp]
      obtain ⟨a, b⟩ := abs_lt.1 (hp 0)
      obtain ⟨a', b'⟩ := abs_lt.1 (hp 2)
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · obtain ⟨i, t, -, e⟩ := mem_coordSet_arcs.1 hq
      have e0 : turnedX (2 * t - 1) = (loopPoint p).1 := congrArg Prod.fst e
      rw [loopPoint_eq hp] at e0
      linarith [turned_ge (2 * t - 1), (abs_lt.1 (hp 0)).2]
  · rw [hK, hE]
    refine K.agreesInColumn (G := loopPoint) _ (fun p _ => column_windowChart p) (by simp) ?_
      (by simp)
    ext q
    rw [mem_coordSet_loop, mem_union, mem_coordSet_arcs, Fin.exists_fin_one, ← range_roundOval]
    exact or_comm

end Canon.Skein.Bigon

end
