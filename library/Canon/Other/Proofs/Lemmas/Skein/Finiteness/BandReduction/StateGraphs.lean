import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.RowGraph
import Mathlib.Data.Fintype.EquivFin

/-!
# A state of the zigzag between its turns

At every level where no crossing is smoothed into turns the state of the zigzag consists of the
rounded order statistics of the row and the zigzag, which are graphs in their order.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.Skein.Encircling

variable {m : ℕ} {δ : ℝ} {x : Fin m → ℝ} {up : Bool} {t : Finset (Fin m × Bool)}

/-- The `k`-th strand of a state at a level clear of its turns. -/
def rowAt (δ : ℝ) (x : Fin m → ℝ) (y : ℝ) (k : Fin (m + 1)) : ℝ := rowGraph δ x k (zigPos y)

lemma contDiff_rowAt (δ : ℝ) (x : Fin m → ℝ) (k : Fin (m + 1)) :
    ContDiff ℝ ∞ fun y => rowAt δ x y k :=
  (contDiff_rowGraph δ x k).comp contDiff_zigPos

namespace IsRow

variable (hx : IsRow δ x)
include hx

/-- Clear of the crossings the zigzag keeps off the row. -/
lemma zigPos_far {y : ℝ} (hy : ∀ p, 3 * δ / 4 ≤ |y - crossAt x p|) (i : Fin m) :
    2 * δ ≤ |zigPos y - x i| := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hl, hr⟩ := abs_lt.1 hlt
  obtain ⟨h₁, h₂⟩ := hx.mem i
  have hb := hx.below i
  have hs := hx.small
  have hδ := hx.pos
  have ho : 0 ≤ 1 - outCut y := sub_nonneg.2 (Real.smoothTransition.le_one _)
  have hzig : zigPos y = (1 - outCut y) * (-1 / 16 + 4 * (bendRadius y - 1 / 12)) := rfl
  have hbr : bendRadius y < 5 / 48 := by
    by_contra hge
    rw [hzig] at hr
    nlinarith [mul_nonneg ho (show (0 : ℝ) ≤ -1 / 16 + 4 * (bendRadius y - 1 / 12) by linarith)]
  rw [hzig, outCut_eq_zero hbr.le, sub_zero, one_mul] at hl hr
  have hy8 : 1 / 128 ≤ |y| := by
    by_contra h
    linarith [bendRadius_le y]
  rw [bendRadius_eq_abs hy8] at hl hr
  obtain ⟨b, hb⟩ : ∃ b, |y| = boolSign b * y := by
    rcases abs_choice y with e | e
    · exact ⟨true, by rw [e]; simp [boolSign]⟩
    · exact ⟨false, by rw [e]; simp [boolSign]⟩
  have h := hy (i, b)
  rw [show y - crossAt x (i, b) = boolSign b * (|y| - crossLevel (x i)) by
    rw [hb, crossAt]; linear_combination -y * boolSign_mul_self b, abs_mul, abs_boolSign,
    one_mul, crossLevel] at h
  rcases abs_choice (|y| - (1 / 12 + (x i + 1 / 16) / 4)) with e | e <;> rw [e] at h <;> linarith

omit hx in
lemma localArcs_boundary {p : Fin m × Bool} {q : ℝ × ℝ} (h : q ∈ localArcs up t p)
    (hs : |q.1| = 3 / 4) : q.2 = q.1 ∨ q.2 = -q.1 := by
  refine abs_eq_abs.1 ?_
  by_cases hgr : IsGraphState up t p
  · rw [h.1 hgr, smoothingWidth_of_half_le_abs (by linarith)]
  · have e := h.2.1 hgr
    rw [hs] at e
    have hd : 1 / 2 ≤ |q.2| := by
      by_contra hlt
      have h1 := sq_smoothingWidth q.2
      rw [← e] at h1
      nlinarith [bend_le (q.2 ^ 2), sq_abs q.2, abs_nonneg q.2]
    rw [hs, e, smoothingWidth_of_half_le_abs hd]

omit hx in
lemma abs_localPoint_snd (hδ : 0 < δ) (p : Fin m × Bool) (q : ℝ × ℝ) :
    |(localPoint δ x p q).2 - crossAt x p| = δ * |q.1| := by
  show |crossAt x p + δ * boolSign p.2 * q.1 - crossAt x p| = _
  rw [add_sub_cancel_left, abs_mul, abs_mul, abs_boolSign, mul_one, abs_of_pos hδ]

lemma zigPos_localPoint {p : Fin m × Bool} {q : ℝ × ℝ} (hq : |q.1| < 2) :
    zigPos (localPoint δ x p q).2 = x p.1 + 4 * δ * q.1 := by
  have h : |(localPoint δ x p q).2 - crossAt x p| < 2 * δ := by
    rw [abs_localPoint_snd hx.pos]; nlinarith [hx.pos]
  rw [hx.zigPos_near (p := p) h]
  show x p.1 + 4 * boolSign p.2 * (crossAt x p + δ * boolSign p.2 * q.1 -
    boolSign p.2 * crossLevel (x p.1)) = _
  rw [crossAt]
  linear_combination (4 * δ * q.1) * boolSign_mul_self p.2

/-- At a level clear of all crossings the state is the row and the zigzag. -/
lemma mem_statePlane_of_far {P : ℝ × ℝ} (hy : ∀ p, 3 * δ / 4 ≤ |P.2 - crossAt x p|) :
    P ∈ statePlane up δ x t ↔ P.1 = zigPos P.2 ∨ ∃ i, P.1 = x i := by
  refine ⟨fun h => ?_, fun h => .inl ⟨h, fun p hp => absurd hp (not_lt.2 (hy p))⟩⟩
  rcases h with h | h
  · exact h.1
  obtain ⟨p, q, hq, rfl⟩ := mem_iUnion.1 h
  have h34 := hy p
  rw [abs_localPoint_snd hx.pos] at h34
  have hq1 : |q.1| = 3 / 4 := le_antisymm hq.2.2 (by nlinarith [hx.pos])
  rcases localArcs_boundary hq hq1 with e | e
  · refine .inl ?_
    rw [hx.zigPos_localPoint (by linarith)]
    show x p.1 + 2 * δ * (q.1 + q.2) = _
    rw [e]; ring
  · refine .inr ⟨p.1, ?_⟩
    show x p.1 + 2 * δ * (q.1 + q.2) = _
    rw [e]; ring

/-- Near a crossing the state is the other strands and the arcs of its smoothing. -/
lemma mem_statePlane_near {P : ℝ × ℝ} {p : Fin m × Bool}
    (hy : |P.2 - crossAt x p| < 3 * δ / 4) :
    P ∈ statePlane up δ x t ↔ (∃ i, i ≠ p.1 ∧ P.1 = x i) ∨
      ∃ q ∈ localArcs up t p, localPoint δ x p q = P := by
  constructor
  · rintro (h | h)
    · exact .inl (h.2 p hy)
    obtain ⟨p', q, hq, rfl⟩ := mem_iUnion.1 h
    obtain rfl : p' = p := by
      by_contra hne
      have hap : 4 * δ < |crossAt x p' - crossAt x p| := hx.levels_apart hne
      have h' := abs_localPoint_snd (x := x) hx.pos p' q
      have := abs_sub_le (crossAt x p') (localPoint δ x p' q).2 (crossAt x p)
      rw [abs_sub_comm (crossAt x p') (localPoint δ x p' q).2, h'] at this
      nlinarith [hq.2.2, hx.pos]
    exact .inr ⟨q, hq, rfl⟩
  · rintro (⟨i, hi, h⟩ | ⟨q, hq, rfl⟩)
    · refine .inl ⟨.inr ⟨i, h⟩, fun p' hp' => ⟨i, ?_, h⟩⟩
      obtain rfl : p' = p := by
        by_contra hne
        have hap : 4 * δ < |crossAt x p' - crossAt x p| := hx.levels_apart hne
        have := abs_sub_le (crossAt x p') P.2 (crossAt x p)
        rw [abs_sub_comm (crossAt x p') P.2] at this
        linarith [hx.pos]
      exact hi
    · exact .inr (mem_iUnion.2 ⟨p, q, hq, rfl⟩)

/-- **Between turns.** At a level in no slab of a turn the state consists of the strands of
`rowAt`. -/
theorem mem_statePlane_iff {P : ℝ × ℝ}
    (hy : ∀ p, |P.2 - crossAt x p| < 3 * δ / 4 → IsGraphState up t p) :
    P ∈ statePlane up δ x t ↔ ∃ k, P.1 = rowAt δ x P.2 k := by
  classical
  have hinj := (hx.strictMono_rowGraph (zigPos P.2)).injective
  by_cases hA : ∃ p, |P.2 - crossAt x p| < 3 * δ / 4
  · obtain ⟨p, hp⟩ := hA
    have hgr := hy p hp
    set s := boolSign p.2 * (P.2 - crossAt x p) / δ with hs
    have hsd : δ * s = boolSign p.2 * (P.2 - crossAt x p) := by
      rw [hs]; field_simp [hx.pos.ne']
    have habs : |s| < 3 / 4 := by
      rw [hs, abs_div, abs_mul, abs_boolSign, one_mul, abs_of_pos hx.pos, div_lt_iff₀ hx.pos]
      linarith
    have hP2 : P.2 = crossAt x p + δ * boolSign p.2 * s := by
      rw [mul_right_comm, hsd]
      linear_combination -(P.2 - crossAt x p) * boolSign_mul_self p.2
    have hg : zigPos P.2 = x p.1 + 4 * δ * s := by
      rw [hP2]; exact hx.zigPos_localPoint (q := (s, 0)) (by show |s| < 2; linarith)
    have hs4 : |4 * δ * s| ≤ 4 * δ := by
      rw [abs_mul, abs_of_pos (by linarith [hx.pos] : (0 : ℝ) < 4 * δ)]
      nlinarith [hx.pos]
    rw [hx.mem_statePlane_near hp]
    constructor
    · rintro (⟨i, hi, h⟩ | ⟨q, hq, hqP⟩)
      · rcases lt_or_gt_of_ne hi with hlt | hgt
        · refine ⟨i.castSucc, ?_⟩
          rw [h, rowAt, hg, hx.rowGraph_near hs4, dif_pos (by simpa using hlt)]
          rfl
        · have hlt : (p.1 : ℕ) < i := hgt
          refine ⟨i.succ, ?_⟩
          rw [h, rowAt, hg, hx.rowGraph_near hs4, dif_neg (by simp; omega), if_neg (by simp; omega),
            if_neg (by simp; omega)]
          congr 1
      · have hqs : q.1 = s := by
          have : crossAt x p + δ * boolSign p.2 * q.1 = crossAt x p + δ * boolSign p.2 * s := by
            rw [← hP2, ← hqP]; rfl
          exact mul_left_cancel₀ (mul_ne_zero hx.pos.ne' (by cases p.2 <;> simp [boolSign]))
            (add_left_cancel this)
        have hd := hq.1 hgr
        rw [hqs] at hd
        rcases (abs_eq (smoothingWidth_pos s).le).1 hd with e | e
        · refine ⟨p.1.succ, ?_⟩
          rw [rowAt, hg, hx.rowGraph_near hs4, dif_neg (by simp), if_neg (by simp),
            if_pos (by simp), ← hqP]
          show x p.1 + 2 * δ * (q.1 + q.2) = _
          rw [hqs, e]
        · refine ⟨p.1.castSucc, ?_⟩
          rw [rowAt, hg, hx.rowGraph_near hs4, dif_neg (by simp), if_pos (by simp), ← hqP]
          show x p.1 + 2 * δ * (q.1 + q.2) = _
          rw [hqs, e]; ring
    · rintro ⟨k, hk⟩
      rw [rowAt, hg, hx.rowGraph_near hs4] at hk
      have harc : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → P.1 = x p.1 + 2 * δ * (s + σ * smoothingWidth s) →
          ∃ q ∈ localArcs up t p, localPoint δ x p q = P := fun σ hσ h =>
        ⟨(s, σ * smoothingWidth s), ⟨fun _ => by
          rcases hσ with rfl | rfl <;> simp [abs_of_pos (smoothingWidth_pos s)],
          fun hn => absurd hgr hn, habs.le⟩, Prod.ext h.symm hP2.symm⟩
      split_ifs at hk with h₁ h₂ h₃
      · exact .inl ⟨⟨k, by omega⟩, fun e => by rw [← e] at h₁; exact lt_irrefl _ h₁, hk⟩
      · exact .inr (harc (-1) (.inr rfl) (by rw [hk]; ring))
      · exact .inr (harc 1 (.inl rfl) (by rw [hk]; ring))
      · refine .inl ⟨⟨k - 1, by omega⟩, fun e => ?_, hk⟩
        have := congrArg Fin.val e
        simp at this
        omega
  · push Not at hA
    rw [hx.mem_statePlane_of_far hA]
    have hfar := hx.zigPos_far hA
    set S : Finset ℝ := insert (zigPos P.2) (Finset.univ.image x) with hS
    have hmaps : ∀ k, rowAt δ x P.2 k ∈ S := fun k => by
      rcases hx.rowGraph_far hfar k with e | ⟨i, e⟩ <;> simp [hS, rowAt, e]
    have hnot : zigPos P.2 ∉ Finset.univ.image x := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i e
      have := hfar i
      rw [e, sub_self, abs_zero] at this
      linarith [hx.pos]
    have hcard : S.card = m + 1 := by
      rw [hS, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hx.injective,
        Finset.card_univ, Fintype.card_fin]
    have himg : Finset.univ.image (rowAt δ x P.2) = S := Finset.eq_of_subset_of_card_le
      (fun a ha => by obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha; exact hmaps k) (by
        rw [Finset.card_image_of_injective _ (show Injective (rowAt δ x P.2) from hinj), hcard,
          Finset.card_univ, Fintype.card_fin])
    rw [show (∃ k, P.1 = rowAt δ x P.2 k) ↔ P.1 ∈ S by rw [← himg]; simp [eq_comm], hS]
    simp [eq_comm]

/-- Far from the middle the strands are the row and the axis. -/
lemma rowAt_outer {y : ℝ} (hy : 1 / 8 ≤ |y|) (k : Fin (m + 1)) :
    rowAt δ x y k = (Fin.snoc x 0 : Fin (m + 1) → ℝ) k := by
  have hδ := hx.pos
  rw [rowAt, zigPos_eq_zero hy, rowGraph]
  have hneg : ∀ i, softPlus δ (x i) = 0 ∧ softPlus δ (-x i) = -x i := fun i => by
    have := hx.below i
    rw [softPlus_eq_max hδ (le_abs.2 (.inr (by linarith))),
      softPlus_eq_max hδ (le_abs.2 (.inl (by linarith)))]
    exact ⟨max_eq_right (by linarith), max_eq_left (by linarith)⟩
  simp only [sub_zero, zero_sub]
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp only [Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true, Fin.snoc_last]
    split_ifs
    · rw [(hneg _).1]; ring
    · ring
  · simp only [Fin.val_castSucc, i.2, dif_pos, Fin.snoc_castSucc, (hneg i).2, Fin.eta]
    split_ifs
    · rw [(hneg _).1]; ring
    · ring

lemma abs_fst_of_mem_statePlane {P : ℝ × ℝ} (h : P ∈ statePlane up δ x t) : |P.1| ≤ 1 / 2 := by
  have hs := hx.small
  rcases h with ⟨h | ⟨i, h⟩, -⟩ | h
  · rw [h]; exact (abs_zigPos_lt _).le
  · rw [h, abs_of_neg (hx.mem i).2]; linarith [(hx.mem i).1]
  · obtain ⟨p, q, hq, rfl⟩ := mem_iUnion.1 h
    obtain ⟨-, hsum⟩ := abs_le_of_mem_localArcs hq
    show |x p.1 + 2 * δ * (q.1 + q.2)| ≤ _
    have h1 := abs_add_le (x p.1) (2 * δ * (q.1 + q.2))
    have h2 : |2 * δ * (q.1 + q.2)| ≤ 2 * δ * 2 := by
      rw [abs_mul, abs_of_pos (by linarith [hx.pos] : (0 : ℝ) < 2 * δ)]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans hsum.le) (by linarith [hx.pos])
    rw [abs_of_neg (hx.mem p.1).2] at h1
    linarith [(hx.mem p.1).1]

end IsRow

end Canon.Skein.Encircling

end
