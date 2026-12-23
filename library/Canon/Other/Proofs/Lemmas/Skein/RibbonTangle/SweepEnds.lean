import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepPieces

/-!
# The ends of the monotone pieces

The pieces lie in the cube, their ends are stationary points of the height, free ends on the
horizontal faces or ports of coupons, and two pieces meet only at a stationary point.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon}

/-- A height at which a strand is stationary. -/
def IsCriticalHeight (G : Tangle κ Coupon) (y : ℝ) : Prop :=
  ∃ a, IsCriticalPoint G a ∧ G.curve a.1 a.2 1 = y

/-- A height at which the projection of the strands has a double point. -/
def IsDoubleHeight (G : Tangle κ Coupon) (y : ℝ) : Prop :=
  ∃ a b, IsDoublePoint G a b ∧ G.curve a.1 a.2 1 = y

/-- A point of the strands is in the cube, or is a free end on its bottom or top face. -/
lemma IsBoxed.curve_mem {δ : ℝ} (hG : IsBoxed G δ) (e : G.Strand) {t : ℝ} (ht : t ∈ G.domain e) :
    |G.curve e t 0| < 1 ∧ -1 ≤ G.curve e t 1 ∧ G.curve e t 1 ≤ 1 ∧ |G.curve e t 2| < 1 := by
  have box : ∀ z : Space, z ∈ modelBox →
      |z 0| < 1 ∧ -1 ≤ z 1 ∧ z 1 ≤ 1 ∧ |z 2| < 1 := fun z hz =>
    ⟨hz 0, (abs_lt.1 (hz 1)).1.le, (abs_lt.1 (hz 1)).2.le, hz 2⟩
  rcases e with i | i
  · exact box _ (hG.loop_mem i t).1
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    rcases h : G.endpoint (i, 0) with ⟨c, q⟩ | k
    · obtain ⟨-, -, hp, -⟩ := G.attached i 0 c q h
      refine box _ ?_
      simp only [Fin.val_zero, Nat.cast_zero] at hp
      show (G.edge i 0).proj ∈ _
      rw [hp]
      exact (hG.coupon_mem c _ (CouponLabel.portPoint_mem (G.label c) q)).1
    · obtain ⟨hx, hy, hz⟩ := hG.free_mem i 0 ⟨k, h⟩
      simp only [Fin.val_zero, Nat.cast_zero] at hx hy hz
      show |(G.edge i 0).proj 0| < 1 ∧ _ ≤ (G.edge i 0).proj 1 ∧
        (G.edge i 0).proj 1 ≤ 1 ∧ |(G.edge i 0).proj 2| < 1
      rw [hz, abs_zero]
      exact ⟨hx, (abs_le.1 hy.le).1, (abs_le.1 hy.le).2, one_pos⟩
  rcases ht.2.eq_or_lt with h1 | h1
  · subst h1
    rcases h : G.endpoint (i, 1) with ⟨c, q⟩ | k
    · obtain ⟨-, -, hp, -⟩ := G.attached i 1 c q h
      refine box _ ?_
      simp only [Fin.val_one, Nat.cast_one] at hp
      show (G.edge i 1).proj ∈ _
      rw [hp]
      exact (hG.coupon_mem c _ (CouponLabel.portPoint_mem (G.label c) q)).1
    · obtain ⟨hx, hy, hz⟩ := hG.free_mem i 1 ⟨k, h⟩
      simp only [Fin.val_one, Nat.cast_one] at hx hy hz
      show |(G.edge i 1).proj 0| < 1 ∧ _ ≤ (G.edge i 1).proj 1 ∧
        (G.edge i 1).proj 1 ≤ 1 ∧ |(G.edge i 1).proj 2| < 1
      rw [hz, abs_zero]
      exact ⟨hx, (abs_le.1 hy.le).1, (abs_le.1 hy.le).2, one_pos⟩
  · exact box _ (hG.edge_mem i t ⟨h0, h1⟩)

namespace Piece

variable (p : Piece G)

/-- A piece lies between the bottom and the top face. -/
lemma range_mem {δ : ℝ} (hG : IsBoxed G δ) : -1 ≤ p.lo ∧ p.hi ≤ 1 :=
  have h := fun u hu => hG.curve_mem p.strand (p.mem_domain (u := u) hu)
  ⟨le_min (h _ (left_mem_Icc.2 p.start_lt_stop.le)).2.1
    (h _ (right_mem_Icc.2 p.start_lt_stop.le)).2.1,
  max_le (h _ (left_mem_Icc.2 p.start_lt_stop.le)).2.2.1
    (h _ (right_mem_Icc.2 p.start_lt_stop.le)).2.2.1⟩

/-- Where the speed does not vanish it has the sign of the piece. -/
lemma sign_speed_of_ne_zero {u : ℝ} (hu : u ∈ Icc p.start p.stop)
    (h : speed G p.strand u 1 ≠ 0) :
    bif p.rises then 0 < speed G p.strand u 1 else speed G p.strand u 1 < 0 := by
  have hd : derivWithin p.height (Icc p.start p.stop) u = speed G p.strand u 1 :=
    ((hasDerivWithinAt_coord G p.strand 1 (p.mem_domain hu)).mono
      fun _ => p.mem_domain).derivWithin (uniqueDiffOn_Icc p.start_lt_stop u hu)
  have hs := left_mem_Icc.2 p.start_lt_stop.le
  have he := right_mem_Icc.2 p.start_lt_stop.le
  rcases p.monotone_cases with ⟨hm, -⟩ | ⟨hm, -⟩
  · have h1 : p.rises = true := by simpa [rises] using hm hs he p.start_lt_stop
    rw [h1]
    exact lt_of_le_of_ne (hd ▸ hm.monotoneOn.derivWithin_nonneg) (Ne.symm h)
  · have h1 : p.rises = false := by simpa [rises] using (hm hs he p.start_lt_stop).le
    rw [h1]
    exact lt_of_le_of_ne (hd ▸ hm.antitoneOn.derivWithin_nonpos) h

/-- An upward piece starts at its lowest height, a downward one at its highest. -/
lemma height_ends : (p.rises = true → p.height p.start = p.lo ∧ p.height p.stop = p.hi) ∧
    (p.rises = false → p.height p.start = p.hi ∧ p.height p.stop = p.lo) := by
  constructor <;> intro h <;> simp only [rises, decide_eq_true_eq, decide_eq_false_iff_not] at h
  · exact ⟨(min_eq_left h.le).symm, (max_eq_right h.le).symm⟩
  · exact ⟨(max_eq_left (not_lt.1 h)).symm, (min_eq_right (not_lt.1 h)).symm⟩

/-- The lowest and the highest height of a piece are those of its two ends. -/
lemma exists_end_eq {y : ℝ} (hy : y = p.lo ∨ y = p.hi) :
    ∃ u, (u = p.start ∨ u = p.stop) ∧ p.height u = y := by
  rcases hy with rfl | rfl
  · rcases min_choice (p.height p.start) (p.height p.stop) with h | h
    exacts [⟨_, .inl rfl, h.symm⟩, ⟨_, .inr rfl, h.symm⟩]
  · rcases max_choice (p.height p.start) (p.height p.stop) with h | h
    exacts [⟨_, .inl rfl, h.symm⟩, ⟨_, .inr rfl, h.symm⟩]

/-- An end of a piece is a standard stationary point or an end of an arc. -/
lemma end_cases {u : ℝ} (hu : u = p.start ∨ u = p.stop) :
    (∃ t, IsCriticalPoint G (p.strand, t) ∧ G.curve p.strand t = G.curve p.strand u) ∨
      ∃ i b, p.strand = Sum.inr i ∧ u = ((b : Fin 2) : ℕ) := by
  obtain ⟨hd, hs | ⟨i, hi, hb⟩⟩ : IsCut G p.strand u := by
    rcases hu with rfl | rfl
    exacts [p.isCut_start, p.isCut_stop]
  · obtain ⟨t, ht, -, hc, hsp, -⟩ := exists_paramSet G p.strand hd
    exact .inl ⟨t, ⟨ht, by show speed G p.strand t 1 = 0; rw [hsp]; exact hs⟩, hc⟩
  · rcases hb with rfl | rfl
    exacts [.inr ⟨i, 0, hi, by simp⟩, .inr ⟨i, 1, hi, by simp⟩]

/-- A piece with an end at the end `b` of an arc starts there if `b = 0` and stops there
otherwise. -/
lemma end_eq {i : Fin G.numEdges} {b : Fin 2} (hp : p.strand = Sum.inr i) {u : ℝ}
    (hu : u = p.start ∨ u = p.stop) (hb : u = ((b : ℕ) : ℝ)) :
    (b = 0 ∧ p.start = 0) ∨ (b = 1 ∧ p.stop = 1) := by
  have hdom : ∀ v, v = p.start ∨ v = p.stop → v ∈ Icc (0 : ℝ) 1 := fun v hv => by
    have h := p.mem_domain (u := v) (by
      rcases hv with rfl | rfl
      exacts [left_mem_Icc.2 p.start_lt_stop.le, right_mem_Icc.2 p.start_lt_stop.le])
    rw [hp] at h
    exact h
  have hlt := p.start_lt_stop
  have h1 := hdom _ (.inl rfl)
  have h2 := hdom _ (.inr rfl)
  fin_cases b <;> simp at hb ⊢ <;> rcases hu with rfl | rfl <;>
    first | exact hb | (exfalso; linarith [h1.1, h1.2, h2.1, h2.2])

/-- Two pieces that start at one point are equal. -/
lemma eq_of_start {p q : Piece G} (h : G.curve p.strand p.start = G.curve q.strand q.start) :
    p = q := by
  obtain ⟨he, hs⟩ := curve_injOn G p.start_mem q.start_mem h
  obtain ⟨e, a, b, ha, hab, hca, hcb, hn⟩ := p
  obtain ⟨e', a', b', ha', hab', hca', hcb', hn'⟩ := q
  dsimp only at *
  subst he hs
  obtain rfl : b = b' := le_antisymm (le_of_not_gt fun hlt => hn b' ⟨hab', hlt⟩ hcb')
    (le_of_not_gt fun hlt => hn' b ⟨hab, hlt⟩ hcb)
  rfl

/-- Two pieces that stop at one point are equal. -/
lemma eq_of_stop {p q : Piece G} (h : G.curve p.strand p.stop = G.curve q.strand q.stop) :
    p = q := by
  have hp := p.mem_domain (right_mem_Icc.2 p.start_lt_stop.le)
  have hq := q.mem_domain (right_mem_Icc.2 q.start_lt_stop.le)
  obtain ⟨t, ht, -, hc, -, k, hk⟩ := exists_paramSet G p.strand hp
  obtain ⟨t', ht', -, hc', -, k', hk'⟩ := exists_paramSet G q.strand hq
  obtain ⟨he, htt⟩ := curve_injOn G ht ht' (by rw [hc, hc', h])
  set ε : ℝ := min (p.stop - p.start) (q.stop - q.start) / 2 with hε
  have hpos : 0 < ε := by
    have := lt_min (sub_pos.2 p.start_lt_stop) (sub_pos.2 q.start_lt_stop)
    linarith
  have h1 := min_le_left (p.stop - p.start) (q.stop - q.start)
  have h2 := min_le_right (p.stop - p.start) (q.stop - q.start)
  refine eq_of_curve_eq (u := p.stop - ε) (u' := q.stop - ε) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ?_
  obtain ⟨e, a, b, ha, hab, hca, hcb, hn⟩ := p
  obtain ⟨e', a', b', ha', hab', hca', hcb', hn'⟩ := q
  dsimp only at *
  subst he
  rcases e with i | i
  · rw [show b' - ε = b - ε + ((k - k' : ℤ) : ℝ) by push_cast; linarith, curve_add_int]
  · rw [show b' = b from (congrArg Prod.snd
      (G.injOn_edge (x₁ := (i, b)) (x₂ := (i, b')) hp hq h)).symm]

/-- Two pieces meet only at a stationary point, where both end. -/
lemma point_eq_imp {p q : Piece G} (hne : p ≠ q) {y : ℝ} (hp : y ∈ Icc p.lo p.hi)
    (hq : y ∈ Icc q.lo q.hi) (h : p.point y = q.point y) :
    IsCriticalHeight G y ∧ (y = p.lo ∨ y = p.hi) := by
  have hu : p.param y = p.start ∨ p.param y = p.stop := by
    by_contra hno
    push Not at hno
    have hm := p.param_mem hp
    exact hne (eq_of_curve_eq ⟨lt_of_le_of_ne hm.1 (Ne.symm hno.1), lt_of_le_of_ne hm.2 hno.2⟩
      (q.param_mem hq) h)
  have hu' : q.param y = q.start ∨ q.param y = q.stop := by
    by_contra hno
    push Not at hno
    have hm := q.param_mem hq
    exact hne.symm (eq_of_curve_eq
      ⟨lt_of_le_of_ne hm.1 (Ne.symm hno.1), lt_of_le_of_ne hm.2 hno.2⟩ (p.param_mem hp) h.symm)
  refine ⟨?_, ?_⟩
  · rcases p.end_cases hu with ⟨t, hcrit, hc⟩ | ⟨i, b, hi, hb⟩
    · exact ⟨(p.strand, t), hcrit, by
        show G.curve p.strand t 1 = y
        rw [hc]; exact p.height_param hp⟩
    exfalso
    obtain ⟨t', ht', -, hc', -⟩ :=
      exists_paramSet G q.strand (q.mem_domain (q.param_mem hq))
    have hbp : p.param y ∈ paramSet G p.strand := by
      rw [hi, hb]
      fin_cases b <;> simp [paramSet]
    obtain ⟨he, htt⟩ := curve_injOn G hbp ht' (by rw [hc']; exact h)
    have hq' : q.strand = Sum.inr i := by rw [← he, hi]
    have hqb : q.param y = ((b : ℕ) : ℝ) := by
      have hd := q.mem_domain (q.param_mem hq)
      rw [hq'] at hd
      have h' := h
      simp only [point, hi, hq'] at h'
      rw [hb] at h'
      have hb01 : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
      exact (congrArg Prod.snd
        (G.injOn_edge (x₁ := (i, ((b : ℕ) : ℝ))) (x₂ := (i, q.param y)) hb01 hd h')).symm
    rcases p.end_eq hi hu hb with ⟨hb0, hp0⟩ | ⟨hb1, hp1⟩ <;>
      rcases q.end_eq hq' hu' hqb with ⟨hb0', hq0⟩ | ⟨hb1', hq1⟩
    · exact hne (eq_of_start (by rw [hp0, hq0, hi, hq']))
    · simp [hb0] at hb1'
    · simp [hb1] at hb0'
    · exact hne (eq_of_stop (by rw [hp1, hq1, hi, hq']))
  · rw [← p.height_param hp]
    rcases hu with e | e <;> rw [e] <;> cases hr : p.rises
    · exact .inr (p.height_ends.2 hr).1
    · exact .inl (p.height_ends.1 hr).1
    · exact .inl (p.height_ends.2 hr).2
    · exact .inr (p.height_ends.1 hr).2

/-- Over a height two pieces of which none ends there have different points of the plane unless
the projection has a double point there. -/
lemma proj_ne {p q : Piece G} (hne : p ≠ q) {y : ℝ} (hp : y ∈ Icc p.lo p.hi)
    (hq : y ∈ Icc q.lo q.hi) (hc : ¬IsCriticalHeight G y) (hd : ¬IsDoubleHeight G y) :
    p.point y 0 ≠ q.point y 0 := fun h => by
  obtain ⟨t, ht, -, hct, -⟩ := exists_paramSet G p.strand (p.mem_domain (p.param_mem hp))
  obtain ⟨t', ht', -, hct', -⟩ := exists_paramSet G q.strand (q.mem_domain (q.param_mem hq))
  refine hd ⟨(p.strand, t), (q.strand, t'), ⟨ht, ht', fun hab => ?_, ?_, ?_⟩, ?_⟩
  · simp only [Prod.mk.injEq] at hab
    refine hc (point_eq_imp hne hp hq ?_).1
    rw [point, point, ← hct, ← hct', hab.1, hab.2]
  · rw [hct, hct']; exact h
  · rw [hct, hct']
    exact (p.height_param hp).trans (q.height_param hq).symm
  · show G.curve p.strand t 1 = y
    rw [hct]
    exact p.height_param hp

end Piece

end Canon.Skein.RibbonTangle

end
