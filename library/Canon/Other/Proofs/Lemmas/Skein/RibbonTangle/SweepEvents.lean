import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.CouponSquare
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepEnds

/-!
# The events of a generic tangle

At an extremum two pieces of one colour and opposite directions end, at a coupon one piece at
each place, and away from these the pieces run through.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon} {δ : ℝ}

/-- The band of heights of a flat coupon. -/
lemma couponBand_eq {c : Fin G.numCoupons} {o : Space} {r h : ℝ}
    (hflat : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.coupon c p = flatCoupon o r h p) :
    couponBand G c = Icc (o 1) (o 1 + h) := by
  rw [couponBand, hflat (0, 0) ⟨le_rfl, zero_le_one⟩,
    hflat (0, 1) ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩, RibbonExamples.flatCoupon_apply,
    RibbonExamples.flatCoupon_apply]
  simp

/-- The column of a flat coupon. -/
lemma couponColumn_eq {c : Fin G.numCoupons} {o : Space} {r h : ℝ}
    (hflat : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.coupon c p = flatCoupon o r h p) :
    Icc (G.coupon c (0, 0) 0) (G.coupon c (1, 0) 0) = Icc (o 0) (o 0 + r) := by
  rw [hflat (0, 0) ⟨le_rfl, zero_le_one⟩,
    hflat (1, 0) ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩, RibbonExamples.flatCoupon_apply,
    RibbonExamples.flatCoupon_apply]
  simp

/-- The height of a place lies in the band of its coupon. -/
lemma port_height_mem (hflat : HasFlatCoupons G) (c : Fin G.numCoupons) (q : (G.label c).Port) :
    G.coupon c ((G.label c).portPoint q) 1 ∈ couponBand G c := by
  obtain ⟨o, r, h, -, hh, hf⟩ := hflat c
  rw [couponBand_eq hf, hf _ (CouponLabel.portPoint_mem _ q), RibbonExamples.flatCoupon_apply]
  rcases q with j | j <;> simp [CouponLabel.portPoint, hh.le]

namespace Piece

/-- The heights of the ends of a piece are those of the horizontal faces of the cube, stationary
heights or heights in bands of coupons. -/
lemma end_height (hG : IsBoxed G δ) (hflat : HasFlatCoupons G) (p : Piece G) {y : ℝ}
    (hy : y = p.lo ∨ y = p.hi) :
    |y| = 1 ∨ IsCriticalHeight G y ∨ ∃ c, y ∈ couponBand G c := by
  obtain ⟨u, hu, rfl⟩ := p.exists_end_eq hy
  rcases p.end_cases hu with ⟨t, ht, hc⟩ | ⟨i, b, hi, rfl⟩
  · exact .inr (.inl ⟨(p.strand, t), ht, by
      show G.curve p.strand t 1 = _
      rw [hc]; rfl⟩)
  have hh : p.height ((b : ℕ) : ℝ) = (G.edge i ((b : ℕ) : ℝ)).proj 1 := by
    rw [height, hi]; rfl
  rw [hh]
  rcases he : G.endpoint (i, b) with ⟨c, q⟩ | k
  · obtain ⟨-, -, hp, -⟩ := G.attached i b c q he
    exact .inr (.inr ⟨c, by rw [hp]; exact port_height_mem hflat c q⟩)
  · exact .inl (hG.free_mem i b ⟨k, he⟩).2.1

/-- A piece that meets an interval without events runs through it. -/
lemma spans (hG : IsBoxed G δ) (hflat : HasFlatCoupons G) (p : Piece G) {a b : ℝ} (ha : -1 ≤ a)
    (hb : b ≤ 1) (hfree : ∀ y ∈ Icc a b, ¬IsCriticalHeight G y ∧ ∀ c, y ∉ couponBand G c)
    (h1 : p.lo ≤ b) (h2 : a ≤ p.hi) : p.lo ≤ a ∧ b ≤ p.hi := by
  have hr := p.range_mem hG
  have key : ∀ y, y = p.lo ∨ y = p.hi → y ∈ Icc a b → y = 1 ∨ y = -1 := fun y hy hI => by
    rcases p.end_height hG hflat hy with h | h | ⟨c, h⟩
    exacts [eq_or_eq_neg_of_abs_eq h, absurd h (hfree y hI).1, absurd h ((hfree y hI).2 c)]
  constructor
  · by_contra hlt
    push Not at hlt
    rcases key p.lo (.inl rfl) ⟨hlt.le, h1⟩ with h | h <;> linarith [p.lo_lt_hi, hr.2]
  · by_contra hlt
    push Not at hlt
    rcases key p.hi (.inr rfl) ⟨h2, hlt.le⟩ with h | h <;> linarith [p.lo_lt_hi, hr.1]

/-- Runs through a band of heights leave out the column of its coupon. -/
lemma notMem_column (hgen : IsGenericProjection G) (p : Piece G) {c : Fin G.numCoupons}
    {y : ℝ} (hy : y ∈ Ioo p.lo p.hi) (hb : y ∈ couponBand G c) :
    p.point y 0 ∉ Icc (G.coupon c (0, 0) 0) (G.coupon c (1, 0) 0) := fun hx => by
  obtain ⟨t, ht, -, hc, -⟩ :=
    exists_paramSet G p.strand (p.mem_domain (p.param_mem (Ioo_subset_Icc_self hy)))
  have h : p.point y ∈ G.coupon c '' Icc (0 : ℝ × ℝ) 1 := by
    have := hgen.coupon_free p.strand t ht c (by rw [hc]; exact hx)
      (by rw [hc]; exact (p.point_one (Ioo_subset_Icc_self hy)).symm ▸ hb)
    rwa [hc] at this
  have hu := p.param_mem_Ioo hy
  have hpt : p.point y = G.curve p.strand (p.param y) := rfl
  rw [hpt] at h
  have hd := p.mem_domain (u := p.start) (left_mem_Icc.2 p.start_lt_stop.le)
  have hd' := p.mem_domain (u := p.stop) (right_mem_Icc.2 p.start_lt_stop.le)
  generalize p.strand = e at h hd hd'
  rcases e with i | i
  · exact G.loop_notMem_coupon i _ c h
  · exact G.edge_notMem_coupon i _ ⟨hd.1.trans_lt hu.1, hu.2.trans_le hd'.2⟩ c h

end Piece

/-- At an extremum two pieces of one colour and opposite directions end, on one side of it, and
no other piece ends at its height. -/
lemma exists_extremum_pieces (hG : IsBoxed G δ) (hflat : HasFlatCoupons G)
    (hgen : IsGenericProjection G) {a : G.Strand × ℝ} (ha : IsCriticalPoint G a) {m : ℝ}
    (hm : G.curve a.1 a.2 1 = m) :
    ∃ p q : Piece G, p ≠ q ∧ ((p.lo = m ∧ q.lo = m) ∨ (p.hi = m ∧ q.hi = m)) ∧
      p.point m = q.point m ∧ q.ending = p.ending.flip ∧
      ∀ r : Piece G, m = r.lo ∨ m = r.hi → r = p ∨ r = q := by
  obtain ⟨e, t⟩ := a
  obtain ⟨ht, hsp⟩ := ha
  dsimp only at ht hsp hm
  have hd := paramSet_subset G e ht
  have hm1 : |m| ≠ 1 := fun hm1 => by
    rcases e with i | i
    · have := (hG.loop_mem i t).2
      change |G.curve (Sum.inl i) t 1| < _ at this
      rw [hm, hm1] at this
      linarith [hG.pos]
    · exact (hG.collar i t ht (by
        show _ ≤ |G.curve (Sum.inr i) t 1|
        rw [hm, hm1]
        linarith [hG.pos])).2.1 hsp
  have hedge : ∀ i, e = Sum.inr i → 0 < t ∧ t < 1 := fun i hi => by
    subst hi
    have key : ∀ b : Fin 2, t ≠ ((b : ℕ) : ℝ) := fun b hb => by
      rcases he : G.endpoint (i, b) with ⟨c, q⟩ | k
      · obtain ⟨-, -, hp, -⟩ := G.attached i b c q he
        refine hgen.critical_notMem_band (Sum.inr i, t) c ⟨ht, hsp⟩ ?_
        show (G.edge i t).proj 1 ∈ _
        rw [hb, hp]
        exact port_height_mem hflat c q
      · refine hm1 (hm ▸ ?_)
        show |(G.edge i t).proj 1| = 1
        rw [hb]
        exact (hG.free_mem i b ⟨k, he⟩).2.1
    exact ⟨ht.1.lt_of_ne fun h => key 0 (by simpa using h.symm),
      ht.2.lt_of_ne fun h => key 1 (by simpa using h)⟩
  have hcut : IsCut G e t := ⟨hd, .inl hsp⟩
  obtain ⟨b, hbc, htb, hnb⟩ := exists_next_cut hgen.finite_critical e hd fun i hi => (hedge i hi).2
  let q : Piece G := ⟨e, t, b, ht, htb, hcut, hbc, hnb⟩
  obtain ⟨a', hac, hat, hna⟩ :=
    exists_prev_cut hgen.finite_critical e hd fun i hi => (hedge i hi).1
  obtain ⟨p, hpe, hpc, hps⟩ : ∃ p : Piece G, p.strand = e ∧
      (G.curve e p.stop = G.curve e t ∧
        ∀ u, speed G e (p.stop - u) = speed G e (t - u)) ∧ p.stop - p.start = t - a' := by
    rcases e with i | i
    · refine ⟨⟨Sum.inl i, a' + ((-⌊a'⌋ : ℤ) : ℝ), t + ((-⌊a'⌋ : ℤ) : ℝ), ⟨?_, ?_⟩,
        by linarith, hac.add_int _, hcut.add_int _, fun u hu hc => ?_⟩, rfl,
        ⟨curve_add_int G i t _, fun u => ?_⟩, ?_⟩
      · push_cast
        linarith [Int.floor_le a']
      · push_cast
        linarith [Int.lt_floor_add_one a']
      · refine hna (u + (⌊a'⌋ : ℝ)) ⟨?_, ?_⟩ (hc.add_int _) <;> push_cast at hu <;>
          linarith [hu.1, hu.2]
      · rw [show t + ((-⌊a'⌋ : ℤ) : ℝ) - u = t - u + ((-⌊a'⌋ : ℤ) : ℝ) by ring, speed_add_int]
      · dsimp only
        ring
    · exact ⟨⟨Sum.inr i, a', t, hac.1, hat, hac, hcut, hna⟩, rfl, ⟨rfl, fun _ => rfl⟩, rfl⟩
  obtain ⟨ε, hε, hext⟩ := hgen.extremum (e, t) ⟨ht, hsp⟩
  set u : ℝ := min ε (min (b - t) (t - a')) / 2 with hu
  have hmin : 0 < min ε (min (b - t) (t - a')) := lt_min hε (lt_min (by linarith) (by linarith))
  have hle1 := min_le_left ε (min (b - t) (t - a'))
  have hle2 := (min_le_right ε (min (b - t) (t - a'))).trans (min_le_left _ _)
  have hle3 := (min_le_right ε (min (b - t) (t - a'))).trans (min_le_right _ _)
  have hext' := hext u ⟨by linarith, by linarith⟩
  dsimp only at hext'
  have sq : bif q.rises then 0 < speed G e (t + u) 1 else speed G e (t + u) 1 < 0 :=
    q.sign_speed (u := t + u) ⟨show t < t + u by linarith, show t + u < b by linarith⟩
  have sp := p.sign_speed (u := p.stop - u) ⟨by linarith, by linarith⟩
  rw [hpe, hpc.2] at sp
  have hne : p.rises = !q.rises := by
    cases hp : p.rises <;> cases hq : q.rises <;> simp only [hp, hq, cond_true, cond_false] at sp sq
    · nlinarith [mul_pos (neg_pos.2 sp) (neg_pos.2 sq)]
    · rfl
    · rfl
    · nlinarith [mul_pos sp sq]
  have hpq : p ≠ q := fun h => by
    rw [h] at hne
    simp at hne
  have hpt : p.height p.stop = m := by
    show G.curve p.strand p.stop 1 = m
    rw [hpe, hpc.1, hm]
  have hqt : q.height q.start = m := hm
  have hside : (p.lo = m ∧ q.lo = m) ∨ (p.hi = m ∧ q.hi = m) := by
    cases hq : q.rises
    · rw [hq] at hne
      exact .inr ⟨by rw [← (p.height_ends.1 hne).2, hpt], by rw [← (q.height_ends.2 hq).1, hqt]⟩
    · rw [hq] at hne
      exact .inl ⟨by rw [← (p.height_ends.2 hne).2, hpt], by rw [← (q.height_ends.1 hq).1, hqt]⟩
  refine ⟨p, q, hpq, hside, ?_, ?_, fun r hr => ?_⟩
  · have h1 : p.param m = p.stop :=
      hpt ▸ p.param_height (right_mem_Icc.2 p.start_lt_stop.le)
    have h2 : q.param m = q.start :=
      hqt ▸ q.param_height (left_mem_Icc.2 q.start_lt_stop.le)
    rw [Piece.point, Piece.point, h1, h2, hpe]
    exact hpc.1
  · refine Prod.ext ?_ ?_
    · show G.strandColour e = G.strandColour p.strand
      rw [hpe]
    · show q.rises = !p.rises
      rw [hne, Bool.not_not]
  obtain ⟨v, hv, hvm⟩ := r.exists_end_eq hr
  rcases r.end_cases hv with ⟨t', ht', hc'⟩ | ⟨i, b', hi, rfl⟩
  · have heq : ((r.strand, t') : G.Strand × ℝ) = (e, t) := by
      by_contra hne'
      refine hgen.critical_ne _ _ ht' ⟨ht, hsp⟩ hne' ?_
      show G.curve r.strand t' 1 = _
      rw [hc', hm]
      exact hvm
    obtain ⟨hre, rfl⟩ := Prod.mk.inj heq
    rw [hre] at hc'
    rcases hv with rfl | rfl
    · refine .inr (Piece.eq_of_start ?_)
      rw [hre]
      exact hc'.symm
    · refine .inl (Piece.eq_of_stop ?_)
      rw [hre, hpe, hpc.1]
      exact hc'.symm
  · exfalso
    have hh : (G.edge i ((b' : ℕ) : ℝ)).proj 1 = m := by
      rw [← hvm, Piece.height, hi]; rfl
    rcases he : G.endpoint (i, b') with ⟨c, j⟩ | k
    · obtain ⟨-, -, hp, -⟩ := G.attached i b' c j he
      refine hgen.critical_notMem_band (e, t) c ⟨ht, hsp⟩ ?_
      show G.curve e t 1 ∈ _
      rw [hm, ← hh, hp]
      exact port_height_mem hflat c j
    · exact hm1 (hh ▸ (hG.free_mem i b' ⟨k, he⟩).2.1)

/-- At a coupon one piece ends at each place, with its colour and direction, below at the bottom
side and above at the top side, and no other piece ends in its band. -/
lemma exists_port_pieces (hG : IsBoxed G δ) (hflat : HasFlatCoupons G)
    (hgen : IsGenericProjection G) (c : Fin G.numCoupons) {o : Space} {r h : ℝ} (hr : 0 < r)
    (hh : 0 < h) (hf : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.coupon c p = flatCoupon o r h p) :
    ∃ P : (G.label c).Port → Piece G, Function.Injective P ∧
      (∀ j, (P j).ending = (G.label c).portEnd j) ∧
      (∀ j, (P (.inl j)).hi = o 1 ∧ (P (.inl j)).point (o 1) =
        flatCoupon o r h ((G.label c).portPoint (.inl j))) ∧
      (∀ j, (P (.inr j)).lo = o 1 + h ∧ (P (.inr j)).point (o 1 + h) =
        flatCoupon o r h ((G.label c).portPoint (.inr j))) ∧
      ∀ (p : Piece G) (y : ℝ), y = p.lo ∨ y = p.hi → y ∈ couponBand G c → ∃ j, P j = p := by
  have key : ∀ j : (G.label c).Port, ∃ p : Piece G,
      p.ending = (G.label c).portEnd j ∧ (∃ i b, G.endpoint (i, b) = Sum.inl ⟨c, j⟩ ∧
        p.strand = Sum.inr i ∧ ((b = 0 ∧ p.start = 0) ∨ (b = 1 ∧ p.stop = 1))) ∧
      (bif decide (((G.label c).portPoint j).2 = 0) then p.hi = o 1 ∧
        p.point (o 1) = flatCoupon o r h ((G.label c).portPoint j)
      else p.lo = o 1 + h ∧ p.point (o 1 + h) = flatCoupon o r h ((G.label c).portPoint j)) := by
    intro j
    obtain ⟨⟨i, b⟩, he⟩ := G.endpoint.surjective (Sum.inl ⟨c, j⟩)
    obtain ⟨hcol, harr, hpt, α, -, hα, -, hv, -⟩ := G.attached i b c j he
    have hb01 : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    obtain ⟨p, hpe, hpb⟩ : ∃ p : Piece G, p.strand = Sum.inr i ∧
        ((b = 0 ∧ p.start = 0) ∨ (b = 1 ∧ p.stop = 1)) := by
      fin_cases b
      · obtain ⟨s, hs, h0s, hn⟩ := exists_next_cut hgen.finite_critical (Sum.inr i)
          (show (0 : ℝ) ∈ G.domain (Sum.inr i) from ⟨le_rfl, zero_le_one⟩) fun _ _ => zero_lt_one
        exact ⟨⟨Sum.inr i, 0, s, ⟨le_rfl, zero_le_one⟩, h0s,
          ⟨⟨le_rfl, zero_le_one⟩, .inr ⟨i, rfl, .inl rfl⟩⟩, hs, hn⟩, rfl, .inl ⟨rfl, rfl⟩⟩
      · obtain ⟨s, hs, hs1, hn⟩ := exists_prev_cut hgen.finite_critical (Sum.inr i)
          (show (1 : ℝ) ∈ G.domain (Sum.inr i) from ⟨zero_le_one, le_rfl⟩) fun _ _ => zero_lt_one
        exact ⟨⟨Sum.inr i, s, 1, hs.1, hs1, hs,
          ⟨⟨zero_le_one, le_rfl⟩, .inr ⟨i, rfl, .inr rfl⟩⟩, hn⟩, rfl, .inr ⟨rfl, rfl⟩⟩
    have hu : ((b : ℕ) : ℝ) ∈ Icc p.start p.stop := by
      rcases hpb with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> simp [← e, p.start_lt_stop.le]
    have hsp : speed G (Sum.inr i) ((b : ℕ) : ℝ) 1 = α * h := by
      have e : (speed G (Sum.inr i) ((b : ℕ) : ℝ) : Space) =
          α • ((r * 0) • EuclideanSpace.single 0 1 + (h * 1) • EuclideanSpace.single 1 1) :=
        hv.trans (congrArg (α • ·) (differential_coupon_of_flat hf (CouponLabel.portPoint_mem _ j)
          (0, 1)))
      rw [e]
      simp
    have hα0 : α ≠ 0 := by
      rintro rfl
      simp at hα
    have hs := p.sign_speed_of_ne_zero hu (by rw [hpe, hsp]; exact mul_ne_zero hα0 hh.ne')
    rw [hpe, hsp] at hs
    have hrise : p.rises = ((G.label c).portEnd j).2 := by
      cases hp : p.rises <;> cases hj : ((G.label c).portEnd j).2 <;>
        simp only [hp, hj, cond_true, cond_false, if_true, if_false, Bool.false_eq_true] at hs hα ⊢
      · nlinarith
      · nlinarith
    have hend : p.ending = (G.label c).portEnd j :=
      Prod.ext (by show G.strandColour p.strand = _; rw [hpe]; exact hcol) hrise
    have hhgt : p.height ((b : ℕ) : ℝ) = o 1 + h * ((G.label c).portPoint j).2 := by
      show G.curve p.strand _ 1 = _
      rw [hpe]
      show (G.edge i _).proj 1 = _
      rw [hpt, hf _ (CouponLabel.portPoint_mem _ j), RibbonExamples.flatCoupon_apply]
      simp
    have hpoint : p.point (p.height ((b : ℕ) : ℝ)) =
        flatCoupon o r h ((G.label c).portPoint j) := by
      rw [Piece.point, p.param_height hu, hpe]
      show (G.edge i _).proj = _
      rw [hpt, hf _ (CouponLabel.portPoint_mem _ j)]
    refine ⟨p, hend, ⟨i, b, he, hpe, hpb⟩, ?_⟩
    rcases j with j | j
    · simp only [CouponLabel.portPoint, Sum.elim_inl, decide_true, cond_true, mul_zero,
        add_zero] at hhgt hpoint ⊢
      rw [hhgt] at hpoint
      refine ⟨?_, hpoint⟩
      rcases hpb with ⟨rfl, e⟩ | ⟨rfl, e⟩
      · have : p.rises = false := by
          rw [hrise]; simpa [CouponLabel.arrives, CouponLabel.portEnd] using harr.symm
        rw [← (p.height_ends.2 this).1, e]
        simpa using hhgt
      · have : p.rises = true := by
          rw [hrise]; simpa [CouponLabel.arrives, CouponLabel.portEnd] using harr.symm
        rw [← (p.height_ends.1 this).2, e]
        simpa using hhgt
    · simp only [CouponLabel.portPoint, Sum.elim_inr, one_ne_zero, decide_false, cond_false,
        mul_one] at hhgt hpoint ⊢
      rw [hhgt] at hpoint
      refine ⟨?_, hpoint⟩
      rcases hpb with ⟨rfl, e⟩ | ⟨rfl, e⟩
      · have : p.rises = true := by
          rw [hrise]; simpa [CouponLabel.arrives, CouponLabel.portEnd] using harr.symm
        rw [← (p.height_ends.1 this).1, e]
        simpa using hhgt
      · have : p.rises = false := by
          rw [hrise]; simpa [CouponLabel.arrives, CouponLabel.portEnd] using harr.symm
        rw [← (p.height_ends.2 this).2, e]
        simpa using hhgt
  choose P hend hedge hpos using key
  refine ⟨P, fun j j' hjj => ?_, hend, fun j => ?_, fun j => ?_, fun p y hy hyb => ?_⟩
  · have hj := hpos j
    have hj' := hpos j'
    rw [← hjj] at hj'
    have hlt := (P j).lo_lt_hi
    rcases j with j | j <;> rcases j' with j' | j' <;>
      simp only [CouponLabel.portPoint, Sum.elim_inl, Sum.elim_inr, one_ne_zero, decide_true,
        decide_false, cond_true, cond_false] at hj hj'
    · have e := congrArg (· 0) (hj.2.symm.trans hj'.2)
      simp [RibbonExamples.flatCoupon_apply, hr.ne'] at e
      rw [div_left_inj' (by positivity), add_left_inj, Nat.cast_inj, Fin.val_inj] at e
      rw [e]
    · linarith [hj.1, hj'.1]
    · linarith [hj.1, hj'.1]
    · have e := congrArg (· 0) (hj.2.symm.trans hj'.2)
      simp [RibbonExamples.flatCoupon_apply, hr.ne'] at e
      rw [div_left_inj' (by positivity), add_left_inj, Nat.cast_inj, Fin.val_inj] at e
      rw [e]
  · simpa [CouponLabel.portPoint] using hpos (.inl j)
  · simpa [CouponLabel.portPoint] using hpos (.inr j)
  obtain ⟨v, hv, hvy⟩ := p.exists_end_eq hy
  have hnb : |y| ≠ 1 := by
    intro hy1
    have h0 := (abs_lt.1 (hG.coupon_mem c (0, 0) ⟨le_rfl, zero_le_one⟩).2).1
    have h1 := (abs_lt.1 (hG.coupon_mem c (0, 1)
      ⟨⟨le_rfl, zero_le_one⟩, zero_le_one, le_rfl⟩).2).2
    linarith [hG.pos, abs_lt.2 (show -1 < y ∧ y < 1 from
      ⟨by linarith [hyb.1, hG.pos], by linarith [hyb.2, hG.pos]⟩)]
  rcases p.end_cases hv with ⟨t, ht, hc⟩ | ⟨i, b, hi, hvb⟩
  · refine absurd ?_ (hgen.critical_notMem_band _ c ht)
    show G.curve p.strand t 1 ∈ _
    rw [hc]
    rw [← hvy] at hyb
    exact hyb
  have hh' : (G.edge i ((b : ℕ) : ℝ)).proj 1 = y := by
    rw [← hvy, hvb, Piece.height, hi]; rfl
  rcases he : G.endpoint (i, b) with ⟨c', j⟩ | k
  · obtain ⟨-, -, hp, -⟩ := G.attached i b c' j he
    obtain rfl : c' = c := by
      by_contra hne
      refine Set.disjoint_left.1 (hgen.band_disjoint hne) ?_ hyb
      rw [← hh', hp]
      exact port_height_mem hflat c' j
    obtain ⟨i', b', he', hpe, hpb⟩ := hedge j
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (G.endpoint.injective (he'.trans he.symm))
    refine ⟨j, ?_⟩
    rcases hpb with ⟨hb, e⟩ | ⟨hb, e⟩ <;>
      rcases p.end_eq hi hv hvb with ⟨hb', e'⟩ | ⟨hb', e'⟩
    · exact Piece.eq_of_start (by rw [hpe, hi, e, e'])
    · simp [hb] at hb'
    · simp [hb] at hb'
    · exact Piece.eq_of_stop (by rw [hpe, hi, e, e'])
  · exact absurd (hh' ▸ (hG.free_mem i b ⟨k, he⟩).2.1) hnb

end Canon.Skein.RibbonTangle

end
