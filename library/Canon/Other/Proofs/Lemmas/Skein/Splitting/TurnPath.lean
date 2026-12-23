import Canon.Other.Proofs.Lemmas.Skein.Splitting.HalfSlot
import Canon.Other.Proofs.Lemmas.Skein.Splitting.SlotPairExchange
import Canon.Other.Proofs.Lemmas.Skein.Splitting.SlotPairMove

/-!
# Two strands that turn about each other in a slot

Two strands symmetric about the middle of a slot are given by the path of one of them. When the
path keeps on one side of the line through its end at the far side, it moves to a path that runs
beside the edge as two strands in the right or the other order and then straight to that end. So
strands that turn in two slots exchange like strands in the two orders.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Canon.Skein.Splitting

open Bigon (StripCurve coordSet graphCurve IsStripTangle lateRamp pairChordHeight edgeChords
  risingChords)
open Real (smoothTransition)

/-- The strand with the path `(Y, H)` about the middle of a slot and its reflection. -/
def pairStrands (Y H : ℝ → ℝ) : Fin 2 → StripCurve := fun i =>
  graphCurve (![Y, fun t => -Y t] i) (![fun t => 1 / 2 + H t, fun t => 1 / 2 - H t] i)

variable {Y H Y' H' : ℝ → ℝ}

/-- A linear combination of two pairs is the pair of the combined paths. -/
lemma mix_pairStrands (p : ℝ) (i : Fin 2) :
    StripCurve.mix p (pairStrands Y H i) (pairStrands Y' H' i) =
      pairStrands (fun t => (1 - p) * Y t + p * Y' t) (fun t => (1 - p) * H t + p * H' t) i := by
  fin_cases i <;> simp [pairStrands, graphCurve, StripCurve.mix] <;> and_intros <;> funext t <;>
    (try simp only [id_eq]) <;> ring

/-- A pair that never meets, with ends of different middle heights on the edge, lies in a slot. -/
lemma isSlotPart_pairStrands (hY : ContDiff ℝ ∞ Y) (hH : ContDiff ℝ ∞ H)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |H t| < 1 / 2) (hne : ∀ t ∈ Icc (0 : ℝ) 1, Y t ≠ 0 ∨ H t ≠ 0)
    (h0 : H 0 ≠ 0) (h04 : |H 0| < 1 / 4) (h1 : H 1 ≠ 0) :
    IsSlotPart (fun i : Fin 0 => i.elim0) (pairStrands Y H) := by
  have harc : ∀ i, (pairStrands Y H i).IsArc := fun i =>
    { smooth := ⟨contDiff_id, by fin_cases i <;> simp [pairStrands, graphCurve] <;> fun_prop,
        by fin_cases i <;> simp [pairStrands, graphCurve] <;> fun_prop⟩
      ends := fun b => by cases b <;> simp [pairStrands, graphCurve, endTime]
      interior := fun t ht => ht
      height := fun t ht => by
        obtain ⟨a, b⟩ := abs_lt.1 (hb t ht)
        fin_cases i <;> simp [pairStrands, graphCurve] <;> constructor <;> linarith
      transverse := fun b => by simp [pairStrands, graphCurve]
      regular := fun _ _ => .inl (by simp [pairStrands, graphCurve])
      injective := fun _ _ _ _ e => congrArg Prod.fst e
      ends_ne := fun e => by simp [pairStrands, graphCurve, endTime] at e }
  have hdis : StripCurve.AreDisjoint (pairStrands Y H 0) (pairStrands Y H 1) :=
    { coord_ne := fun s hs t _ e => by
        simp only [pairStrands, StripCurve.coord, graphCurve, Prod.mk.injEq, id_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one] at e
        obtain ⟨rfl, e2, e3⟩ := e
        rcases hne s hs with h | h
        exacts [h (by linarith), h (by linarith)]
      ends_ne := fun a b e => by
        cases a <;> cases b <;> simp [pairStrands, graphCurve, endTime] at e ⊢
        exacts [fun h => h0 (by linarith), fun h => h1 (by linarith)] }
  refine ⟨⟨fun i => i.elim0, harc, fun i => i.elim0, fun i => i.elim0, fun i j hij => ?_⟩,
    fun i b hx => ?_⟩
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, hdis, hdis.symm, absurd rfl hij]
  · obtain ⟨a, a'⟩ := abs_lt.1 h04
    cases b <;> fin_cases i <;> simp [pairStrands, graphCurve, endTime] at hx ⊢ <;>
      constructor <;> linarith

/-- The points of a pair. -/
lemma mem_coordSet_pairStrands {q : ℝ × ℝ × ℝ} :
    q ∈ coordSet (fun i : Fin 0 => i.elim0) (pairStrands Y H) ↔
      ∃ t ∈ Icc (0 : ℝ) 1, q = (t, Y t, 1 / 2 + H t) ∨ q = (t, -Y t, 1 / 2 - H t) := by
  rw [Bigon.mem_coordSet_arcs]
  constructor
  · rintro ⟨i, t, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    fin_cases i
    exacts [.inl rfl, .inr rfl]
  · rintro ⟨t, ht, rfl | rfl⟩
    exacts [⟨0, t, ht, rfl⟩, ⟨1, t, ht, rfl⟩]

/-- The signed ends of a pair on the edge. -/
lemma edgeEnds_pairStrands (ν μ : Fin 2 → ℤˣ) :
    edgeEnds (pairStrands Y H) ν μ =
      {((0, Y 0, 1 / 2 + H 0), ν 0), ((0, -Y 0, 1 / 2 - H 0), ν 1)} := by
  ext e
  constructor
  · intro he
    obtain ⟨i, b, rfl, hx⟩ := exists_of_mem_edgeEnds he
    cases b <;> fin_cases i <;>
      simp [pairStrands, graphCurve, endTime, StripCurve.coord] at hx ⊢
  · rintro (rfl | rfl)
    exacts [mem_edgeEnds (ν := ν) (μ := μ) (arc := pairStrands Y H) 0 false rfl,
      mem_edgeEnds (ν := ν) (μ := μ) (arc := pairStrands Y H) 1 false rfl]

/-- Two symmetric strands with the sign `h` at the higher end on the edge and `l` at the other. -/
def pairPart (Y H : ℝ → ℝ) (h l : ℤˣ) : Part :=
  Part.of (fun i : Fin 0 => i.elim0) (pairStrands Y H) (if 0 < H 0 then ![h, l] else ![l, h])
    ![1, 1]

/-- The position along the edge of the straightened path: on the line beside the edge, then to the
end. -/
def meetY (c t : ℝ) : ℝ := -(1 / 4) + smoothTransition (8 * t - 5) * ((1 - c) / 4)

/-- The height of the straightened path: from `a` to `-g`, then to `c g`. -/
def meetH (g c a t : ℝ) : ℝ :=
  a + lateRamp (2 * t) * (-g - a) + smoothTransition (8 * t - 5) * (c * g + g)

/-- A path to `c (-1/4, g)`, constant from one half on, that before keeps on one side of the line
through its end and starts at a middle height of the sign of `a`. -/
structure IsTurnPath (g c a : ℝ) (Y H : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ Y ∧ ContDiff ℝ ∞ H
  exit : ∀ t ∈ Icc (1 / 2 : ℝ) 1, Y t = c * -(1 / 4) ∧ H t = c * g
  side : ∀ t ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ -g * (H t / 4 + g * Y t)
  height : ∀ t ∈ Icc (0 : ℝ) 1, |H t| < 1 / 2
  ne : ∀ t ∈ Icc (0 : ℝ) 1, Y t ≠ 0 ∨ H t ≠ 0
  edge : 0 < a * H 0
  small : |H 0| < 1 / 4

variable {g c a : ℝ}

/-- Where the straightened path leaves the line beside the edge. -/
lemma meet_of_le {t : ℝ} (ht : t ≤ 1 / 2) :
    meetY c t = -(1 / 4) ∧ meetH g c a t = a + lateRamp (2 * t) * (-g - a) := by
  have : smoothTransition (8 * t - 5) = 0 := smoothTransition.zero_of_nonpos (by linarith)
  simp [meetY, meetH, this]

/-- From one half on the straightened path is a segment to the end. -/
lemma meet_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) :
    meetY c t = -(1 / 4) + smoothTransition (8 * t - 5) * ((1 - c) / 4) ∧
      meetH g c a t = -g + smoothTransition (8 * t - 5) * (c * g + g) := by
  have : lateRamp (2 * t) = 1 := smoothTransition.one_of_one_le (by linarith)
  refine ⟨rfl, ?_⟩
  rw [meetH, this]
  ring

section Meet

variable (hg : |g| ∈ Ioo (1 / 8 : ℝ) (1 / 4)) (hc : c = 1 ∨ c = -1) (ha : |a| = 1 / 16)

include hg hc ha

/-- A path on one side moves to the straightened one. -/
theorem IsTurnPath.isMove (h : IsTurnPath g c a Y H) :
    IsMove (fun i : Fin 0 => i.elim0) (pairStrands Y H) (fun i : Fin 0 => i.elim0)
        (pairStrands (meetY c) (meetH g c a)) ∧
      ∀ p ∈ Ioo (0 : ℝ) 1, IsSlotPart
        (fun i : Fin 0 => StripCurve.mix p i.elim0 i.elim0)
        fun i => StripCurve.mix p (pairStrands Y H i)
          (pairStrands (meetY c) (meetH g c a) i) := by
  have hg0 : g ≠ 0 := fun e => by rw [e, abs_zero] at hg; linarith [hg.1]
  have ha0 : a ≠ 0 := fun e => by rw [e, abs_zero] at ha; norm_num at ha
  have hgg : 1 / 64 < g * g := by nlinarith [hg.1, abs_mul_abs_self g, abs_nonneg g]
  have hsm : ContDiff ℝ ∞ (meetY c) ∧ ContDiff ℝ ∞ (meetH g c a) := by
    have hρ : ContDiff ℝ ∞ fun t : ℝ => smoothTransition (8 * t - 5) :=
      smoothTransition.contDiff.comp (by fun_prop)
    have hl : ContDiff ℝ ∞ fun t : ℝ => lateRamp (2 * t) :=
      Bigon.isProfile_lateRamp.smooth.comp (by fun_prop)
    exact ⟨contDiff_const.add (hρ.mul contDiff_const),
      (contDiff_const.add (hl.mul contDiff_const)).add (hρ.mul contDiff_const)⟩
  -- the mixed paths
  have main : ∀ p ∈ Icc (0 : ℝ) 1,
      (∀ t ∈ Icc (0 : ℝ) 1, |(1 - p) * H t + p * meetH g c a t| < 1 / 2 ∧
        ((1 - p) * Y t + p * meetY c t ≠ 0 ∨ (1 - p) * H t + p * meetH g c a t ≠ 0)) ∧
      (1 - p) * H 0 + p * meetH g c a 0 ≠ 0 ∧ |(1 - p) * H 0 + p * meetH g c a 0| < 1 / 4 ∧
      (1 - p) * H 1 + p * meetH g c a 1 ≠ 0 := by
    intro p hp
    have hq : 0 ≤ 1 - p := sub_nonneg.2 hp.2
    obtain ⟨-, e0⟩ := meet_of_le (g := g) (c := c) (a := a) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [mul_zero, Bigon.lateRamp_of_le (by norm_num : (0 : ℝ) ≤ 3 / 4), zero_mul, add_zero] at e0
    have e1 : (1 - p) * H 1 + p * meetH g c a 1 = c * g := by
      rw [(h.exit 1 ⟨by norm_num, le_rfl⟩).2, (meet_of_ge (by norm_num : (1 : ℝ) / 2 ≤ 1)).2,
        smoothTransition.one_of_one_le (by norm_num)]
      ring
    refine ⟨fun t ht => ?_, fun e => ?_, ?_, by
      rw [e1]; rcases hc with rfl | rfl <;> simpa using hg0⟩
    · have hb := abs_lt.1 (h.height t ht)
      rcases le_or_gt t (1 / 2) with ht' | ht'
      · obtain ⟨eY, eH⟩ := meet_of_le (g := g) (c := c) (a := a) ht'
        set l := lateRamp (2 * t)
        have hl : l ∈ Icc (0 : ℝ) 1 :=
          Bigon.isProfile_lateRamp.mem (2 * t) ⟨by linarith [ht.1], by linarith⟩
        have hP : |meetH g c a t| < 1 / 4 := by
          rw [eH, abs_lt]
          obtain ⟨g1, g2⟩ := abs_lt.1 hg.2
          obtain ⟨a1, a2⟩ := abs_le.1 ha.le
          constructor <;> nlinarith [hl.1, hl.2]
        have hL : 0 < -g * (meetH g c a t / 4 + g * meetY c t) := by
          rw [eY, eH]
          have : g * a < g * g := by
            refine lt_of_le_of_lt (le_abs_self _) ?_
            rw [abs_mul, ha, ← abs_mul_abs_self g]
            nlinarith [hg.1, abs_nonneg g]
          nlinarith [mul_le_mul_of_nonneg_left this.le (sub_nonneg.2 hl.2),
            mul_le_mul_of_nonneg_left (show g * -g ≤ g * g by nlinarith) hl.1]
        refine ⟨abs_lt.2 ?_, ?_⟩
        · obtain ⟨p1, p2⟩ := abs_lt.1 hP
          constructor <;> nlinarith [hp.1]
        rcases eq_or_lt_of_le hp.1 with rfl | hp0
        · simpa using h.ne t ht
        by_contra! e
        have := add_pos_of_nonneg_of_pos (mul_nonneg hq (h.side t ⟨ht.1, ht'⟩))
          (mul_pos hp0 hL)
        have e' : (1 - p) * (-g * (H t / 4 + g * Y t)) +
            p * (-g * (meetH g c a t / 4 + g * meetY c t)) = 0 := by
          linear_combination (-g / 4) * e.2 + (-g * g) * e.1
        linarith
      · obtain ⟨eY, eH⟩ := meet_of_ge (g := g) (c := c) (a := a) ht'.le
        obtain ⟨qY, qH⟩ := h.exit t ⟨ht'.le, ht.2⟩
        set r := smoothTransition (8 * t - 5)
        have hr0 : 0 ≤ r := smoothTransition.nonneg _
        have hr1 : r ≤ 1 := smoothTransition.le_one _
        obtain ⟨g1, g2⟩ := abs_lt.1 hg.2
        rw [eY, eH, qY, qH]
        rcases hc with rfl | rfl
        · refine ⟨abs_lt.2 ?_, .inl ?_⟩
          · have := mul_nonneg hp.1 hr0
            have := mul_le_of_le_one_right hp.1 hr1
            constructor <;> nlinarith
          · ring_nf
            norm_num
        · refine ⟨abs_lt.2 ?_, .inr ?_⟩
          · constructor <;> nlinarith
          · ring_nf
            simpa using hg0
    · rw [e0] at e
      have e' : (1 - p) * (a * H 0) + p * (a * a) = 0 := by linear_combination a * e
      rcases eq_or_lt_of_le hp.1 with rfl | hp0
      · linarith [h.edge]
      · linarith [mul_nonneg hq h.edge.le, mul_pos hp0 (mul_self_pos.2 ha0)]
    · rw [e0]
      obtain ⟨b1, b2⟩ := abs_lt.1 h.small
      obtain ⟨a1, a2⟩ := abs_le.1 ha.le
      rw [abs_lt]
      constructor <;> nlinarith [hp.1]
  have slot : ∀ p ∈ Icc (0 : ℝ) 1, IsSlotPart (fun i : Fin 0 => i.elim0)
      (pairStrands (fun t => (1 - p) * Y t + p * meetY c t)
        fun t => (1 - p) * H t + p * meetH g c a t) := fun p hp => by
    obtain ⟨h1, h2, h3, h4⟩ := main p hp
    exact isSlotPart_pairStrands
      ((contDiff_const.mul h.smooth.1).add (contDiff_const.mul hsm.1))
      ((contDiff_const.mul h.smooth.2).add (contDiff_const.mul hsm.2))
      (fun t ht => (h1 t ht).1) (fun t ht => (h1 t ht).2) h2 h3 h4
  refine ⟨⟨?_, ?_, fun i b => ?_, fun i b hx => ?_⟩, fun p hp => ?_⟩
  · simpa using slot 0 ⟨le_rfl, zero_le_one⟩
  · simpa using slot 1 ⟨zero_le_one, le_rfl⟩
  · simp [pairStrands, graphCurve]
  · cases b
    · simp [pairStrands, graphCurve, endTime] at hx
    · have hev : Ioi (3 / 4 : ℝ) ∩ Icc 0 1 ∈ nhdsWithin (endTime true) (Icc 0 1) := by
        refine Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ?_)) self_mem_nhdsWithin
        norm_num [endTime]
      filter_upwards [hev] with t ⟨ht, ht'⟩
      have ht'' : (3 / 4 : ℝ) < t := ht
      have hh : (1 : ℝ) / 2 ≤ t := by linarith
      obtain ⟨eY, eH⟩ := meet_of_ge (g := g) (c := c) (a := a) hh
      rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ 8 * t - 5)] at eY eH
      obtain ⟨qY, qH⟩ := h.exit t ⟨hh, ht'.2⟩
      fin_cases i <;> simp [pairStrands, graphCurve, StripCurve.coord, eY, eH, qY, qH] <;>
        ring
  · rw [show (fun i : Fin 0 => StripCurve.mix p i.elim0 i.elim0) = fun i : Fin 0 => i.elim0 from
      funext fun i => i.elim0]
    simp only [mix_pairStrands]
    exact slot p ⟨hp.1.le, hp.2.le⟩

end Meet

/-- The points of the straightened pair beyond one half. -/
def meetTail (g c : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ t ∈ Icc (1 / 2 : ℝ) 1,
    q = (t, meetY c t, 1 / 2 + meetH g c 0 t) ∨ q = (t, -meetY c t, 1 / 2 - meetH g c 0 t)}

/-- The straightened pair is strands beside the edge in the half next to it and its tail. -/
lemma coordSet_meet (g c a : ℝ) :
    coordSet (fun i : Fin 0 => i.elim0) (pairStrands (meetY c) (meetH g c a)) =
      halfCoord '' coordSet (fun i : Fin 0 => i.elim0)
          (pairStrands (fun _ => -(1 / 4)) fun t => a + lateRamp t * (-g - a)) ∪
        meetTail g c := by
  have e : ∀ t : ℝ, 1 / 2 ≤ t → meetH g c 0 t = meetH g c a t := fun t ht => by
    rw [(meet_of_ge ht).2, (meet_of_ge ht).2]
  ext q
  simp only [mem_coordSet_pairStrands, mem_union, mem_image, meetTail, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, hq⟩
    rcases le_or_gt t (1 / 2) with h | h
    · obtain ⟨eY, eH⟩ := meet_of_le (g := g) (c := c) (a := a) h
      rw [eY, eH] at hq
      rcases hq with rfl | rfl
      exacts [.inl ⟨_, ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, .inl rfl⟩, by simp [halfCoord]⟩,
        .inl ⟨_, ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, .inr rfl⟩, by simp [halfCoord]⟩]
    · exact .inr ⟨t, ⟨h.le, ht.2⟩, by rwa [e t h.le]⟩
  · rintro (⟨_, ⟨t, ht, hq⟩, rfl⟩ | ⟨t, ht, hq⟩)
    · obtain ⟨eY, eH⟩ := meet_of_le (g := g) (c := c) (a := a)
        (show t / 2 ≤ 1 / 2 by linarith [ht.2])
      refine ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [eY, eH, show 2 * (t / 2) = t by ring]
      rcases hq with rfl | rfl
      exacts [.inl rfl, .inr rfl]
    · exact ⟨t, ⟨by linarith [ht.1], ht.2⟩, by rwa [← e t ht.1]⟩

/-- The straight pairs beside the edge are the two orders of strands. -/
lemma pairStrands_chords (g : ℝ) :
    pairStrands (fun _ => -(1 / 4)) (fun t => 1 / 16 + lateRamp t * (-g - 1 / 16)) =
        edgeChords (1 / 2 - g) (1 / 2 + g) ∧
      pairStrands (fun _ => -(1 / 4)) (fun t => -(1 / 16) + lateRamp t * (-g - -(1 / 16))) =
        risingChords (1 / 2 - g) (1 / 2 + g) := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [pairStrands, edgeChords, risingChords, graphCurve] <;>
    funext t <;> simp only [pairChordHeight] <;> ring

namespace SlotPair

variable {κ : Type*} [DecidableEq κ] {M : κ → Type*} [∀ k, TopologicalSpace (M k)]
  [∀ k, ChartedSpace (EuclideanHalfSpace 2) (M k)] [∀ k, IsManifold (𝓡∂ 2) ∞ (M k)]
  [∀ k, T2Space (M k)] {o : ∀ k, ManifoldOrientation (𝓡∂ 2) (M k)} {D : SlotPair o}
  {R : Type*} [CommRing R] {u : Rˣ} {g c a : Bool → ℝ} {Y H : Bool → ℝ → ℝ}

/-- Turning pairs in two slots have the values of strands beside the edges in the halves. -/
theorem value_turnPath (hg : ∀ s, |g s| ∈ Ioo (1 / 8 : ℝ) (1 / 4)) (hc : ∀ s, c s = 1 ∨ c s = -1)
    (ha : ∀ s, a s = 1 / 16 ∨ a s = -(1 / 16)) (hp : ∀ s, IsTurnPath (g s) (c s) (a s) (Y s) (H s))
    (hQ : ∀ s, ∀ q ∈ meetTail (g s) (c s), 1 / 2 ≤ q.1) (h l : ℤˣ)
    {T : ∀ k, StatedTangle (M k)} (hT : D.IsFilled (fun s => pairPart (Y s) (H s) h l) T) :
    let P : Bool → Part := fun s => if 0 < a s then edgePart (1 / 2 - g s) (1 / 2 + g s) h l
      else risingPart (1 / 2 - g s) (1 / 2 + g s) h l
    (∃ T', (D.half (fun s => meetTail (g s) (c s)) hQ).IsFilled P T') ∧
      (D.value u (fun s => pairPart (Y s) (H s) h l) : ⨂[R] k, StatedSkeinAlgebra (o k) u) =
        (D.half (fun s => meetTail (g s) (c s)) hQ).value u P := by
  intro P
  have ha' : ∀ s, |a s| = 1 / 16 := fun s => by rcases ha s with e | e <;> rw [e] <;> norm_num
  let ν : Bool → Fin 2 → ℤˣ := fun s => if 0 < H s 0 then ![h, l] else ![l, h]
  let Z : Bool → Part := fun s => Part.of (fun i : Fin 0 => i.elim0)
    (pairStrands (meetY (c s)) (meetH (g s) (c s) (a s))) (ν s) ![1, 1]
  obtain ⟨hm, hx⟩ := (hp true).isMove (hg true) (hc true) (ha' true)
  obtain ⟨⟨T₁, hT₁⟩, h₁⟩ := hT.exists_move (u := u) (R := R) (s := true) rfl hm hx
  obtain ⟨hm, hx⟩ := (hp false).isMove (hg false) (hc false) (ha' false)
  obtain ⟨⟨T₂, hT₂⟩, h₂⟩ := hT₁.exists_move (u := u) (R := R) (s := false)
    (update_of_ne (by simp) ..) hm hx
  have hZ : Function.update (Function.update (fun s => pairPart (Y s) (H s) h l) true (Z true))
      false (Z false) = Z := funext fun s => by cases s <;> simp
  rw [hZ] at hT₂ h₂
  have hν : ∀ s, ν s = if 0 < a s then ![h, l] else ![l, h] := fun s => by
    have he := (hp s).edge
    rcases ha s with e | e <;> rw [e] at he ⊢
    · rw [if_pos (by norm_num : (0 : ℝ) < 1 / 16)]
      exact if_pos (by linarith)
    · rw [if_neg (by norm_num : ¬(0 : ℝ) < -(1 / 16))]
      exact if_neg (by linarith)
  have hP : ∀ s, P s = Part.of (fun i : Fin 0 => i.elim0) (pairStrands (fun _ => -(1 / 4))
      fun t => a s + lateRamp t * (-g s - a s)) (ν s) ![1, 1] := fun s => by
    rw [hν s]
    obtain ⟨e1, e2⟩ := pairStrands_chords (g s)
    rcases ha s with e | e <;> simp only [P, e]
    · rw [if_pos (by norm_num : (0 : ℝ) < 1 / 16), if_pos (by norm_num : (0 : ℝ) < 1 / 16), e1]
      rfl
    · rw [if_neg (by norm_num : ¬(0 : ℝ) < -(1 / 16)),
        if_neg (by norm_num : ¬(0 : ℝ) < -(1 / 16)), e2]
      rfl
  have hf : (D.half (fun s => meetTail (g s) (c s)) hQ).IsFilled P T₂ := by
    refine hT₂.half (fun s => ?_) (fun s => ?_) (fun s q hq => ?_) fun s e he => ?_
    · rw [hP s]; exact coordSet_meet _ _ _
    · rw [hP s]
      show edgeEnds _ _ _ = _ '' edgeEnds _ _ _
      rw [edgeEnds_pairStrands, edgeEnds_pairStrands, image_pair]
      obtain ⟨eY, eH⟩ := meet_of_le (g := g s) (c := c s) (a := a s)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      simp [eY, eH, halfCoord]
    · rw [hP s] at hq
      obtain ⟨t, ht, rfl | rfl⟩ := mem_coordSet_pairStrands.1 hq <;> exact ht.1
    · rw [hP s] at he
      obtain ⟨i, b, rfl, hx'⟩ := exists_of_mem_edgeEnds he
      exact hx'.ge
  refine ⟨⟨_, hf⟩, h₁.trans (h₂.trans ?_)⟩
  rw [value_eq hT₂, value_eq hf]

/-- Turning pairs exchange like strands in the two orders: turned one way in one slot and the
other way in the other, the sums over common signs are those with the ways exchanged. -/
theorem sum_exchange_turnPath {Y' H' : Bool → ℝ → ℝ} (s₀ : Bool)
    (hg : ∀ s, |g s| ∈ Ioo (1 / 8 : ℝ) (1 / 4)) (hc : ∀ s, c s = 1 ∨ c s = -1)
    (hp : ∀ s, IsTurnPath (g s) (c s) (if s = s₀ then -(1 / 16) else 1 / 16) (Y s) (H s))
    (hp' : ∀ s, IsTurnPath (g s) (c s) (if s = s₀ then 1 / 16 else -(1 / 16)) (Y' s) (H' s))
    (hT : ∀ h l, ∃ T, D.IsFilled (fun s => pairPart (Y s) (H s) h l) T)
    (hT' : ∀ h l, ∃ T, D.IsFilled (fun s => pairPart (Y' s) (H' s) h l) T) :
    ∑ h : ℤˣ, ∑ l : ℤˣ, D.value u (fun s => pairPart (Y s) (H s) h l) =
      ∑ h : ℤˣ, ∑ l : ℤˣ, (D.value u (fun s => pairPart (Y' s) (H' s) h l) :
        ⨂[R] k, StatedSkeinAlgebra (o k) u) := by
  have hQ : ∀ s, ∀ q ∈ meetTail (g s) (c s), 1 / 2 ≤ q.1 := by
    rintro s _ ⟨t, ht, rfl | rfl⟩ <;> exact ht.1
  have ha : ∀ s, (if s = s₀ then -(1 / 16 : ℝ) else 1 / 16) = 1 / 16 ∨
      (if s = s₀ then -(1 / 16 : ℝ) else 1 / 16) = -(1 / 16) := fun s => by
    split_ifs <;> [exact .inr rfl; exact .inl rfl]
  have ha' : ∀ s, (if s = s₀ then (1 / 16 : ℝ) else -(1 / 16)) = 1 / 16 ∨
      (if s = s₀ then (1 / 16 : ℝ) else -(1 / 16)) = -(1 / 16) := fun s => by
    split_ifs <;> [exact .inl rfl; exact .inr rfl]
  set E := fun (s : Bool) (h l : ℤˣ) => edgePart (1 / 2 - g s) (1 / 2 + g s) h l
  set X := fun (s : Bool) (h l : ℤˣ) => risingPart (1 / 2 - g s) (1 / 2 + g s) h l
  have eα : ∀ h l, (fun s => if 0 < (if s = s₀ then -(1 / 16 : ℝ) else 1 / 16) then E s h l
      else X s h l) = sides s₀ (X s₀ h l) (E (!s₀) h l) := fun h l => funext fun s => by
    rcases Bool.eq_or_eq_not s s₀ with rfl | rfl
    · norm_num
    · rw [if_neg (show (!s₀) ≠ s₀ by simp), sides_not]
      norm_num
  have eβ : ∀ h l, (fun s => if 0 < (if s = s₀ then (1 / 16 : ℝ) else -(1 / 16)) then E s h l
      else X s h l) = sides s₀ (E s₀ h l) (X (!s₀) h l) := fun h l => funext fun s => by
    rcases Bool.eq_or_eq_not s s₀ with rfl | rfl
    · norm_num
    · rw [if_neg (show (!s₀) ≠ s₀ by simp), sides_not]
      norm_num
  have hα := fun h l => value_turnPath (u := u) (R := R) hg hc ha hp hQ h l (hT h l).choose_spec
  have hβ := fun h l => value_turnPath (u := u) (R := R) hg hc ha' hp' hQ h l (hT' h l).choose_spec
  obtain ⟨T₁, h₁⟩ := (hα 1 1).1
  obtain ⟨T₂, h₂⟩ := (hβ 1 1).1
  simp only [E, X] at eα eβ
  rw [eα] at h₁
  rw [eβ] at h₂
  have hb : ∀ s, 1 / 2 - g s ∈ Ioo (0 : ℝ) 1 ∧ 1 / 2 + g s ∈ Ioo (0 : ℝ) 1 ∧
      1 / 2 - g s ≠ 1 / 2 + g s := fun s => by
    obtain ⟨g1, g2⟩ := abs_lt.1 (hg s).2
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun e => ?_⟩
    have : g s = 0 := by linarith
    linarith [(hg s).1, show |g s| = 0 by rw [this, abs_zero]]
  simp only [(hα _ _).2, (hβ _ _).2, eα, eβ]
  exact sum_exchange (hb s₀).1 (hb s₀).2.1 (hb s₀).2.2 (hb !s₀).1 (hb !s₀).2.1 (hb !s₀).2.2 h₁ h₂

end SlotPair

end Canon.Skein.Splitting

end
