import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.PieceGluing.Basic
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Regular

/-!
# A tangle cut at finitely many times

Times on each component, increasing from one end of a period of a loop to the other or from one
end of an arc to the other, cut the tangle into pieces that are glued again at the cuts.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Tangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] (T : Tangle F) {m : ℕ}

/-- A component of a tangle: a loop or an arc. -/
abbrev Comp : Type := Fin T.numLoops ⊕ Fin T.numArcs

/-- Cut times on every component increase over a period of a loop and over the interval of an
arc. -/
structure IsCutting (c : T.Comp → Fin (m + 2) → ℝ) : Prop where
  strictMono : ∀ k, StrictMono (c k)
  loop : ∀ i, c (.inl i) (Fin.last _) = c (.inl i) 0 + 1
  arc : ∀ i, c (.inr i) 0 = 0 ∧ c (.inr i) (Fin.last _) = 1

/-- The index of the cut at an end of a piece. -/
def cutIndex (j : Fin (m + 1)) (b : Bool) : Fin (m + 2) := cond b j.succ j.castSucc

open scoped Classical in
/-- The pieces between consecutive cuts. -/
def cutPieces (c : T.Comp → Fin (m + 2) → ℝ) : Pieces F Empty (T.Comp × Fin (m + 1)) where
  loop := Empty.elim
  piece e t := T.compPath e.1 (c e.1 e.2.castSucc + t)
  len e := c e.1 e.2.succ - c e.1 e.2.castSucc
  glued := Finset.univ.filter fun e => e.1.1.isLeft ∨
    ¬(e.1.2 = 0 ∧ e.2 = false ∨ e.1.2 = Fin.last _ ∧ e.2 = true)
  partner e := if e.2 then ((e.1.1, e.1.2 + 1), false) else ((e.1.1, e.1.2 - 1), true)

variable {T} {c : T.Comp → Fin (m + 2) → ℝ}

/-- The time on the component of an end of a piece. -/
lemma cutPieces_endPar (e : (T.Comp × Fin (m + 1)) × Bool) :
    c e.1.1 e.1.2.castSucc + (T.cutPieces c).endPar e = c e.1.1 (cutIndex e.1.2 e.2) := by
  obtain ⟨e, _ | _⟩ := e <;> simp [cutPieces, Pieces.endPar, cutIndex]

/-- The point at an end of a piece. -/
lemma cutPieces_endPt (e : (T.Comp × Fin (m + 1)) × Bool) :
    (T.cutPieces c).endPt e = T.compPath e.1.1 (c e.1.1 (cutIndex e.1.2 e.2)) := by
  rw [← cutPieces_endPar (c := c) e]; rfl

/-- A free end is an end of an arc. -/
lemma eq_endTime_of_not_glued (h : T.IsCutting c) {e : (T.Comp × Fin (m + 1)) × Bool}
    (he : e ∉ (T.cutPieces c).glued) :
    ∃ i, e.1.1 = .inr i ∧ e.1.2 = cond e.2 (Fin.last _) 0 ∧
      c e.1.1 (cutIndex e.1.2 e.2) = endTime e.2 := by
  obtain ⟨⟨k | k, j⟩, b⟩ := e
  · simp [cutPieces] at he
  · obtain ⟨h0, h1⟩ := h.arc k
    cases b <;> simp [cutPieces] at he <;> subst he <;>
      simp [cutIndex, endTime, h0, h1]

/-- Equal times on two pieces of one component are at a common cut, or the pieces are one. -/
lemma cases_of_time_eq {g : Fin (m + 2) → ℝ} (hg : StrictMono g) {j j' : Fin (m + 1)} {u : ℝ}
    (hu : u ∈ Icc (g j.castSucc) (g j.succ)) (hu' : u ∈ Icc (g j'.castSucc) (g j'.succ)) :
    j = j' ∨ (j' = j + 1 ∧ j ≠ Fin.last m ∧ u = g j.succ ∧ u = g j'.castSucc) ∨
      (j = j' + 1 ∧ j' ≠ Fin.last m ∧ u = g j'.succ ∧ u = g j.castSucc) := by
  rcases lt_trichotomy j j' with h | h | h
  · have h1 : g j.succ ≤ g j'.castSucc := hg.monotone (Fin.succ_le_castSucc_iff.2 h)
    have e : j.succ = j'.castSucc := hg.injective (le_antisymm h1 (hu'.1.trans hu.2))
    have hne : j ≠ Fin.last m := (h.trans_le (Fin.le_last _)).ne
    refine .inr (.inl ⟨?_, hne, le_antisymm hu.2 (h1.trans hu'.1), le_antisymm
      (hu.2.trans h1) hu'.1⟩)
    ext
    rw [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hne)]
    exact (congrArg Fin.val e).symm
  · exact .inl h
  · have h1 : g j'.succ ≤ g j.castSucc := hg.monotone (Fin.succ_le_castSucc_iff.2 h)
    have e : j'.succ = j.castSucc := hg.injective (le_antisymm h1 (hu.1.trans hu'.2))
    have hne : j' ≠ Fin.last m := (h.trans_le (Fin.le_last _)).ne
    refine .inr (.inr ⟨?_, hne, le_antisymm hu'.2 (h1.trans hu.1), le_antisymm
      (hu'.2.trans h1) hu.1⟩)
    ext
    rw [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hne)]
    exact (congrArg Fin.val e).symm

/-- The times of a piece lie between the first and last cut. -/
lemma mem_Icc_cut (h : T.IsCutting c) (e : T.Comp × Fin (m + 1)) {t : ℝ}
    (ht : t ∈ Icc 0 ((T.cutPieces c).len e)) :
    c e.1 e.2.castSucc + t ∈ Icc (c e.1 e.2.castSucc) (c e.1 e.2.succ) ∧
      c e.1 e.2.castSucc + t ∈ Icc (c e.1 0) (c e.1 (Fin.last _)) := by
  have h' : c e.1 e.2.castSucc + t ∈ Icc (c e.1 e.2.castSucc) (c e.1 e.2.succ) :=
    ⟨le_add_of_nonneg_right ht.1, by have := ht.2; simp [cutPieces] at this; linarith⟩
  exact ⟨h', ((h.strictMono _).monotone (Fin.zero_le _)).trans h'.1,
    h'.2.trans ((h.strictMono _).monotone (Fin.le_last _))⟩

/-- On an arc a piece reaches an end only at a free end. -/
lemma mem_Ioo_of_ne_free (h : T.IsCutting c) {i : Fin T.numArcs} {j : Fin (m + 1)} {t : ℝ}
    (ht : t ∈ Icc 0 ((T.cutPieces c).len (.inr i, j)))
    (hfree : ∀ b, ((.inr i, j), b) ∉ (T.cutPieces c).glued →
      t ≠ (T.cutPieces c).endPar ((.inr i, j), b)) :
    c (.inr i) j.castSucc + t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := mem_Icc_cut h _ ht
  simp only [(h.arc i).1, (h.arc i).2] at h2
  refine ⟨h2.1.lt_of_ne fun e => ?_, h2.2.lt_of_ne fun e => ?_⟩
  · have hj : j = 0 := by
      by_contra hne
      have := (h.strictMono (.inr i)) (show (0 : Fin (m + 2)) < j.castSucc from by
        simpa [Fin.pos_iff_ne_zero] using hne)
      simp only [(h.arc i).1] at this
      linarith [h1.1]
    subst hj
    refine hfree false (by simp [cutPieces]) ?_
    have e' : c (.inr i) (0 : Fin (m + 1)).castSucc = 0 := by simpa using (h.arc i).1
    simp only [Pieces.endPar, cond_false]
    linarith
  · have hj : j = Fin.last _ := by
      by_contra hne
      have := (h.strictMono (.inr i)) (show j.succ < Fin.last _ from by
        simpa [Fin.lt_last_iff_ne_last] using hne)
      simp only [(h.arc i).2] at this
      linarith [h1.2]
    subst hj
    refine hfree true (by simp [cutPieces]) ?_
    simp [Pieces.endPar, cutPieces, (h.arc i).2]
    linarith

/-- Near a finish of a piece the component runs on into the next piece. -/
lemma germ_cut (h : T.IsCutting c) {k : T.Comp} {j : Fin (m + 1)}
    (he : k.isLeft ∨ j ≠ Fin.last m) (τ : ℝ) :
    T.compPath k (c k j.succ + τ) = T.compPath k (c k (j + 1).castSucc + τ) := by
  by_cases hj : j = Fin.last m
  · subst hj
    obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 (he.resolve_right (by simp))
    simp only [Fin.succ_last, Fin.last_add_one, Fin.castSucc_zero, h.loop i, compPath, Sum.elim_inl]
    rw [add_right_comm]
    exact T.isTangleBand.loops.periodic i _
  · congr 3
    ext
    simp [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hj)]

/-- The pieces between cuts make up a tangle. -/
theorem isValid_cutPieces (h : T.IsCutting c) : (T.cutPieces c).IsValid := by
  classical
  have hlen : ∀ e, 0 < (T.cutPieces c).len e := fun e =>
    sub_pos.2 (h.strictMono _ Fin.castSucc_lt_succ)
  have hmem : ∀ e b, ((e, b) ∈ (T.cutPieces c).glued ↔ e.1.isLeft ∨
      ¬(e.2 = 0 ∧ b = false ∨ e.2 = Fin.last _ ∧ b = true)) := fun e b => by simp [cutPieces]
  have hone : ∀ j : Fin (m + 1), j + 1 = 0 ↔ j = Fin.last _ := fun j => by
    rw [← Fin.last_add_one m, add_left_inj]
  have hsub : ∀ j : Fin (m + 1), j - 1 = Fin.last _ ↔ j = 0 := fun j => by
    rw [sub_eq_iff_eq_add, Fin.last_add_one]
  have harc : ∀ i j, ∀ t ∈ Icc 0 ((T.cutPieces c).len (.inr i, j)),
      c (.inr i) j.castSucc + t ∈ Icc (0 : ℝ) 1 := fun i j t ht => by
    have := (mem_Icc_cut h _ ht).2
    simpa only [(h.arc i).1, (h.arc i).2] using this
  have hband : ∀ e, ∀ t ∈ Icc 0 ((T.cutPieces c).len e),
      IsBandWithinAt ((T.cutPieces c).piece e) (Icc 0 ((T.cutPieces c).len e)) t := by
    rintro ⟨k | k, j⟩ t ht
    · have := ((T.isBandWithinAt_loop k (c (.inl k) j.castSucc + 1 * t)).comp_affine one_ne_zero
        (mapsTo_univ _ univ)).mono (subset_univ (Icc 0 ((T.cutPieces c).len (.inl k, j))))
      simpa [cutPieces, compPath] using this
    · have := IsBandWithinAt.comp_affine (P := T.arc k) (a := c (.inr k) j.castSucc) (d := 1)
        (s' := Icc 0 ((T.cutPieces c).len (.inr k, j))) (t := t)
        (by rw [one_mul]; exact T.isBandWithinAt_arc k (harc k j t ht)) one_ne_zero
        fun τ hτ => by simpa using harc k j τ hτ
      simpa [cutPieces, compPath] using this
  have hends : ∀ e ∈ Set.compl ((T.cutPieces c).glued : Set _), ∃ p : T.End,
      (T.cutPieces c).endPt e = T.endPoint p ∧ p.2 = e.2 ∧ e.1.1 = .inr p.1 := by
    intro e he
    obtain ⟨i, hi, -, ht⟩ := eq_endTime_of_not_glued h he
    refine ⟨(i, e.2), ?_, rfl, hi⟩
    rw [cutPieces_endPt, ht, hi]
    rfl
  refine ⟨hlen, fun ⟨⟨k, j⟩, b⟩ he => ?_, fun ⟨⟨k, j⟩, b⟩ he => ?_, fun ⟨⟨k, j⟩, b⟩ he => ?_,
    fun k => k.elim, fun k => k.elim, fun k => k.elim, fun k => k.elim, fun k => k.elim, hband,
    fun ⟨⟨k, j⟩, b⟩ he => ?_, fun ⟨⟨k, j⟩, b⟩ he => ?_, fun ⟨k, j⟩ t ht => ?_,
    fun ⟨k, j⟩ t ht hf => ?_, fun e he => ?_, fun e he v hv => ?_, fun e he => ?_,
    fun e he e' he' hne hs => ?_, fun ⟨k, j⟩ ⟨k', j'⟩ s hs t ht heq => ?_, fun k => k.elim⟩
  · rw [hmem] at he
    cases b <;> simp only [cutPieces, Bool.false_eq_true, if_false, if_true]
    · simp_all [Finset.mem_filter]
    · simp_all [Finset.mem_filter]
  · cases b <;> simp [cutPieces]
  · cases b <;> simp [cutPieces]
  · rcases k with k | k
    · have := (T.isBandWithinAt_loop k (c (.inl k) j.castSucc + 1 *
        (T.cutPieces c).endPar ((.inl k, j), b))).comp_affine one_ne_zero (mapsTo_univ _ univ)
      simpa [cutPieces, compPath] using this
    · have hI : c (.inr k) j.castSucc + 1 * (T.cutPieces c).endPar ((.inr k, j), b) ∈
          Ioo (0 : ℝ) 1 := by
        rw [one_mul]
        refine mem_Ioo_of_ne_free h ?_ fun b' hb' e => ?_
        · have := (hlen (.inr k, j)).le
          cases b <;> simp [Pieces.endPar, this]
        · have hbb : b' = b := by
            have := hlen (.inr k, j)
            cases b <;> cases b' <;> first | rfl | (simp [Pieces.endPar] at e; linarith)
          exact hb' (hbb ▸ he)
      have := ((T.isBandWithinAt_arc k (Ioo_subset_Icc_self hI)).mono_of_mem_nhdsWithin
        (s' := univ) (nhdsWithin_le_nhds (Icc_mem_nhds hI.1 hI.2))).comp_affine one_ne_zero
        (mapsTo_univ _ univ)
      simpa [cutPieces, compPath] using this
  · rw [hmem] at he
    refine .of_forall fun τ => ?_
    cases b
    · have hk : k.isLeft ∨ j - 1 ≠ Fin.last m := he.imp id fun h' e => h' (.inl ⟨(hsub j).1 e, rfl⟩)
      have := germ_cut h hk (-τ)
      rw [sub_add_cancel] at this
      convert this.symm using 1 <;> simp only [cutPieces, Pieces.outward, Bool.false_eq_true,
        if_false, cond_false, cond_true]
      congr 1; ring
    · have hk : k.isLeft ∨ j ≠ Fin.last m := he.imp id fun h' e => h' (.inr ⟨e, rfl⟩)
      simpa [cutPieces, Pieces.outward, ← add_assoc] using germ_cut h hk τ
  · rcases k with k | k
    exacts [T.isTangleBand.loop_height k _, T.isTangleBand.arc_height k _ (harc k j t ht)]
  · rcases k with k | k
    exacts [T.isTangleBand.loop_interior k _,
      T.isTangleBand.arc_interior k _ (mem_Ioo_of_ne_free h ht hf)]
  · obtain ⟨p, hp, -⟩ := hends e he
    rw [hp]; exact T.isTangleBand.end_boundary p.1 p.2
  · obtain ⟨i, hi, -, hp⟩ := eq_endTime_of_not_glued h he
    obtain ⟨⟨k, j⟩, b⟩ := e
    subst hi
    simp only at hp
    have htime := cutPieces_endPar (c := c) ((((.inr i : T.Comp), j), b))
    set t := (T.cutPieces c).endPar (((.inr i : T.Comp), j), b) with hteq
    simp only [hp] at htime
    have ht : t ∈ Icc 0 ((T.cutPieces c).len (.inr i, j)) := by
      have := (hlen (.inr i, j)).le
      rw [hteq]
      cases b <;> simp [Pieces.endPar, this]
    have hd : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun u => c (.inr i) j.castSucc + u)
        (Icc 0 ((T.cutPieces c).len (.inr i, j))) t (ContinuousLinearMap.id ℝ ℝ) :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
        ((hasFDerivAt_id t).const_add _).hasFDerivWithinAt
    have hg := (((Bundle.contMDiff_proj _).comp_contMDiffOn (T.isTangleBand.smooth i)
      (endTime b) (endTime_mem b)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    rw [← htime] at hg
    have hc := HasMFDerivWithinAt.comp (g := fun u => (T.arc i u).proj) t hg hd
      fun u hu => harc i j u hu
    have huniq : UniqueMDiffWithinAt 𝓘(ℝ) (Icc 0 ((T.cutPieces c).len (.inr i, j))) t :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        (uniqueDiffOn_Icc (hlen (.inr i, j)) t ht)
    have e1 := huniq.eq hv hc
    rw [e1]
    have := T.isTangleBand.transverse i b
    rw [arcVelocity] at this
    rw [htime]
    exact this
  · obtain ⟨p, hp, -⟩ := hends e he
    rw [hp]; exact T.isTangleBand.vertical p.1 p.2
  · obtain ⟨p, hp, hp2, hp1⟩ := hends e he
    obtain ⟨q, hq, hq2, hq1⟩ := hends e' he'
    rw [hp, hq] at hs ⊢
    refine T.isTangleBand.heights_ne p q (fun hpq => hne ?_) hs
    obtain ⟨i, hi, hj, -⟩ := eq_endTime_of_not_glued h he
    obtain ⟨i', hi', hj', -⟩ := eq_endTime_of_not_glued h he'
    subst hpq
    exact Prod.ext (Prod.ext (hp1.trans hq1.symm) (by rw [hj, hj', ← hp2, hq2]))
      (hp2.symm.trans hq2)
  · obtain ⟨hs1, hs2⟩ := mem_Icc_cut h _ hs
    obtain ⟨ht1, ht2⟩ := mem_Icc_cut h _ ht
    simp only at hs1 hs2 ht1 ht2
    set u := c k j.castSucc + s with hu
    set u' := c k' j'.castSucc + t with hu'
    have hnext : ∀ {k : T.Comp} {j : Fin (m + 1)}, j ≠ Fin.last m →
        ((k, j), true) ∈ (T.cutPieces c).glued := fun {k j} hj => (hmem _ _).2 (.inr (by simp [hj]))
    have hprev : ∀ {k : T.Comp} {j : Fin (m + 1)}, j ≠ Fin.last m →
        ((k, j + 1), false) ∈ (T.cutPieces c).glued :=
      fun {k j} hj => (hmem _ _).2 (.inr (by simp [hone, hj]))
    rcases k with k | k <;> rcases k' with k' | k'
    · obtain ⟨rfl, z, hz⟩ := T.isTangleBand.loops.injective k k' u u' heq
      rw [h.loop k] at hs2 ht2
      have hz1 : (-1 : ℤ) ≤ z := by
        have : ((-1 : ℤ) : ℝ) ≤ z := by push_cast; linarith [ht2.1, hs2.2]
        exact_mod_cast this
      have hz2 : z ≤ 1 := by
        have : (z : ℝ) ≤ ((1 : ℤ) : ℝ) := by push_cast; linarith [ht2.2, hs2.1]
        exact_mod_cast this
      obtain rfl | rfl | rfl : z = -1 ∨ z = 0 ∨ z = 1 := by omega
      · right
        have e1 : u = c (.inl k) 0 + 1 := by push_cast at hz; linarith [ht2.1, hs2.2]
        have e2 : u' = c (.inl k) 0 := by push_cast at hz; linarith
        have hj : j = Fin.last m := by
          by_contra hne
          have := h.strictMono (.inl k) (show j.succ < Fin.last _ from by
            simpa [Fin.lt_last_iff_ne_last] using hne)
          linarith [h.loop k, hs1.2]
        have hj' : j' = 0 := by
          by_contra hne
          have := h.strictMono (.inl k) (show (0 : Fin (m + 2)) < j'.castSucc from by
            simpa [Fin.pos_iff_ne_zero] using hne)
          linarith [ht1.1]
        subst hj hj'
        refine ⟨((.inl k, Fin.last m), true), (hmem _ _).2 (.inl rfl), rfl, ?_, ?_, ?_⟩
        · simp only [Pieces.endPar, cutPieces, cond_true, Fin.succ_last, h.loop k]
          linarith
        · simp [cutPieces]
        · simp [cutPieces, Pieces.endPar]
          simp only [Fin.castSucc_zero] at hu'
          linarith
      · have e : u' = u := by push_cast at hz; linarith
        rcases cases_of_time_eq (h.strictMono _) hs1 (e ▸ ht1) with rfl | ⟨rfl, hj, e1, e2⟩ |
          ⟨rfl, hj, e1, e2⟩
        · exact .inl ⟨rfl, by linarith⟩
        · exact .inr ⟨_, hnext hj, rfl, by simp [Pieces.endPar, cutPieces]; linarith, by
            simp [cutPieces], by simp [Pieces.endPar, cutPieces]; linarith⟩
        · exact .inr ⟨_, hprev hj, rfl, by simp [Pieces.endPar]; linarith, by simp [cutPieces],
            by simp [Pieces.endPar, cutPieces]; linarith⟩
      · right
        have e1 : u = c (.inl k) 0 := by push_cast at hz; linarith [ht2.2, hs2.1]
        have e2 : u' = c (.inl k) 0 + 1 := by push_cast at hz; linarith
        have hj' : j' = Fin.last m := by
          by_contra hne
          have := h.strictMono (.inl k) (show j'.succ < Fin.last _ from by
            simpa [Fin.lt_last_iff_ne_last] using hne)
          linarith [h.loop k, ht1.2]
        have hj : j = 0 := by
          by_contra hne
          have := h.strictMono (.inl k) (show (0 : Fin (m + 2)) < j.castSucc from by
            simpa [Fin.pos_iff_ne_zero] using hne)
          linarith [hs1.1]
        subst hj hj'
        refine ⟨((.inl k, 0), false), (hmem _ _).2 (.inl rfl), rfl, ?_, ?_, ?_⟩
        · simp only [Pieces.endPar, cond_false]
          simp only [Fin.castSucc_zero] at hu
          linarith
        · simp [cutPieces, (hsub 0).2 rfl]
        · have hl : (0 : Fin (m + 1)) - 1 = Fin.last m := (hsub 0).2 rfl
          simp [cutPieces, Pieces.endPar, hl, h.loop k]
          linarith
    · exact absurd heq (T.isTangleBand.disjoint k k' u u' (harc k' j' t ht))
    · exact absurd heq.symm (T.isTangleBand.disjoint k' k u' u (harc k j s hs))
    · obtain ⟨rfl, e⟩ := T.isTangleBand.injective k k' u (harc k j s hs) u' (harc k' j' t ht) heq
      rcases cases_of_time_eq (h.strictMono _) hs1 (e ▸ ht1) with rfl | ⟨rfl, hj, e1, e2⟩ |
        ⟨rfl, hj, e1, e2⟩
      · exact .inl ⟨rfl, by linarith⟩
      · exact .inr ⟨_, hnext hj, rfl, by simp [Pieces.endPar, cutPieces]; linarith, by
          simp [cutPieces], by simp [Pieces.endPar, cutPieces]; linarith⟩
      · exact .inr ⟨_, hprev hj, rfl, by simp [Pieces.endPar]; linarith, by simp [cutPieces],
          by simp [Pieces.endPar, cutPieces]; linarith⟩

/-- A time between the first and the last cut is on one of the pieces. -/
lemma exists_cut_mem {g : Fin (m + 2) → ℝ} {u : ℝ} (hu : u ∈ Icc (g 0) (g (Fin.last _))) :
    ∃ j : Fin (m + 1), u ∈ Icc (g j.castSucc) (g j.succ) := by
  by_contra hne
  push Not at hne
  have : ∀ i : Fin (m + 2), g i ≤ u := by
    intro i
    induction i using Fin.induction with
    | zero => exact hu.1
    | succ j ih => exact le_of_not_ge fun hle => hne j ⟨ih, hle⟩
  have h' : ∀ i : Fin (m + 2), i ≠ 0 → g i < u := by
    intro i hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    exact lt_of_not_ge fun hle => hne j ⟨this _, hle⟩
  exact absurd hu.2 (h' _ (Fin.last_pos.ne')).not_ge

/-- The pieces between cuts have the framed points of the tangle. -/
lemma support_cutPieces (h : T.IsCutting c) : (T.cutPieces c).support = T.support := by
  ext z
  simp only [Pieces.support, mem_union, mem_iUnion, mem_image, Tangle.support, mem_range,
    IsEmpty.exists_iff, false_or]
  constructor
  · rintro ⟨⟨k | k, j⟩, t, ht, rfl⟩
    · exact .inl ⟨k, _, rfl⟩
    · refine .inr ⟨k, _, ?_, rfl⟩
      have := (mem_Icc_cut h _ ht).2
      simpa only [(h.arc k).1, (h.arc k).2] using this
  · have key : ∀ k, ∀ u ∈ Icc (c k 0) (c k (Fin.last _)), ∃ e t,
        t ∈ Icc 0 ((T.cutPieces c).len e) ∧ (T.cutPieces c).piece e t = T.compPath k u := by
      intro k u hu
      obtain ⟨j, hj⟩ := exists_cut_mem hu
      exact ⟨(k, j), u - c k j.castSucc, ⟨by linarith [hj.1], by
        simp [cutPieces]; linarith [hj.2]⟩, by simp [cutPieces]⟩
    rintro (⟨i, t, rfl⟩ | ⟨i, t, ht, rfl⟩)
    · obtain ⟨u, hu, e⟩ := (T.isTangleBand.loops.periodic i).exists_mem_Ico one_pos t (c (.inl i) 0)
      rw [e]
      exact key (.inl i) u ⟨hu.1, (h.loop i).symm ▸ hu.2.le⟩
    · exact key (.inr i) t (by rwa [(h.arc i).1, (h.arc i).2])

/-- The free ends of the pieces are the ends of the tangle. -/
lemma freePoints_cutPieces (h : T.IsCutting c) :
    (T.cutPieces c).freePoints = range T.endPoint := by
  ext z
  simp only [Pieces.freePoints, mem_image, mem_ofPred_eq, mem_range]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨i, hi, -, hp⟩ := eq_endTime_of_not_glued h he
    refine ⟨(i, e.2), ?_⟩
    rw [cutPieces_endPt, hp, hi]
    rfl
  · rintro ⟨⟨i, b⟩, rfl⟩
    refine ⟨(((.inr i : T.Comp), cond b (Fin.last _) 0), b), by cases b <;> simp [cutPieces], ?_⟩
    rw [cutPieces_endPt]
    show T.arc i (c (.inr i) _) = T.arc i (endTime b)
    cases b <;> simp [cutIndex, endTime, h.arc i]

end Canon.Skein.Tangle

end
