import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.PieceGluing.Basic
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.BandPath
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Card

/-!
# Joining two pieces

When the finish of a path is glued to the start of another one, the two are run one after the
other; the other pieces stay.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Pieces

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {κ ι : Type} (P : Pieces F κ ι) (i j : ι)

open scoped Classical in
/-- An end of the joined family, as an end of the old one: the finish of the joined path is that
of the second path. -/
def oldEnd (e : {k // k ≠ j} × Bool) : ι × Bool :=
  if e.1.1 = i ∧ e.2 = true then (j, true) else (e.1.1, e.2)

lemma oldEnd_injective : Function.Injective (oldEnd i j) := fun a b h => by
  obtain ⟨⟨k, hk⟩, c⟩ := a
  obtain ⟨⟨l, hl⟩, d⟩ := b
  simp only [oldEnd] at h
  split_ifs at h with h1 h2 h2
  · simp [h1.1, h2.1, h1.2, h2.2]
  · exact absurd (congrArg Prod.fst h).symm hl
  · exact absurd (congrArg Prod.fst h) hk
  · simpa using h

open scoped Classical in
/-- An end of the old family, as one of the joined family. -/
def newEnd (hij : i ≠ j) (e : ι × Bool) : {k // k ≠ j} × Bool :=
  if h : e.1 = j then (⟨i, hij⟩, true) else (⟨e.1, h⟩, e.2)

open scoped Classical in
/-- The pieces with the path `j` run after the path `i`. -/
def join (hij : i ≠ j) : Pieces F κ {k // k ≠ j} where
  loop := P.loop
  piece k := if k.1 = i then pathTrans (P.len i) (P.piece i) (P.piece j) else P.piece k.1
  len k := if k.1 = i then P.len i + P.len j else P.len k.1
  glued := P.glued.preimage (oldEnd i j) (oldEnd_injective i j).injOn
  partner e := newEnd i j hij (P.partner (oldEnd i j e))

variable {P i j} {hij : i ≠ j}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The glued ends of the joined family. -/
lemma mem_glued_join {e : {k // k ≠ j} × Bool} :
    e ∈ (P.join i j hij).glued ↔ oldEnd i j e ∈ P.glued := by
  simp [join]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The piece and length of a joined path. -/
lemma piece_join_self : (P.join i j hij).piece ⟨i, hij⟩ = pathTrans (P.len i) (P.piece i)
    (P.piece j) ∧
    (P.join i j hij).len ⟨i, hij⟩ = P.len i + P.len j := by
  simp [join]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The piece and length of an untouched path. -/
lemma piece_join_other {k : {k // k ≠ j}} (hk : k.1 ≠ i) :
    (P.join i j hij).piece k = P.piece k.1 ∧ (P.join i j hij).len k = P.len k.1 := by
  simp [join, hk]

/-- The time in the old family of a time on the second half of the joined path, and conversely. -/
lemma oldEnd_cases (e : {k // k ≠ j} × Bool) :
    (e.1.1 = i ∧ e.2 = true ∧ oldEnd i j e = (j, true)) ∨
      (e.1.1 = i ∧ e.2 = false ∧ oldEnd i j e = (i, false)) ∨
      (e.1.1 ≠ i ∧ oldEnd i j e = (e.1.1, e.2)) := by
  obtain ⟨⟨k, hk⟩, b⟩ := e
  by_cases h : k = i <;> cases b <;> simp [oldEnd, h]

section

variable (h : P.IsValid) (he : (i, true) ∈ P.glued) (hp : P.partner (i, true) = (j, false))
include h he hp

/-- The start of the second path is glued to the finish of the first. -/
lemma second_glued : (j, false) ∈ P.glued ∧ P.partner (j, false) = (i, true) :=
  ⟨hp ▸ h.partner_mem _ he, hp ▸ h.partner_partner _ he⟩

/-- Near the join the first path continues as the second. -/
lemma germ_join : (fun τ => P.piece i (P.len i + τ)) =ᶠ[𝓝 0] P.piece j := by
  have h0 := h.germ _ he
  rw [hp] at h0
  exact h0.mono fun τ hτ => by simpa [outward] using hτ

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] h he hp in
/-- An old end that is neither of the joined two is an end of the joined family. -/
lemma oldEnd_newEnd (hij : i ≠ j) {e : ι × Bool} (h1 : e ≠ (i, true)) (h2 : e ≠ (j, false)) :
    oldEnd i j (newEnd i j hij e) = e := by
  obtain ⟨k, b⟩ := e
  by_cases hk : k = j <;> by_cases hk' : k = i <;> cases b <;>
    simp_all [oldEnd, newEnd]

/-- The partner of a glued end of the joined family. -/
lemma oldEnd_partner_join {e : {k // k ≠ j} × Bool} (hg : e ∈ (P.join i j hij).glued) :
    oldEnd i j ((P.join i j hij).partner e) = P.partner (oldEnd i j e) := by
  have hne : oldEnd i j e ≠ (i, true) ∧ oldEnd i j e ≠ (j, false) := by
    rcases oldEnd_cases (i := i) e with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨hk, h'⟩ <;> rw [h'] <;>
      simp [hij.symm, e.1.2, *]
  have hpp := h.partner_partner _ (mem_glued_join.1 hg)
  refine oldEnd_newEnd hij (fun h' => hne.2 ?_) fun h' => hne.1 ?_
  · rw [← hpp, h', hp]
  · rw [← hpp, h', (second_glued h he hp).2]

omit he hp in
/-- Reading outwards through an end of the joined family. -/
lemma outward_join (e : {k // k ≠ j} × Bool) :
    (P.join i j hij).outward e =ᶠ[𝓝 0] P.outward (oldEnd i j e) := by
  rcases oldEnd_cases (i := i) e with ⟨hk, hb, h'⟩ | ⟨hk, hb, h'⟩ | ⟨hk, h'⟩
  · obtain ⟨k, b⟩ := e
    obtain rfl : k = ⟨i, hij⟩ := Subtype.ext hk
    obtain rfl : b = true := hb
    rw [h']
    refine (pathTrans_eventuallyEq_end (P := P.piece i) (Q := P.piece j) (T := P.len i)
      (h.len_pos j)).mono fun τ hτ => ?_
    simpa [outward, piece_join_self] using hτ
  · obtain ⟨k, b⟩ := e
    obtain rfl : k = ⟨i, hij⟩ := Subtype.ext hk
    obtain rfl : b = false := hb
    rw [h']
    have hn : Tendsto (fun τ : ℝ => -τ) (𝓝 0) (𝓝 0) := by
      simpa using continuous_neg.tendsto (0 : ℝ)
    refine (hn.eventually (pathTrans_eventuallyEq_start (P := P.piece i) (Q := P.piece j)
      (h.len_pos i))).mono fun τ hτ => ?_
    simpa [outward, piece_join_self] using hτ
  · rw [h']
    refine .of_eq ?_
    funext τ
    simp [outward, piece_join_other hk]

omit he hp in
/-- The joined family has the old end points. -/
lemma endPt_join (e : {k // k ≠ j} × Bool) :
    (P.join i j hij).endPt e = P.endPt (oldEnd i j e) := by
  have := (outward_join h (hij := hij) e).self_of_nhds
  obtain ⟨k, b⟩ := e
  revert this
  generalize oldEnd i j (k, b) = e'
  obtain ⟨l, c⟩ := e'
  cases b <;> cases c <;> simp [outward, endPt, endPar]

omit [IsManifold (𝓡∂ 2) ∞ F] h hp in
/-- Two ends fewer are glued after joining. -/
lemma card_glued_join : (P.join i j hij).glued.card < P.glued.card := by
  classical
  rw [← Finset.card_image_of_injective _ (oldEnd_injective i j)]
  refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · obtain ⟨e, he', rfl⟩ := Finset.mem_image.1 hx
    exact mem_glued_join.1 he'
  · obtain ⟨e, -, h'⟩ := Finset.mem_image.1 (hsub he)
    rcases oldEnd_cases (i := i) e with ⟨-, -, h''⟩ | ⟨-, -, h''⟩ | ⟨hk, h''⟩ <;>
      rw [h''] at h' <;> simp at h'
    · exact hij h'.symm
    · exact hk h'.1

/-- Joining keeps the free points. -/
lemma freePoints_join : (P.join i j hij).freePoints = P.freePoints := by
  ext z
  simp only [freePoints, mem_image, mem_ofPred_eq, mem_glued_join, endPt_join h]
  refine ⟨fun ⟨e, h1, h2⟩ => ⟨_, h1, h2⟩, fun ⟨e, h1, h2⟩ => ?_⟩
  have hx : oldEnd i j (newEnd i j hij e) = e := oldEnd_newEnd hij
    (fun e' => h1 (e' ▸ he)) fun e' => h1 (e' ▸ (second_glued h he hp).1)
  exact ⟨newEnd i j hij e, by rwa [hx], by rwa [hx]⟩

/-- Joining keeps the framed points. -/
lemma support_join : (P.join i j hij).support = P.support := by
  have hmeet : P.piece i (P.len i) = P.piece j 0 := by
    simpa using (germ_join h he hp).self_of_nhds
  refine congrArg ((⋃ k, range (P.loop k)) ∪ ·) (subset_antisymm ?_ ?_)
  · refine iUnion_subset fun k => ?_
    by_cases hk : k.1 = i
    · obtain rfl : k = ⟨i, hij⟩ := Subtype.ext hk
      rw [piece_join_self.1, piece_join_self.2,
        image_pathTrans (h.len_pos i).le (h.len_pos j).le hmeet]
      exact union_subset (subset_iUnion (fun l => P.piece l '' Icc 0 (P.len l)) i)
        (subset_iUnion (fun l => P.piece l '' Icc 0 (P.len l)) j)
    · rw [(piece_join_other hk).1, (piece_join_other hk).2]
      exact subset_iUnion (fun l => P.piece l '' Icc 0 (P.len l)) k.1
  · refine iUnion_subset fun l => ?_
    by_cases hl : l = i ∨ l = j
    · refine Subset.trans ?_ (subset_iUnion _ (⟨i, hij⟩ : {k // k ≠ j}))
      rw [piece_join_self.1, piece_join_self.2,
        image_pathTrans (h.len_pos i).le (h.len_pos j).le hmeet]
      rcases hl with rfl | rfl
      exacts [subset_union_left, subset_union_right]
    · obtain ⟨hi', hj'⟩ := not_or.1 hl
      refine Subset.trans ?_ (subset_iUnion _ (⟨l, hj'⟩ : {k // k ≠ j}))
      rw [(piece_join_other (k := ⟨l, hj'⟩) hi').1, (piece_join_other (k := ⟨l, hj'⟩) hi').2]

omit [IsManifold (𝓡∂ 2) ∞ F] h he hp in
/-- The old path and time of a time on a joined path. -/
lemma exists_old_time {k : {k // k ≠ j}} {t : ℝ} (ht : t ∈ Icc 0 ((P.join i j hij).len k)) :
    ∃ l u, u ∈ Icc 0 (P.len l) ∧ (P.join i j hij).piece k t = P.piece l u ∧
      ((l = k.1 ∧ u = t ∧ (k.1 = i → t < P.len i)) ∨
        (k.1 = i ∧ l = j ∧ u = t - P.len i ∧ P.len i ≤ t)) := by
  by_cases hk : k.1 = i
  · obtain rfl : k = ⟨i, hij⟩ := Subtype.ext hk
    rw [piece_join_self.2] at ht
    rcases lt_or_ge t (P.len i) with hlt | hge
    · exact ⟨i, t, ⟨ht.1, hlt.le⟩, by rw [piece_join_self.1, pathTrans, if_pos hlt],
        .inl ⟨rfl, rfl, fun _ => hlt⟩⟩
    · exact ⟨j, t - P.len i, ⟨by linarith, by linarith [ht.2]⟩,
        by rw [piece_join_self.1, pathTrans, if_neg hge.not_gt], .inr ⟨rfl, rfl, rfl, hge⟩⟩
  · rw [(piece_join_other hk).2] at ht
    exact ⟨k.1, t, ht, by rw [(piece_join_other hk).1], .inl ⟨rfl, rfl, fun h' => absurd h' hk⟩⟩

omit [IsManifold (𝓡∂ 2) ∞ F] h he in
/-- A time of the joined family at which an old end sits is the time of that end in the new
family, unless the end is one of the two joined. -/
lemma exists_end_of_old {k : {k // k ≠ j}} {t u : ℝ} {l : ι} {b : Bool}
    (hlu : (l = k.1 ∧ u = t ∧ (k.1 = i → t < P.len i)) ∨
        (k.1 = i ∧ l = j ∧ u = t - P.len i ∧ P.len i ≤ t))
    (hu : u = P.endPar (l, b)) (h1 : (l, b) ≠ (j, false)) :
    oldEnd i j (k, b) = (l, b) ∧ (P.join i j hij).endPar (k, b) = t := by
  rcases hlu with ⟨rfl, rfl, hlt⟩ | ⟨hk, rfl, rfl, hge⟩
  · by_cases hk : k.1 = i
    · obtain rfl : k = ⟨i, hij⟩ := Subtype.ext hk
      cases b
      · exact ⟨by simp [oldEnd], by simpa [endPar] using hu.symm⟩
      · exact absurd (show u = P.len i by simpa [endPar] using hu) (hlt rfl).ne
    · exact ⟨by simp [oldEnd, hk], by
        simpa [endPar, (piece_join_other (hij := hij) hk).2] using hu.symm⟩
  · obtain rfl : k = ⟨i, hij⟩ := Subtype.ext hk
    cases b
    · exact absurd rfl h1
    · refine ⟨by simp [oldEnd], ?_⟩
      simp [endPar] at hu
      simp [endPar, piece_join_self.2]
      linarith

/-- The joined path is a band at every time. -/
lemma band_joined {t : ℝ} (ht : t ∈ Icc 0 (P.len i + P.len j)) :
    IsBandWithinAt (pathTrans (P.len i) (P.piece i) (P.piece j))
      (Icc 0 (P.len i + P.len j)) t := by
  rcases lt_trichotomy t (P.len i) with hlt | rfl | hgt
  · refine ((h.band i t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Iio (P.len i), isOpen_Iio, hlt,
        fun τ hτ => ⟨hτ.2.1, le_of_lt hτ.1⟩⟩)).congr ?_ (if_pos hlt)
    exact mem_nhdsWithin_of_mem_nhds ((gt_mem_nhds hlt).mono fun τ hτ => if_pos hτ)
  · refine ((h.band_glued _ he).mono (subset_univ _)).congr ?_ ?_
    · refine mem_nhdsWithin_of_mem_nhds ?_
      have hten : Tendsto (fun τ => τ - P.len i) (𝓝 (P.len i)) (𝓝 0) := by
        simpa using (continuous_sub_right (P.len i)).tendsto (P.len i)
      filter_upwards [hten.eventually (germ_join h he hp)] with τ hτ
      simp only [add_sub_cancel] at hτ
      show pathTrans (P.len i) (P.piece i) (P.piece j) τ = P.piece i τ
      rw [pathTrans]
      split_ifs
      · rfl
      · exact hτ.symm
    · have hm := (germ_join h he hp).self_of_nhds
      simp only [add_zero] at hm
      simp [pathTrans, endPar, hm]
  · have hb := h.band j (t - P.len i) ⟨by linarith, by linarith [ht.2]⟩
    rw [show t - P.len i = -P.len i + 1 * t by ring] at hb
    have hb' := hb.comp_affine (s' := Icc (P.len i) (P.len i + P.len j)) one_ne_zero
      fun τ hτ => ⟨by show 0 ≤ -P.len i + 1 * τ; linarith [hτ.1],
        by show -P.len i + 1 * τ ≤ _; linarith [hτ.2]⟩
    refine (hb'.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Ioi (P.len i), isOpen_Ioi, hgt,
      fun τ hτ => ⟨le_of_lt hτ.1, hτ.2.2⟩⟩)).congr ?_ ?_
    · refine mem_nhdsWithin_of_mem_nhds ((lt_mem_nhds hgt).mono fun τ hτ => ?_)
      show pathTrans (P.len i) (P.piece i) (P.piece j) τ = P.piece j (-P.len i + 1 * τ)
      rw [pathTrans, if_neg hτ.le.not_gt]; ring_nf
    · rw [pathTrans, if_neg hgt.le.not_gt]; ring_nf

omit he hp in
/-- The joined path is a full band at its glued ends. -/
lemma band_glued_joined {e : {k // k ≠ j} × Bool} (hg : e ∈ (P.join i j hij).glued) :
    IsBandWithinAt ((P.join i j hij).piece e.1) univ ((P.join i j hij).endPar e) := by
  have hb := h.band_glued _ (mem_glued_join.1 hg)
  rcases oldEnd_cases (i := i) e with ⟨hk, hb', h'⟩ | ⟨hk, hb', h'⟩ | ⟨hk, h'⟩
  · obtain ⟨k, b⟩ := e
    obtain rfl : k = ⟨i, hij⟩ := Subtype.ext hk
    obtain rfl : b = true := hb'
    rw [h'] at hb
    simp only [endPar, cond_true, piece_join_self.1, piece_join_self.2] at hb ⊢
    rw [show P.len j = -P.len i + 1 * (P.len i + P.len j) by ring] at hb
    refine (hb.comp_affine (s' := univ) one_ne_zero fun τ _ => mem_univ _).congr ?_ ?_
    · rw [nhdsWithin_univ]
      refine (lt_mem_nhds (lt_add_of_pos_right (P.len i) (h.len_pos j))).mono fun τ hτ => ?_
      rw [pathTrans, if_neg hτ.le.not_gt]; ring_nf
    · rw [pathTrans, if_neg (lt_add_of_pos_right _ (h.len_pos j)).le.not_gt]; ring_nf
  · obtain ⟨k, b⟩ := e
    obtain rfl : k = ⟨i, hij⟩ := Subtype.ext hk
    obtain rfl : b = false := hb'
    rw [h'] at hb
    simp only [endPar, cond_false, piece_join_self.1] at hb ⊢
    refine hb.congr ?_ (if_pos (h.len_pos i))
    rw [nhdsWithin_univ]
    exact pathTrans_eventuallyEq_start (h.len_pos i)
  · obtain ⟨k, b⟩ := e
    rw [h'] at hb
    simpa [endPar, piece_join_other (hij := hij) hk] using hb

omit he hp in
/-- The velocity at a free end of the joined family is one of the old end. -/
lemma transverse_joined {e : {k // k ≠ j} × Bool} (hg : e ∉ (P.join i j hij).glued)
    {v : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ}
    (hv : HasMFDerivWithinAt 𝓘(ℝ) thickeningModel (fun u => ((P.join i j hij).piece e.1 u).proj)
      (Icc 0 ((P.join i j hij).len e.1)) ((P.join i j hij).endPar e) v) : (v 1).1 0 ≠ 0 := by
  have hfree := mt mem_glued_join.2 hg
  rcases oldEnd_cases (i := i) e with ⟨hk, hb', h'⟩ | ⟨hk, hb', h'⟩ | ⟨hk, h'⟩
  · obtain ⟨k, b⟩ := e
    obtain rfl : k = ⟨i, hij⟩ := Subtype.ext hk
    obtain rfl : b = true := hb'
    rw [h'] at hfree
    have hj := h.len_pos j
    simp only [endPar, cond_true] at hv
    rw [piece_join_self.1, piece_join_self.2] at hv
    have hm : MapsTo (fun τ => P.len i + 1 * τ) (Icc 0 (P.len j))
        (Icc 0 (P.len i + P.len j)) := fun τ hτ =>
      ⟨by show 0 ≤ P.len i + 1 * τ; linarith [hτ.1, h.len_pos i],
        by show P.len i + 1 * τ ≤ _; linarith [hτ.2]⟩
    rw [show P.len i + P.len j = P.len i + 1 * P.len j by ring] at hv hm
    have hd : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun τ => P.len i + 1 * τ) (Icc 0 (P.len j)) (P.len j)
        ((1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
        (((hasFDerivAt_id _).const_mul _).const_add _).hasFDerivWithinAt
    have hc := HasMFDerivWithinAt.comp
      (g := fun u => (pathTrans (P.len i) (P.piece i) (P.piece j) u).proj)
      (f := fun τ => P.len i + 1 * τ) _ hv hd hm
    have hn := h.free_transverse _ hfree _ (hc.congr_of_eventuallyEq
      (f₁ := fun u => (P.piece j u).proj) (mem_nhdsWithin_of_mem_nhds
        ((lt_mem_nhds hj).mono fun τ hτ => by
          show (P.piece j τ).proj = (pathTrans (P.len i) _ _ (P.len i + 1 * τ)).proj
          rw [pathTrans, if_neg (by linarith)]; ring_nf)) (by
          show (P.piece j (P.len j)).proj = (pathTrans (P.len i) _ _ (P.len i + 1 * P.len j)).proj
          rw [pathTrans, if_neg (by linarith)]; ring_nf))
    simp at hn
    exact hn
  · obtain ⟨k, b⟩ := e
    obtain rfl : k = ⟨i, hij⟩ := Subtype.ext hk
    obtain rfl : b = false := hb'
    rw [h'] at hfree
    simp only [endPar, cond_false] at hv
    rw [piece_join_self.1, piece_join_self.2] at hv
    have hi := h.len_pos i
    refine h.free_transverse _ hfree v ((hv.mono_of_mem_nhdsWithin (mem_nhdsWithin.2
      ⟨Iio (P.len i + P.len j), isOpen_Iio, by show (0 : ℝ) < _; linarith [h.len_pos j],
        fun τ hτ => ⟨hτ.2.1, le_of_lt hτ.1⟩⟩)).congr_of_eventuallyEq ?_ ?_)
    · exact mem_nhdsWithin_of_mem_nhds ((gt_mem_nhds hi).mono fun τ hτ => by
        show (P.piece i τ).proj = (pathTrans (P.len i) (P.piece i) (P.piece j) τ).proj
        rw [pathTrans, if_pos hτ])
    · show (P.piece i 0).proj = (pathTrans (P.len i) (P.piece i) (P.piece j) 0).proj
      rw [pathTrans, if_pos hi]
  · obtain ⟨k, b⟩ := e
    rw [h'] at hfree
    obtain ⟨hk1, hk2⟩ := piece_join_other (P := P) (hij := hij) hk
    simp only [endPar] at hv
    rw [hk1, hk2] at hv
    exact h.free_transverse _ hfree v hv

/-- The joined pieces meet only at glued ends. -/
lemma injective_joined (k l : {k // k ≠ j}) {s t : ℝ}
    (hs : s ∈ Icc 0 ((P.join i j hij).len k)) (ht : t ∈ Icc 0 ((P.join i j hij).len l))
    (heq : ((P.join i j hij).piece k s).proj = ((P.join i j hij).piece l t).proj) :
    (k = l ∧ s = t) ∨ ∃ e ∈ (P.join i j hij).glued, e.1 = k ∧ (P.join i j hij).endPar e = s ∧
      ((P.join i j hij).partner e).1 = l ∧
        (P.join i j hij).endPar ((P.join i j hij).partner e) = t := by
  obtain ⟨k', u, hu, hku, hk⟩ := exists_old_time hs
  obtain ⟨l', v, hv, hlv, hl⟩ := exists_old_time ht
  rw [hku, hlv] at heq
  obtain ⟨hj', hj''⟩ := second_glued h he hp
  rcases h.injective k' l' u hu v hv heq with ⟨e1, e2⟩ | ⟨⟨m, b⟩, hg, hm, hb, hm', hb'⟩
  · refine .inl ?_
    rcases hk with ⟨r1, r2, r3⟩ | ⟨r1, r2, r3, r4⟩ <;>
      rcases hl with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3, q4⟩
    · exact ⟨Subtype.ext (r1.symm.trans (e1.trans q1)), by linarith⟩
    · exact absurd (r1.symm.trans (e1.trans q2)) k.2
    · exact absurd (q1.symm.trans (e1.symm.trans r2)) l.2
    · exact ⟨Subtype.ext (r1.trans q1.symm), by linarith⟩
  · obtain rfl : m = k' := hm
    -- an end among the two joined ones forces the two times to be the join time
    by_cases hbad : (m, b) = (j, false) ∨ (m, b) = (i, true)
    · rcases hbad with h' | h'
      · obtain ⟨rfl, rfl⟩ : m = j ∧ b = false := by simpa using h'
        rw [hj''] at hm' hb'
        rcases hl with ⟨q1, q2, q3⟩ | ⟨q1, q2, -⟩
        · simp [endPar] at hb'
          have : P.len i < P.len i := by
            have hli : l.1 = i := q1.symm.trans hm'.symm
            linarith [q3 hli]
          exact absurd this (lt_irrefl _)
        · exact absurd (hm'.trans q2) hij
      · obtain ⟨rfl, rfl⟩ : m = i ∧ b = true := by simpa using h'
        rcases hk with ⟨r1, r2, r3⟩ | ⟨-, r2, -⟩
        · simp [endPar] at hb
          exact absurd (r3 r1.symm) (by linarith)
        · exact absurd r2 hij
    · obtain ⟨hb1, hb2⟩ := not_or.1 hbad
      obtain ⟨he1, he2⟩ := exists_end_of_old hp (hij := hij) hk hb.symm hb1
      have hg' : (k, b) ∈ (P.join i j hij).glued := mem_glued_join.2 (he1.symm ▸ hg)
      have hpe := oldEnd_partner_join h he hp hg'
      rw [he1] at hpe
      refine .inr ⟨(k, b), hg', rfl, he2, ?_⟩
      generalize (P.join i j hij).partner (k, b) = f at hpe ⊢
      obtain ⟨g, c⟩ := f
      generalize hq : P.partner (m, b) = q at hm' hb' hpe
      obtain ⟨l'', c'⟩ := q
      obtain rfl : l'' = l' := hm'
      have hb3 : (l'', c') ≠ (j, false) := fun h' => by
        have := h.partner_partner _ hg
        rw [hq, h', hj''] at this
        exact hb2 this.symm
      obtain ⟨hf1, hf2⟩ := exists_end_of_old hp (hij := hij) hl hb'.symm hb3
      have hfg : ((g, c) : {k // k ≠ j} × Bool) = (l, c') :=
        oldEnd_injective i j (hpe.trans hf1.symm)
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hfg
      exact ⟨rfl, hf2⟩

/-- Joined pieces are valid. -/
theorem IsValid.join : (P.join i j hij).IsValid := by
  refine ⟨fun k => ?_, fun e hg => ?_, fun e hg => ?_, fun e hg => ?_, h.loop_band,
    h.loop_periodic, h.loop_injective, h.loop_height, h.loop_interior, fun k t ht => ?_,
    fun e hg => band_glued_joined h hg, fun e hg => ?_, fun k t ht => ?_,
    fun k t ht hfree => ?_, fun e hg => ?_, fun e hg v hv => transverse_joined h hg hv,
    fun e hg => ?_, fun e hg e' hg' hne hs => ?_,
    fun k l s hs t ht heq => injective_joined h he hp k l hs ht heq, fun m k s t ht heq => ?_⟩
  · by_cases hk : k.1 = i
    · obtain rfl : k = ⟨i, hij⟩ := Subtype.ext hk
      rw [piece_join_self.2]; exact add_pos (h.len_pos i) (h.len_pos j)
    · rw [(piece_join_other hk).2]; exact h.len_pos k.1
  · rw [mem_glued_join, oldEnd_partner_join h he hp hg]
    exact h.partner_mem _ (mem_glued_join.1 hg)
  · refine oldEnd_injective i j ?_
    have h' : (P.join i j hij).partner e ∈ (P.join i j hij).glued := by
      rw [mem_glued_join, oldEnd_partner_join h he hp hg]
      exact h.partner_mem _ (mem_glued_join.1 hg)
    rw [oldEnd_partner_join h he hp h', oldEnd_partner_join h he hp hg,
      h.partner_partner _ (mem_glued_join.1 hg)]
  · intro h'
    refine h.partner_ne _ (mem_glued_join.1 hg) ?_
    rw [← oldEnd_partner_join h he hp hg, h']
  · by_cases hk : k.1 = i
    · obtain rfl : k = ⟨i, hij⟩ := Subtype.ext hk
      rw [piece_join_self.2] at ht ⊢
      rw [piece_join_self.1]
      exact band_joined h he hp ht
    · rw [(piece_join_other hk).2] at ht ⊢
      rw [(piece_join_other hk).1]
      exact h.band k.1 t ht
  · refine (outward_join h e).trans ((h.germ _ (mem_glued_join.1 hg)).trans ?_)
    rw [← oldEnd_partner_join h he hp hg]
    have hn : Tendsto (fun τ : ℝ => -τ) (𝓝 0) (𝓝 0) := by
      simpa using continuous_neg.tendsto (0 : ℝ)
    exact (hn.eventually (outward_join h (hij := hij) _)).mono fun τ hτ => hτ.symm
  · obtain ⟨l, u, hu, he', -⟩ := exists_old_time ht
    rw [he']; exact h.height l u hu
  · obtain ⟨l, u, hu, he', hl⟩ := exists_old_time ht
    rw [he']
    refine h.interior l u hu fun b hb hub => ?_
    have hne : (l, b) ≠ (j, false) := fun h' => hb (h' ▸ (second_glued h he hp).1)
    obtain ⟨h1, h2⟩ := exists_end_of_old hp (hij := hij) hl hub hne
    exact hfree b (fun hg => hb (h1 ▸ mem_glued_join.1 hg)) h2.symm
  · rw [endPt_join h]
    exact h.free_boundary (oldEnd i j e) (mt mem_glued_join.2 hg)
  · rw [endPt_join h]
    exact h.free_vertical (oldEnd i j e) (mt mem_glued_join.2 hg)
  · rw [endPt_join h, endPt_join h] at hs ⊢
    exact h.free_heights (oldEnd i j e) (mt mem_glued_join.2 hg) (oldEnd i j e')
      (mt mem_glued_join.2 hg') ((oldEnd_injective i j).ne hne) hs
  · obtain ⟨l, u, hu, he', -⟩ := exists_old_time ht
    rw [he'] at heq
    exact h.disjoint m l s u hu heq

end

end Canon.Skein.Pieces

end
