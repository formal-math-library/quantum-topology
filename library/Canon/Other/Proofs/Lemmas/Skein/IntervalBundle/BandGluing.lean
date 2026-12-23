import Canon.Other.Proofs.Lemmas.Skein.Homotopy.BandPath

/-!
# Gluing paths of framed points into a link

Paths of framed points whose ends are paired, so that at each pair one path continues the other
smoothly, and which have no other points in common, make up a framed link: two paths at a pair
are replaced by one until every path continues itself.
-/

noncomputable section

open Bundle Filter Function Set
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The path number `e.1`, leaving its first end if `e.2` is false and its last end otherwise. -/
def leavingPath {ι : Type*} (P : ι → ℝ → TangentBundle I M) (T : ι → ℝ) (e : ι × Bool) (τ : ℝ) :
    TangentBundle I M :=
  if e.2 then P e.1 (T e.1 - τ) else P e.1 τ

section

variable {ι : Type*} {P : ι → ℝ → TangentBundle I M} {T : ι → ℝ}

omit [IsManifold I ∞ M] in
/-- Leaving the first end follows the path. -/
@[simp] lemma leavingPath_false (i : ι) : leavingPath P T (i, false) = P i := rfl

omit [IsManifold I ∞ M] in
/-- Leaving the last end follows the path backwards. -/
@[simp] lemma leavingPath_true (i : ι) : leavingPath P T (i, true) = fun τ => P i (T i - τ) := rfl

omit [IsManifold I ∞ M] in
/-- Leaving one end is leaving the other end run backwards. -/
lemma leavingPath_not (i : ι) (b : Bool) (τ : ℝ) :
    leavingPath P T (i, !b) τ = leavingPath P T (i, b) (T i - τ) := by
  cases b <;> simp

/-- The conditions on paths whose ends are paired by `m`. -/
structure IsGluable (P : ι → ℝ → TangentBundle I M) (T : ι → ℝ) (m : ι × Bool → ι × Bool) :
    Prop where
  isBandPath : ∀ i, IsBandPath (P i) (T i)
  involutive : Involutive m
  ne_self : ∀ e, m e ≠ e
  join : ∀ e, (fun τ => leavingPath P T (m e) (-τ)) =ᶠ[𝓝 0] leavingPath P T e
  inner : ∀ i j, ∀ s ∈ Ioo 0 (T i), ∀ t ∈ Icc 0 (T j), (P i s).proj = (P j t).proj → i = j ∧ s = t
  ends : ∀ e e', (leavingPath P T e 0).proj = (leavingPath P T e' 0).proj → e' = e ∨ e' = m e

variable {m : ι × Bool → ι × Bool}

/-- A path followed from either end is a band path. -/
lemma IsGluable.isBandPath_leavingPath (h : IsGluable P T m) (e : ι × Bool) :
    IsBandPath (leavingPath P T e) (T e.1) := by
  obtain ⟨i, b⟩ := e
  cases b
  · exact h.isBandPath i
  obtain ⟨hT, hband, hinj⟩ := h.isBandPath i
  refine ⟨hT, fun t ht => ?_, fun s hs t ht e => ?_⟩
  · have hb : IsBandAt (fun τ => P i (T i + (-1) * τ)) t :=
      (hband _ ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp_affine (by norm_num)
    simpa [← sub_eq_add_neg] using hb
  · simp only [leavingPath_true] at e
    rcases hs.1.eq_or_lt with rfl | hs0
    · rcases ht.1.eq_or_lt with rfl | ht0
      · rfl
      · obtain ⟨-, he⟩ := h.inner i i (T i - t) ⟨by linarith [ht.2], by linarith⟩ (T i)
          ⟨hT.le, le_rfl⟩ (by simpa using e.symm)
        linarith
    · obtain ⟨-, he⟩ := h.inner i i (T i - s) ⟨by linarith [hs.2], by linarith⟩ (T i - t)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ e
      linarith

/-- Gluable paths that all continue themselves make up a link. -/
private lemma IsGluable.exists_framedLink_of_closed [Fintype ι] (h : IsGluable P T m)
    (hc : ∀ i, m (i, true) = (i, false)) :
    ∃ L : FramedLink I M, L.support = ⋃ i, P i '' Icc 0 (T i) := by
  let e := (Fintype.equivFin ι).symm
  have hcl : ∀ i, (fun τ => P i (T i + τ)) =ᶠ[𝓝 0] P i := fun i => by
    have hm : m (i, false) = (i, true) := by rw [← hc i, h.involutive]
    simpa [hm] using h.join (i, false)
  have hend : ∀ i, P i (T i) = P i 0 := fun i => by simpa using (hcl i).self_of_nhds
  have hdisj : Pairwise fun a b : Fin (Fintype.card ι) =>
      Disjoint ((fun t => (P (e a) t).proj) '' Icc 0 (T (e a)))
        ((fun t => (P (e b) t).proj) '' Icc 0 (T (e b))) := by
    intro a b hab
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    have hne : e a ≠ e b := e.injective.ne hab
    rcases hs.1.eq_or_lt with rfl | hs0
    · rcases ht.1.eq_or_lt with rfl | ht0
      · rcases h.ends (e a, false) (e b, false) hst.symm with h1 | h1
        · exact hne (congrArg Prod.fst h1).symm
        · rw [← hc (e a), h.involutive] at h1
          simp at h1
      rcases ht.2.eq_or_lt with rfl | htT
      · rcases h.ends (e a, false) (e b, true) (by simpa using hst.symm) with h1 | h1
        · simp at h1
        · rw [← hc (e a), h.involutive] at h1
          exact hne (congrArg Prod.fst h1).symm
      · exact hne (h.inner _ _ t ⟨ht0, htT⟩ 0 ⟨le_rfl, hs.2⟩ hst).1.symm
    rcases hs.2.eq_or_lt with rfl | hsT
    · rcases ht.1.eq_or_lt with rfl | ht0
      · rcases h.ends (e a, true) (e b, false) (by simpa using hst.symm) with h1 | h1
        · simp at h1
        · exact hne (congrArg Prod.fst (h1.trans (hc (e a)))).symm
      rcases ht.2.eq_or_lt with rfl | htT
      · rcases h.ends (e a, true) (e b, true) (by simpa using hst.symm) with h1 | h1
        · exact hne (congrArg Prod.fst h1).symm
        · rw [hc (e a)] at h1
          simp at h1
      · exact hne (h.inner _ _ t ⟨ht0, htT⟩ _ hs hst).1.symm
    exact hne (h.inner _ _ s ⟨hs0, hsT⟩ t ht hst.symm).1
  obtain ⟨L, hL⟩ := exists_framedLink_of_loops (P := fun a => P (e a)) (T := fun a => T (e a))
    (fun a => h.isBandPath (e a)) (fun a => hcl (e a)) hdisj
  exact ⟨L, hL.trans (e.surjective.iUnion_comp fun i => P i '' Icc 0 (T i))⟩

open Classical in
/-- The paths left when the path leaving the end `q` has been appended to the path `i`. -/
private def joinedPath (P : ι → ℝ → TangentBundle I M) (T : ι → ℝ) (i : ι) (q : ι × Bool)
    (k : {k // k ≠ q.1}) : ℝ → TangentBundle I M :=
  if k.1 = i then pathTrans (T i) (P i) (leavingPath P T q) else P k.1

open Classical in
/-- The lengths of the paths left. -/
private def joinedTime (T : ι → ℝ) (i : ι) (q : ι × Bool) (k : {k // k ≠ q.1}) : ℝ :=
  if k.1 = i then T i + T q.1 else T k.1

open Classical in
/-- An end of a path left, among the ends of the paths before. -/
private def joinedEnd (i : ι) (q : ι × Bool) (e : {k // k ≠ q.1} × Bool) : ι × Bool :=
  if e.1.1 = i ∧ e.2 = true then (q.1, !q.2) else (e.1.1, e.2)

/-- Two paths that meet at an end are joined into one, with the same points. -/
private lemma IsGluable.join_step (h : IsGluable P T m) {i : ι} {q : ι × Bool}
    (hq : m (i, true) = q) (hiq : i ≠ q.1) :
    ∃ m', IsGluable (joinedPath P T i q) (joinedTime T i q) m' ∧
      (⋃ k, joinedPath P T i q k '' Icc 0 (joinedTime T i q k)) = ⋃ k, P k '' Icc 0 (T k) := by
  classical
  obtain ⟨j, c⟩ := q
  have hmq : m (j, c) = (i, true) := by rw [← hq, h.involutive]
  have hTi := (h.isBandPath i).pos
  have hTj := (h.isBandPath j).pos
  have hj : (fun τ => P i (T i + τ)) =ᶠ[𝓝 0] leavingPath P T (j, c) := by
    simpa [hmq] using h.join (j, c)
  have hj0 : P i (T i) = leavingPath P T (j, c) 0 := by simpa using hj.self_of_nhds
  have hleave_mem : ∀ t, t ∈ Icc 0 (T j) → ∃ t' ∈ Icc 0 (T j),
      leavingPath P T (j, c) t = P j t' ∧ (t ∈ Ioo 0 (T j) → t' ∈ Ioo 0 (T j)) ∧
        t' = (if c then T j - t else t) := fun t ht => by
    cases c
    · exact ⟨t, ht, rfl, id, rfl⟩
    · exact ⟨T j - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl,
        fun h => ⟨by linarith [h.2], by linarith [h.1]⟩, rfl⟩
  have hdisj : Disjoint ((fun t => (P i t).proj) '' Ico 0 (T i))
      ((fun t => (leavingPath P T (j, c) t).proj) '' Ico 0 (T j)) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    obtain ⟨t', ht', e', hin, -⟩ := hleave_mem t (Ico_subset_Icc_self ht)
    rcases hs.1.eq_or_lt with rfl | hs0
    · rcases ht.1.eq_or_lt with rfl | ht0
      · rcases h.ends (j, c) (i, false) hst with h1 | h1
        · exact hiq (congrArg Prod.fst h1)
        · rw [hmq] at h1; simp at h1
      · exact hiq (h.inner j i t' (hin ⟨ht0, ht.2⟩) 0 ⟨le_rfl, hTi.le⟩
          (by rw [← e']; exact hst)).1.symm
    · exact hiq (h.inner i j s ⟨hs0, hs.2⟩ t' ht' (by rw [← e']; exact hst.symm)).1
  have hR : IsBandPath (pathTrans (T i) (P i) (leavingPath P T (j, c))) (T i + T j) :=
    (h.isBandPath i).trans (h.isBandPath_leavingPath (j, c)) hj hdisj
  set R := pathTrans (T i) (P i) (leavingPath P T (j, c)) with hRdef
  have hPi : ∀ k : {k // k ≠ j}, k.1 = i → joinedPath P T i (j, c) k = R ∧
      joinedTime T i (j, c) k = T i + T j := fun k hk => by simp [joinedPath, joinedTime, hk, hRdef]
  have hPo : ∀ k : {k // k ≠ j}, k.1 ≠ i → joinedPath P T i (j, c) k = P k.1 ∧
      joinedTime T i (j, c) k = T k.1 := fun k hk => by simp [joinedPath, joinedTime, hk]
  -- the correspondence of ends
  let f : {k // k ≠ j} × Bool → ι × Bool := joinedEnd i (j, c)
  have hf : ∀ e, f e ≠ (i, true) ∧ f e ≠ (j, c) := fun e => by
    obtain ⟨⟨k, hk⟩, b⟩ := e
    change k ≠ j at hk
    simp only [f, joinedEnd]
    split_ifs with h1
    · exact ⟨fun e => hiq (congrArg Prod.fst e).symm, by simp⟩
    · exact ⟨fun e => h1 (by simpa [Prod.ext_iff] using e),
        fun e => hk (congrArg Prod.fst e)⟩
  have hfi : Injective f := fun e e' he => by
    obtain ⟨⟨k, hk⟩, b⟩ := e
    obtain ⟨⟨k', hk'⟩, b'⟩ := e'
    change k ≠ j at hk
    change k' ≠ j at hk'
    simp only [f, joinedEnd] at he
    split_ifs at he with h1 h2 h2
    · simp [h1.1, h1.2, h2.1, h2.2]
    · exact absurd (congrArg Prod.fst he).symm hk'
    · exact absurd (congrArg Prod.fst he) hk
    · simpa [Prod.ext_iff, Subtype.ext_iff] using he
  have hfs : ∀ e, e ≠ (i, true) → e ≠ (j, c) → ∃ e', f e' = e := fun e h1 h2 => by
    obtain ⟨k, b⟩ := e
    by_cases hk : k = j
    · refine ⟨(⟨i, hiq⟩, true), ?_⟩
      subst hk
      have : b = !c := by cases b <;> cases c <;> simp_all
      simp [f, joinedEnd, this]
    · refine ⟨(⟨k, hk⟩, b), ?_⟩
      simp only [f, joinedEnd]
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact h1 rfl
  have hmf : ∀ e, ∃ e', f e' = m (f e) := fun e => hfs _
    (fun h1 => (hf e).2 (by rw [← h.involutive (f e), h1, hq]))
    (fun h1 => (hf e).1 (by rw [← h.involutive (f e), h1, hmq]))
  choose m' hm' using hmf
  have hstart : ∀ e, leavingPath (joinedPath P T i (j, c)) (joinedTime T i (j, c)) e
      =ᶠ[𝓝 0] leavingPath P T (f e) := fun e => by
    obtain ⟨k, b⟩ := e
    by_cases hk : k.1 = i
    · cases b
      · simpa [f, joinedEnd, hk, (hPi k hk).1] using
          pathTrans_eventuallyEq_start (Q := leavingPath P T (j, c)) hTi
      · have he := (pathTrans_eventuallyEq_end (T := T i) (P := P i)
          (Q := leavingPath P T (j, c)) hTj).comp_tendsto
            (by simpa using (continuous_neg (G := ℝ)).tendsto 0)
        filter_upwards [he] with τ hτ
        simp only [comp_apply] at hτ
        have hfe : f (k, true) = (j, !c) := by simp [f, joinedEnd, hk]
        rw [hfe, leavingPath_not, leavingPath_true]
        simp only [(hPi k hk).1, (hPi k hk).2, sub_eq_add_neg]
        exact hτ
    · have hfe : f (k, b) = (k.1, b) := by simp [f, joinedEnd, hk]
      rw [hfe]
      cases b
      · simp [(hPo k hk).1]
      · simp [(hPo k hk).1, (hPo k hk).2]
  -- values of the joined path
  have hlow : ∀ t ≤ T i, R t = P i t := fun t ht => by
    rcases ht.lt_or_eq with hlt | rfl
    · exact if_pos hlt
    · rw [hj0]; simp [R, pathTrans]
  have hhigh : ∀ t, T i ≤ t → R t = leavingPath P T (j, c) (t - T i) := fun t ht =>
    if_neg ht.not_gt
  have hjunction : ∀ l, ∀ u ∈ Icc 0 (T l), (P i (T i)).proj = (P l u).proj →
      l = i ∧ u = T i ∨ l = j ∧ u = if c then T j else 0 := fun l u hu he => by
    have hinner : u ∉ Ioo 0 (T l) := fun hu' => by
      obtain ⟨rfl, rfl⟩ := h.inner l i u hu' (T i) ⟨hTi.le, le_rfl⟩ he.symm
      exact lt_irrefl _ hu'.2
    obtain ⟨b, hb⟩ : ∃ b : Bool, u = if b then T l else 0 := by
      rcases hu.1.eq_or_lt with h0 | h0
      · exact ⟨false, by simp [← h0]⟩
      · exact ⟨true, by simpa using (hu.2.eq_or_lt).resolve_right fun h1 => hinner ⟨h0, h1⟩⟩
    have hlp : leavingPath P T (l, b) 0 = P l u := by cases b <;> simp [hb]
    rcases h.ends (i, true) (l, b) (by simpa [hlp] using he) with h1 | h1
    · obtain ⟨rfl, rfl⟩ : l = i ∧ b = true := Prod.ext_iff.1 h1
      exact .inl ⟨rfl, by simpa using hb⟩
    · rw [hq] at h1
      obtain ⟨rfl, rfl⟩ : l = j ∧ b = c := Prod.ext_iff.1 h1
      exact .inr ⟨rfl, hb⟩
  have horig : ∀ k : {k // k ≠ j}, ∀ t ∈ Icc 0 (joinedTime T i (j, c) k),
      ∃ l, ∃ u ∈ Icc 0 (T l), joinedPath P T i (j, c) k t = P l u ∧
        (k.1 ≠ i ∧ l = k.1 ∧ u = t ∨ k.1 = i ∧ t ≤ T i ∧ l = i ∧ u = t ∨
          k.1 = i ∧ T i ≤ t ∧ l = j ∧ u = if c then T j - (t - T i) else t - T i) :=
    fun k t ht => by
    by_cases hk : k.1 = i
    · rw [(hPi k hk).2] at ht
      rw [(hPi k hk).1]
      rcases le_total t (T i) with ht' | ht'
      · exact ⟨i, t, ⟨ht.1, ht'⟩, hlow t ht', .inr (.inl ⟨hk, ht', rfl, rfl⟩)⟩
      · obtain ⟨u, hu, e, -, hue⟩ := hleave_mem (t - T i) ⟨by linarith, by linarith [ht.2]⟩
        exact ⟨j, u, hu, (hhigh t ht').trans e, .inr (.inr ⟨hk, ht', rfl, hue⟩)⟩
    · rw [(hPo k hk).2] at ht
      rw [(hPo k hk).1]
      exact ⟨k.1, t, ht, rfl, .inl ⟨hk, rfl, rfl⟩⟩
  refine ⟨m', ⟨fun k => ?_, fun e => hfi (by rw [hm', hm', h.involutive]), fun e h1 =>
    h.ne_self (f e) (by rw [← hm', h1]), fun e => ?_, fun k k' s hs t ht he => ?_,
    fun e e' he => ?_⟩, ?_⟩
  · by_cases hk : k.1 = i
    · rw [(hPi k hk).1, (hPi k hk).2]; exact hR
    · rw [(hPo k hk).1, (hPo k hk).2]; exact h.isBandPath k.1
  · refine EventuallyEq.trans ?_ (hstart e).symm
    refine EventuallyEq.trans ?_ (h.join (f e))
    rw [← hm']
    exact (hstart (m' e)).comp_tendsto (by simpa using (continuous_neg (G := ℝ)).tendsto 0)
  · obtain ⟨l', u', hu', e', hcase⟩ := horig k' t ht
    rw [e'] at he
    by_cases hk : k.1 = i
    · rw [(hPi k hk).2] at hs
      rw [(hPi k hk).1] at he
      rcases lt_trichotomy s (T i) with hs' | rfl | hs'
      · rw [hlow s hs'.le] at he
        obtain ⟨rfl, rfl⟩ := h.inner i l' s ⟨hs.1, hs'⟩ u' hu' he
        rcases hcase with ⟨hne, hl, -⟩ | ⟨hk', -, -, rfl⟩ | ⟨-, -, hl, -⟩
        · exact absurd hl.symm hne
        · exact ⟨Subtype.ext (hk.trans hk'.symm), rfl⟩
        · exact absurd hl hiq
      · rw [hlow _ le_rfl] at he
        rcases hjunction l' u' hu' he with ⟨rfl, rfl⟩ | ⟨rfl, hu''⟩
        · rcases hcase with ⟨hne, hl, -⟩ | ⟨hk', -, -, e2⟩ | ⟨-, -, hl, -⟩
          · exact absurd hl.symm hne
          · exact ⟨Subtype.ext (hk.trans hk'.symm), e2⟩
          · exact absurd hl hiq
        · rcases hcase with ⟨-, hl, -⟩ | ⟨-, -, hl, -⟩ | ⟨hk', -, -, e2⟩
          · exact absurd hl.symm k'.2
          · exact absurd hl.symm hiq
          · refine ⟨Subtype.ext (hk.trans hk'.symm), ?_⟩
            cases c <;> simp at hu'' e2 <;> linarith
      · rw [hhigh s hs'.le] at he
        obtain ⟨u, hu, e, hin, hue⟩ := hleave_mem (s - T i)
          ⟨by linarith, by linarith [hs.2]⟩
        rw [e] at he
        obtain ⟨rfl, rfl⟩ := h.inner j l' u (hin ⟨by linarith, by linarith [hs.2]⟩) u' hu' he
        rcases hcase with ⟨-, hl, -⟩ | ⟨-, -, hl, -⟩ | ⟨hk', -, -, e2⟩
        · exact absurd hl.symm k'.2
        · exact absurd hl.symm hiq
        · refine ⟨Subtype.ext (hk.trans hk'.symm), ?_⟩
          cases c <;> simp at hue e2 <;> linarith
    · rw [(hPo k hk).2] at hs
      rw [(hPo k hk).1] at he
      obtain ⟨rfl, rfl⟩ := h.inner k.1 l' s hs u' hu' he
      rcases hcase with ⟨-, hl, rfl⟩ | ⟨-, -, hl, -⟩ | ⟨-, -, hl, -⟩
      · exact ⟨Subtype.ext hl, rfl⟩
      · exact absurd hl hk
      · exact absurd hl k.2
  · rw [(hstart e).self_of_nhds, (hstart e').self_of_nhds] at he
    exact (h.ends _ _ he).imp (fun h1 => hfi h1) fun h1 => hfi (h1.trans (hm' e).symm)
  · have himg : R '' Icc 0 (T i + T j) = P i '' Icc 0 (T i) ∪ P j '' Icc 0 (T j) := by
      rw [image_pathTrans hTi.le hTj.le hj0]
      congr 1
      cases c
      · rfl
      · simp only [leavingPath_true]
        rw [← image_image (P j) (fun τ => T j - τ), image_const_sub_Icc, sub_self, sub_zero]
    refine subset_antisymm (iUnion_subset fun k => ?_) (iUnion_subset fun l => ?_)
    · by_cases hk : k.1 = i
      · rw [(hPi k hk).1, (hPi k hk).2, himg]
        exact union_subset (subset_iUnion (fun l => P l '' Icc 0 (T l)) i)
          (subset_iUnion (fun l => P l '' Icc 0 (T l)) j)
      · rw [(hPo k hk).1, (hPo k hk).2]
        exact subset_iUnion (fun l => P l '' Icc 0 (T l)) k.1
    · by_cases hl : l = i ∨ l = j
      · refine subset_trans ?_ (subset_iUnion _ (⟨i, hiq⟩ : {k // k ≠ j}))
        rw [(hPi ⟨i, hiq⟩ rfl).1, (hPi ⟨i, hiq⟩ rfl).2, himg]
        rcases hl with rfl | rfl
        · exact subset_union_left
        · exact subset_union_right
      · push Not at hl
        refine subset_trans ?_ (subset_iUnion _ (⟨l, hl.2⟩ : {k // k ≠ j}))
        rw [(hPo ⟨l, hl.2⟩ hl.1).1, (hPo ⟨l, hl.2⟩ hl.1).2]

/-- **Gluing.** Gluable paths make up a framed link with their framed points. -/
theorem IsGluable.exists_framedLink [Fintype ι] (h : IsGluable P T m) :
    ∃ L : FramedLink I M, L.support = ⋃ i, P i '' Icc 0 (T i) := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | _ n ih =>
    by_cases hc : ∀ i, m (i, true) = (i, false)
    · exact h.exists_framedLink_of_closed hc
    push Not at hc
    obtain ⟨i, hi⟩ := hc
    have hiq : i ≠ (m (i, true)).1 := fun e => by
      rcases hb : (m (i, true)).2 with _ | _
      · exact hi (Prod.ext e.symm hb)
      · exact h.ne_self (i, true) (Prod.ext e.symm hb)
    obtain ⟨m', h', hU⟩ := h.join_step rfl hiq
    obtain ⟨L, hL⟩ := ih _ (hn ▸ Fintype.card_subtype_lt (x := (m (i, true)).1) (by simp)) h' rfl
    exact ⟨L, hL.trans hU⟩

end

end Canon
