import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Multiset.Filter

/-!
# Leading terms in the chord calculus

Count the chords of a diagram by the pairs of sides that they join. When no chord returns to its
side and two chords can only cross if they share a side, the skein is determined, up to a unit
and modulo diagrams of lower weight, by this count and the set of strands: crossings may be
switched and two ends on one side exchanged at the price of a unit.
-/

namespace Canon.ChordCalculus

variable {β : Type*}

/-- The pair of sides joined by a chord. -/
def sidePair (c : Port β × Port β) : Sym2 (β × Bool) := s(side c.1, side c.2)

/-- The pairs of sides joined by the chords of a list, with multiplicity. -/
def sidePairs (l : List (Port β × Port β)) : Multiset (Sym2 (β × Bool)) := ↑(l.map sidePair)

/-- A count of side pairs has no pair of equal sides, and chords realising two of its pairs only
cross if these pairs share a side. -/
def IsNoncrossing (pos : β × Bool → ℕ) (m : Multiset (Sym2 (β × Bool))) : Prop :=
  (∀ z ∈ m, ¬z.IsDiag) ∧
    ∀ x y, sidePair x ∈ m → sidePair y ∈ m → Cross pos x y →
      ∃ s, s ∈ sidePair x ∧ s ∈ sidePair y

/-- The chord side pairs of a permuted list are the same. -/
lemma sidePairs_perm {l l' : List (Port β × Port β)} (h : l.Perm l') :
    sidePairs l = sidePairs l' :=
  Multiset.coe_eq_coe.2 (h.map _)

/-- Membership in the side pairs of a list. -/
lemma mem_sidePairs {l : List (Port β × Port β)} {c : Port β × Port β} (h : c ∈ l) :
    sidePair c ∈ sidePairs l :=
  List.mem_map_of_mem h

/-- Of the three pairings of four distinct points, one crosses. -/
lemma crosses_cases {α : Type*} [LinearOrder α] {a b p q : α} (h : [a, p, b, q].Nodup) :
    Crosses (a, p) (b, q) ∨ Crosses (a, q) (b, p) ∨ Crosses (p, q) (a, b) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at h
  simp only [Crosses, Between]
  grind

/-- Being a state depends only on the ends and on the side pairs. -/
lemma IsState.of_sidePairs {disc : β × Bool → ℕ} {pre l l' : List (Port β × Port β)}
    (h : IsState disc (pre ++ l)) (hp : (ends l).Perm (ends l'))
    (hs : sidePairs l = sidePairs l') : IsState disc (pre ++ l') := by
  refine h.of_ends_perm (by simpa using hp.append_left (ends pre)) fun c hc => ?_
  obtain hc | hc := List.mem_append.1 hc
  · exact h.disc_eq c (List.mem_append.2 (.inl hc))
  obtain ⟨d, hd, hdc⟩ := List.mem_map.1 ((Multiset.coe_eq_coe.1 hs).mem_iff.2
    (List.mem_map_of_mem (f := sidePair) hc))
  have := h.disc_eq d (List.mem_append.2 (.inr hd))
  simp only [sidePair, Sym2.eq_iff] at hdc
  rcases hdc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2, this]

namespace Rules

variable {R K : Type*} [CommRing R] [Ring K] [Algebra R K] (C : Rules β R K)

/-- The two elements differ by a unit scalar, modulo diagrams with fewer than `n` chords. -/
def Agree (n : ℕ) (x y : K) : Prop := ∃ u : Rˣ, x - (u : R) • y ∈ C.lower n

variable {C} {n : ℕ} {x y z : K}

/-- Agreement is reflexive. -/
lemma Agree.refl (x : K) : C.Agree n x x := ⟨1, by simp⟩

/-- Agreement is symmetric. -/
lemma Agree.symm (h : C.Agree n x y) : C.Agree n y x := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u⁻¹, ?_⟩
  have := (C.lower n).smul_mem (-(↑u⁻¹ : R)) hu
  rwa [smul_sub, smul_smul, neg_mul, Units.inv_mul, neg_smul, neg_smul, one_smul, sub_neg_eq_add,
    neg_add_eq_sub] at this

/-- Agreement is transitive. -/
lemma Agree.trans (h : C.Agree n x y) (h' : C.Agree n y z) : C.Agree n x z := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  refine ⟨u * v, ?_⟩
  have := (C.lower n).add_mem hu ((C.lower n).smul_mem (u : R) hv)
  rwa [smul_sub, smul_smul, sub_add_sub_cancel] at this

/-- Unit multiples agree. -/
lemma Agree.of_unitMultiple (h : UnitMultiple R x y) : C.Agree n x y := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u, by simp⟩

variable (C)

/-- At a crossing one of whose smoothings has a turn, either order of the two chords agrees with
the other smoothing. -/
lemma agree_smoothing {pre post : List (Port β × Port β)} {a c b d : Port β}
    (hs : IsState C.disc (pre ++ (a, c) :: (b, d) :: post)) (hx : Cross C.pos (a, c) (b, d)) :
    ((side a = side b ∨ side c = side d) →
      C.Agree (pre.length + post.length + 2) (C.val (pre ++ (a, c) :: (b, d) :: post))
          (C.val (pre ++ (a, d) :: (c, b) :: post)) ∧
        C.Agree (pre.length + post.length + 2) (C.val (pre ++ (b, d) :: (a, c) :: post))
          (C.val (pre ++ (a, d) :: (c, b) :: post))) ∧
    ((side a = side d ∨ side c = side b) →
      C.Agree (pre.length + post.length + 2) (C.val (pre ++ (a, c) :: (b, d) :: post))
          (C.val (pre ++ (a, b) :: (c, d) :: post)) ∧
        C.Agree (pre.length + post.length + 2) (C.val (pre ++ (b, d) :: (a, c) :: post))
          (C.val (pre ++ (a, b) :: (c, d) :: post))) := by
  obtain ⟨u, v, u', v', h₁, h₂⟩ := C.val_skein pre a c b d post hs hx
  have low : ∀ x y : Port β × Port β, IsState C.disc (pre ++ x :: y :: post) →
      side x.1 = side x.2 ∨ side y.1 = side y.2 → ∀ r : R,
        r • C.val (pre ++ x :: y :: post) ∈ C.lower (pre.length + post.length + 2) := by
    intro x y hst hxy r
    refine Submodule.smul_mem _ r ?_
    have := C.val_mem_lower_of_hasTurn hst
      (hxy.elim (fun h => ⟨x, by simp, h⟩) fun h => ⟨y, by simp, h⟩)
    rwa [List.length_append, List.length_cons, List.length_cons,
      show pre.length + (post.length + 1 + 1) = pre.length + post.length + 2 by omega] at this
  rw [h₁, h₂]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := low (a, b) (c, d) (C.isState_smoothA hs hx) h
    exact ⟨⟨v, by simpa using this u⟩, ⟨v', by simpa using this u'⟩⟩
  · have := low (a, d) (c, b) (C.isState_smoothB hs hx) h
    exact ⟨⟨u, by simpa using this v⟩, ⟨u', by simpa using this v'⟩⟩

/-- Reordering the heights of the chords changes the skein by a unit, modulo lower weight. -/
theorem agree_perm {l l' : List (Port β × Port β)} (hl : IsState C.disc l)
    (hm : IsNoncrossing C.pos (sidePairs l)) (hp : l.Perm l') :
    C.Agree l.length (C.val l) (C.val l') := by
  refine perm_invariant (Q := fun m => l.Perm m)
    (P := fun m => C.Agree l.length (C.val l) (C.val m)) (fun _ _ h h' => h'.trans h) ?_ hp []
    (List.Perm.refl _) (Agree.refl _)
  intro pre x y post hpm hm'
  have hs := hl.perm hpm
  obtain ⟨a, c⟩ := x
  obtain ⟨b, d⟩ := y
  by_cases hx : Cross C.pos (a, c) (b, d)
  · have hlen : l.length = pre.length + post.length + 2 := by
      rw [hpm.length_eq]; simp; omega
    rw [hlen] at hm' ⊢
    have hsh := hm.2 (a, c) (b, d) (mem_sidePairs (hpm.mem_iff.2 (by simp)))
      (mem_sidePairs (hpm.mem_iff.2 (by simp))) hx
    simp only [sidePair, Sym2.mem_iff] at hsh
    have : (side a = side b ∨ side c = side d) ∨ side a = side d ∨ side c = side b := by
      obtain ⟨s, rfl | rfl, h | h⟩ := hsh <;> simp [h]
    obtain h | h := this
    · exact hm'.trans (((C.agree_smoothing hs hx).1 h).1.trans
        ((C.agree_smoothing hs hx).1 h).2.symm)
    · exact hm'.trans (((C.agree_smoothing hs hx).2 h).1.trans
        ((C.agree_smoothing hs hx).2 h).2.symm)
  · exact hm'.trans ((Agree.of_unitMultiple (C.val_comm pre _ _ post hs hx)).symm)

/-- Two chords may exchange their ends on one side at the price of a unit, modulo lower weight. -/
theorem agree_exchange {pre post : List (Port β × Port β)} {a p b q : Port β}
    (hs : IsState C.disc (pre ++ (a, p) :: (b, q) :: post)) (hpq : side p = side q)
    (ha : side a ≠ side p) (hb : side b ≠ side p) :
    C.Agree (pre.length + post.length + 2) (C.val (pre ++ (a, p) :: (b, q) :: post))
      (C.val (pre ++ (a, q) :: (b, p) :: post)) := by
  have hs' : IsState C.disc (pre ++ (a, q) :: (b, p) :: post) :=
    hs.of_ends_perm (ends_middle_perm (List.Perm.cons a
      (((List.Perm.swap b p [q]).trans ((List.Perm.swap q p []).cons b)).trans
        (List.Perm.swap q b [p])))) fun e he => by
      simp only [List.mem_append, List.mem_cons] at he
      have h1 : C.disc (side a) = C.disc (side p) := hs.disc_eq (a, p) (by simp)
      have h2 : C.disc (side b) = C.disc (side q) := hs.disc_eq (b, q) (by simp)
      rcases he with h | rfl | rfl | h
      · exact hs.disc_eq e (by simp [h])
      · exact h1.trans (congrArg _ hpq)
      · exact h2.trans (congrArg _ hpq.symm)
      · exact hs.disc_eq e (by simp [h])
  have hnd : [key C.pos a, key C.pos p, key C.pos b, key C.pos q].Nodup := by
    refine (hs.nodup.map (key_injective C.pos_injective)).sublist ?_
    simp
  obtain hx | hx | hx := crosses_cases hnd
  · refine ((C.agree_smoothing hs hx).1 (.inr hpq)).1.trans (Agree.of_unitMultiple ?_)
    simpa using C.val_flip (pre ++ [(a, q)]) b p post (by simpa using hs')
  · refine (((C.agree_smoothing hs' hx).1 (.inr hpq.symm)).1.trans (Agree.of_unitMultiple ?_)).symm
    simpa using C.val_flip (pre ++ [(a, p)]) b q post (by simpa using hs)
  · rcases side_eq_of_cross C.pos_injective hpq hx with h | h
    · exact absurd h ha
    · exact absurd h hb

/-- Diagrams on the same strands with the same count of side pairs agree up to a unit, modulo
lower weight, when this count is noncrossing. -/
theorem agree_of_sidePairs_eq {l l' : List (Port β × Port β)} (hl : IsState C.disc l)
    (hm : IsNoncrossing C.pos (sidePairs l)) (he : (ends l).Perm (ends l'))
    (hs : sidePairs l = sidePairs l') : C.Agree l.length (C.val l) (C.val l') := by
  suffices h : ∀ pre, IsState C.disc (pre ++ l) → IsNoncrossing C.pos (sidePairs (pre ++ l)) →
      C.Agree (pre ++ l).length (C.val (pre ++ l)) (C.val (pre ++ l')) from h [] hl hm
  clear hl hm
  induction l' generalizing l with
  | nil =>
    have : l = [] := List.map_eq_nil_iff.1 (List.perm_nil.1 (Multiset.coe_eq_coe.1 hs))
    subst this
    exact fun pre _ _ => Agree.refl _
  | cons c' r' ih =>
    intro pre hst hnc
    obtain ⟨c, hc, hcc⟩ := List.mem_map.1
      ((Multiset.coe_eq_coe.1 hs).mem_iff.2 (by simp : sidePair c' ∈ (c' :: r').map sidePair))
    obtain ⟨r, hr⟩ : ∃ r, l.Perm (c :: r) := by
      classical exact ⟨_, List.perm_cons_erase hc⟩
    obtain ⟨a', b'⟩ := c'
    set N := (pre ++ l).length with hN
    -- `x` keeps its sides while one of its ends is exchanged for `q`
    have step : ∀ (x : Port β × Port β) (s : List (Port β × Port β)) (q : Port β),
        (ends l).Perm (ends (x :: s)) → sidePairs l = sidePairs (x :: s) →
        C.Agree N (C.val (pre ++ l)) (C.val (pre ++ x :: s)) → q ∈ ends (x :: s) →
        side q = side x.2 → ∃ t, (ends l).Perm (ends ((x.1, q) :: t)) ∧
          sidePairs l = sidePairs ((x.1, q) :: t) ∧
          C.Agree N (C.val (pre ++ l)) (C.val (pre ++ (x.1, q) :: t)) := by
      intro x s q hes hps hag hq hside
      obtain ⟨a, p⟩ := x
      have hne : ∀ e ∈ (a, p) :: s, side e.1 ≠ side e.2 := fun e he hh => hnc.1 (sidePair e)
        (by
          have := mem_sidePairs he
          rw [← hps] at this
          simpa [sidePairs] using Or.inr this) hh
      simp only [ends_cons, List.mem_cons] at hq
      rcases hq with rfl | rfl | hq
      · exact absurd hside (hne _ List.mem_cons_self)
      · exact ⟨s, hes, hps, hag⟩
      obtain ⟨e, he, hqe⟩ := List.mem_flatMap.1 hq
      obtain ⟨t, ht⟩ : ∃ t, s.Perm (e :: t) := by classical exact ⟨_, List.perm_cons_erase he⟩
      have hp1 : (pre ++ (a, p) :: s).Perm (pre ++ (a, p) :: e :: t) := (ht.cons _).append_left _
      have hsx : IsState C.disc (pre ++ (a, p) :: s) := hst.of_sidePairs hes hps
      have hlenS : (pre ++ (a, p) :: s).length = N := by
        have := congrArg Multiset.card hps
        simp [sidePairs] at this
        simp [hN, this]
      have hncS : IsNoncrossing C.pos (sidePairs (pre ++ (a, p) :: s)) := by
        simpa [sidePairs, ← Multiset.coe_add, show ((s.map sidePair).cons (sidePair (a, p)) :
          Multiset (Sym2 (β × Bool))) = sidePairs l from hps.symm] using hnc
      have hag1 := hag.trans (hlenS ▸ C.agree_perm hsx hncS hp1)
      -- direct `e` towards `q`
      obtain ⟨b, hbe, hag2, hse, hsp⟩ : ∃ b, side b ≠ side q ∧
          C.Agree N (C.val (pre ++ l)) (C.val (pre ++ (a, p) :: (b, q) :: t)) ∧
          (ends l).Perm (ends ((a, p) :: (b, q) :: t)) ∧
          sidePairs l = sidePairs ((a, p) :: (b, q) :: t) := by
        have hes' : (ends l).Perm (ends ((a, p) :: e :: t)) := hes.trans (ends_perm (ht.cons _))
        have hps' := hps.trans (sidePairs_perm (ht.cons _))
        have hne' := hne e (List.mem_cons_of_mem _ (ht.mem_iff.2 List.mem_cons_self))
        obtain ⟨e₁, e₂⟩ := e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
        rcases hqe with rfl | rfl
        · refine ⟨e₂, hne'.symm, hag1.trans (Agree.of_unitMultiple ?_).symm, ?_, ?_⟩
          · simpa using C.val_flip (pre ++ [(a, p)]) q e₂ t (by simpa using hsx.perm hp1)
          · refine hes'.trans ?_
            simpa using ((List.Perm.swap e₂ q (ends t)).cons p).cons a
          · simpa [sidePairs, sidePair, Sym2.eq_swap] using hps'
        · exact ⟨e₁, hne', hag1, hes', hps'⟩
      have hst2 : IsState C.disc (pre ++ (a, p) :: (b, q) :: t) := hst.of_sidePairs hse hsp
      have hlen2 : pre.length + t.length + 2 = N := by
        rw [← hlenS]; simp [ht.length_eq]; omega
      refine ⟨(b, p) :: t, ?_, ?_, hag2.trans (hlen2 ▸ C.agree_exchange hst2 hside.symm
        (hne (a, p) List.mem_cons_self) (hside ▸ hbe))⟩
      · refine hse.trans ?_
        simpa using (((List.Perm.swap b p _).trans ((List.Perm.swap q p _).cons b)).trans
          (List.Perm.swap q b _)).cons a
      · rw [hsp]
        simp only [sidePairs, sidePair, List.map_cons, hside]
    -- start: bring `c` to the front and direct it as the target
    have hl0 : (ends l).Perm (ends (c :: r)) := ends_perm hr
    have hag0 : C.Agree N (C.val (pre ++ l)) (C.val (pre ++ c :: r)) :=
      C.agree_perm hst hnc (hr.append_left pre)
    have hst0 : IsState C.disc (pre ++ c :: r) := hst.perm (hr.append_left pre)
    obtain ⟨c₁, c₂, hc1, hc2, hlc, hag⟩ : ∃ c₁ c₂, side c₁ = side a' ∧ side c₂ = side b' ∧
        (ends l).Perm (ends ((c₁, c₂) :: r)) ∧
        C.Agree N (C.val (pre ++ l)) (C.val (pre ++ (c₁, c₂) :: r)) := by
      obtain ⟨c₁, c₂⟩ := c
      simp only [sidePair, Sym2.eq_iff] at hcc
      rcases hcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨c₁, c₂, h1, h2, hl0, hag0⟩
      · exact ⟨c₂, c₁, h2, h1, hl0.trans (List.Perm.swap c₂ c₁ _),
          hag0.trans (Agree.of_unitMultiple (C.val_flip pre c₁ c₂ r hst0)).symm⟩
    have hps1 : sidePairs l = sidePairs ((c₁, c₂) :: r) := by
      rw [sidePairs_perm hr]
      simp only [sidePairs, List.map_cons, hcc]
      simp [sidePair, hc1, hc2]
    obtain ⟨t₁, he₁, hp₁, hag₁⟩ := step (c₁, c₂) r b' hlc hps1 hag
      (hlc.mem_iff.1 (he.mem_iff.2 (by simp))) hc2.symm
    have hst1 : IsState C.disc (pre ++ (c₁, b') :: t₁) := hst.of_sidePairs he₁ hp₁
    obtain ⟨t₂, he₂, hp₂, hag₂⟩ := step (b', c₁) t₁ a' (he₁.trans (List.Perm.swap b' c₁ _))
      (hp₁.trans (by simp [sidePairs, sidePair, Sym2.eq_swap]))
      (hag₁.trans (Agree.of_unitMultiple (C.val_flip pre c₁ b' t₁ hst1)).symm)
      ((he₁.trans (List.Perm.swap b' c₁ _)).mem_iff.1 (he.mem_iff.2 (by simp))) hc1.symm
    have hst2 : IsState C.disc (pre ++ (b', a') :: t₂) := hst.of_sidePairs he₂ hp₂
    have hag₃ : C.Agree N (C.val (pre ++ l)) (C.val (pre ++ (a', b') :: t₂)) :=
      hag₂.trans (Agree.of_unitMultiple (C.val_flip pre b' a' t₂ hst2)).symm
    have he₃ : (ends l).Perm (ends ((a', b') :: t₂)) := he₂.trans (List.Perm.swap a' b' _)
    have hp₃ : sidePairs l = sidePairs ((a', b') :: t₂) :=
      hp₂.trans (by simp [sidePairs, sidePair, Sym2.eq_swap])
    have hrec := ih (l := t₂)
      (by simpa [List.perm_cons] using he₃.symm.trans he)
      (by simpa [sidePairs] using hp₃.symm.trans hs) (pre ++ [(a', b')])
      (by simpa using (hst.of_sidePairs he₃ hp₃ : IsState C.disc (pre ++ (a', b') :: t₂)))
      (by
        have e1 : sidePairs (pre ++ [(a', b')] ++ t₂) = sidePairs (pre ++ l) := by
          rw [sidePairs, sidePairs, List.map_append (l₂ := l), ← Multiset.coe_add,
            show ((l.map sidePair : List _) : Multiset _) = sidePairs l from rfl, hp₃]
          simp [sidePairs, ← Multiset.coe_add]
        rwa [e1])
    have hlen : (pre ++ [(a', b')] ++ t₂).length = N := by
      have := congrArg Multiset.card hp₃
      simp [sidePairs] at this
      simp [hN, this]
    rw [hlen] at hrec
    simpa using hag₃.trans (by simpa using hrec)

end Rules

end Canon.ChordCalculus
