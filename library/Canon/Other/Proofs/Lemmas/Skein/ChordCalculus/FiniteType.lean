import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.LeadingTerm
import Mathlib.RingTheory.FiniteType
import Mathlib.Order.WellQuasiOrder
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin

/-!
# Finitely many ordered monomials span in the chord calculus

The counts of side pairs of crossingless diagrams without turns form, for each noncrossing set
of pairs, a monoid of lattice points. By Dickson's lemma these counts have finitely many minimal
non-zero members, and a diagram with a decomposable count is, up to a unit and modulo lower
weight, a product of diagrams with minimal counts in any order. So the ordered monomials in
finitely many diagrams span all diagrams; this is the combinatorial core of Bullock's theorem.
-/

namespace Canon.ChordCalculus

variable {β : Type*}

open Classical in
/-- The number of ends on a side in a count of side pairs without equal sides. -/
noncomputable def sideDegree (m : Multiset (Sym2 (β × Bool))) (s : β × Bool) : ℕ :=
  m.countP (s ∈ ·)

/-- The two sides of every band receive the same number of ends. -/
def IsBalanced (m : Multiset (Sym2 (β × Bool))) : Prop :=
  ∀ b, sideDegree m (b, false) = sideDegree m (b, true)

/-- Each pair of the count joins sides of one disc. -/
def IsInDiscs (disc : β × Bool → ℕ) (m : Multiset (Sym2 (β × Bool))) : Prop :=
  ∀ s t, s(s, t) ∈ m → disc s = disc t

/-- The strands of a diagram are, in each band, those numbered from `lo` on, `n` of them. -/
def HasStrands (l : List (Port β × Port β)) (lo n : β → ℕ) : Prop :=
  ∀ p : Port β, p ∈ ends l ↔ lo p.1.1 ≤ p.1.2 ∧ p.1.2 < lo p.1.1 + n p.1.1

/-- The count of side pairs of two juxtaposed diagrams is the sum of theirs. -/
lemma sidePairs_append (l l' : List (Port β × Port β)) :
    sidePairs (l ++ l') = sidePairs l + sidePairs l' := by
  simp [sidePairs, ← Multiset.coe_add]

open Classical in
/-- The side degree is additive. -/
lemma sideDegree_add (m m' : Multiset (Sym2 (β × Bool))) (s : β × Bool) :
    sideDegree (m + m') s = sideDegree m s + sideDegree m' s :=
  Multiset.countP_add ..

open Classical in
/-- Without turns, the ends on a side are counted by the side pairs. -/
lemma countP_side {l : List (Port β × Port β)} (h : ∀ c ∈ l, side c.1 ≠ side c.2)
    (s : β × Bool) : (ends l).countP (fun p => side p = s) = sideDegree (sidePairs l) s := by
  induction l with
  | nil => simp [sideDegree, sidePairs]
  | cons c l ih =>
    have hc := h c List.mem_cons_self
    have e : sidePairs (c :: l) = sidePair c ::ₘ sidePairs l := rfl
    rw [e, ends_cons]
    simp only [sideDegree] at ih ⊢
    rw [Multiset.countP_cons, ← ih fun d hd => h d (List.mem_cons_of_mem _ hd)]
    simp only [sidePair, Sym2.mem_iff, List.countP_cons, decide_eq_true_eq]
    grind

/-- The count of a diagram without turns is balanced. -/
lemma IsState.isBalanced {disc : β × Bool → ℕ} {l : List (Port β × Port β)} (hl : IsState disc l)
    (h : ∀ c ∈ l, side c.1 ≠ side c.2) : IsBalanced (sidePairs l) := by
  classical
  intro b
  rw [← countP_side h, ← countP_side h]
  have hp : ((ends l).map partner).Perm (ends l) := by
    refine (List.perm_ext_iff_of_nodup ((hl.nodup.map ?_)) hl.nodup).2 fun p => ?_
    · intro p q hpq
      have := congrArg partner hpq
      simpa [partner] using this
    · simp only [List.mem_map]
      refine ⟨fun ⟨q, hq, e⟩ => e ▸ hl.partner_mem q hq,
        fun hp => ⟨partner p, hl.partner_mem p hp, ?_⟩⟩
      simp [partner]
  conv_lhs => rw [← hp.countP_eq]
  rw [List.countP_map]
  refine List.countP_congr fun p _ => ?_
  obtain ⟨⟨b', j⟩, e⟩ := p
  cases e <;> simp [partner, side]

/-- When four sides are distinct, chords cross as their sides are placed. -/
lemma cross_iff_pos {pos : β × Bool → ℕ} (h : Function.Injective pos) {x y : Port β × Port β}
    (h1 : side y.1 ≠ side x.1) (h2 : side y.1 ≠ side x.2) (h3 : side y.2 ≠ side x.1)
    (h4 : side y.2 ≠ side x.2) :
    Cross pos x y ↔ Crosses (pos (side x.1), pos (side x.2)) (pos (side y.1), pos (side y.2)) := by
  have e1 := h.ne h1
  have e2 := h.ne h2
  have e3 := h.ne h3
  have e4 := h.ne h4
  simp only [Cross, Crosses, Between, Prod.map_fst, Prod.map_snd, key, Prod.Lex.toLex_lt_toLex]
  simp only [e1, e2, e3, e4, e1.symm, e2.symm, e3.symm, e4.symm, false_and, or_false]

/-- The count of a crossingless diagram without turns is noncrossing. -/
lemma isNoncrossing_sidePairs {pos : β × Bool → ℕ} (h : Function.Injective pos)
    {l : List (Port β × Port β)} (hc : IsCrossingless pos l) (ht : ¬HasTurn l) :
    IsNoncrossing pos (sidePairs l) := by
  refine ⟨?_, fun x y hx hy hxy => ?_⟩
  · intro z hz hd
    obtain ⟨c, hcl, rfl⟩ := List.mem_map.1 (show z ∈ l.map sidePair from hz)
    exact ht ⟨c, hcl, hd⟩
  by_contra hsh
  obtain ⟨x', hx', ex⟩ := List.mem_map.1 (show sidePair x ∈ l.map sidePair from hx)
  obtain ⟨y', hy', ey⟩ := List.mem_map.1 (show sidePair y ∈ l.map sidePair from hy)
  have hd : ∀ u v : Port β × Port β, sidePair u = sidePair x → sidePair v = sidePair y →
      side v.1 ≠ side u.1 ∧ side v.1 ≠ side u.2 ∧ side v.2 ≠ side u.1 ∧ side v.2 ≠ side u.2 := by
    intro u v hu hv
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> apply hsh
    · exact ⟨side u.1, hu ▸ Sym2.mem_mk_left _ _, hv ▸ e ▸ Sym2.mem_mk_left _ _⟩
    · exact ⟨side u.2, hu ▸ Sym2.mem_mk_right _ _, hv ▸ e ▸ Sym2.mem_mk_left _ _⟩
    · exact ⟨side u.1, hu ▸ Sym2.mem_mk_left _ _, hv ▸ e ▸ Sym2.mem_mk_right _ _⟩
    · exact ⟨side u.2, hu ▸ Sym2.mem_mk_right _ _, hv ▸ e ▸ Sym2.mem_mk_right _ _⟩
  obtain ⟨a1, a2, a3, a4⟩ := hd x y rfl rfl
  obtain ⟨b1, b2, b3, b4⟩ := hd x' y' ex ey
  rw [cross_iff_pos h a1 a2 a3 a4] at hxy
  refine hc x' hx' y' hy' ((cross_iff_pos h b1 b2 b3 b4).2 ?_)
  simp only [sidePair, Sym2.eq_iff] at ex ey
  rcases ex with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases ey with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
    rw [e1, e2, e3, e4]
  · exact hxy
  · exact (crosses_swap_right _ (pos (side y.1), pos (side y.2))).2 hxy
  · exact (crosses_swap_left (pos (side x.1), pos (side x.2)) _).2 hxy
  · exact (crosses_swap_left (pos (side x.1), pos (side x.2)) _).2
      ((crosses_swap_right _ (pos (side y.1), pos (side y.2))).2 hxy)

open Classical in
/-- Given ports with the prescribed number on every side, chords with prescribed side pairs
match them up. -/
lemma exists_chords (zs : List (Sym2 (β × Bool))) (hd : ∀ z ∈ zs, ¬z.IsDiag) (P : Finset (Port β))
    (hP : ∀ s, (P.filter fun p => side p = s).card = sideDegree ↑zs s) :
    ∃ l, (ends l).Nodup ∧ (∀ p, p ∈ ends l ↔ p ∈ P) ∧ sidePairs l = ↑zs := by
  induction zs generalizing P with
  | nil =>
    refine ⟨[], List.nodup_nil, fun p => ?_, rfl⟩
    have := hP (side p)
    simp only [sideDegree, Multiset.coe_nil, Multiset.countP_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff] at this
    simp only [ends_nil, List.not_mem_nil, false_iff]
    exact fun hp => this hp rfl
  | cons z zs ih =>
    induction z using Sym2.ind with
    | _ s t =>
    have hst : s ≠ t := fun h => hd s(s, t) List.mem_cons_self h
    have hdeg : ∀ u, sideDegree (↑(s(s, t) :: zs) : Multiset _) u =
        sideDegree ↑zs u + if u = s ∨ u = t then 1 else 0 := fun u => by
      simp [sideDegree, ← Multiset.cons_coe, Multiset.countP_cons]
    have pick : ∀ u, u = s ∨ u = t → ∃ p ∈ P, side p = u := fun u hu => by
      have := hP u
      rw [hdeg, if_pos hu] at this
      obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < (P.filter fun p => side p = u).card)
      exact ⟨p, Finset.mem_filter.1 hp⟩
    obtain ⟨p, hp, hps⟩ := pick s (.inl rfl)
    obtain ⟨q, hq, hqt⟩ := pick t (.inr rfl)
    have hpq : p ≠ q := fun h => hst (hps ▸ hqt ▸ h ▸ rfl)
    obtain ⟨l, hl1, hl2, hl3⟩ := ih (fun z hz => hd z (List.mem_cons_of_mem _ hz))
      ((P.erase p).erase q) fun u => by
        have := hP u
        rw [hdeg] at this
        rw [Finset.filter_erase, Finset.filter_erase, Finset.card_erase_eq_ite,
          Finset.card_erase_eq_ite]
        simp only [Finset.mem_erase, Finset.mem_filter]
        split_ifs at this ⊢ <;> grind
    refine ⟨(p, q) :: l, ?_, fun r => ?_, ?_⟩
    · simp [hl1, hl2, hpq]
    · simp only [ends_cons, List.mem_cons, hl2, Finset.mem_erase]
      grind
    · simp only [sidePairs] at hl3
      simp [sidePairs, sidePair, hps, hqt, ← Multiset.cons_coe, hl3]

/-- A balanced count without equal sides is realised on any given strand numbers. -/
lemma exists_state [Fintype β] {disc : β × Bool → ℕ} {m : Multiset (Sym2 (β × Bool))}
    (hd : ∀ z ∈ m, ¬z.IsDiag) (hb : IsBalanced m) (hi : IsInDiscs disc m) (lo : β → ℕ) :
    ∃ l, IsState disc l ∧
      HasStrands l lo (fun b => sideDegree m (b, false)) ∧ sidePairs l = m := by
  classical
  obtain ⟨zs, rfl⟩ := Quot.exists_rep m
  set P : Finset (Port β) := ((Finset.univ : Finset β).biUnion fun b =>
    (Finset.Ico (lo b) (lo b + sideDegree (↑zs : Multiset _) (b, false))).image (Prod.mk b)) ×ˢ
      Finset.univ with hPdef
  have hP : ∀ p : Port β, p ∈ P ↔ lo p.1.1 ≤ p.1.2 ∧
      p.1.2 < lo p.1.1 + sideDegree (↑zs : Multiset _) (p.1.1, false) := by
    rintro ⟨⟨b, j⟩, e⟩
    simp [hPdef]
  obtain ⟨l, h1, h2, h3⟩ := exists_chords zs hd P fun ⟨b, e⟩ => by
    have : P.filter (fun p => side p = (b, e)) =
        (Finset.Ico (lo b) (lo b + sideDegree (↑zs : Multiset _) (b, false))).image
          fun j => ((b, j), e) := by
      ext ⟨⟨b', j⟩, e'⟩
      simp only [Finset.mem_filter, hP, side, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
      constructor
      · rintro ⟨h', rfl, rfl⟩
        exact ⟨j, h', ⟨rfl, rfl⟩, rfl⟩
      · rintro ⟨i, hi, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨hi, rfl, rfl⟩
    rw [this, Finset.card_image_of_injective _ fun i j h => by simpa using h, Nat.card_Ico,
      add_tsub_cancel_left]
    cases e
    · rfl
    · exact hb b
  refine ⟨l, ⟨h1, fun p hp => ?_, fun c hc => hi _ _ (?_ : sidePair c ∈ _)⟩,
    fun p => (h2 p).trans (hP p), h3⟩
  case refine_2 =>
    have := mem_sidePairs hc
    rwa [h3] at this
  rw [h2, hP] at hp ⊢
  exact hp

/-- Relabelling the strands injectively band by band gives a state with the same side pairs. -/
lemma IsState.map_relabel {disc : β × Bool → ℕ} {l : List (Port β × Port β)} (hl : IsState disc l)
    {f : β → ℕ → ℕ} (hf : ∀ b, Set.InjOn (f b) {j | ((b, j), false) ∈ ends l}) :
    IsState disc (l.map (Prod.map (relabel f) (relabel f))) ∧
      ends (l.map (Prod.map (relabel f) (relabel f))) = (ends l).map (relabel f) ∧
      sidePairs (l.map (Prod.map (relabel f) (relabel f))) = sidePairs l := by
  have hfalse : ∀ p : Port β, p ∈ ends l → (p.1, false) ∈ ends l := by
    rintro ⟨t, e⟩ hp
    cases e
    · exact hp
    · exact hl.partner_mem _ hp
  have hends : ends (l.map (Prod.map (relabel f) (relabel f))) = (ends l).map (relabel f) := by
    simp [ends, List.map_flatMap, List.flatMap_map]
  refine ⟨⟨?_, fun p hp => ?_, fun c hc => ?_⟩, hends, ?_⟩
  · rw [hends]
    refine hl.nodup.map_on ?_
    rintro ⟨⟨b, i⟩, e⟩ hp ⟨⟨b', j⟩, e'⟩ hq h
    simp only [relabel, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, hij⟩, rfl⟩ := h
    rw [hf b (hfalse _ hp) (hfalse _ hq) hij]
  · rw [hends, List.mem_map] at hp ⊢
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨partner q, hl.partner_mem q hq, rfl⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    exact hl.disc_eq d hd
  · simp only [sidePairs, List.map_map]
    congr 1

open Classical in
/-- A diagram is relabelled onto the first strands of each band. -/
lemma IsState.exists_relabel {disc : β × Bool → ℕ} {l : List (Port β × Port β)}
    (hl : IsState disc l) (h : ∀ c ∈ l, side c.1 ≠ side c.2) :
    ∃ f : β → ℕ → ℕ, (∀ b, StrictMonoOn (f b) {j | ((b, j), false) ∈ ends l}) ∧
      IsState disc (l.map (Prod.map (relabel f) (relabel f))) ∧
      sidePairs (l.map (Prod.map (relabel f) (relabel f))) = sidePairs l ∧
      HasStrands (l.map (Prod.map (relabel f) (relabel f))) (fun _ => 0)
        fun b => sideDegree (sidePairs l) (b, false) := by
  have hfalse : ∀ p : Port β, p ∈ ends l ↔ (p.1, false) ∈ ends l := by
    rintro ⟨t, e⟩
    cases e
    · rfl
    · exact ⟨fun h => hl.partner_mem _ h, fun h => hl.partner_mem _ h⟩
  let S : β → Finset ℕ := fun b =>
    ((ends l).filter fun p => side p = (b, false)).toFinset.image fun p => p.1.2
  have hS : ∀ b j, j ∈ S b ↔ ((b, j), false) ∈ ends l := by
    intro b j
    simp [S, side]
  have hcard : ∀ b, (S b).card = sideDegree (sidePairs l) (b, false) := fun b => by
    rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup (hl.nodup.filter _),
      ← List.countP_eq_length_filter, countP_side h]
    intro p hp q hq hpq
    simp [side] at hp hq
    obtain ⟨⟨b1, j1⟩, e1⟩ := p
    obtain ⟨⟨b2, j2⟩, e2⟩ := q
    simp_all
  refine ⟨fun b j => ((S b).filter (· < j)).card, ?_⟩
  have hmono : ∀ b, StrictMonoOn (fun j => ((S b).filter (· < j)).card) (S b : Set ℕ) := by
    intro b i hi j _ hij
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => ?_).2
      ⟨i, Finset.mem_filter.2 ⟨hi, hij⟩, fun h => lt_irrefl i (Finset.mem_filter.1 h).2⟩)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨h1, h2.trans hij⟩
  have himage : ∀ b, (S b).image (fun j => ((S b).filter (· < j)).card) =
      Finset.range (S b).card := by
    refine fun b => Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (Finset.card_lt_card
        (Finset.filter_ssubset.2 ⟨j, hj, lt_irrefl j⟩))
    · rw [Finset.card_range, Finset.card_image_of_injOn (hmono b).injOn]
  set f : β → ℕ → ℕ := fun b j => ((S b).filter (· < j)).card with hf
  obtain ⟨hst, hends, hsp⟩ := hl.map_relabel (f := f)
    fun b => (hmono b).injOn.mono fun j hj => (hS b j).2 hj
  refine ⟨fun b => (hmono b).mono fun j hj => (hS b j).2 hj, hst, hsp, ?_⟩
  · rintro ⟨⟨b, j⟩, e⟩
    rw [hends, List.mem_map]
    simp only [zero_add, zero_le, true_and]
    rw [← hcard, ← Finset.mem_range, ← himage, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨b', i⟩, e'⟩, hq, heq⟩
      simp only [relabel, Prod.mk.injEq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact ⟨i, (hS _ i).2 ((hfalse _).1 hq), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨((b, i), e), (hfalse _).2 ((hS b i).1 hi), rfl⟩

namespace Rules

variable {R K : Type*} [CommRing R] [Ring K] [Algebra R K] (C : Rules β R K)

/-- A count that a crossingless diagram without turns can have. -/
def IsGood (m : Multiset (Sym2 (β × Bool))) : Prop :=
  IsBalanced m ∧ IsNoncrossing C.pos m ∧ IsInDiscs C.disc m

variable {C} in
/-- A balanced part of a good count is good. -/
lemma IsGood.mono {m m' : Multiset (Sym2 (β × Bool))} (h : C.IsGood m) (hle : m' ≤ m)
    (hb : IsBalanced m') : C.IsGood m' :=
  ⟨hb, ⟨fun z hz => h.2.1.1 z (Multiset.mem_of_le hle hz),
    fun x y hx hy => h.2.1.2 x y (Multiset.mem_of_le hle hx) (Multiset.mem_of_le hle hy)⟩,
    fun s t hz => h.2.2 s t (Multiset.mem_of_le hle hz)⟩

variable [Fintype β]

/-- A chosen diagram with a given good count, on the first strands of each band. -/
noncomputable def rep {m : Multiset (Sym2 (β × Bool))} (h : C.IsGood m) :
    List (Port β × Port β) :=
  (exists_state h.2.1.1 h.1 h.2.2 fun _ => 0).choose

/-- The properties of the chosen diagram. -/
lemma rep_spec {m : Multiset (Sym2 (β × Bool))} (h : C.IsGood m) : IsState C.disc (C.rep h) ∧
    HasStrands (C.rep h) (fun _ => 0) (fun b => sideDegree m (b, false)) ∧
    sidePairs (C.rep h) = m :=
  (exists_state h.2.1.1 h.1 h.2.2 fun _ => 0).choose_spec

/-- Every diagram with a good count agrees with the chosen one. -/
lemma agree_rep {l : List (Port β × Port β)} (hl : IsState C.disc l)
    {m : Multiset (Sym2 (β × Bool))} (hs : sidePairs l = m) (hm : C.IsGood m) :
    C.Agree l.length (C.val l) (C.val (C.rep hm)) := by
  have hside : ∀ c ∈ l, side c.1 ≠ side c.2 := fun c hc e =>
    hm.2.1.1 (sidePair c) (hs ▸ mem_sidePairs hc) e
  obtain ⟨f, hf, hst, hsp, hfill⟩ := hl.exists_relabel hside
  obtain ⟨h1, h2, h3⟩ := C.rep_spec hm
  refine (Agree.of_unitMultiple (C.val_relabel l f hl hf)).symm.trans ?_
  have := C.agree_of_sidePairs_eq hst (hsp.trans hs ▸ hm.2.1)
    ((List.perm_ext_iff_of_nodup hst.nodup h1.nodup).2 fun p => (hfill p).trans
      ((h2 p).trans (by rw [hs])).symm) ((hsp.trans hs).trans h3.symm)
  simpa using this

omit [Fintype β] in
/-- The product of two diagrams is their juxtaposition, the second moved onto further strands. -/
lemma exists_juxtapose {l l' : List (Port β × Port β)} (hl : IsState C.disc l)
    (hl' : IsState C.disc l') : ∃ f : β → ℕ → ℕ,
      IsState C.disc (l ++ l'.map (Prod.map (relabel f) (relabel f))) ∧
      UnitMultiple R (C.val (l ++ l'.map (Prod.map (relabel f) (relabel f))))
        (C.val l * C.val l') := by
  classical
  set M := ((ends l).toFinset.image fun p => p.1.2 + 1).sup id with hM
  have hlt : ∀ p ∈ ends l, p.1.2 < M := fun p hp => by
    have : p.1.2 + 1 ≤ M :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (List.mem_toFinset.2 hp))
    omega
  let f : β → ℕ → ℕ := fun _ j => M + j
  have hmono : ∀ b, StrictMonoOn (f b) {j | ((b, j), false) ∈ ends l'} :=
    fun _ _ _ _ _ h => Nat.add_lt_add_left h M
  obtain ⟨hst, hends, -⟩ := hl'.map_relabel (f := f) fun b => (hmono b).injOn
  set l₂ := l'.map (Prod.map (relabel f) (relabel f))
  have hu : IsState C.disc (l ++ l₂) := by
    refine ⟨?_, fun p hp => ?_, fun c hc => ?_⟩
    · rw [ends_append, List.nodup_append]
      refine ⟨hl.nodup, hst.nodup, ?_⟩
      rintro p hp q hq rfl
      rw [hends, List.mem_map] at hq
      obtain ⟨q, -, rfl⟩ := hq
      have := hlt _ hp
      simp [relabel, f] at this
    · rw [ends_append, List.mem_append] at hp ⊢
      exact hp.imp (hl.partner_mem p) (hst.partner_mem p)
    · exact (List.mem_append.1 hc).elim (hl.disc_eq c) (hst.disc_eq c)
  obtain ⟨u, hu₁⟩ := C.val_append l l₂ hl hst hu
  obtain ⟨v, hv⟩ := C.val_relabel l' f hl' hmono
  exact ⟨f, hu, u * v, by rw [hu₁, hv, mul_smul_comm, smul_smul, Units.val_mul]⟩

omit [Fintype β] in
/-- The product of two diagrams is a diagram: the second is moved onto further strands. -/
lemma exists_mul {l l' : List (Port β × Port β)} (hl : IsState C.disc l)
    (hl' : IsState C.disc l') : ∃ l'', IsState C.disc l'' ∧
      UnitMultiple R (C.val l'') (C.val l * C.val l') ∧
      sidePairs l'' = sidePairs l + sidePairs l' ∧ l''.length = l.length + l'.length := by
  obtain ⟨f, hu, hval⟩ := C.exists_juxtapose hl hl'
  refine ⟨_, hu, hval, ?_, by simp⟩
  rw [sidePairs_append]
  simp only [sidePairs, List.map_map]
  rfl

omit [Fintype β] in
/-- Multiplication by a diagram raises the weight bound by its weight. -/
lemma val_mul_mem_lower {l : List (Port β × Port β)} (hl : IsState C.disc l) {n : ℕ} {x : K}
    (hx : x ∈ C.lower n) : C.val l * x ∈ C.lower (l.length + n) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l', ⟨hl', hlt⟩, rfl⟩ := hx
    obtain ⟨l'', h1, h2, -, h4⟩ := C.exists_mul hl hl'
    obtain ⟨u, hu⟩ := h2
    rw [show C.val l * C.val l' = (↑u⁻¹ : R) • C.val l'' by simp [hu, smul_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l'', ⟨h1, by omega⟩, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

omit [Fintype β] in
/-- The number of chords is the number of side pairs. -/
lemma length_eq_card (l : List (Port β × Port β)) : l.length = Multiset.card (sidePairs l) := by
  simp [sidePairs]

/-- A product of chosen diagrams agrees with the chosen diagram of the sum of their counts. -/
lemma agree_prod_rep (gs : List {m // C.IsGood m}) {m : Multiset (Sym2 (β × Bool))}
    (hsum : (gs.map Subtype.val).sum = m) (hm : C.IsGood m) :
    C.Agree (Multiset.card m) ((gs.map fun g => C.val (C.rep g.2)).prod) (C.val (C.rep hm)) := by
  induction gs generalizing m with
  | nil =>
    have h0 : sidePairs ([] : List (Port β × Port β)) = m := hsum
    have := C.agree_rep (l := []) ⟨List.nodup_nil, by simp, by simp⟩ h0 hm
    simpa [C.val_nil, ← hsum] using this
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons] at hsum
    set t := (gs.map Subtype.val).sum with ht
    have htb : IsBalanced t := fun b => by
      have := hm.1 b
      rw [← hsum, sideDegree_add, sideDegree_add, g.2.1 b] at this
      exact Nat.add_left_cancel this
    have htg : C.IsGood t := hm.mono (hsum ▸ Multiset.le_add_left _ _) htb
    obtain ⟨u, hu⟩ := ih ht.symm htg
    obtain ⟨hg1, -, hg3⟩ := C.rep_spec g.2
    obtain ⟨ht1, -, ht3⟩ := C.rep_spec htg
    obtain ⟨l'', h1, h2, h3, h4⟩ := C.exists_mul hg1 ht1
    obtain ⟨v, hv⟩ := C.agree_rep h1 (h3.trans (by rw [hg3, ht3, hsum])) hm
    have hcard : Multiset.card m = (C.rep g.2).length + (C.rep htg).length := by
      rw [length_eq_card, length_eq_card, hg3, ht3, ← hsum, Multiset.card_add]
    have hlow := C.val_mul_mem_lower hg1 hu
    rw [h4, ← hcard] at hv
    rw [length_eq_card (C.rep g.2), hg3, ← Multiset.card_add, hsum] at hlow
    obtain ⟨w, hw⟩ := h2
    refine ⟨u * w⁻¹ * v, ?_⟩
    have := (C.lower _).add_mem hlow ((C.lower _).smul_mem ((u * w⁻¹ : Rˣ) : R) hv)
    rw [List.map_cons, List.prod_cons]
    rwa [hw, mul_sub, mul_smul_comm, smul_sub, smul_smul, smul_smul, Units.val_mul,
      mul_assoc (u : R), Units.inv_mul, mul_one, sub_add_sub_cancel, ← Units.val_mul,
      ← Units.val_mul] at this

omit [Fintype β] in
/-- With finitely many bands, finitely many diagrams have ordered monomials that span all
diagrams: Bullock's theorem in combinatorial form. -/
theorem exists_ordered_monomials [Finite β] :
    ∃ (r : ℕ) (g : Fin r → List (Port β × Port β)), (∀ i, IsState C.disc (g i)) ∧
      ∀ l, IsState C.disc l → C.val l ∈ Submodule.span R
        (Set.range fun a : Fin r → ℕ => (List.ofFn fun i => C.val (g i) ^ a i).prod) := by
  classical
  have := Fintype.ofFinite β
  let P : Multiset (Sym2 (β × Bool)) → Prop := fun m => m ≠ 0 ∧ C.IsGood m
  have hfin : {m | Minimal P m}.Finite := by
    let F : Multiset (Sym2 (β × Bool)) → Sym2 (β × Bool) → ℕ := fun m z => m.count z
    refine Set.Finite.of_finite_image ?_ (f := F)
      fun m _ m' _ h => Multiset.ext.2 (congrFun h)
    refine WellQuasiOrderedLE.finite_of_isAntichain ?_
    rintro _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ hne hle
    exact hne (congrArg F (hm'.eq_of_le hm.prop (Multiset.le_iff_count.2 hle)))
  obtain ⟨r, h, -, hh⟩ := hfin.fin_param
  have hmin : ∀ i, Minimal P (h i) := fun i => (Set.ext_iff.1 hh (h i)).1 (Set.mem_range_self i)
  refine ⟨r, fun i => C.rep (hmin i).prop.2, fun i => (C.rep_spec _).1, ?_⟩
  set S := Submodule.span R (Set.range fun a : Fin r → ℕ =>
    (List.ofFn fun i => C.val (C.rep (hmin i).prop.2) ^ a i).prod)
  -- a good count is a sum of minimal ones
  have decomp : ∀ k, ∀ m, C.IsGood m → Multiset.card m ≤ k →
      ∃ a : Fin r → ℕ, ∑ i, a i • h i = m := by
    intro k
    induction k with
    | zero => exact fun m _ hk => ⟨0, by simp [Multiset.card_eq_zero.1 (Nat.le_zero.1 hk)]⟩
    | succ k ih =>
      intro m hm hk
      by_cases h0 : m = 0
      · exact ⟨0, by simp [h0]⟩
      obtain ⟨g, hgm, hg⟩ := exists_minimal_le_of_wellFoundedLT P m ⟨h0, hm⟩
      obtain ⟨i, rfl⟩ : g ∈ Set.range h := (Set.ext_iff.1 hh g).2 hg
      obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.1 hgm
      have htb : IsBalanced t := fun b => by
        have := hm.1 b
        rw [sideDegree_add, sideDegree_add, hg.prop.2.1 b] at this
        exact Nat.add_left_cancel this
      have hpos := Multiset.card_pos.2 hg.prop.1
      rw [Multiset.card_add] at hk
      obtain ⟨a, ha⟩ := ih t (hm.mono (Multiset.le_add_left _ _) htb) (by omega)
      refine ⟨a + Pi.single i 1, ?_⟩
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ha]
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp [add_comm]
  intro l hl
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  have hlow : C.lower n ≤ S := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨m, ⟨hm, hlt⟩, rfl⟩
    exact ih _ hlt m hm rfl
  refine Submodule.span_le.2 ?_ (C.val_mem_resolved hl)
  rintro _ ⟨l₀, ⟨hl₀, hlen, hc, -⟩, rfl⟩
  rw [hn] at hlen
  by_cases ht : HasTurn l₀
  · exact hlow (hlen ▸ C.val_mem_lower_of_hasTurn hl₀ ht)
  have hgood : C.IsGood (sidePairs l₀) :=
    ⟨hl₀.isBalanced fun c hc e => ht ⟨c, hc, e⟩, isNoncrossing_sidePairs C.pos_injective hc ht,
      fun s t hst => by
        obtain ⟨c, hc, e⟩ := List.mem_map.1 (show s(s, t) ∈ l₀.map sidePair from hst)
        have := hl₀.disc_eq c hc
        simp only [sidePair, Sym2.eq_iff] at e
        rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [this, this.symm]⟩
  obtain ⟨a, ha⟩ := decomp _ _ hgood le_rfl
  let gs : List {m // C.IsGood m} :=
    (List.ofFn fun i => List.replicate (a i) ⟨h i, (hmin i).prop.2⟩).flatten
  have hsum : (gs.map Subtype.val).sum = sidePairs l₀ := by
    rw [← ha, List.map_flatten, List.sum_flatten, List.map_map, List.map_ofFn, List.sum_ofFn]
    simp [Function.comp_def]
  have hprod : (gs.map fun g => C.val (C.rep g.2)).prod =
      (List.ofFn fun i => C.val (C.rep (hmin i).prop.2) ^ a i).prod := by
    rw [List.map_flatten, List.prod_flatten, List.map_map, List.map_ofFn]
    simp [Function.comp_def]
  have hag := C.agree_prod_rep gs hsum hgood
  rw [← length_eq_card] at hag
  obtain ⟨v, hv⟩ := (C.agree_rep hl₀ rfl hgood).trans hag.symm
  rw [hlen, hprod] at hv
  have hmem : (List.ofFn fun i => C.val (C.rep (hmin i).prop.2) ^ a i).prod ∈ S :=
    Submodule.subset_span ⟨a, rfl⟩
  simpa using add_mem (hlow hv) (S.smul_mem (v : R) hmem)

omit [Fintype β] in
/-- An algebra spanned by products of chord diagrams with finitely many bands is finitely
generated. -/
theorem finiteType [Finite β]
    (h : Algebra.adjoin R (C.val '' {l | IsState C.disc l}) = ⊤) : Algebra.FiniteType R K := by
  classical
  obtain ⟨r, g, -, hmem⟩ := C.exists_ordered_monomials
  refine ⟨⟨(Finset.univ : Finset (Fin r)).image fun i => C.val (g i), top_le_iff.1 (h ▸ ?_)⟩⟩
  refine Algebra.adjoin_le (Set.image_subset_iff.2 fun l hl => ?_)
  refine Submodule.span_le (p := Subalgebra.toSubmodule (Algebra.adjoin R _)).2 ?_ (hmem l hl)
  rintro _ ⟨a, rfl⟩
  refine Subalgebra.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _

end Rules

end Canon.ChordCalculus
