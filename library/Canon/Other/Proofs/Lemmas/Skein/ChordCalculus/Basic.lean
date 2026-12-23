import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.Crossings
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Prod.Lex
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Chord calculus on discs with bands

A surface made of discs and bands carries simple link diagrams: parallel strands in the bands,
joined in the discs by straight chords at distinct heights. Such a diagram is a list of chords,
the uppermost first, between the strand ends. This file records, as a structure, the local rules
that the skeins of these diagrams obey up to units (flip, exchange of disjoint chords, crossing relation,
a turn back into one band giving one shorter diagram, stacking, relabelling of strands), and shows
that every diagram is a combination of crossingless ones of the same weight, and that one with a
chord returning to its side is a combination of diagrams of lower weight.
-/

namespace Canon.ChordCalculus

variable {β : Type*}

/-- An end of a strand: the strand `(b, j)` is the `j`-th in the band `b`. -/
abbrev Port (β : Type*) := (β × ℕ) × Bool

/-- The side of the disc at which a port lies. -/
def side (p : Port β) : β × Bool := (p.1.1, p.2)

/-- The other end of the same strand. -/
def partner (p : Port β) : Port β := (p.1, !p.2)

/-- All ends of the chords in a list. -/
def ends {α : Type*} (l : List (α × α)) : List α := l.flatMap fun c => [c.1, c.2]

/-- The chords match up the ends of a set of strands, each inside one disc; `disc` tells the disc
at which a side lies. -/
structure IsState (disc : β × Bool → ℕ) (l : List (Port β × Port β)) : Prop where
  nodup : (ends l).Nodup
  partner_mem : ∀ p ∈ ends l, partner p ∈ ends l
  disc_eq : ∀ c ∈ l, disc (side c.1) = disc (side c.2)

/-- The place of a port on the boundary of the disc, for given places of the sides. The strands
of a band meet its two sides in opposite orders. -/
def key (pos : β × Bool → ℕ) (p : Port β) : ℕ ×ₗ ℤ :=
  toLex (pos (side p), if p.2 then -(p.1.2 : ℤ) else (p.1.2 : ℤ))

/-- Two chords cross in the disc. -/
def Cross (pos : β × Bool → ℕ) (x y : Port β × Port β) : Prop :=
  Crosses (Prod.map (key pos) (key pos) x) (Prod.map (key pos) (key pos) y)

/-- Relabel the strands, band by band. -/
def relabel (f : β → ℕ → ℕ) (p : Port β) : Port β := ((p.1.1, f p.1.1 p.1.2), p.2)

/-- The number of chords with ends on different sides of a cut of the sides. -/
def cutCount (cut : β × Bool → Bool) (l : List (Port β × Port β)) : ℕ :=
  l.countP fun c => cut (side c.1) != cut (side c.2)

/-- The first element is a unit multiple of the second. -/
def UnitMultiple (R : Type*) {K : Type*} [Monoid R] [SMul R K] (x y : K) : Prop :=
  ∃ u : Rˣ, x = (u : R) • y

/-- Local rules for the skeins of chord diagrams on a disc with bands indexed by `β`, with values
in an algebra `K`. -/
structure Rules (β R K : Type*) [CommRing R] [Ring K] [Algebra R K] where
  /-- The places of the sides on the boundary of the disc. -/
  pos : β × Bool → ℕ
  pos_injective : Function.Injective pos
  /-- The disc at which a side lies; the sides of one disc are neighbours in the order. -/
  disc : β × Bool → ℕ
  disc_mono : ∀ s t, pos s ≤ pos t → disc s ≤ disc t
  /-- The skein of a diagram. -/
  val : List (Port β × Port β) → K
  val_nil : val [] = 1
  val_flip : ∀ pre a b post, IsState disc (pre ++ (a, b) :: post) →
    UnitMultiple R (val (pre ++ (b, a) :: post)) (val (pre ++ (a, b) :: post))
  val_comm : ∀ pre x y post, IsState disc (pre ++ x :: y :: post) → ¬Cross pos x y →
    UnitMultiple R (val (pre ++ y :: x :: post)) (val (pre ++ x :: y :: post))
  val_skein : ∀ pre a c b d post, IsState disc (pre ++ (a, c) :: (b, d) :: post) →
    Cross pos (a, c) (b, d) → ∃ u v u' v' : Rˣ,
      val (pre ++ (a, c) :: (b, d) :: post) = (u : R) • val (pre ++ (a, b) :: (c, d) :: post) +
          (v : R) • val (pre ++ (a, d) :: (c, b) :: post) ∧
        val (pre ++ (b, d) :: (a, c) :: post) = (u' : R) • val (pre ++ (a, b) :: (c, d) :: post) +
          (v' : R) • val (pre ++ (a, d) :: (c, b) :: post)
  val_turn : ∀ a b rest, IsState disc ((a, b) :: rest) → side a = side b →
    (∀ q ∈ ends ((a, b) :: rest), ¬Between (key pos a, key pos b) (key pos q)) →
    (∀ x ∈ (a, b) :: rest, ∀ y ∈ (a, b) :: rest, ¬Cross pos x y) →
    ∃ l', IsState disc l' ∧ l'.length < rest.length + 1 ∧
      (∀ p ∈ ends l', p ∈ ends ((a, b) :: rest)) ∧
      (∀ cut, cutCount cut l' ≤ cutCount cut ((a, b) :: rest)) ∧
      ∃ r : R, val ((a, b) :: rest) = r • val l'
  val_append : ∀ l l', IsState disc l → IsState disc l' → IsState disc (l ++ l') →
    UnitMultiple R (val (l ++ l')) (val l * val l')
  val_relabel : ∀ l f, IsState disc l →
    (∀ b, StrictMonoOn (f b) {j | ((b, j), false) ∈ ends l}) →
    UnitMultiple R (val (l.map (Prod.map (relabel f) (relabel f)))) (val l)

/-- The ends of a chord list are those of its parts. -/
@[simp] lemma ends_append {α : Type*} (l l' : List (α × α)) :
    ends (l ++ l') = ends l ++ ends l' :=
  List.flatMap_append

/-- The ends of a chord list with one chord in front. -/
@[simp] lemma ends_cons {α : Type*} (c : α × α) (l : List (α × α)) :
    ends (c :: l) = c.1 :: c.2 :: ends l := rfl

/-- The empty list has no ends. -/
@[simp] lemma ends_nil {α : Type*} : ends ([] : List (α × α)) = [] := rfl

/-- Reordered chords have reordered ends. -/
lemma ends_perm {α : Type*} {l l' : List (α × α)} (h : l.Perm l') : (ends l).Perm (ends l') :=
  h.flatMap_right _

/-- A list of chords inside discs with the ends of a state is a state. -/
lemma IsState.of_ends_perm {disc : β × Bool → ℕ} {l l' : List (Port β × Port β)}
    (h : IsState disc l) (hp : (ends l).Perm (ends l'))
    (hd : ∀ c ∈ l', disc (side c.1) = disc (side c.2)) : IsState disc l' :=
  ⟨hp.nodup_iff.1 h.nodup, fun p hp' => hp.mem_iff.1 (h.partner_mem p (hp.mem_iff.2 hp')), hd⟩

/-- Reordered states are states. -/
lemma IsState.perm {disc : β × Bool → ℕ} {l l' : List (Port β × Port β)} (h : IsState disc l)
    (hp : l.Perm l') : IsState disc l' :=
  h.of_ends_perm (ends_perm hp) fun c hc => h.disc_eq c (hp.mem_iff.2 hc)

/-- Crossing chords of a state lie in one disc. -/
lemma disc_eq_of_cross {pos disc : β × Bool → ℕ} (h : ∀ s t, pos s ≤ pos t → disc s ≤ disc t)
    {a c b d : Port β} (hac : disc (side a) = disc (side c)) (hbd : disc (side b) = disc (side d))
    (hx : Cross pos (a, c) (b, d)) : disc (side a) = disc (side b) := by
  have hb : ∀ q, Between (key pos a, key pos c) (key pos q) → disc (side q) = disc (side a) := by
    intro q hq
    simp only [Between, key, Prod.Lex.toLex_lt_toLex] at hq
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := h (side a) (side q) (by omega)
      have := h (side q) (side c) (by omega)
      omega
    · have := h (side c) (side q) (by omega)
      have := h (side q) (side a) (by omega)
      omega
  by_contra hn
  exact hx (iff_of_false (fun h' => hn (hb b h').symm) fun h' => hn ((hb d h').symm.trans hbd.symm))

/-- The ends after a change of two neighbouring chords. -/
lemma ends_middle_perm {α : Type*} {pre post : List (α × α)} {x y x' y' : α × α}
    (h : [x.1, x.2, y.1, y.2].Perm [x'.1, x'.2, y'.1, y'.2]) :
    (ends (pre ++ x :: y :: post)).Perm (ends (pre ++ x' :: y' :: post)) := by
  simpa using List.Perm.append_left (ends pre) (h.append_right (ends post))

/-- A smoothing of two neighbouring chords, first kind, has the same ends. -/
lemma ends_smoothA {α : Type*} (pre post : List (α × α)) (a b c d : α) :
    (ends (pre ++ (a, c) :: (b, d) :: post)).Perm (ends (pre ++ (a, b) :: (c, d) :: post)) :=
  ends_middle_perm ((List.Perm.swap b c [d]).cons a)

/-- A smoothing of two neighbouring chords, second kind, has the same ends. -/
lemma ends_smoothB {α : Type*} (pre post : List (α × α)) (a b c d : α) :
    (ends (pre ++ (a, c) :: (b, d) :: post)).Perm (ends (pre ++ (a, d) :: (c, b) :: post)) :=
  ends_middle_perm (List.Perm.cons a ((((List.Perm.swap d b []).cons c)).trans
    (List.Perm.swap d c [b])))

/-- The places of the ports are distinct. -/
lemma key_injective {pos : β × Bool → ℕ} (h : Function.Injective pos) :
    Function.Injective (key pos) := by
  intro ⟨⟨b, i⟩, e⟩ ⟨⟨b', j⟩, e'⟩ hpq
  simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at hpq
  obtain ⟨hb, he⟩ := Prod.mk.inj (h hpq.1)
  simp only at hb he
  subst hb he
  cases e <;> simp at hpq <;> simp [hpq]

/-- A port between two ports of one side lies on that side. -/
lemma side_eq_of_between {pos : β × Bool → ℕ} (h : Function.Injective pos) {a b q : Port β}
    (hab : side a = side b) (hq : Between (key pos a, key pos b) (key pos q)) :
    side q = side a := by
  apply h
  simp only [Between, key, Prod.Lex.toLex_lt_toLex, ← hab] at hq
  omega

/-- A chord that crosses one with both ends on one side has an end on that side. -/
lemma side_eq_of_cross {pos : β × Bool → ℕ} (h : Function.Injective pos) {a c b d : Port β}
    (hac : side a = side c) (hx : Cross pos (a, c) (b, d)) :
    side b = side a ∨ side d = side a := by
  by_contra hn
  push Not at hn
  exact hx (iff_of_false (fun hb => hn.1 (side_eq_of_between h hac hb))
    (fun hd => hn.2 (side_eq_of_between h hac hd)))

/-- A list has a chord with both ends on one side. -/
def HasTurn (l : List (Port β × Port β)) : Prop := ∃ c ∈ l, side c.1 = side c.2

/-- No two chords of the list cross. -/
def IsCrossingless (pos : β × Bool → ℕ) (l : List (Port β × Port β)) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, ¬Cross pos x y

/-- Turning a chord round does not change what it crosses. -/
lemma cross_flip_left (pos : β × Bool → ℕ) (a b : Port β) (y : Port β × Port β) :
    Cross pos (b, a) y ↔ Cross pos (a, b) y :=
  crosses_swap_left (key pos a, key pos b) _

/-- Turning a chord round does not change what crosses it. -/
lemma cross_flip_right (pos : β × Bool → ℕ) (a b : Port β) (x : Port β × Port β) :
    Cross pos x (b, a) ↔ Cross pos x (a, b) :=
  crosses_swap_right _ (key pos a, key pos b)

/-- A property of lists invariant under neighbouring swaps is invariant under permutations. -/
lemma perm_invariant {α : Type*} {Q P : List α → Prop}
    (hQ : ∀ l l', List.Perm l l' → Q l → Q l')
    (h : ∀ pre x y post, Q (pre ++ x :: y :: post) →
      P (pre ++ x :: y :: post) → P (pre ++ y :: x :: post))
    {l l' : List α} (hl : List.Perm l l') :
    ∀ pre, Q (pre ++ l) → P (pre ++ l) → P (pre ++ l') := by
  induction hl with
  | nil => exact fun _ _ hp => hp
  | cons x _ ih =>
    intro pre hq hp
    simpa using ih (pre ++ [x]) (by simpa using hq) (by simpa using hp)
  | swap x y l => exact fun pre => h pre y x l
  | trans h₁ _ ih₁ ih₂ =>
    exact fun pre hq hp => ih₂ pre (hQ _ _ (h₁.append_left pre) hq) (ih₁ pre hq hp)

/-- Both smoothings of a crossing in a list with a turn have a turn. -/
lemma HasTurn.smoothing {pos : β × Bool → ℕ} (hpos : Function.Injective pos)
    {pre post : List (Port β × Port β)} {a c b d : Port β}
    (hnd : (ends (pre ++ (a, c) :: (b, d) :: post)).Nodup) (hx : Cross pos (a, c) (b, d))
    (ht : HasTurn (pre ++ (a, c) :: (b, d) :: post)) :
    HasTurn (pre ++ (a, b) :: (c, d) :: post) ∧ HasTurn (pre ++ (a, d) :: (c, b) :: post) := by
  obtain ⟨e, he, hee⟩ := ht
  simp only [List.mem_append, List.mem_cons] at he
  rcases he with h | rfl | rfl | h
  · exact ⟨⟨e, by simp [h], hee⟩, ⟨e, by simp [h], hee⟩⟩
  · rcases side_eq_of_cross hpos hee hx with hb | hd
    · exact ⟨⟨(a, b), by simp, hb.symm⟩, ⟨(c, b), by simp, hee ▸ hb.symm⟩⟩
    · exact ⟨⟨(c, d), by simp, hee ▸ hd.symm⟩, ⟨(a, d), by simp, hd.symm⟩⟩
  · have hx' : Cross pos (b, d) (a, c) := by
      refine (crosses_comm ?_).1 hx
      refine (hnd.map (key_injective hpos)).sublist ?_
      simp
    rcases side_eq_of_cross hpos hee hx' with ha | hc
    · exact ⟨⟨(a, b), by simp, ha⟩, ⟨(a, d), by simp, ha.trans hee⟩⟩
    · exact ⟨⟨(c, d), by simp, hc.trans hee⟩, ⟨(c, b), by simp, hc⟩⟩
  · exact ⟨⟨e, by simp [h], hee⟩, ⟨e, by simp [h], hee⟩⟩

namespace Rules

variable {R K : Type*} [CommRing R] [Ring K] [Algebra R K] (C : Rules β R K)

/-- A smoothing of two crossing neighbouring chords of a state, first kind, is a state. -/
lemma isState_smoothA {pre post : List (Port β × Port β)} {a c b d : Port β}
    (hs : IsState C.disc (pre ++ (a, c) :: (b, d) :: post)) (hx : Cross C.pos (a, c) (b, d)) :
    IsState C.disc (pre ++ (a, b) :: (c, d) :: post) := by
  refine hs.of_ends_perm (ends_smoothA pre post a b c d) fun e he => ?_
  have h1 : C.disc (side a) = C.disc (side c) := hs.disc_eq (a, c) (by simp)
  have h2 : C.disc (side b) = C.disc (side d) := hs.disc_eq (b, d) (by simp)
  have h3 := disc_eq_of_cross C.disc_mono h1 h2 hx
  simp only [List.mem_append, List.mem_cons] at he
  rcases he with h | rfl | rfl | h
  · exact hs.disc_eq e (by simp [h])
  · exact h3
  · exact h1.symm.trans (h3.trans h2)
  · exact hs.disc_eq e (by simp [h])

/-- A smoothing of two crossing neighbouring chords of a state, second kind, is a state. -/
lemma isState_smoothB {pre post : List (Port β × Port β)} {a c b d : Port β}
    (hs : IsState C.disc (pre ++ (a, c) :: (b, d) :: post)) (hx : Cross C.pos (a, c) (b, d)) :
    IsState C.disc (pre ++ (a, d) :: (c, b) :: post) := by
  refine hs.of_ends_perm (ends_smoothB pre post a b c d) fun e he => ?_
  have h1 : C.disc (side a) = C.disc (side c) := hs.disc_eq (a, c) (by simp)
  have h2 : C.disc (side b) = C.disc (side d) := hs.disc_eq (b, d) (by simp)
  have h3 := disc_eq_of_cross C.disc_mono h1 h2 hx
  simp only [List.mem_append, List.mem_cons] at he
  rcases he with h | rfl | rfl | h
  · exact hs.disc_eq e (by simp [h])
  · exact h3.trans h2
  · exact h1.symm.trans h3
  · exact hs.disc_eq e (by simp [h])

/-- The span of the diagrams with fewer than `n` chords. -/
def lower (n : ℕ) : Submodule R K :=
  Submodule.span R (C.val '' {l | IsState C.disc l ∧ l.length < n})

/-- The span of crossingless diagrams of a given weight, with a turn if the given one has. -/
def resolved (n : ℕ) (turn : Prop) : Submodule R K :=
  Submodule.span R (C.val ''
    {l | IsState C.disc l ∧ l.length = n ∧ IsCrossingless C.pos l ∧ (turn → HasTurn l)})

/-- Every diagram is a combination of crossingless diagrams with the same number of chords,
each with a turn if it has one. -/
theorem val_mem_resolved {l : List (Port β × Port β)} (hl : IsState C.disc l) :
    C.val l ∈ C.resolved l.length (HasTurn l) := by
  induction hN : crossCount (l.map (Prod.map (key C.pos) (key C.pos)))
    using Nat.strong_induction_on generalizing l with
  | _ N ih =>
  subst hN
  set T : Submodule R K := C.resolved l.length (HasTurn l)
  have hinj := key_injective C.pos_injective
  -- a diagram in which two neighbouring chords cross is resolved by induction
  have key : ∀ pre a c b d post, List.Perm l (pre ++ (a, c) :: (b, d) :: post) →
      Cross C.pos (a, c) (b, d) →
      C.val (pre ++ (a, c) :: (b, d) :: post) ∈ T ∧
        C.val (pre ++ (b, d) :: (a, c) :: post) ∈ T := by
    intro pre a c b d post hp hx
    have hs := hl.perm hp
    set r := pre ++ post
    have hp' : List.Perm l ((a, c) :: (b, d) :: r) :=
      hp.trans (List.perm_middle.trans (List.perm_middle.cons _))
    have hsA := C.isState_smoothA hs hx
    have hsB := C.isState_smoothB hs hx
    have hnd := (hl.perm hp').nodup.map hinj
    have hlenA : (pre ++ (a, b) :: (c, d) :: post).length = l.length := by simp [hp.length_eq]
    have hlenB : (pre ++ (a, d) :: (c, b) :: post).length = l.length := by simp [hp.length_eq]
    have hturn : HasTurn l → HasTurn (pre ++ (a, b) :: (c, d) :: post) ∧
        HasTurn (pre ++ (a, d) :: (c, b) :: post) := fun ⟨e, he, hee⟩ =>
      HasTurn.smoothing C.pos_injective hs.nodup hx ⟨e, hp.mem_iff.1 he, hee⟩
    have low : ∀ x y : Port β × Port β, crossCount ((x :: y :: r).map
          (Prod.map (key C.pos) (key C.pos))) <
          crossCount (l.map (Prod.map (key C.pos) (key C.pos))) →
        IsState C.disc (pre ++ x :: y :: post) → (pre ++ x :: y :: post).length = l.length →
        (HasTurn l → HasTurn (pre ++ x :: y :: post)) →
        C.val (pre ++ x :: y :: post) ∈ T := by
      intro x y hlt hst hlen ht
      have := ih _ ((crossCount_perm
        ((List.perm_middle.trans (List.perm_middle.cons x)).map _)).trans_lt hlt) hst rfl
      rw [hlen] at this
      refine Submodule.span_mono (Set.image_mono ?_) this
      exact fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1, fun h => hz.2.2.2 (ht h)⟩
    rw [crossCount_perm (hp'.map _)] at low
    have hA := low (a, b) (c, d) (by
      simp only [List.map_cons, Prod.map_apply]
      exact crossCount_smooth_lt hx (by simpa [ends, List.map_flatMap, List.flatMap_map] using hnd))
      hsA hlenA fun h => (hturn h).1
    have hB := low (a, d) (c, b) (by
      simp only [List.map_cons, Prod.map_apply]
      exact crossCount_smooth_lt' hx
          (by simpa [ends, List.map_flatMap, List.flatMap_map] using hnd))
      hsB hlenB fun h => (hturn h).2
    obtain ⟨u, v, u', v', h₁, h₂⟩ := C.val_skein pre a c b d post hs hx
    rw [h₁, h₂]
    exact ⟨T.add_mem (T.smul_mem _ hA) (T.smul_mem _ hB),
      T.add_mem (T.smul_mem _ hA) (T.smul_mem _ hB)⟩
  by_cases hc : IsCrossingless C.pos l
  · exact Submodule.subset_span ⟨l, ⟨hl, rfl, hc, id⟩, rfl⟩
  simp only [IsCrossingless, not_forall, not_not] at hc
  obtain ⟨x, hx, y, hy, hxy⟩ := hc
  have hne : x ≠ y := fun h => not_crosses_self _ (h ▸ hxy : Cross C.pos x x)
  obtain ⟨r, hr⟩ : ∃ r, l.Perm (x :: y :: r) := by
    classical
    refine ⟨(l.erase x).erase y, (List.perm_cons_erase hx).trans ?_⟩
    exact (List.perm_cons_erase ((List.mem_erase_of_ne hne.symm).2 hy)).cons x
  obtain ⟨a, c⟩ := x
  obtain ⟨b, d⟩ := y
  refine perm_invariant (Q := fun m => l.Perm m) (P := fun m => C.val m ∈ T)
    (fun _ _ h h' => h'.trans h) ?_ hr.symm [] (by simpa using hr)
    (by simpa using (key [] a c b d r hr hxy).1)
  intro pre x y post hp hm
  obtain ⟨a, c⟩ := x
  obtain ⟨b, d⟩ := y
  by_cases hxy : Cross C.pos (a, c) (b, d)
  · exact (key pre a c b d post hp hxy).2
  · obtain ⟨u, hu⟩ := C.val_comm pre _ _ post (hl.perm hp) hxy
    rw [hu]; exact T.smul_mem _ hm

/-- The skein of a crossingless diagram with a turn is a multiple of that of a shorter diagram
whose ends are among its ends and which separates no more chords at any cut. -/
lemma exists_turn_reduction {m : List (Port β × Port β)} (hm : IsState C.disc m)
    (hc : IsCrossingless C.pos m) (ht : HasTurn m) :
    ∃ l', IsState C.disc l' ∧ l'.length < m.length ∧ (∀ p ∈ ends l', p ∈ ends m) ∧
      (∀ cut, cutCount cut l' ≤ cutCount cut m) ∧ ∃ r : R, C.val m = r • C.val l' := by
  classical
  -- an innermost turn
  let between (x : Port β × Port β) : Finset (Port β) :=
    (ends m).toFinset.filter fun q => Between (key C.pos x.1, key C.pos x.2) (key C.pos q)
  obtain ⟨c₀, hc₀, hc₀'⟩ := ht
  obtain ⟨c, hcm, hmin⟩ := (m.toFinset.filter fun c => side c.1 = side c.2).exists_min_image
    (fun c => (between c).card) ⟨c₀, by simp [hc₀, hc₀']⟩
  simp only [Finset.mem_filter, List.mem_toFinset] at hcm hmin
  obtain ⟨a, b⟩ := c
  obtain ⟨hcm, hab⟩ := hcm
  have hinner : ∀ q ∈ ends m, ¬Between (key C.pos a, key C.pos b) (key C.pos q) := by
    intro q hq hb
    obtain ⟨e, he, hqe⟩ := List.mem_flatMap.1 hq
    have hboth : Between (key C.pos a, key C.pos b) (key C.pos e.1) ∧
        Between (key C.pos a, key C.pos b) (key C.pos e.2) := by
      have : Between (key C.pos a, key C.pos b) (key C.pos e.1) ↔
          Between (key C.pos a, key C.pos b) (key C.pos e.2) :=
        not_not.1 (hc (a, b) hcm e he)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
      rcases hqe with rfl | rfl
      · exact ⟨hb, this.1 hb⟩
      · exact ⟨this.2 hb, hb⟩
    have hside : side e.1 = side e.2 :=
      (side_eq_of_between C.pos_injective hab hboth.1).trans
        (side_eq_of_between C.pos_injective hab hboth.2).symm
    refine (hmin e ⟨he, hside⟩).not_gt (Finset.card_lt_card ?_)
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨e.1, by simpa [between] using ⟨List.mem_flatMap.2 ⟨e, he, by simp⟩, hboth.1⟩, ?_⟩
      intro h
      rcases (Finset.mem_filter.1 h).2 with ⟨h, -⟩ | ⟨-, h⟩ <;> exact lt_irrefl _ h
    · intro z hz
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_filter.1 hz
      refine Finset.mem_filter.2 ⟨hz₁, ?_⟩
      simp only [Between] at hboth hz₂ ⊢
      grind
  have hp := List.perm_cons_erase hcm
  obtain ⟨l', hl', hlen', hsub, hcut, r, hr⟩ := C.val_turn a b (m.erase (a, b)) (hm.perm hp) hab
    (fun q hq => hinner q ((ends_perm hp).mem_iff.2 hq))
    (fun x hx y hy => hc x (hp.mem_iff.2 hx) y (hp.mem_iff.2 hy))
  refine ⟨l', hl', ?_, fun p h => (ends_perm hp).mem_iff.2 (hsub p h),
    fun cut => (hcut cut).trans_eq (hp.symm.countP_eq _), ?_⟩
  · rwa [List.length_erase_of_mem hcm, Nat.sub_add_cancel (List.length_pos_of_mem hcm)] at hlen'
  refine perm_invariant (Q := fun m' => m.Perm m')
    (P := fun m' => ∃ r : R, C.val m' = r • C.val l') (fun _ _ h h' => h'.trans h) ?_ hp.symm []
    (by simpa using hp) ⟨r, hr⟩
  rintro pre x y post hp' ⟨r', hr'⟩
  obtain ⟨u, hu⟩ := C.val_comm pre x y post (hm.perm hp')
    (hc x (hp'.mem_iff.2 (by simp)) y (hp'.mem_iff.2 (by simp)))
  exact ⟨u * r', by rw [hu, hr', smul_smul]⟩

/-- A diagram with a chord returning to its side is a combination of diagrams with fewer
chords. -/
theorem val_mem_lower_of_hasTurn {l : List (Port β × Port β)} (hl : IsState C.disc l)
    (ht : HasTurn l) :
    C.val l ∈ C.lower l.length := by
  refine Submodule.span_le.2 ?_ (C.val_mem_resolved hl)
  rintro _ ⟨m, ⟨hm, hlen, hc, ht'⟩, rfl⟩
  obtain ⟨l', hl', hlt, -, -, r, hr⟩ := C.exists_turn_reduction hm hc (ht' ht)
  rw [hr]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l', ⟨hl', hlen ▸ hlt⟩, rfl⟩)

end Rules

end Canon.ChordCalculus
