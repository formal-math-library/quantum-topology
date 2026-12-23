import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.FiniteType
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.Colouring
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.Profile

/-!
# Colours of chord diagrams

The colour of a chord diagram gives the number of strands in each band and, for the sides of all
discs in their order, the number of chords separated at each boundary between consecutive sides.
The colours of diagrams without turns are the colourings of this polygon that vanish between
different discs; they form a monoid, the same for all rules on the same discs. Each of them is the
colour of a crossingless diagram without turns, whose skein is unique up to a unit.

## Main definitions

* `Canon.ChordCalculus.colour`, `Canon.ChordCalculus.colours`
* `Canon.ChordCalculus.Rules.colourVal`

## Main results

* `Canon.ChordCalculus.IsState.colour_mem_colours`
* `Canon.ChordCalculus.exists_state_of_mem_colours`
* `Canon.ChordCalculus.Rules.unitMultiple_colourVal`
-/

noncomputable section

namespace Canon.ChordCalculus

open Skein.LeadTerm (IsAcross IsMatching chordCut colourings)

variable {β : Type*} [Fintype β]

/-! ### The sides in their order -/

open Classical in
/-- The number of sides placed before a place. -/
def placeRank (pos : β × Bool → ℕ) (x : ℕ) : ℕ :=
  (Finset.univ.filter fun t => pos t < x).card

/-- The number of sides before a side. -/
abbrev rank (pos : β × Bool → ℕ) (s : β × Bool) : ℕ := placeRank pos (pos s)

/-- The number of sides before the side of a place of a port. -/
def keyRank (pos : β × Bool → ℕ) (x : ℕ ×ₗ ℤ) : ℕ := placeRank pos (ofLex x).1

/-- The number of sides before a place increases with the place. -/
lemma keyRank_monotone (pos : β × Bool → ℕ) : Monotone (keyRank pos) := by
  intro x y h
  have hxy : (ofLex x).1 ≤ (ofLex y).1 := by
    rcases Prod.Lex.le_iff.1 h with h | h
    · exact h.le
    · exact h.1.le
  classical
  exact Finset.card_le_card fun t ht => by
    simp only [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, ht.2.trans_le hxy⟩

/-- The rank of the side of a port. -/
lemma keyRank_key (pos : β × Bool → ℕ) (p : Port β) :
    keyRank pos (key pos p) = rank pos (side p) := rfl

/-- Sides with the larger place have the larger rank. -/
lemma rank_lt_rank {pos : β × Bool → ℕ} {s t : β × Bool} (h : pos s < pos t) :
    rank pos s < rank pos t := by
  classical
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun u hu => ?_).2 ⟨s, ?_, ?_⟩) <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
  · exact hu.trans h
  · exact h
  · exact lt_irrefl _

/-- The rank determines the side. -/
lemma rank_injective {pos : β × Bool → ℕ} (h : Function.Injective pos) :
    Function.Injective (rank pos) := fun s t hst => h <| by
  rcases lt_trichotomy (pos s) (pos t) with h' | h' | h'
  · exact absurd hst (rank_lt_rank h').ne
  · exact h'
  · exact absurd hst (rank_lt_rank h').ne'

/-- Ranks are less than the number of sides. -/
lemma rank_lt_card (pos : β × Bool → ℕ) (s : β × Bool) :
    rank pos s < Fintype.card (β × Bool) := by
  classical
  exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨s, Finset.mem_univ s, lt_irrefl _⟩)

/-- The sides in their order. -/
def sideEquiv {pos : β × Bool → ℕ} (h : Function.Injective pos) :
    β × Bool ≃ Fin (Fintype.card (β × Bool)) :=
  Equiv.ofBijective (fun s => ⟨rank pos s, rank_lt_card pos s⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ e => rank_injective h (congrArg Fin.val e), by simp⟩)

/-- The band of each side, in the order of the sides. -/
def bandAt {pos : β × Bool → ℕ} (h : Function.Injective pos) :
    Fin (Fintype.card (β × Bool)) → β :=
  fun v => ((sideEquiv h).symm v).1

/-! ### Colours -/

/-- Whether a side comes before the boundary `j`. -/
def prefixCut (pos : β × Bool → ℕ) (j : ℕ) (s : β × Bool) : Bool := decide (rank pos s < j)

/-- The boundary `j` separates two discs. -/
def IsDiscBoundary (pos disc : β × Bool → ℕ) (j : ℕ) : Prop :=
  ∀ s t, rank pos s < j → j ≤ rank pos t → disc s ≠ disc t

open Classical in
/-- The colour of a diagram: the numbers of strands in the bands and of chords separated at the
boundaries. -/
def colour (pos : β × Bool → ℕ) (l : List (Port β × Port β)) :
    β ⊕ Fin (Fintype.card (β × Bool) + 1) → ℕ :=
  Sum.elim (fun b => (ends l).countP fun p => side p = (b, false))
    fun j => cutCount (prefixCut pos j) l

/-- The colours: colourings of the sides in their order that vanish between different discs. -/
def colours {pos : β × Bool → ℕ} (hpos : Function.Injective pos) (disc : β × Bool → ℕ) :
    AddSubmonoid (β ⊕ Fin (Fintype.card (β × Bool) + 1) → ℕ) where
  carrier := {c | c ∈ colourings (bandAt hpos) ∧
    ∀ j : Fin (Fintype.card (β × Bool) + 1), IsDiscBoundary pos disc j → c (.inr j) = 0}
  zero_mem' := ⟨zero_mem _, fun _ _ => rfl⟩
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, fun j hj => by simp [ha.2 j hj, hb.2 j hj]⟩

/-- The colour of a juxtaposition. -/
lemma colour_append (pos : β × Bool → ℕ) (l l' : List (Port β × Port β)) :
    colour pos (l ++ l') = colour pos l + colour pos l' := by
  funext i
  cases i <;> simp [colour, cutCount, List.countP_append]

/-- The colour of the empty diagram. -/
lemma colour_nil (pos : β × Bool → ℕ) :
    colour pos ([] : List (Port β × Port β)) = 0 := by
  funext i
  cases i <;> simp [colour, cutCount]

/-- Reordered chords have the same colour. -/
lemma colour_perm (pos : β × Bool → ℕ) {l l' : List (Port β × Port β)} (h : l.Perm l') :
    colour pos l = colour pos l' := by
  funext i
  cases i
  · exact (ends_perm h).countP_eq _
  · exact h.countP_eq _

/-- Relabelled strands have the same colour. -/
lemma colour_map_relabel (pos : β × Bool → ℕ) (f : β → ℕ → ℕ) (l : List (Port β × Port β)) :
    colour pos (l.map (Prod.map (relabel f) (relabel f))) = colour pos l := by
  have hside : ∀ p : Port β, side (relabel f p) = side p := fun _ => rfl
  funext i
  cases i
  · have : ends (l.map (Prod.map (relabel f) (relabel f))) = (ends l).map (relabel f) := by
      simp [ends, List.map_flatMap, List.flatMap_map]
    simp only [colour, Sum.elim_inl, this, List.countP_map, Function.comp_def]
    rfl
  · simp [colour, cutCount, List.countP_map, Function.comp_def, hside]

omit [Fintype β] in
open Classical in
/-- The two sides of a band carry the same number of ends of a diagram. -/
lemma IsState.countP_side_eq {disc : β × Bool → ℕ} {l : List (Port β × Port β)}
    (hl : IsState disc l) (b : β) (e : Bool) :
    (ends l).countP (fun p => side p = (b, e)) = (ends l).countP fun p => side p = (b, false) := by
  cases e
  · rfl
  have hinj : Function.Injective (partner : Port β → Port β) := fun p q h => by
    simpa [partner] using congrArg partner h
  have hp : ((ends l).map partner).Perm (ends l) := by
    refine (List.perm_ext_iff_of_nodup (hl.nodup.map hinj) hl.nodup).2 fun p => ?_
    simp only [List.mem_map]
    refine ⟨fun ⟨q, hq, e⟩ => e ▸ hl.partner_mem q hq,
      fun hp => ⟨partner p, hl.partner_mem p hp, ?_⟩⟩
    simp [partner]
  conv_lhs => rw [← hp.countP_eq]
  rw [List.countP_map]
  refine List.countP_congr fun p _ => ?_
  obtain ⟨⟨b', i⟩, e⟩ := p
  cases e <;> simp [partner, side]

open Classical in
/-- The ends are counted by the strands in the bands. -/
lemma IsState.length_eq_sum_colour {pos disc : β × Bool → ℕ} {l : List (Port β × Port β)}
    (hl : IsState disc l) : l.length = ∑ b, colour pos l (.inl b) := by
  have hlen : (ends l).length = 2 * l.length := by
    clear hl
    induction l with
    | nil => rfl
    | cons c l ih => simp [ih]; omega
  have hsum : ∀ m : List (Port β), ∑ s, m.countP (fun p => decide (side p = s)) = m.length := by
    intro m
    induction m with
    | nil => simp
    | cons p m ih => simp [List.countP_cons, Finset.sum_add_distrib, ih, Finset.sum_ite_eq]
  rw [← hsum, Fintype.sum_prod_type] at hlen
  simp only [Fintype.sum_bool, hl.countP_side_eq] at hlen
  rw [Finset.sum_add_distrib] at hlen
  simp only [colour, Sum.elim_inl]
  omega

/-! ### Chords between the places of their ends -/

/-- A chord as a pair of places, the smaller first. -/
def keyChord (pos : β × Bool → ℕ) (c : Port β × Port β) : (ℕ ×ₗ ℤ) × (ℕ ×ₗ ℤ) :=
  if key pos c.1 ≤ key pos c.2 then (key pos c.1, key pos c.2) else (key pos c.2, key pos c.1)

omit [Fintype β] in
/-- The chord as a pair of places is the given one or its reverse. -/
lemma keyChord_cases (pos : β × Bool → ℕ) (c : Port β × Port β) :
    keyChord pos c = (key pos c.1, key pos c.2) ∨
      keyChord pos c = (key pos c.2, key pos c.1) := by
  unfold keyChord
  split_ifs <;> simp

/-- The cuts of chords are read off from the places of their ends. -/
lemma cutCount_keyChord (pos : β × Bool → ℕ) (j : ℕ) (l : List (Port β × Port β)) :
    cutCount (prefixCut pos j) l =
      Skein.LeadTerm.cutCount (keyRank pos) j (l.map (keyChord pos)) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have h : chordCut (keyRank pos) j (keyChord pos c) =
        if prefixCut pos j (side c.1) != prefixCut pos j (side c.2) then 1 else 0 := by
      rcases keyChord_cases pos c with h | h <;>
        simp only [h, chordCut, keyRank_key, prefixCut] <;>
        by_cases h₁ : rank pos (side c.1) < j <;> by_cases h₂ : rank pos (side c.2) < j <;>
        simp [h₁, h₂]
    simp only [cutCount] at ih
    rw [cutCount, List.countP_cons, ih, List.map_cons]
    simp only [Skein.LeadTerm.cutCount, List.map_cons, List.sum_cons, h]
    omega

omit [Fintype β] in
/-- Chords written from their smaller ends, with distinct first ends and distinct second ends,
cross when their ends interleave. -/
lemma crosses_iff_interleave {α : Type*} [LinearOrder α] {u v : α × α} (hu : u.1 < u.2)
    (hv : v.1 < v.2) (h₁ : u.1 ≠ v.1) (h₂ : u.2 ≠ v.2) :
    Crosses u v ↔ (u.1 < v.1 ∧ v.1 < u.2 ∧ u.2 < v.2) ∨ (v.1 < u.1 ∧ u.1 < v.2 ∧ v.2 < u.2) := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := v
  simp only [Crosses, Between] at *
  grind

omit [Fintype β] in
/-- The places of a state form a matching. -/
lemma IsState.isMatching {pos disc : β × Bool → ℕ} (hpos : Function.Injective pos)
    {l : List (Port β × Port β)} (hl : IsState disc l) :
    IsMatching ((ends l).map (key pos)).toFinset (l.map (keyChord pos)) := by
  have hperm : (ends (l.map (keyChord pos))).Perm ((ends l).map (key pos)) := by
    clear hl
    induction l with
    | nil => rfl
    | cons c l ih =>
      simp only [List.map_cons, ends_cons]
      rcases keyChord_cases pos c with h | h <;> rw [h]
      · exact (ih.cons _).cons _
      · exact (List.Perm.swap _ _ _).trans ((ih.cons _).cons _)
  refine ⟨hperm.nodup_iff.2 (hl.nodup.map (key_injective hpos)), fun p => ?_, fun c hc => ?_⟩
  · rw [hperm.mem_iff, List.mem_toFinset]
  obtain ⟨c, hcl, rfl⟩ := List.mem_map.1 hc
  have hne : key pos c.1 ≠ key pos c.2 := by
    refine (key_injective hpos).ne fun h => ?_
    have := hl.nodup.sublist ((List.sublist_flatten_of_mem (List.mem_map_of_mem
      (f := fun z : Port β × Port β => [z.1, z.2]) hcl)).trans
      (by simp [ends, List.flatMap]))
    simp [h] at this
  unfold keyChord
  split_ifs with h
  · exact h.lt_of_ne hne
  · exact not_le.1 h

/-- Without turns no chord has both ends at the rank of one side. -/
lemma isAcross_keyChord {pos : β × Bool → ℕ} (hpos : Function.Injective pos)
    {l : List (Port β × Port β)} (ht : ¬HasTurn l) :
    ∀ c ∈ l.map (keyChord pos), IsAcross (keyRank pos) c := by
  intro c hc
  obtain ⟨c, hcl, rfl⟩ := List.mem_map.1 hc
  have hne : side c.1 ≠ side c.2 := fun h => ht ⟨c, hcl, h⟩
  rcases keyChord_cases pos c with h | h <;> rw [h, IsAcross, keyRank_key, keyRank_key]
  · exact (rank_injective hpos).ne hne
  · exact (rank_injective hpos).ne hne.symm

omit [Fintype β] in
/-- Crossings are interleavings of the places. -/
lemma IsState.isCrossingless_iff {pos disc : β × Bool → ℕ} (hpos : Function.Injective pos)
    {l : List (Port β × Port β)} (hl : IsState disc l) :
    IsCrossingless pos l ↔ Skein.LeadTerm.IsNoncrossing (l.map (keyChord pos)) := by
  have hcross : ∀ x y, Cross pos x y ↔ Crosses (keyChord pos x) (keyChord pos y) := by
    intro x y
    have e : ∀ z, keyChord pos z = Prod.map (key pos) (key pos) z ∨
        keyChord pos z = (Prod.map (key pos) (key pos) z).swap := fun z => keyChord_cases pos z
    rcases e x with hx | hx <;> rcases e y with hy | hy <;>
      simp only [hx, hy, crosses_swap_left, crosses_swap_right, Cross]
  have hm := hl.isMatching hpos (pos := pos)
  simp only [IsCrossingless, Skein.LeadTerm.IsNoncrossing, List.forall_mem_map, hcross]
  have hm' : ∀ x ∈ l, (keyChord pos x).1 < (keyChord pos x).2 := fun x hx =>
    hm.lt _ (List.mem_map_of_mem hx)
  constructor
  · intro h x hx y hy hi
    obtain ⟨h₁, h₂, h₃⟩ := id hi
    exact h x hx y hy ((crosses_iff_interleave (hm' x hx) (hm' y hy) h₁.ne h₃.ne).2 (.inl hi))
  · intro h x hx y hy hc
    by_cases hxy : keyChord pos x = keyChord pos y
    · exact not_crosses_self _ (hxy ▸ hc)
    have d₁ : (keyChord pos x).1 ≠ (keyChord pos y).1 := fun e =>
      hxy (Skein.LeadTerm.eq_of_common_end hm.nodup (List.mem_map_of_mem hx)
        (List.mem_map_of_mem hy) (Or.inl rfl) (Or.inl e))
    have d₂ : (keyChord pos x).2 ≠ (keyChord pos y).2 := fun e =>
      hxy (Skein.LeadTerm.eq_of_common_end hm.nodup (List.mem_map_of_mem hx)
        (List.mem_map_of_mem hy) (Or.inr rfl) (Or.inr e))
    exact ((crosses_iff_interleave (hm' x hx) (hm' y hy) d₁ d₂).1 hc).elim (h x hx y hy)
      (h y hy x hx)

/-- The colour of a diagram without turns is a colour. -/
theorem IsState.colour_mem_colours {pos disc : β × Bool → ℕ} (hpos : Function.Injective pos)
    {l : List (Port β × Port β)} (hl : IsState disc l) (ht : ¬HasTurn l) :
    colour pos l ∈ colours hpos disc := by
  classical
  set pts := ((ends l).map (key pos)).toFinset with hpts
  have hlt : ∀ p ∈ pts, keyRank pos p < Fintype.card (β × Bool) := by
    intro p hp
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
    exact rank_lt_card pos _
  have hadm := Skein.LeadTerm.isAdmissible_cutCount (keyRank_monotone pos) hlt
    (hl.isMatching hpos) (isAcross_keyChord hpos ht)
  refine ⟨(Skein.LeadTerm.colouring_iff_isAdmissible (bandAt hpos) (keyRank pos) pts hlt
    (colour pos l) fun v => ?_).2 ?_, fun j hj => ?_⟩
  · have : {p ∈ pts | keyRank pos p = (v : ℕ)} =
        (((ends l).filter fun p => side p = (sideEquiv hpos).symm v).map (key pos)).toFinset := by
      ext p
      simp only [hpts, Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, h⟩
        exact ⟨q, ⟨hq, (Equiv.eq_symm_apply _).2 (Fin.ext h)⟩, rfl⟩
      · rintro ⟨q, ⟨hq, h⟩, rfl⟩
        exact ⟨⟨q, hq, rfl⟩, congrArg Fin.val ((Equiv.eq_symm_apply _).1 h)⟩
    rw [this, List.toFinset_card_of_nodup ((hl.nodup.filter _).map (key_injective hpos)),
      List.length_map, ← List.countP_eq_length_filter, bandAt]
    obtain ⟨b, e⟩ := (sideEquiv hpos).symm v
    exact hl.countP_side_eq b e
  · convert hadm using 1
    funext j
    unfold Skein.LeadTerm.cutWeight
    split_ifs with hj
    · exact cutCount_keyChord pos j l
    · exact (hadm.top j (by omega)).symm
  · refine List.countP_eq_zero.2 fun c hc h => ?_
    simp only [prefixCut, bne_iff_ne, ne_eq, decide_eq_decide] at h
    by_cases h₁ : rank pos (side c.1) < (j : ℕ)
    · exact hj _ _ h₁ (not_lt.1 fun h₂ => h (iff_of_true h₁ h₂)) (hl.disc_eq c hc)
    · exact hj _ _ (not_le.1 fun h₂ => h (iff_of_false h₁ (not_lt.2 h₂))) (not_lt.1 h₁)
        (hl.disc_eq c hc).symm

/-- Every colour is that of a crossingless diagram without turns. -/
theorem exists_state_of_mem_colours {pos disc : β × Bool → ℕ} (hpos : Function.Injective pos)
    (hdisc : ∀ s t, pos s ≤ pos t → disc s ≤ disc t)
    {c : β ⊕ Fin (Fintype.card (β × Bool) + 1) → ℕ} (hc : c ∈ colours hpos disc) :
    ∃ l, IsState disc l ∧ IsCrossingless pos l ∧ ¬HasTurn l ∧ colour pos l = c := by
  classical
  set P : Finset (Port β) := ((Finset.univ : Finset β).biUnion fun b =>
    (Finset.range (c (.inl b))).image (Prod.mk b)) ×ˢ Finset.univ with hPdef
  have hP : ∀ p : Port β, p ∈ P ↔ p.1.2 < c (.inl p.1.1) := by
    rintro ⟨⟨b, j⟩, e⟩
    simp [hPdef]
  have hPcard : ∀ s, (P.filter fun p => side p = s).card = c (.inl s.1) := by
    rintro ⟨b, e⟩
    have : P.filter (fun p => side p = (b, e)) =
        (Finset.range (c (.inl b))).image fun j => ((b, j), e) := by
      ext ⟨⟨b', j⟩, e'⟩
      simp only [Finset.mem_filter, hP, side, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl, rfl⟩
        exact ⟨j, h, ⟨rfl, rfl⟩, rfl⟩
      · rintro ⟨i, hi, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨hi, rfl, rfl⟩
    rw [this, Finset.card_image_of_injective _ fun i j h => by simpa using h, Finset.card_range]
  set pts := P.image (key pos) with hpts
  have hlt : ∀ p ∈ pts, keyRank pos p < Fintype.card (β × Bool) := by
    intro p hp
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
    exact rank_lt_card pos _
  have hadm : Skein.LeadTerm.IsAdmissible (keyRank pos) pts (Fintype.card (β × Bool))
      (Skein.LeadTerm.cutWeight c) := by
    refine (Skein.LeadTerm.colouring_iff_isAdmissible (bandAt hpos) (keyRank pos) pts hlt c
      fun v => ?_).1 hc.1
    have : {p ∈ pts | keyRank pos p = (v : ℕ)} =
        (P.filter fun p => side p = (sideEquiv hpos).symm v).image (key pos) := by
      ext p
      simp only [hpts, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, h⟩
        exact ⟨q, ⟨hq, (Equiv.eq_symm_apply _).2 (Fin.ext h)⟩, rfl⟩
      · rintro ⟨q, ⟨hq, h⟩, rfl⟩
        exact ⟨⟨q, hq, rfl⟩, congrArg Fin.val ((Equiv.eq_symm_apply _).1 h)⟩
    rw [this, Finset.card_image_of_injective _ (key_injective hpos), hPcard, bandAt]
  obtain ⟨s, hs, hsn, hsa, hsc⟩ :=
    Skein.LeadTerm.exists_isNoncrossing_of_isAdmissible (keyRank_monotone pos) hadm
  obtain ⟨l, rfl⟩ : s ∈ Set.range (List.map (Prod.map (key pos) (key pos))) := by
    rw [Set.range_list_map]
    intro x hx
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 ((hs.mem_iff x.1).1
      (Skein.LeadTerm.mem_chordEnds.2 ⟨x, hx, Or.inl rfl⟩))
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 ((hs.mem_iff x.2).1
      (Skein.LeadTerm.mem_chordEnds.2 ⟨x, hx, Or.inr rfl⟩))
    exact ⟨(a, b), Prod.ext ha hb⟩
  have hkc : ∀ e ∈ l, keyChord pos e = Prod.map (key pos) (key pos) e := fun e he =>
    if_pos (hs.lt _ (List.mem_map_of_mem he)).le
  have hmap : l.map (keyChord pos) = l.map (Prod.map (key pos) (key pos)) :=
    List.map_congr_left hkc
  have hends : ends (l.map (Prod.map (key pos) (key pos))) = (ends l).map (key pos) := by
    simp [ends, List.map_flatMap, List.flatMap_map]
  have hmem : ∀ p, p ∈ ends l ↔ p ∈ P := by
    intro p
    have := hs.mem_iff (key pos p)
    rw [hends, hpts, List.mem_map_of_injective (key_injective hpos)] at this
    exact this.trans ⟨fun h => by
      obtain ⟨q, hq, e⟩ := Finset.mem_image.1 h
      exact key_injective hpos e ▸ hq, Finset.mem_image_of_mem _⟩
  have hcut : ∀ j, cutCount (prefixCut pos j) l = Skein.LeadTerm.cutWeight c j := fun j => by
    rw [cutCount_keyChord, hmap, hsc]
  have hst : IsState disc l := by
    refine ⟨List.Nodup.of_map (key pos) (hends ▸ hs.nodup), fun p hp => ?_, fun e he => ?_⟩
    · rw [hmem, hP] at hp ⊢
      exact hp
    by_contra hne
    have hle : disc (side e.1) < disc (side e.2) := by
      refine lt_of_le_of_ne (hdisc _ _ ?_) hne
      have := hs.lt _ (List.mem_map_of_mem he)
      simp only [Prod.map_fst, Prod.map_snd, key, Prod.Lex.toLex_lt_toLex] at this
      omega
    obtain ⟨t₀, ht₀, hmin⟩ := (Finset.univ.filter fun t => disc (side e.1) < disc t)
      |>.exists_min_image pos ⟨side e.2, by simp [hle]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₀ hmin
    have hlow : ∀ u, rank pos u < rank pos t₀ ↔ disc u ≤ disc (side e.1) := by
      intro u
      refine ⟨fun hu => not_lt.1 fun h => hu.not_ge ?_, fun hu => rank_lt_rank ?_⟩
      · rcases (hmin u h).lt_or_eq with h' | h'
        · exact (rank_lt_rank h').le
        · exact (congrArg (placeRank pos) h').le
      · exact not_le.1 fun h => absurd ((hdisc _ _ h).trans hu) ht₀.not_ge
    have hb : IsDiscBoundary pos disc (rank pos t₀) := fun u v hu hv h => by
      exact absurd ((hlow v).2 (h ▸ (hlow u).1 hu)) hv.not_gt
    have hzero := hc.2 ⟨rank pos t₀, Nat.lt_succ_of_lt (rank_lt_card pos t₀)⟩ hb
    have := hcut (rank pos t₀)
    rw [Skein.LeadTerm.cutWeight, dif_pos (Nat.lt_succ_of_lt (rank_lt_card pos t₀)), hzero] at this
    refine List.countP_eq_zero.1 this e he ?_
    simp [prefixCut, hlow, hle]
  refine ⟨l, hst, (hst.isCrossingless_iff hpos).2 (hmap ▸ hsn), ?_, funext fun i => ?_⟩
  · rintro ⟨e, he, hside⟩
    exact hsa _ (List.mem_map_of_mem he) (congrArg (rank pos) hside)
  rcases i with b | j
  · simp only [colour, Sum.elim_inl, List.countP_eq_length_filter]
    rw [← List.toFinset_card_of_nodup (hst.nodup.filter _), ← hPcard (b, false)]
    congr 1
    ext p
    simp [hmem]
  · simp only [colour, Sum.elim_inr, hcut, Skein.LeadTerm.cutWeight, j.2, dite_true, Fin.eta]

open Classical in
/-- The chosen crossingless diagram without turns of a colour. It depends only on the order of the
sides and the discs. -/
def colourState (pos disc : β × Bool → ℕ) (c : β ⊕ Fin (Fintype.card (β × Bool) + 1) → ℕ) :
    List (Port β × Port β) :=
  if h : ∃ l, IsState disc l ∧ IsCrossingless pos l ∧ ¬HasTurn l ∧ colour pos l = c then h.choose
  else []

/-- The chosen diagram of a colour is crossingless, without turns and of that colour. -/
lemma colourState_spec {pos disc : β × Bool → ℕ} (hpos : Function.Injective pos)
    (hdisc : ∀ s t, pos s ≤ pos t → disc s ≤ disc t)
    {c : β ⊕ Fin (Fintype.card (β × Bool) + 1) → ℕ} (hc : c ∈ colours hpos disc) :
    IsState disc (colourState pos disc c) ∧ IsCrossingless pos (colourState pos disc c) ∧
      ¬HasTurn (colourState pos disc c) ∧ colour pos (colourState pos disc c) = c := by
  rw [colourState, dif_pos (exists_state_of_mem_colours hpos hdisc hc)]
  exact (exists_state_of_mem_colours hpos hdisc hc).choose_spec

/-! ### The skein of a colour -/

namespace Rules

variable {R K : Type*} [CommRing R] [Ring K] [Algebra R K] (C : Rules β R K)

/-- The skein of a colour. -/
def colourVal (c : β ⊕ Fin (Fintype.card (β × Bool) + 1) → ℕ) : K :=
  C.val (colourState C.pos C.disc c)

/-- The skein of the zero colour is one. -/
lemma colourVal_zero : C.colourVal 0 = 1 := by
  obtain ⟨hs, -, -, hc⟩ := colourState_spec C.pos_injective C.disc_mono (zero_mem _)
  have := hs.length_eq_sum_colour (pos := C.pos)
  rw [hc] at this
  have hz : (colourState C.pos C.disc 0).length = 0 := by simpa using this
  rw [colourVal, List.eq_nil_of_length_eq_zero hz, C.val_nil]

omit [Fintype β] in
/-- Crossingless diagrams made of the same chords, up to their directions and order, have skeins
that differ by a unit. -/
lemma unitMultiple_of_keyChord_perm {l l' : List (Port β × Port β)} (hl : IsState C.disc l)
    (hl' : IsState C.disc l') (hc : IsCrossingless C.pos l)
    (h : (l.map (keyChord C.pos)).Perm (l'.map (keyChord C.pos))) :
    UnitMultiple R (C.val l) (C.val l') := by
  let o : Port β × Port β → Port β × Port β := fun c =>
    if key C.pos c.1 ≤ key C.pos c.2 then c else c.swap
  have ho : ∀ c, keyChord C.pos c = Prod.map (key C.pos) (key C.pos) (o c) := fun c => by
    by_cases h : key C.pos c.1 ≤ key C.pos c.2 <;> simp [keyChord, o, h] <;> rfl
  have flip : ∀ pre m, IsState C.disc (pre ++ m) →
      IsState C.disc (pre ++ m.map o) ∧
        UnitMultiple R (C.val (pre ++ m.map o)) (C.val (pre ++ m)) := by
    intro pre m
    induction m generalizing pre with
    | nil => exact fun h => ⟨h, 1, by simp⟩
    | cons c m ih =>
      intro hm
      have hstep : IsState C.disc (pre ++ o c :: m) ∧
          UnitMultiple R (C.val (pre ++ o c :: m)) (C.val (pre ++ c :: m)) := by
        by_cases h : key C.pos c.1 ≤ key C.pos c.2
        · rw [show o c = c from if_pos h]
          exact ⟨hm, 1, by simp⟩
        rw [show o c = c.swap from if_neg h]
        refine ⟨hm.of_ends_perm ?_ fun e he => ?_, C.val_flip pre c.1 c.2 m hm⟩
        · simpa using (List.Perm.swap c.2 c.1 _).append_left (ends pre)
        simp only [List.mem_append, List.mem_cons] at he
        rcases he with he | rfl | he
        · exact hm.disc_eq e (by simp [he])
        · exact (hm.disc_eq c (by simp)).symm
        · exact hm.disc_eq e (by simp [he])
      obtain ⟨h₁, u, hu⟩ := ih (pre ++ [o c]) (by simpa using hstep.1)
      obtain ⟨v, hv⟩ := hstep.2
      exact ⟨by simpa using h₁, u * v,
        by rw [Units.val_mul, ← smul_smul, ← hv]; simpa using hu⟩
  obtain ⟨hlo, u, hu⟩ := flip [] l hl
  obtain ⟨-, v, hv⟩ := flip [] l' hl'
  simp only [List.nil_append] at hlo hu hv
  have hp : (l.map o).Perm (l'.map o) := by
    refine (List.map_perm_map_iff
      ((key_injective C.pos_injective).prodMap (key_injective C.pos_injective))).1 ?_
    simpa [List.map_map, Function.comp_def, ← ho] using h
  have hco : IsCrossingless C.pos (l.map o) := by
    simp only [IsCrossingless, List.forall_mem_map]
    intro x hx y hy
    have hsw : ∀ z, o z = z ∨ o z = z.swap := fun z => ite_eq_or_eq _ _ _
    rcases hsw x with h₁ | h₁ <;> rcases hsw y with h₂ | h₂ <;>
      simp only [h₁, h₂, cross_flip_left, cross_flip_right, Prod.swap] <;> exact hc x hx y hy
  obtain ⟨w, hw⟩ : UnitMultiple R (C.val (l'.map o)) (C.val (l.map o)) := by
    refine perm_invariant (Q := fun m => (l.map o).Perm m)
      (P := fun m => UnitMultiple R (C.val m) (C.val (l.map o)))
      (fun _ _ h h' => h'.trans h) ?_ hp [] (List.Perm.refl _) ⟨1, by simp⟩
    rintro pre x y post hpm ⟨w, hw⟩
    obtain ⟨t, ht⟩ := C.val_comm pre x y post (hlo.perm hpm)
      (hco x (hpm.mem_iff.2 (by simp)) y (hpm.mem_iff.2 (by simp)))
    exact ⟨t * w, by rw [ht, hw, smul_smul, Units.val_mul]⟩
  refine ⟨u⁻¹ * w⁻¹ * v, ?_⟩
  rw [hu, hv, smul_smul] at hw
  rw [Units.val_mul, Units.val_mul, mul_assoc, ← smul_smul _ _ (C.val l'), ← smul_smul, hw]
  simp only [smul_smul]
  rw [show ((↑u⁻¹ : R) * (↑w⁻¹ * (↑w * ↑u))) = 1 by simp, one_smul]

omit [Fintype β] in
/-- Relabelling keeps the order of the places of the ends of a diagram. -/
lemma key_relabel_lt_iff {l : List (Port β × Port β)} (hl : IsState C.disc l) {f : β → ℕ → ℕ}
    (hf : ∀ b, StrictMonoOn (f b) {j | ((b, j), false) ∈ ends l}) {p q : Port β}
    (hp : p ∈ ends l) (hq : q ∈ ends l) :
    key C.pos (relabel f p) < key C.pos (relabel f q) ↔ key C.pos p < key C.pos q := by
  have hfalse : ∀ r ∈ ends l, (r.1, false) ∈ ends l := by
    rintro ⟨t, e⟩ hr
    cases e
    · exact hr
    · exact hl.partner_mem _ hr
  have hp' := hfalse p hp
  have hq' := hfalse q hq
  obtain ⟨⟨b, i⟩, e⟩ := p
  obtain ⟨⟨b', j⟩, e'⟩ := q
  simp only [key, relabel, side, Prod.Lex.toLex_lt_toLex]
  refine or_congr Iff.rfl (and_congr_right fun h => ?_)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (C.pos_injective h)
  have h₁ := (hf b).lt_iff_lt hp' hq'
  have h₂ := (hf b).lt_iff_lt hq' hp'
  cases e <;> simp [h₁, h₂]

/-- A crossingless diagram without turns is a unit multiple of the skein of its colour. -/
theorem unitMultiple_colourVal {l : List (Port β × Port β)} (hl : IsState C.disc l)
    (hc : IsCrossingless C.pos l) (ht : ¬HasTurn l) :
    UnitMultiple R (C.val l) (C.colourVal (colour C.pos l)) := by
  classical
  obtain ⟨hs, hsc, hst, hcol⟩ :=
    colourState_spec C.pos_injective C.disc_mono (hl.colour_mem_colours C.pos_injective ht)
  -- both diagrams moved onto the first strands of each band
  have norm : ∀ m, IsState C.disc m → IsCrossingless C.pos m → ¬HasTurn m →
      ∃ m', IsState C.disc m' ∧ IsCrossingless C.pos m' ∧ ¬HasTurn m' ∧
        colour C.pos m' = colour C.pos m ∧
        (∀ p : Port β, p ∈ ends m' ↔ p.1.2 < colour C.pos m (.inl p.1.1)) ∧
        UnitMultiple R (C.val m') (C.val m) := by
    intro m hm hmc hmt
    have hside : ∀ c ∈ m, side c.1 ≠ side c.2 := fun c h e => hmt ⟨c, h, e⟩
    obtain ⟨f, hf, hm', -, hfill⟩ := hm.exists_relabel hside
    refine ⟨_, hm', ?_, ?_, colour_map_relabel _ f m, fun p => ?_, C.val_relabel m f hm hf⟩
    · simp only [IsCrossingless, List.forall_mem_map]
      intro x hx y hy hxy
      have mem : ∀ c ∈ m, c.1 ∈ ends m ∧ c.2 ∈ ends m := fun c h =>
        ⟨List.mem_flatMap.2 ⟨c, h, by simp⟩, List.mem_flatMap.2 ⟨c, h, by simp⟩⟩
      obtain ⟨x₁, x₂⟩ := mem x hx
      obtain ⟨y₁, y₂⟩ := mem y hy
      refine hmc x hx y hy ?_
      simp only [Cross, Crosses, Between, Prod.map_fst, Prod.map_snd] at hxy ⊢
      rw [C.key_relabel_lt_iff hm hf x₁ y₁, C.key_relabel_lt_iff hm hf y₁ x₂,
        C.key_relabel_lt_iff hm hf x₂ y₁, C.key_relabel_lt_iff hm hf y₁ x₁,
        C.key_relabel_lt_iff hm hf x₁ y₂, C.key_relabel_lt_iff hm hf y₂ x₂,
        C.key_relabel_lt_iff hm hf x₂ y₂, C.key_relabel_lt_iff hm hf y₂ x₁] at hxy
      exact hxy
    · rintro ⟨c, hc', e⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc'
      exact hside d hd e
    · rw [hfill p]
      simp [colour, countP_side hside]
  obtain ⟨a, ha, hac, hat, hca, hpa, u, hu⟩ := norm l hl hc ht
  obtain ⟨b, hb, hbc, hbt, hcb, hpb, v, hv⟩ := norm _ hs hsc hst
  have hpts : ((ends a).map (key C.pos)).toFinset = ((ends b).map (key C.pos)).toFinset := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, hpa, hpb, hcol]
  have hma := ha.isMatching C.pos_injective (pos := C.pos)
  have hmb := hpts ▸ hb.isMatching C.pos_injective (pos := C.pos)
  have hcut : ∀ j, Skein.LeadTerm.cutCount (keyRank C.pos) j (a.map (keyChord C.pos)) =
      Skein.LeadTerm.cutCount (keyRank C.pos) j (b.map (keyChord C.pos)) := by
    intro j
    have hzero : ∀ m : List (Port β × Port β), Fintype.card (β × Bool) < j →
        cutCount (prefixCut C.pos j) m = 0 := fun m hj => by
      refine List.countP_eq_zero.2 fun c _ => ?_
      simp [prefixCut, (rank_lt_card C.pos _).trans hj]
    rw [← cutCount_keyChord, ← cutCount_keyChord]
    by_cases hj : Fintype.card (β × Bool) < j
    · rw [hzero a hj, hzero b hj]
    · exact congrFun (hca.trans (hcol.symm.trans hcb.symm)) (.inr ⟨j, by omega⟩)
  have hperm : (a.map (keyChord C.pos)).Perm (b.map (keyChord C.pos)) := by
    have nd : ∀ {pts} {s : List ((ℕ ×ₗ ℤ) × (ℕ ×ₗ ℤ))}, IsMatching pts s → s.Nodup :=
      fun {_ s} h => by
        refine List.Pairwise.of_map Prod.fst (fun _ _ hne he => hne (congrArg Prod.fst he))
          (h.nodup.sublist ?_)
        clear h
        induction s with
        | nil => simp
        | cons c s ih =>
          simp only [ends_cons, List.map_cons] at ih ⊢
          exact (ih.cons _).cons_cons _
    refine (List.perm_ext_iff_of_nodup (nd hma) (nd hmb)).2 ?_
    exact Skein.LeadTerm.mem_iff_of_cutCount_eq (keyRank_monotone _) hma hmb
      ((ha.isCrossingless_iff C.pos_injective).1 hac)
      ((hb.isCrossingless_iff C.pos_injective).1 hbc)
      (isAcross_keyChord C.pos_injective hat) (isAcross_keyChord C.pos_injective hbt) hcut
  obtain ⟨w, hw⟩ := C.unitMultiple_of_keyChord_perm ha hb hac hperm
  refine ⟨u⁻¹ * (w * v), ?_⟩
  rw [Units.val_mul, Units.val_mul, colourVal, ← smul_smul, ← smul_smul, ← hv, ← hw, hu,
    smul_smul, Units.inv_mul, one_smul]

end Rules

end Canon.ChordCalculus

end
