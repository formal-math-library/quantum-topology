import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.Colour

/-!
# The leading colour of a diagram and of a product

Resolving the crossings of a diagram without turns, one smoothing keeps the colour and has no turn
and every other one has a turn or a smaller colour; a turn leads to smaller colours. Hence the
skein of such a diagram is a unit multiple of that of its colour up to componentwise smaller
colours, and so is a product of the skeins of two colours for the sum of the colours.

## Main results

* `Canon.ChordCalculus.Rules.val_colour_leading`
* `Canon.ChordCalculus.Rules.colourVal_mul`
* `Canon.ChordCalculus.Rules.span_colourVal_eq_top`
-/

noncomputable section

namespace Canon.ChordCalculus

open Skein.LeadTerm (chordCut chordCut_swap)

/-- Of a crossing with chords `a c` and `b d`, the smoothing `a b`, `c d` keeps the weights and has
no returning chord, and the other one has a returning chord or weighs less somewhere. -/
def IsKeptPairing {P : Type*} (r : P → ℕ) (a c b d : P) : Prop :=
  (∀ j, chordCut r j (a, b) + chordCut r j (c, d) = chordCut r j (a, c) + chordCut r j (b, d)) ∧
    (r a ≠ r b ∧ r c ≠ r d) ∧
      ((r a = r d ∨ r c = r b) ∨ ∃ p ∈ [a, c, b, d],
        chordCut r (r p) (a, d) + chordCut r (r p) (c, b) <
          chordCut r (r p) (a, c) + chordCut r (r p) (b, d))

/-- Reversing both crossing chords does not matter. -/
lemma IsKeptPairing.reverse {P : Type*} {r : P → ℕ} {a c b d : P}
    (h : IsKeptPairing r a c b d) : IsKeptPairing r c a d b := by
  have cs : ∀ j (u v : P), chordCut r j (u, v) = chordCut r j (v, u) := fun j u v =>
    chordCut_swap r j (v, u)
  obtain ⟨h₁, ⟨h₂, h₃⟩, h₄⟩ := h
  refine ⟨fun j => ?_, ⟨h₃, h₂⟩, h₄.imp (fun h => h.symm.imp id id) ?_⟩
  · rw [cs j c a, cs j d b, ← h₁ j, add_comm]
  · rintro ⟨p, hp, hlt⟩
    refine ⟨p, by simp at hp ⊢; tauto, ?_⟩
    rwa [cs (r p) c a, cs (r p) d b, add_comm]

/-- The order of the crossing chords does not matter. -/
lemma IsKeptPairing.exchange {P : Type*} {r : P → ℕ} {a c b d : P}
    (h : IsKeptPairing r a c b d) : IsKeptPairing r b d a c := by
  have cs : ∀ j (u v : P), chordCut r j (u, v) = chordCut r j (v, u) := fun j u v =>
    chordCut_swap r j (v, u)
  obtain ⟨h₁, ⟨h₂, h₃⟩, h₄⟩ := h
  refine ⟨fun j => ?_, ⟨h₂.symm, h₃.symm⟩,
    h₄.imp (fun h => h.symm.imp Eq.symm Eq.symm) ?_⟩
  · rw [cs j b a, cs j d c, h₁ j, add_comm]
  · rintro ⟨p, hp, hlt⟩
    refine ⟨p, by simp at hp ⊢; tauto, ?_⟩
    rwa [cs (r p) b c, cs (r p) d a, add_comm (chordCut r (r p) (c, b)),
      add_comm (chordCut r (r p) (b, d))]

/-- The effect of the two smoothings of a crossing on the weights: neither weighs more, and
unless one of the crossing chords returns to its side one of them is kept. -/
lemma smoothing_weights {P : Type*} [LinearOrder P] {r : P → ℕ} (hr : Monotone r) {a c b d : P}
    (h : [a, c, b, d].Nodup) (hx : Crosses (a, c) (b, d)) :
    (∀ j, chordCut r j (a, b) + chordCut r j (c, d) ≤ chordCut r j (a, c) + chordCut r j (b, d) ∧
        chordCut r j (a, d) + chordCut r j (c, b) ≤ chordCut r j (a, c) + chordCut r j (b, d)) ∧
      (r a ≠ r c → r b ≠ r d → IsKeptPairing r a c b d ∨ IsKeptPairing r a c d b) := by
  have cs : ∀ j (u v : P), chordCut r j (u, v) = chordCut r j (v, u) := fun j u v =>
    chordCut_swap r j (v, u)
  let Q : P → P → P → P → Prop := fun a c b d =>
    (∀ j, chordCut r j (a, b) + chordCut r j (c, d) ≤ chordCut r j (a, c) + chordCut r j (b, d) ∧
        chordCut r j (a, d) + chordCut r j (c, b) ≤ chordCut r j (a, c) + chordCut r j (b, d)) ∧
      (r a ≠ r c → r b ≠ r d → IsKeptPairing r a c b d ∨ IsKeptPairing r a c d b)
  have flip₁ : ∀ a c b d, Q a c b d → Q c a b d := by
    rintro a c b d ⟨h₁, h₂⟩
    refine ⟨fun j => ?_, fun hac hbd =>
      (h₂ hac.symm hbd).symm.imp IsKeptPairing.reverse IsKeptPairing.reverse⟩
    rw [cs j c a, add_comm (chordCut r j (c, b)), add_comm (chordCut r j (c, d))]
    exact (h₁ j).symm
  have flip₂ : ∀ a c b d, Q a c b d → Q a c d b := by
    rintro a c b d ⟨h₁, h₂⟩
    refine ⟨fun j => ?_, fun hac hbd => (h₂ hac hbd.symm).symm⟩
    rw [cs j d b]
    exact (h₁ j).symm
  have exch : ∀ a c b d, Q a c b d → Q b d a c := by
    rintro a c b d ⟨h₁, h₂⟩
    refine ⟨fun j => ?_, fun hbd hac => (h₂ hac hbd).imp IsKeptPairing.exchange
      fun h => h.exchange.reverse⟩
    have := h₁ j
    rw [cs j b a, cs j d c, cs j b c, cs j d a]
    omega
  have base : ∀ a b c d, a < b → b < c → c < d → Q a c b d := by
    intro a b c d hab hbc hcd
    refine ⟨fun j => ?_, fun hac hbd => ?_⟩
    · have hk := Skein.LeadTerm.cutCount_keptSmoothing hr hab hbc hcd j
      have hl := Skein.LeadTerm.cutCount_lostSmoothing_le hr hab hbc hcd j
      simp only [Skein.LeadTerm.keptSmoothing, Skein.LeadTerm.lostSmoothing] at hk hl
      split_ifs at hk hl <;>
        simp only [Skein.LeadTerm.cutCount, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil] at hk hl <;>
        rw [cs j c b] <;> omega
    have hk := Skein.LeadTerm.cutCount_keptSmoothing hr hab hbc hcd
    have hl := Skein.LeadTerm.lostSmoothing_lower hr hab hbc hcd
    have ha := Skein.LeadTerm.isAcross_keptSmoothing hr hab hbc hcd hac hbd
    simp only [Skein.LeadTerm.keptSmoothing, Skein.LeadTerm.lostSmoothing] at hk hl ha
    split_ifs at hk hl ha with h
    · exact Or.inl ⟨fun j => by simpa [Skein.LeadTerm.cutCount] using hk j,
        ⟨ha (a, b) (by simp), ha (c, d) (by simp)⟩, Or.inl (Or.inr h.symm)⟩
    · refine Or.inr ⟨fun j => ?_, ⟨ha (a, d) (by simp), fun e => h e.symm⟩, ?_⟩
      · have := hk j
        simp only [Skein.LeadTerm.cutCount, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil] at this
        rw [cs j c b, cs j d b]
        omega
      rcases hl with ⟨e, he, hne⟩ | hl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact Or.inl (Or.inl (not_not.1 hne))
        · exact Or.inl (Or.inr (not_not.1 hne))
      · refine Or.inr ⟨c, by simp, ?_⟩
        rw [cs (r c) d b]
        simpa [Skein.LeadTerm.cutCount] using hl
  change Q a c b d
  suffices ∀ a c b d, [a, c, b, d].Nodup → Crosses (a, c) (b, d) → a < c → b < d → Q a c b d by
    have hne : a ≠ c ∧ b ≠ d := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      exact ⟨h.1.1, h.2.2.1⟩
    rcases hne.1.lt_or_gt with h₁ | h₁ <;> rcases hne.2.lt_or_gt with h₂ | h₂
    · exact this _ _ _ _ h hx h₁ h₂
    · exact flip₂ _ _ _ _ (this a c d b (((List.Perm.swap d b []).cons c).cons a |>.nodup_iff.1 h)
        ((crosses_swap_right (a, c) (b, d)).2 hx) h₁ h₂)
    · exact flip₁ _ _ _ _ (this c a b d ((List.Perm.swap c a _).nodup_iff.1 h)
        ((crosses_swap_left (a, c) (b, d)).2 hx) h₁ h₂)
    · refine flip₁ _ _ _ _ (flip₂ _ _ _ _ (this c a d b ?_ ?_ h₁ h₂))
      · exact ((List.Perm.swap c a _).trans (((List.Perm.swap d b []).cons a).cons c)).nodup_iff.1 h
      · exact (crosses_swap_left (a, c) (d, b)).2 ((crosses_swap_right (a, c) (b, d)).2 hx)
  intro a c b d h hx hac hbd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rcases (crosses_iff_interleave hac hbd h.1.2.1 h.2.1.2).1 hx with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact base _ _ _ _ h₁ h₂ h₃
  · exact exch _ _ _ _ (base _ _ _ _ h₁ h₂ h₃)

variable {β : Type*} [Fintype β]

/-- The cuts are read off from the places of the ends. -/
lemma cutCount_map_key (pos : β × Bool → ℕ) (j : ℕ) (l : List (Port β × Port β)) :
    cutCount (prefixCut pos j) l =
      (l.map fun c => chordCut (keyRank pos) j (key pos c.1, key pos c.2)).sum := by
  rw [cutCount_keyChord, Skein.LeadTerm.cutCount, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
  rcases keyChord_cases pos c with h | h <;> simp only [Function.comp_apply, h]
  exact chordCut_swap _ _ (key pos c.1, key pos c.2)

/-- A diagram with fewer chords, among the ends of another one and with no larger cuts, has a
smaller colour. -/
lemma colour_lt_of_length_lt {pos disc : β × Bool → ℕ} {l l' : List (Port β × Port β)}
    (hl : IsState disc l) (hl' : IsState disc l') (hlen : l'.length < l.length)
    (hsub : ∀ p ∈ ends l', p ∈ ends l)
    (hcut : ∀ cut, cutCount cut l' ≤ cutCount cut l) : colour pos l' < colour pos l := by
  refine lt_of_le_of_ne (fun i => ?_) fun h => ?_
  · rcases i with b | j
    · exact (List.subperm_of_subset hl'.nodup hsub).countP_le _
    · exact hcut _
  · rw [hl.length_eq_sum_colour (pos := pos), hl'.length_eq_sum_colour (pos := pos), h] at hlen
    exact lt_irrefl _ hlen

namespace Rules

variable {R K : Type*} [CommRing R] [Ring K] [Algebra R K] (C : Rules β R K)

/-- The span of the skeins of the colours below the given one. -/
def colourLower (c : β ⊕ Fin (Fintype.card (β × Bool) + 1) → ℕ) : Submodule R K :=
  Submodule.span R (C.colourVal '' {q | q ∈ colours C.pos_injective C.disc ∧ q < c})

/-- The span below a colour increases with it. -/
lemma colourLower_mono {c d : β ⊕ Fin (Fintype.card (β × Bool) + 1) → ℕ} (h : c ≤ d) :
    C.colourLower c ≤ C.colourLower d :=
  Submodule.span_mono (Set.image_mono fun _ hq => ⟨hq.1, hq.2.trans_le h⟩)

/-- The leading colour of a diagram: with a turn its skein lies below its colour, and without one
it is a unit multiple of that of its colour up to lower colours. -/
def HasLeadingColour (l : List (Port β × Port β)) : Prop :=
  (HasTurn l → C.val l ∈ C.colourLower (colour C.pos l)) ∧
    (¬HasTurn l → ∃ u : Rˣ,
      C.val l - (u : R) • C.colourVal (colour C.pos l) ∈ C.colourLower (colour C.pos l))

variable {C} in
/-- A diagram with a leading colour lies below every larger colour. -/
lemma HasLeadingColour.mem_colourLower {l : List (Port β × Port β)}
    (h : C.HasLeadingColour l) (hl : IsState C.disc l)
    {c : β ⊕ Fin (Fintype.card (β × Bool) + 1) → ℕ} (hc : colour C.pos l < c) :
    C.val l ∈ C.colourLower c := by
  by_cases ht : HasTurn l
  · exact C.colourLower_mono hc.le (h.1 ht)
  obtain ⟨u, hu⟩ := h.2 ht
  have hD : (u : R) • C.colourVal (colour C.pos l) ∈ C.colourLower c :=
    Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, ⟨hl.colour_mem_colours C.pos_injective ht, hc⟩, rfl⟩)
  simpa using Submodule.add_mem _ (C.colourLower_mono hc.le hu) hD

variable {C} in
/-- A leading colour does not depend on a unit. -/
lemma HasLeadingColour.of_unitMultiple {l l' : List (Port β × Port β)}
    (h : C.HasLeadingColour l) (hp : l.Perm l') (hu : UnitMultiple R (C.val l') (C.val l)) :
    C.HasLeadingColour l' := by
  obtain ⟨v, hv⟩ := hu
  have ht : HasTurn l' ↔ HasTurn l := by simp [HasTurn, hp.mem_iff]
  rw [HasLeadingColour, ← colour_perm C.pos hp, ht, hv]
  refine ⟨fun h' => Submodule.smul_mem _ _ (h.1 h'), fun h' => ?_⟩
  obtain ⟨u, hu⟩ := h.2 h'
  exact ⟨v * u, by
    rw [Units.val_mul, ← smul_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ hu⟩

/-- A combination of two smoothings with unit coefficients has the leading colour of the
crossing. -/
lemma hasLeadingColour_of_smoothing {pre post : List (Port β × Port β)} {a c b d : Port β}
    {m : List (Port β × Port β)} (hs : IsState C.disc (pre ++ (a, c) :: (b, d) :: post))
    (hx : Cross C.pos (a, c) (b, d)) (hm : (pre ++ (a, c) :: (b, d) :: post).Perm m)
    (hA : C.HasLeadingColour (pre ++ (a, b) :: (c, d) :: post))
    (hB : C.HasLeadingColour (pre ++ (a, d) :: (c, b) :: post))
    (hval : ∃ u v : Rˣ, C.val m = (u : R) • C.val (pre ++ (a, b) :: (c, d) :: post) +
      (v : R) • C.val (pre ++ (a, d) :: (c, b) :: post)) :
    C.HasLeadingColour m := by
  classical
  obtain ⟨u, v, huv⟩ := hval
  have hsA := C.isState_smoothA hs hx
  have hsB := C.isState_smoothB hs hx
  have hinj := key_injective C.pos_injective
  have hnd : [key C.pos a, key C.pos c, key C.pos b, key C.pos d].Nodup := by
    refine (hs.nodup.map hinj).sublist ?_
    simp
  obtain ⟨hle, hlead⟩ := smoothing_weights (keyRank_monotone C.pos) hnd hx
  set O := pre ++ (a, c) :: (b, d) :: post with hO
  set A := pre ++ (a, b) :: (c, d) :: post with hAdef
  set B := pre ++ (a, d) :: (c, b) :: post with hBdef
  have hAle : colour C.pos A ≤ colour C.pos O := by
    intro i
    rcases i with e | j
    · exact ((ends_smoothA pre post a b c d).countP_eq _).ge
    · simp only [colour, Sum.elim_inr, cutCount_map_key, hO, hAdef, List.map_append,
        List.map_cons, List.sum_append, List.sum_cons]
      have := (hle j).1
      omega
  have hBle : colour C.pos B ≤ colour C.pos O := by
    intro i
    rcases i with e | j
    · exact ((ends_smoothB pre post a b c d).countP_eq _).ge
    · simp only [colour, Sum.elim_inr, cutCount_map_key, hO, hBdef, List.map_append,
        List.map_cons, List.sum_append, List.sum_cons]
      have := (hle j).2
      omega
  have hturn : HasTurn m ↔ HasTurn O := by simp [HasTurn, hm.mem_iff]
  rw [HasLeadingColour, ← colour_perm C.pos hm, hturn, huv]
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · obtain ⟨htA, htB⟩ := HasTurn.smoothing C.pos_injective hs.nodup hx ht
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (C.colourLower_mono hAle (hA.1 htA)))
      (Submodule.smul_mem _ _ (C.colourLower_mono hBle (hB.1 htB)))
  have hrest : ∀ e, (e ∈ pre ∨ e ∈ post) → side e.1 ≠ side e.2 := fun e he h =>
    ht ⟨e, by simp only [hO, List.mem_append, List.mem_cons]; tauto, h⟩
  have hrank : ∀ p q : Port β, keyRank C.pos (key C.pos p) = keyRank C.pos (key C.pos q) ↔
      side p = side q := fun p q => (rank_injective C.pos_injective).eq_iff
  have hac : side a ≠ side c := fun h => ht ⟨(a, c), by simp [hO], h⟩
  have hbd : side b ≠ side d := fun h => ht ⟨(b, d), by simp [hO], h⟩
  have hlt : ∀ p : Port β, keyRank C.pos (key C.pos p) < Fintype.card (β × Bool) + 1 :=
    fun p => Nat.lt_succ_of_lt (rank_lt_card C.pos _)
  have lose : ∀ (p : ℕ ×ₗ ℤ) (x y z w : Port β) (L : List (Port β × Port β)),
      L = pre ++ (x, y) :: (z, w) :: post →
      p ∈ [key C.pos a, key C.pos c, key C.pos b, key C.pos d] →
      chordCut (keyRank C.pos) (keyRank C.pos p) (key C.pos x, key C.pos y) +
          chordCut (keyRank C.pos) (keyRank C.pos p) (key C.pos z, key C.pos w) <
        chordCut (keyRank C.pos) (keyRank C.pos p) (key C.pos a, key C.pos c) +
          chordCut (keyRank C.pos) (keyRank C.pos p) (key C.pos b, key C.pos d) →
      colour C.pos L ≠ colour C.pos O := by
    intro p x y z w L hL hp hlt' h
    obtain ⟨q, rfl⟩ : ∃ q, key C.pos q = p := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    have := congrFun h (.inr ⟨_, hlt q⟩)
    simp only [colour, Sum.elim_inr, cutCount_map_key, hO, hL, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons] at this
    omega
  rcases hlead (fun h => hac ((hrank a c).1 h)) (fun h => hbd ((hrank b d).1 h)) with
    ⟨hkeep, ⟨h₁, h₂⟩, hl⟩ | ⟨hkeep', ⟨h₁, h₂⟩, hl'⟩
  · have htA : ¬HasTurn A := by
      rintro ⟨e, he, hee⟩
      simp only [hAdef, List.mem_append, List.mem_cons] at he
      rcases he with he | rfl | rfl | he
      exacts [hrest e (.inl he) hee, h₁ ((hrank a b).2 hee), h₂ ((hrank c d).2 hee),
        hrest e (.inr he) hee]
    have hcol : colour C.pos A = colour C.pos O := by
      funext i
      rcases i with e | j
      · exact ((ends_smoothA pre post a b c d).countP_eq _).symm
      · simp only [colour, Sum.elim_inr, cutCount_map_key, hO, hAdef, List.map_append,
          List.map_cons, List.sum_append, List.sum_cons]
        have := hkeep j
        omega
    obtain ⟨w, hw⟩ := hA.2 htA
    have hlow : C.val B ∈ C.colourLower (colour C.pos O) := by
      rcases hl with (h | h) | ⟨p, hp, h⟩
      · exact C.colourLower_mono hBle (hB.1 ⟨(a, d), by simp [hBdef], (hrank a d).1 h⟩)
      · exact C.colourLower_mono hBle (hB.1 ⟨(c, b), by simp [hBdef], (hrank c b).1 h⟩)
      · exact hB.mem_colourLower hsB (lt_of_le_of_ne hBle (lose p a d c b B hBdef hp h))
    refine ⟨u * w, ?_⟩
    rw [hcol] at hw
    rw [Units.val_mul, ← smul_smul, add_sub_right_comm, ← smul_sub]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hw) (Submodule.smul_mem _ _ hlow)
  · have hbd' : ∀ j, chordCut (keyRank C.pos) j (key C.pos d, key C.pos b) =
        chordCut (keyRank C.pos) j (key C.pos b, key C.pos d) := fun j =>
      chordCut_swap _ j (key C.pos b, key C.pos d)
    simp only [hbd'] at hkeep' hl'
    have htB : ¬HasTurn B := by
      rintro ⟨e, he, hee⟩
      simp only [hBdef, List.mem_append, List.mem_cons] at he
      rcases he with he | rfl | rfl | he
      exacts [hrest e (.inl he) hee, h₁ ((hrank a d).2 hee), h₂ ((hrank c b).2 hee),
        hrest e (.inr he) hee]
    have hcol : colour C.pos B = colour C.pos O := by
      funext i
      rcases i with e | j
      · exact ((ends_smoothB pre post a b c d).countP_eq _).symm
      · simp only [colour, Sum.elim_inr, cutCount_map_key, hO, hBdef, List.map_append,
          List.map_cons, List.sum_append, List.sum_cons]
        have := hkeep' j
        omega
    obtain ⟨w, hw⟩ := hB.2 htB
    have hlow : C.val A ∈ C.colourLower (colour C.pos O) := by
      rcases hl' with (h | h) | ⟨p, hp, h⟩
      · exact C.colourLower_mono hAle (hA.1 ⟨(a, b), by simp [hAdef], (hrank a b).1 h⟩)
      · exact C.colourLower_mono hAle (hA.1 ⟨(c, d), by simp [hAdef], (hrank c d).1 h⟩)
      · exact hA.mem_colourLower hsA (lt_of_le_of_ne hAle (lose p a b c d A hAdef
          (by simp at hp ⊢; tauto) h))
    refine ⟨v * w, ?_⟩
    rw [hcol] at hw
    rw [Units.val_mul, ← smul_smul, add_sub_assoc, ← smul_sub]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hlow) (Submodule.smul_mem _ _ hw)

/-- Every diagram has a leading colour. -/
theorem val_colour_leading {l : List (Port β × Port β)} (hl : IsState C.disc l) :
    C.HasLeadingColour l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ihn =>
  induction hN : crossCount (l.map (Prod.map (key C.pos) (key C.pos)))
    using Nat.strong_induction_on generalizing l with
  | _ N ih =>
  subst hN hn
  have hinj := key_injective C.pos_injective
  by_cases hc : IsCrossingless C.pos l
  · refine ⟨fun ht => ?_, fun ht => ?_⟩
    · obtain ⟨l', hl', hlen, hsub, hcut, r, hr⟩ := C.exists_turn_reduction hl hc ht
      rw [hr]
      exact Submodule.smul_mem _ _ ((ihn _ hlen hl' rfl).mem_colourLower hl'
        (colour_lt_of_length_lt hl hl' hlen hsub hcut))
    · obtain ⟨u, hu⟩ := C.unitMultiple_colourVal hl hc ht
      exact ⟨u, by simp [hu]⟩
  -- two neighbouring chords cross
  have key : ∀ pre a c b d post, l.Perm (pre ++ (a, c) :: (b, d) :: post) →
      Cross C.pos (a, c) (b, d) →
      C.HasLeadingColour (pre ++ (a, c) :: (b, d) :: post) ∧
        C.HasLeadingColour (pre ++ (b, d) :: (a, c) :: post) := by
    intro pre a c b d post hp hx
    have hs := hl.perm hp
    have hp' : l.Perm ((a, c) :: (b, d) :: (pre ++ post)) :=
      hp.trans (List.perm_middle.trans (List.perm_middle.cons _))
    have hnd : ((((a, c) :: (b, d) :: (pre ++ post)).map
        (Prod.map (key C.pos) (key C.pos))).flatMap fun z => [z.1, z.2]).Nodup := by
      simpa [ends, List.map_flatMap, List.flatMap_map] using (hl.perm hp').nodup.map hinj
    simp only [List.map_cons, Prod.map_apply] at hnd
    have low : ∀ x y : Port β × Port β,
        crossCount ((x :: y :: (pre ++ post)).map (Prod.map (key C.pos) (key C.pos))) <
          crossCount (((a, c) :: (b, d) :: (pre ++ post)).map
            (Prod.map (key C.pos) (key C.pos))) →
        IsState C.disc (pre ++ x :: y :: post) → C.HasLeadingColour (pre ++ x :: y :: post) := by
      intro x y hlt hst
      refine ih _ ?_ hst (by simp [hp.length_eq]) rfl
      rw [crossCount_perm (hp'.map _), crossCount_perm
        ((List.perm_middle.trans (List.perm_middle.cons x)).map _)]
      exact hlt
    have hA := low (a, b) (c, d) (crossCount_smooth_lt hx hnd) (C.isState_smoothA hs hx)
    have hB := low (a, d) (c, b) (crossCount_smooth_lt' hx hnd) (C.isState_smoothB hs hx)
    obtain ⟨u, v, u', v', h₁, h₂⟩ := C.val_skein pre a c b d post hs hx
    exact ⟨C.hasLeadingColour_of_smoothing hs hx (List.Perm.refl _) hA hB ⟨u, v, h₁⟩,
      C.hasLeadingColour_of_smoothing hs hx ((List.Perm.swap _ _ _).append_left pre) hA hB
        ⟨u', v', h₂⟩⟩
  simp only [IsCrossingless, not_forall, not_not] at hc
  obtain ⟨x, hx, y, hy, hxy⟩ := hc
  have hne : x ≠ y := fun h => not_crosses_self _ (h ▸ hxy : Cross C.pos x x)
  obtain ⟨r, hr⟩ : ∃ r, l.Perm (x :: y :: r) := by
    classical
    exact ⟨(l.erase x).erase y, (List.perm_cons_erase hx).trans
      ((List.perm_cons_erase ((List.mem_erase_of_ne hne.symm).2 hy)).cons x)⟩
  obtain ⟨a, c⟩ := x
  obtain ⟨b, d⟩ := y
  refine perm_invariant (Q := fun m => l.Perm m) (P := C.HasLeadingColour)
    (fun _ _ h h' => h'.trans h) ?_ hr.symm [] (by simpa using hr)
    (by simpa using (key [] a c b d r hr hxy).1)
  rintro pre ⟨a, c⟩ ⟨b, d⟩ post hp hm
  by_cases hxy : Cross C.pos (a, c) (b, d)
  · exact (key pre a c b d post hp hxy).2
  · exact hm.of_unitMultiple ((List.Perm.swap _ _ _).append_left pre)
      (C.val_comm pre _ _ post (hl.perm hp) hxy)

/-- The product of the skeins of two colours is a unit multiple of that of their sum, up to
smaller colours. -/
theorem colourVal_mul {s t : β ⊕ Fin (Fintype.card (β × Bool) + 1) → ℕ}
    (hs : s ∈ colours C.pos_injective C.disc) (ht : t ∈ colours C.pos_injective C.disc) :
    ∃ u : Rˣ, C.colourVal s * C.colourVal t - (u : R) • C.colourVal (s + t) ∈
      C.colourLower (s + t) := by
  obtain ⟨hl, -, hlt, hls⟩ := colourState_spec C.pos_injective C.disc_mono hs
  obtain ⟨hl', -, hlt', hlt₂⟩ := colourState_spec C.pos_injective C.disc_mono ht
  obtain ⟨f, hu, v, hv⟩ := C.exists_juxtapose hl hl'
  have hturn : ¬HasTurn (colourState C.pos C.disc s ++
      (colourState C.pos C.disc t).map (Prod.map (relabel f) (relabel f))) := by
    rintro ⟨e, he, hee⟩
    rcases List.mem_append.1 he with he | he
    · exact hlt ⟨e, he, hee⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
      exact hlt' ⟨d, hd, hee⟩
  obtain ⟨u, hu'⟩ := (C.val_colour_leading hu).2 hturn
  rw [colour_append, colour_map_relabel, hls, hlt₂, hv] at hu'
  refine ⟨v⁻¹ * u, ?_⟩
  have := Submodule.smul_mem _ (↑v⁻¹ : R) hu'
  rwa [smul_sub, smul_smul, smul_smul, Units.inv_mul, one_smul, ← Units.val_mul] at this

/-- The skeins of the colours span the skeins of all diagrams. -/
theorem span_colourVal_eq_top (h : Submodule.span R (C.val '' {l | IsState C.disc l}) = ⊤) :
    Submodule.span R (C.colourVal '' (colours C.pos_injective C.disc : Set _)) = ⊤ := by
  refine top_le_iff.1 (h ▸ Submodule.span_le.2 ?_)
  rintro _ ⟨l, hl, rfl⟩
  have hlow : ∀ c, C.colourLower c ≤
      Submodule.span R (C.colourVal '' (colours C.pos_injective C.disc : Set _)) := fun c =>
    Submodule.span_mono (Set.image_mono fun q hq => hq.1)
  by_cases ht : HasTurn l
  · exact hlow _ ((C.val_colour_leading hl).1 ht)
  obtain ⟨u, hu⟩ := (C.val_colour_leading hl).2 ht
  have hD : (u : R) • C.colourVal (colour C.pos l) ∈
      Submodule.span R (C.colourVal '' (colours C.pos_injective C.disc : Set _)) :=
    Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, hl.colour_mem_colours C.pos_injective ht, rfl⟩)
  simpa using Submodule.add_mem _ (hlow _ hu) hD

end Rules

end Canon.ChordCalculus

end
