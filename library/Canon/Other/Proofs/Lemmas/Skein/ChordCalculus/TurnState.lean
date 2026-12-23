import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.Orientation

/-!
# Taking a turn out of a crossingless diagram

When a chord of a crossingless diagram returns to the side of a band from which it started and no
port lies inside it, its two strands are neighbours in the band, so their other ends are neighbours
too. Pulling the turn through the band either closes up a small circle or joins the two chords at
these other ends into one chord that crosses nothing.
-/

namespace Canon.ChordCalculus

variable {β : Type*} {pos disc : β × Bool → ℕ} {l : List (Port β × Port β)} {a b : Port β}

/-- The other ends of strands from one side lie on one side. -/
lemma side_partner (hab : side a = side b) : side (partner a) = side (partner b) := by
  simp only [side, Prod.ext_iff] at hab
  simp [side, partner, hab]

/-- Going to the other ends of strands on one side keeps betweenness. -/
lemma between_partner_iff {q : Port β} (hab : side a = side b) (hqa : side q = side a) :
    Between (key pos (partner a), key pos (partner b)) (key pos (partner q)) ↔
      Between (key pos a, key pos b) (key pos q) := by
  obtain ⟨⟨e, i⟩, c⟩ := a
  obtain ⟨⟨e₁, j⟩, c₁⟩ := b
  obtain ⟨⟨e₂, k⟩, c₂⟩ := q
  obtain ⟨rfl, rfl⟩ : e = e₁ ∧ c = c₁ := Prod.mk.inj hab
  obtain ⟨rfl, rfl⟩ : e₂ = e ∧ c₂ = c := Prod.mk.inj hqa
  simp only [Between, key, side, partner, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, false_or,
    true_and]
  cases c₂ <;> simp <;> omega

/-- Without ports between two strands at one side there are none between them at their other
ends. -/
lemma not_between_partner (hpos : Function.Injective pos) (hl : IsState disc l)
    (hab : side a = side b)
    (hinner : ∀ q ∈ ends l, ¬Between (key pos a, key pos b) (key pos q)) {q : Port β}
    (hq : q ∈ ends l) :
    ¬Between (key pos (partner a), key pos (partner b)) (key pos q) := fun h => by
  have hs := side_eq_of_between hpos (side_partner hab) h
  have hpp : partner (partner q) = q := by simp [partner]
  have hs' : side (partner q) = side a := by
    rw [side_partner hs]
    simp [partner]
  rw [← hpp, between_partner_iff hab hs'] at h
  exact hinner _ (hl.partner_mem q hq) h

/-- The rules for betweenness along three consecutive chords. -/
lemma between_trans_iff {α : Type*} [LinearOrder α] {x a b y p : α} (hpx : p ≠ x) (hpa : p ≠ a)
    (hpb : p ≠ b) (hpy : p ≠ y) :
    Between (x, y) p ↔
      ((Between (x, a) p ↔ Between (a, b) p) ↔ Between (b, y) p) := by
  simp only [Between]
  rcases lt_or_gt_of_ne hpx with h₁ | h₁ <;> rcases lt_or_gt_of_ne hpa with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hpb with h₃ | h₃ <;> rcases lt_or_gt_of_ne hpy with h₄ | h₄ <;>
    simp [h₁, h₂, h₃, h₄, h₁.not_gt, h₂.not_gt, h₃.not_gt, h₄.not_gt]

/-- A chord that joins the far ends of two chords whose near ends enclose no end of a further
chord crosses the latter only if one of them does. -/
lemma not_crosses_join {α : Type*} [LinearOrder α] {x a b y p q : α}
    (hxa : ¬Crosses (x, a) (p, q)) (hby : ¬Crosses (b, y) (p, q)) (hp : ¬Between (a, b) p)
    (hq : ¬Between (a, b) q) (hpn : ∀ u ∈ [x, a, b, y], p ≠ u)
    (hqn : ∀ u ∈ [x, a, b, y], q ≠ u) : ¬Crosses (x, y) (p, q) := by
  simp only [Crosses, not_not] at hxa hby ⊢
  rw [between_trans_iff (hpn x (by simp)) (hpn a (by simp)) (hpn b (by simp)) (hpn y (by simp)),
    between_trans_iff (hqn x (by simp)) (hqn a (by simp)) (hqn b (by simp)) (hqn y (by simp))]
  simp only [iff_false_intro hp, iff_false_intro hq, hxa, hby]

/-- The same for ports: the joined chord and a further chord cross in neither order. -/
lemma not_cross_join (hpos : Function.Injective pos) {x a' b' y : Port β} {z : Port β × Port β}
    (hxy : x ≠ y) (hz : z.1 ≠ z.2) (hxa : ¬Cross pos (x, a') z) (hby : ¬Cross pos (b', y) z)
    (hne : ∀ u ∈ [x, a', b', y], z.1 ≠ u ∧ z.2 ≠ u)
    (hb₁ : ¬Between (key pos a', key pos b') (key pos z.1))
    (hb₂ : ¬Between (key pos a', key pos b') (key pos z.2)) :
    ¬Cross pos (x, y) z ∧ ¬Cross pos z (x, y) := by
  have hk := key_injective hpos
  obtain ⟨⟨x₁, x₂⟩, ⟨a₁, a₂⟩, ⟨b₁, b₂⟩, y₁, y₂⟩ := And.intro (hne x (by simp)) <|
    And.intro (hne a' (by simp)) <| And.intro (hne b' (by simp)) (hne y (by simp))
  have h1 : ¬Cross pos (x, y) z :=
    not_crosses_join (a := key pos a') (b := key pos b') hxa hby hb₁ hb₂
      (by simp [hk.ne x₁, hk.ne a₁, hk.ne b₁, hk.ne y₁])
      (by simp [hk.ne x₂, hk.ne a₂, hk.ne b₂, hk.ne y₂])
  refine ⟨h1, fun h2 => h1 ((crosses_comm ?_).2 h2)⟩
  simp [hk.ne hxy, hk.ne hz, hk.ne x₁.symm, hk.ne x₂.symm, hk.ne y₁.symm, hk.ne y₂.symm]

variable (hpos : Function.Injective pos) {rest : List (Port β × Port β)}
  (hl : IsState disc ((a, b) :: rest)) (hab : side a = side b)
  (hinner : ∀ q ∈ ends ((a, b) :: rest), ¬Between (key pos a, key pos b) (key pos q))
  (hcross : IsCrossingless pos ((a, b) :: rest))
include hpos hl hab hinner hcross

omit hpos hinner hcross in
/-- The other ends of the turn are ports of the rest of the diagram. -/
lemma partner_mem_rest {p : Port β} (hp : p = a ∨ p = b) : partner p ∈ ends rest := by
  have h : partner p ∈ ends ((a, b) :: rest) :=
    hl.partner_mem p (by rcases hp with rfl | rfl <;> simp)
  have hs : side (partner p) ≠ side a := by
    intro h'
    simp only [side, Prod.mk.injEq] at hab
    have h2 : (!p.2) = a.2 := congrArg Prod.snd h'
    have h3 : a.2 = b.2 := hab.2
    clear hl h
    rcases hp with rfl | rfl
    · exact Bool.not_ne_self _ h2
    · exact Bool.not_ne_self _ (h2.trans h3)
  simp only [ends_cons, List.mem_cons] at h
  rcases h with h | h | h
  · exact absurd (congrArg side h) hs
  · exact absurd ((congrArg side h).trans hab.symm) hs
  · exact h

omit hpos hinner in
/-- When the other ends of the turn are joined, they and the turn form a component that may be
dropped. -/
theorem IsState.drop_turn_circle (h : mate rest (partner a) = partner b) :
    ∃ c r, List.Perm rest (c :: r) ∧
      (c = (partner a, partner b) ∨ c = (partner b, partner a)) ∧
      IsState disc r ∧ IsCrossingless pos r ∧
      ∀ cut, cutCount cut r ≤ cutCount cut ((a, b) :: rest) := by
  classical
  have hnd : (ends rest).Nodup := ((List.nodup_cons.1 ((List.nodup_cons.1 hl.nodup).2)).2)
  obtain ⟨c, hc, hc'⟩ := exists_chord hnd (partner_mem_rest hl hab (.inl rfl))
  rw [h] at hc'
  have hp := List.perm_cons_erase hc
  have hp' : List.Perm ((a, b) :: rest) ((a, b) :: c :: rest.erase c) := hp.cons _
  have hl' := hl.perm hp'
  refine ⟨c, rest.erase c, hp, hc', ⟨?_, fun q hq => ?_, fun e he => hl'.disc_eq e (by simp [he])⟩,
    fun x hx y hy => hcross x (hp'.mem_iff.2 (by simp [hx])) y (hp'.mem_iff.2 (by simp [hy])),
    fun cut => ?_⟩
  · exact (List.nodup_append.1 (show (ends [(a, b), c] ++ ends (rest.erase c)).Nodup by
      simpa using hl'.nodup)).2.1
  · have hq' := hl'.partner_mem q (by simp [hq])
    have hn := hl'.nodup
    simp only [ends_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    have hpp : partner (partner q) = q := by simp [partner]
    simp only [ends_cons, List.mem_cons] at hq'
    rcases hc' with rfl | rfl <;> rcases hq' with h | h | h | h | h <;>
      first
        | exact h
        | (have := congrArg partner h; simp only [hpp] at this; subst this;
           simp_all [partner])
  · simp only [cutCount, List.countP_cons, hp.countP_eq]
    omega

/-- When the other ends of the turn are on two chords, those are replaced by the chord between
their far ends. -/
theorem IsState.join_turn (h : mate rest (partner a) ≠ partner b) :
    ∃ r, let x := mate rest (partner a); let y := mate rest (partner b)
      [a, b, partner a, partner b, x, y].Nodup ∧
      (∃ c d, List.Perm rest (c :: d :: r) ∧ (c = (x, partner a) ∨ c = (partner a, x)) ∧
        (d = (y, partner b) ∨ d = (partner b, y))) ∧
      IsState disc ((x, y) :: r) ∧ IsCrossingless pos ((x, y) :: r) ∧
      ∀ cut, cutCount cut ((x, y) :: r) ≤ cutCount cut ((a, b) :: rest) := by
  classical
  have hnd : (ends rest).Nodup := ((List.nodup_cons.1 ((List.nodup_cons.1 hl.nodup).2)).2)
  have hA := partner_mem_rest hl hab (.inl rfl)
  have hB := partner_mem_rest hl hab (.inr rfl)
  obtain ⟨c, hc, hc'⟩ := exists_chord hnd hA
  obtain ⟨d, hd, hd'⟩ := exists_chord hnd hB
  have hs' := side_partner hab
  have hbp := fun q (hq : q ∈ ends ((a, b) :: rest)) => not_between_partner hpos hl hab hinner hq
  obtain ⟨a', ha'⟩ : ∃ q, q = partner a := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ q, q = partner b := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ q, q = mate rest a' := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ q, q = mate rest b' := ⟨_, rfl⟩
  simp only [← ha', ← hb'] at h hA hB hc' hd' hs' hbp ⊢
  simp only [← hx, ← hy] at h hc' hd' ⊢
  have hab' : a ≠ b := fst_ne_snd hl.nodup List.mem_cons_self
  have hab'' : a' ≠ b' := fun e => hab' (by simpa [ha', hb', partner] using congrArg partner e)
  have hcd : c ≠ d := by
    rintro rfl
    rcases hc' with e | e <;> rcases hd' with e' | e' <;> rw [e] at e' <;>
      simp only [Prod.mk.injEq] at e'
    · exact hab'' e'.1
    · exact h e'.2
    · exact h e'.1
    · exact hab'' e'.2
  set r := (rest.erase c).erase d
  have hp : List.Perm rest (c :: d :: r) :=
    (List.perm_cons_erase hc).trans ((List.perm_cons_erase
      ((List.mem_erase_of_ne hcd.symm).2 hd)).cons c)
  have hp' : List.Perm ((a, b) :: rest) ((a, b) :: c :: d :: r) := hp.cons _
  have hl' := hl.perm hp'
  have hc'' : (ends ((a, b) :: c :: d :: r)).Perm (a :: b :: a' :: b' :: x :: y :: ends r) := by
    have e : ([c.1, c.2, d.1, d.2] : List (Port β)).Perm [a', b', x, y] := by
      rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl
      · exact (List.Perm.swap _ _ _).cons _
      · exact ((List.Perm.swap _ _ _).cons _).cons _ |>.trans ((List.Perm.swap _ _ _).cons _)
      · exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
      · exact ((List.Perm.swap _ _ _).trans ((((List.Perm.swap _ _ _).cons _)).cons _)).trans
          ((List.Perm.swap _ _ _).cons _)
    simpa using (e.append_right (ends r)).cons b |>.cons a
  have hn := hc''.nodup_iff.1 hl'.nodup
  have h6 : [a, b, a', b', x, y].Nodup :=
    (List.nodup_append.1 (show ([a, b, a', b', x, y] ++ ends r).Nodup by simpa using hn)).1
  have hsplit := List.nodup_append.1 (show ([a, b, a', b', x, y] ++ ends r).Nodup by simpa using hn)
  have hmem : ∀ q, q ∈ ends ((a, b) :: rest) ↔
      q = a ∨ q = b ∨ q = a' ∨ q = b' ∨ q = x ∨ q = y ∨ q ∈ ends r := fun q => by
    rw [((ends_perm hp').trans hc'').mem_iff]
    simp
  refine ⟨r, h6, ⟨c, d, hp, ?_, ?_⟩, ⟨?_, fun q hq => ?_, fun e he => ?_⟩, ?_, fun cut => ?_⟩
  · exact hc'.symm
  · exact hd'.symm
  · simp only [ends_cons]
    exact hn.sublist ((((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _)).trans
      (List.sublist_cons_self _ _)).trans (List.sublist_cons_self _ _))
  · simp only [ends_cons, List.mem_cons] at hq ⊢
    have hq' : q ∈ ends ((a, b) :: rest) := (hmem q).2 (by tauto)
    have hpq := (hmem _).1 (hl.partner_mem q hq')
    have hne : q ≠ a ∧ q ≠ b ∧ q ≠ a' ∧ q ≠ b' := by
      have h6' := h6
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h6'
      rcases hq with rfl | rfl | hq
      · exact ⟨Ne.symm h6'.1.2.2.2.1, Ne.symm h6'.2.1.2.2.1, Ne.symm h6'.2.2.1.2.1,
          Ne.symm h6'.2.2.2.1.1⟩
      · exact ⟨Ne.symm h6'.1.2.2.2.2, Ne.symm h6'.2.1.2.2.2, Ne.symm h6'.2.2.1.2.2,
          Ne.symm h6'.2.2.2.1.2⟩
      · exact ⟨(hsplit.2.2 a (by simp) q hq).symm, (hsplit.2.2 b (by simp) q hq).symm,
          (hsplit.2.2 a' (by simp) q hq).symm, (hsplit.2.2 b' (by simp) q hq).symm⟩
    have hpp : partner (partner q) = q := by simp [partner]
    rcases hpq with e | e | e | e | e | e | e
    · exact absurd ((hpp.symm.trans (congrArg partner e)).trans ha'.symm : q = a') hne.2.2.1
    · exact absurd ((hpp.symm.trans (congrArg partner e)).trans hb'.symm : q = b') hne.2.2.2
    · exact absurd (by have := congrArg partner e; simpa [hpp, ha', partner] using this) hne.1
    · exact absurd (by have := congrArg partner e; simpa [hpp, hb', partner] using this) hne.2.1
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr e)
  · rcases List.mem_cons.1 he with rfl | he
    · have h1 := hl'.disc_eq c (by simp)
      have h2 := hl'.disc_eq d (by simp)
      have h3 : disc (side a') = disc (side b') := congrArg disc hs'
      rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl <;> simp only at h1 h2 ⊢ <;> omega
    · exact hl'.disc_eq e (by simp [he])
  · -- the new chord crosses nothing
    have key' : ∀ z ∈ r, ¬Cross pos (x, y) z ∧ ¬Cross pos z (x, y) := by
      intro z hz
      obtain ⟨hz₁, hz₂⟩ := mem_ends_of_mem hz
      have hzl : z ∈ (a, b) :: rest := hp'.mem_iff.2 (by simp [hz])
      have hcl : c ∈ (a, b) :: rest := hp'.mem_iff.2 (by simp)
      have hdl : d ∈ (a, b) :: rest := hp'.mem_iff.2 (by simp)
      have hx1 : ¬Cross pos (x, a') z := by
        rcases hc' with rfl | rfl
        · exact fun hx => hcross _ hcl z hzl ((cross_flip_left _ _ _ _).1 hx)
        · exact hcross _ hcl z hzl
      have hy1 : ¬Cross pos (b', y) z := by
        rcases hd' with rfl | rfl
        · exact hcross _ hdl z hzl
        · exact fun hx => hcross _ hdl z hzl ((cross_flip_left _ _ _ _).1 hx)
      have h6' := h6
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h6'
      refine not_cross_join hpos h6'.2.2.2.2.1 (fst_ne_snd hl.nodup hzl) hx1 hy1 (fun u hu => ?_)
        (hbp _ ((hmem _).2 (by simp [hz₁]))) (hbp _ ((hmem _).2 (by simp [hz₂])))
      have hu' : u ∈ [a, b, a', b', x, y] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
        rcases hu with e | e | e | e <;> simp [e]
      exact ⟨(hsplit.2.2 u hu' _ hz₁).symm, (hsplit.2.2 u hu' _ hz₂).symm⟩
    intro u hu w hw
    rcases List.mem_cons.1 hu with rfl | hu <;> rcases List.mem_cons.1 hw with rfl | hw
    · exact not_crosses_self _
    · exact (key' w hw).1
    · exact (key' u hu).2
    · exact hcross u (hp'.mem_iff.2 (by simp [hu])) w (hp'.mem_iff.2 (by simp [hw]))
  · simp only [cutCount, List.countP_cons, hp.countP_eq]
    have h3 : cut (side a') = cut (side b') := congrArg cut hs'
    rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl <;> simp only [h3] <;>
      cases cut (side x) <;> cases cut (side y) <;> cases cut (side b') <;> simp <;> omega

end Canon.ChordCalculus
