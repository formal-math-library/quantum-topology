import Canon.Topology.Knot.Polynomial.Existence.Top

namespace Khovanov.Code
open LinkCode

namespace Params
variable {R : Type*} [CommRing R] (P : Params R)
namespace P4B
open OCode

alias arcRel_base := O1.arcRel_base
alias ncomp_erase := O1.ncomp_erase
alias bot_switch := O2.P4B.bot_switch
alias bot_smooth := O3.bot_smooth
alias bot_smooth_sw := O4.bot_smooth_sw
alias planar_erase_closed := O2.P4B.planar_erase_closed
alias closed_base := O1.closed_base
alias cbot_switch := O2.P4B.cbot_switch
alias cbot_smooth := O2.P4B.cbot_smooth
alias cbot_smooth_sw := O4.cbot_smooth_sw

theorem sw_switch_eq (N N' : OCode) (g : N.M.C) (g' : N'.M.C) (hsg : N'.sign g' = N.sign g)
    (hself : N'.Self g' ↔ N.Self g) :
    (N.switch g).sw - N.sw = (N'.switch g').sw - N'.sw := by
  rw [sw_switch N g, sw_switch N' g', hsg]
  by_cases h : N.Self g
  · rw [if_pos h, if_pos (hself.2 h)]; ring
  · rw [if_neg h, if_neg (fun h' => h (hself.1 h'))]; ring

theorem card_smooth_lt (s : OCode) (g : s.M.C) : (s.smooth g).card < s.card := by
  have h := LinkCode.card_smooth s.M g (decide (s.M.sign s.o g = -1))
  have hpos : 0 < Fintype.card s.M.C := Fintype.card_pos_iff.2 ⟨g⟩
  show Fintype.card (s.M.smooth g (decide (s.M.sign s.o g = -1))).C < Fintype.card s.M.C
  omega

theorem card_erase_le (N : OCode) (S : Finset N.M.C) : (N.erase S).card ≤ N.card := by
  show Fintype.card (LinkCode.erase _ _).C ≤ _
  rw [LinkCode.card_erase]; exact Nat.sub_le _ _

theorem desc_of_nbad (N : OCode) (A : N.Arc) (hA : A.IsBottom) (b : N.Starts)
    (hb : N.Valid b) (hl : ArcLast A b) (h0 : nbad A b = 0) : N.Desc b := by
  intro c hc
  by_cases hcA : c ∈ A.cross
  · exact not_bad_of_bottom N A hA b hb hl c hcA hc
  · have : c ∈ Finset.univ.filter fun c => c ∉ A.cross ∧ N.Bad b c := by simp [hcA, hc]
    rw [nbad, Finset.card_eq_zero] at h0
    simp [h0] at this

theorem exists_bad (N : OCode) (A : N.Arc) (b : N.Starts) (h : 0 < nbad A b) :
    ∃ c, c ∉ A.cross ∧ N.Bad b c := by
  obtain ⟨c, hc⟩ := Finset.card_pos.1 h
  exact ⟨c, (Finset.mem_filter.1 hc).2⟩

/-- Equal normalised values from equal values of oriented-isomorphic codes. -/
theorem norm_oiso_lt {n : ℕ} (ih : P.IH n) (s t : OCode) (hs : s.card < n)
    (hsP : s.M.Planar) (htP : t.M.Planar) (e : OIso s.o t.o) : P.norm s = P.norm t := by
  rw [norm, norm, value_oiso_lt P ih s t hs hsP htP e, sw_oiso s t e]

/-- The graded relation for bottom arc replacement. -/
def BotRel (n k : ℕ) (N N' : OCode) : Prop :=
  N.M.Planar ∧ N'.M.Planar ∧ N.card ≤ n ∧ N'.card ≤ n ∧ ∃ (A : N.Arc) (A' : N'.Arc),
    A.IsBottom ∧ A'.IsBottom ∧ N.ArcRel N' A A' ∧ ∃ b, N.Valid b ∧ ArcLast A b ∧ nbad A b ≤ k

theorem botRel_norm {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hind : ∀ t : OCode, t.card = n → P.IndepAt t) :
    ∀ k N N', BotRel n k N N' → P.norm N = P.norm N' := by
  refine norm_eq_of_rel P (BotRel n) ?_ ?_
  · rintro N N' ⟨hP, hP', hN, hN', A, A', hA, hA', hr, b, hb, hl, h0⟩
    obtain ⟨b', hb', hl', h0'⟩ := arcRel_base N N' A A' hA hA' hr b hb hl
    have h0 : nbad A b = 0 := Nat.le_zero.1 h0
    rw [norm_desc P ih hind N hN hP b hb (desc_of_nbad N A hA b hb hl h0),
      norm_desc P ih hind N' hN' hP' b' hb' (desc_of_nbad N' A' hA' b' hb' hl' (h0' ▸ h0))]
    obtain ⟨i, -⟩ := hr
    rw [← ncomp_erase N A.cross, ← ncomp_erase N' A'.cross,
      ncomp_oiso _ _ i]
  · rintro k N N' ⟨hP, hP', hN, hN', A, A', hA, hA', ⟨i, hi⟩, b, hb, hl, hk⟩
    by_cases hle : nbad A b ≤ k
    · exact Or.inl ⟨hP, hP', hN, hN', A, A', hA, hA', ⟨i, hi⟩, b, hb, hl, hle⟩
    right
    obtain ⟨g, hg, hgb⟩ := exists_bad N A b (by omega)
    set g' : N'.M.C := (i.e (⟨g, hg⟩ : {c // c ∉ A.cross})).1 with hg'
    obtain ⟨hr', hsg, hself⟩ := bot_switch N N' A A' hA hA' i hi g hg g' hg'
    have hsw1 := sw_switch_eq N N' g g' hsg hself
    have hA'g : g' ∉ A'.cross := (i.e (⟨g, hg⟩ : {c // c ∉ A.cross})).2
    have hcount := swArc_nbad N g A hg b hgb
    have hsm := bot_smooth N N' A A' hA hA' i hi g hg g' hg'
    have hsw2 := bot_smooth_sw N N' hP hP' A A' hA hA' i hi g hg g' hg'
    refine ⟨g, g', ⟨planar_switch N g hP, planar_switch N' g' hP', hN, hN', swArc N g A,
      swArc N' g' A', swArc_bottom N g A hA hg, swArc_bottom N' g' A' hA' (hg' ▸ hA'g), hr', _,
      valid_bswitch N b g hb, swArc_last N g A b hl, ?_⟩, skein_le P ih hsw hind N hN hP g,
      skein_le P ih hsw hind N' hN' hP' g', hsg, hsw1, hsw2, ?_⟩
    · omega
    · have hlt := lt_of_lt_of_le (card_smooth_lt N g) hN
      have hlt' := lt_of_lt_of_le (card_smooth_lt N' g') hN'
      have hPs := planar_smooth N g hP
      have hPs' := planar_smooth N' g' hP'
      rcases hsm with ⟨C, C', hC, hC', hrC⟩ | ⟨C, hC, hCc, ⟨e⟩⟩ | ⟨C, hC, hCc, ⟨e⟩⟩ | ⟨⟨e⟩⟩
      · exact ih.bot _ _ hlt hlt' hPs hPs' C C' hC hC' hrC
      · rw [ih.cbot _ hlt hPs C hC hCc]
        exact norm_oiso_lt P ih _ _ (lt_of_le_of_lt (card_erase_le _ _) hlt)
          (planar_erase_closed _ hPs C hC.1 hCc) hPs' e
      · rw [ih.cbot _ hlt' hPs' C hC hCc]
        exact (norm_oiso_lt P ih _ _ (lt_of_le_of_lt (card_erase_le _ _) hlt')
          (planar_erase_closed _ hPs' C hC.1 hCc) hPs e).symm
      · exact norm_oiso_lt P ih _ _ hlt hPs hPs' e

/-- The graded relation for closed bottom components. -/
def CbotRel (n k : ℕ) (N N'' : OCode) : Prop :=
  N.M.Planar ∧ N''.M.Planar ∧ N.card ≤ n ∧ N''.card ≤ n ∧ ∃ U : N.Arc, U.IsBottom ∧ U.Closed ∧
    Nonempty (OIso (N.erase U.cross).o N''.o) ∧ ∃ b, N.Valid b ∧ ArcLast U b ∧ nbad U b ≤ k

theorem cbotRel_norm {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hind : ∀ t : OCode, t.card = n → P.IndepAt t) :
    ∀ k N N'', CbotRel n k N N'' → P.norm N = P.norm N'' := by
  refine norm_eq_of_rel P (CbotRel n) ?_ ?_
  · rintro N N'' ⟨hP, hP', hN, hN', U, hU, hc, ⟨j⟩, b, hb, hl, h0⟩
    have h0 : nbad U b = 0 := Nat.le_zero.1 h0
    obtain ⟨b'', hb'', hd''⟩ := closed_base N N'' U hU hc j b hb hl h0
    rw [norm_desc P ih hind N hN hP b hb (desc_of_nbad N U hU b hb hl h0),
      norm_desc P ih hind N'' hN' hP' b'' hb'' hd'', ← ncomp_oiso _ _ j, ncomp_erase]
  · rintro k N N'' ⟨hP, hP', hN, hN', U, hU, hc, ⟨j⟩, b, hb, hl, hk⟩
    by_cases hle : nbad U b ≤ k
    · exact Or.inl ⟨hP, hP', hN, hN', U, hU, hc, ⟨j⟩, b, hb, hl, hle⟩
    right
    obtain ⟨g, hg, hgb⟩ := exists_bad N U b (by omega)
    set g'' : N''.M.C := j.e (⟨g, hg⟩ : {c // c ∉ U.cross}) with hg''
    obtain ⟨hj', hsg, hself⟩ := cbot_switch N N'' U hU hc j g hg g'' hg''
    have hsw1 := sw_switch_eq N N'' g g'' hsg hself
    have hcount := swArc_nbad N g U hg b hgb
    have hsm := cbot_smooth N N'' U hU hc j g hg g'' hg''
    have hsw2 := cbot_smooth_sw N N'' hP U hU hc j g hg g'' hg''
    refine ⟨g, g'', ⟨planar_switch N g hP, planar_switch N'' g'' hP', hN, hN', swArc N g U,
      swArc_bottom N g U hU hg, swArc_closed N g U hc, hj', _, valid_bswitch N b g hb,
      swArc_last N g U b hl, ?_⟩, skein_le P ih hsw hind N hN hP g,
      skein_le P ih hsw hind N'' hN' hP' g'', hsg, hsw1, hsw2, ?_⟩
    · omega
    · have hlt := lt_of_lt_of_le (card_smooth_lt N g) hN
      have hPs := planar_smooth N g hP
      have hPs'' := planar_smooth N'' g'' hP'
      rcases hsm with ⟨C, hC, hCc, ⟨e⟩⟩ | ⟨⟨e⟩⟩
      · rw [ih.cbot _ hlt hPs C hC hCc]
        exact norm_oiso_lt P ih _ _ (lt_of_le_of_lt (card_erase_le _ _) hlt)
          (planar_erase_closed _ hPs C hC.1 hCc) hPs'' e
      · exact norm_oiso_lt P ih _ _ hlt hPs hPs'' e

end P4B

/-- Bottom arc replacement up to level `n`. -/
theorem bot_step {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hind : ∀ t : OCode, t.card = n → P.IndepAt t) (N N' : OCode) (hN : N.card ≤ n)
    (hN' : N'.card ≤ n) : P.BotPair N N' := by
  intro hP hP' A A' hA hA' hr
  obtain ⟨b, hb, hl⟩ := P4B.arcLast_exists N A hA.1
  exact P4B.botRel_norm P ih hsw hind _ N N'
    ⟨hP, hP', hN, hN', A, A', hA, hA', hr, b, hb, hl, le_rfl⟩

/-- Closed bottom components up to level `n`. -/
theorem cbot_step {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hind : ∀ t : OCode, t.card = n → P.IndepAt t) (N : OCode) (hN : N.card ≤ n) :
    P.ClosedBotAt N := by
  intro hP U hU hc
  obtain ⟨b, hb, hl⟩ := P4B.arcLast_exists N U hU.1
  exact P4B.cbotRel_norm P ih hsw hind _ N _
    ⟨hP, P4B.planar_erase_closed N hP U hU.1 hc, hN, (P4B.card_erase_le N _).trans hN, U, hU,
      hc, ⟨OIso.refl _⟩, b, hb, hl, le_rfl⟩
end Params
end Khovanov.Code
