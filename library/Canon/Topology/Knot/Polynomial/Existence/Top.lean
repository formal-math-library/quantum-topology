import Canon.Topology.Knot.Polynomial.Existence.ArcWrithe

namespace Khovanov.Code
open LinkCode

namespace Params
variable {R : Type*} [CommRing R] (P : Params R)
namespace P4A

alias arcRel_switch := O2.P4A.arcRel_switch
alias erase_switch := O2.P4A.erase_switch
alias desc_transfer := O1.desc_transfer
alias desc_transfer_closed := O1.desc_transfer_closed
alias ncomp_erase := O1.ncomp_erase
alias sw_smooth_top := O4.sw_smooth_top
alias sw_smooth_closed := O4.sw_smooth_closed
alias arc_smooth := O3.arc_smooth
alias closed_smooth := O2.P4A.closed_smooth
alias planar_erase_closed := O2.P4A.planar_erase_closed

end P4A
namespace P4A

variable {P}

theorem head_bswitch (N : OCode) (A : N.Arc) (b : N.Starts) (hh : b.head? = some A.start)
    (c : N.M.C) : (N.bswitch b c).head? = some (aswitch A c).start := by
  cases b with
  | nil => simp at hh
  | cons d b =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rfl

theorem sign_erase (N : OCode) (S : Finset N.M.C) (c : N.M.C) (hc : c ∉ S) :
    (N.erase S).sign ⟨c, hc⟩ = N.sign c := rfl

theorem sign_oiso (s t : OCode) (e : OIso s.o t.o) (c : s.M.C) : t.sign (e.e c) = s.sign c :=
  e.sign_eq c

theorem card_smooth_lt (N : OCode) (c : N.M.C) : (N.smooth c).card < N.card := by
  have h := LinkCode.card_smooth N.M c (decide (N.M.sign N.o c = -1))
  have h0 : 0 < N.card := Fintype.card_pos_iff.2 ⟨c⟩
  change Fintype.card (N.M.smooth c _).C < N.card
  rw [h]
  change Fintype.card N.M.C - 1 < Fintype.card N.M.C
  exact Nat.sub_lt h0 one_pos

theorem card_erase_le (N : OCode) (S : Finset N.M.C) : (N.erase S).card ≤ N.card := by
  change Fintype.card (N.M.erase S).C ≤ Fintype.card N.M.C
  rw [LinkCode.card_erase]
  exact Nat.sub_le _ _

theorem card_oiso (s t : OCode) (e : OIso s.o t.o) : s.card = t.card :=
  Fintype.card_congr e.e

theorem zpow_mul (x y : ℤ) :
    ((P.a ^ x : Rˣ) : R) * ((P.a ^ y : Rˣ) : R) = ((P.a ^ (x + y) : Rˣ) : R) := by
  rw [← Units.val_mul, ← zpow_add]

theorem value_eq_norm (s : OCode) : P.value s = ((P.a ^ s.sw : Rˣ) : R) * P.norm s := by
  unfold norm
  rw [← mul_assoc, zpow_mul, add_neg_cancel, zpow_zero, Units.val_one, one_mul]

theorem norm_oiso {n : ℕ} (ih : P.IH n) (s t : OCode) (hs : s.card < n) (hsP : s.M.Planar)
    (htP : t.M.Planar) (e : OIso s.o t.o) : P.norm s = P.norm t := by
  unfold norm
  rw [P.value_oiso_lt ih s t hs hsP htP e, sw_oiso s t e]

/-- Both laws hold at every level up to `n`. -/
theorem laws_le {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hind : ∀ t : OCode, t.card = n → P.IndepAt t) (N : OCode) (hN : N.card ≤ n) :
    P.IndepAt N ∧ P.SwitchAt N := by
  rcases lt_or_eq_of_le hN with h | h
  · exact ⟨ih.indep N h, ih.switch N h⟩
  · exact ⟨hind N h, hsw N h⟩

theorem skein_le {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hind : ∀ t : OCode, t.card = n → P.IndepAt t) (N : OCode) (hN : N.card ≤ n)
    (hP : N.M.Planar) (c : N.M.C) :
    P.value N = P.value (N.switch c) + (N.sign c : ℤ) * P.z * P.value (N.smooth c) := by
  obtain ⟨b, hb⟩ := valid_exists N
  have h1 := laws_le ih hsw hind N hN
  have h2 := laws_le ih hsw hind (N.switch c) hN
  rw [← h1.1 hP b hb, h1.2 hP b hb c,
    h2.1 (planar_switch N c hP) _ (valid_bswitch N b c hb)]

theorem value_desc {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hind : ∀ t : OCode, t.card = n → P.IndepAt t) (N : OCode) (hN : N.card ≤ n)
    (hP : N.M.Planar) (b : N.Starts) (hb : N.Valid b) (hd : N.Desc b) :
    P.value N = P.stacked N := by
  rw [← (laws_le ih hsw hind N hN).1 hP b hb, valueAt_desc]
  exact hd

/-- The common induction: pairs that are descending with equal component counts, or that
reduce by one switch in parallel to a pair with a smaller measure, have equal norms. -/
theorem norm_eq_of_steps (Q : ℕ → OCode → OCode → Prop)
    (hstep : ∀ k N N', Q k N N' →
      (P.value N = P.stacked N ∧ P.value N' = P.stacked N' ∧ N.ncomp = N'.ncomp) ∨
      ∃ (c : N.M.C) (c' : N'.M.C), (∃ j < k, Q j (N.switch c) (N'.switch c')) ∧
        P.value N = P.value (N.switch c) + (N.sign c : ℤ) * P.z * P.value (N.smooth c) ∧
        P.value N' = P.value (N'.switch c') + (N'.sign c' : ℤ) * P.z * P.value (N'.smooth c') ∧
        N.sign c = N'.sign c' ∧ (N.switch c).sw - N.sw = (N'.switch c').sw - N'.sw ∧
        ((P.a ^ ((N.smooth c).sw - N.sw) : Rˣ) : R) * P.norm (N.smooth c) =
          ((P.a ^ ((N'.smooth c').sw - N'.sw) : Rˣ) : R) * P.norm (N'.smooth c'))
    (k : ℕ) : ∀ N N', Q k N N' → P.norm N = P.norm N' := by
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro N N' hQ
  have key : ∀ s : OCode, P.norm s = ((P.a ^ (-s.sw) : Rˣ) : R) * P.value s := fun _ => rfl
  rcases hstep k N N' hQ with ⟨h1, h2, h3⟩ | ⟨c, c', ⟨j, hj, hQ'⟩, h1, h2, hs, hw, hm⟩
  · rw [key, key, h1, h2, stacked, stacked, ← mul_assoc, ← mul_assoc, zpow_mul, zpow_mul,
      neg_add_cancel, neg_add_cancel, h3]
  · have e1 := IH j hj _ _ hQ'
    rw [key, key, h1, h2, value_eq_norm (N.switch c), value_eq_norm (N'.switch c'),
      value_eq_norm (N.smooth c), value_eq_norm (N'.smooth c'), e1, hs]
    have r : ∀ (s s1 s2 : ℤ) (n1 n2 : R), ((P.a ^ (-s) : Rˣ) : R) *
        (((P.a ^ s1 : Rˣ) : R) * n1 + (N'.sign c' : ℤ) * P.z * (((P.a ^ s2 : Rˣ) : R) * n2)) =
        ((P.a ^ (s1 - s) : Rˣ) : R) * n1 +
          (N'.sign c' : ℤ) * P.z * (((P.a ^ (s2 - s) : Rˣ) : R) * n2) := by
      intro s s1 s2 n1 n2
      rw [sub_eq_neg_add, sub_eq_neg_add, ← zpow_mul, ← zpow_mul]
      ring
    rw [r, r, hw, hm]

end P4A

open P4A in
/-- Top arc replacement up to level `n`. -/
theorem top_step {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hind : ∀ t : OCode, t.card = n → P.IndepAt t) (N N' : OCode) (hN : N.card ≤ n)
    (hN' : N'.card ≤ n) : P.TopPair N N' := by
  intro hP hP' A A' hA hA' hr
  let Q : ℕ → OCode → OCode → Prop := fun k N N' => N.M.Planar ∧ N'.M.Planar ∧
    N.card ≤ n ∧ N'.card ≤ n ∧ ∃ (A : N.Arc) (A' : N'.Arc), A.IsTop ∧ A'.IsTop ∧
      N.ArcRel N' A A' ∧ ∃ b, N.Valid b ∧ b.head? = some A.start ∧ nbad N b ≤ k
  obtain ⟨b, hb, hh⟩ := exists_first N A hA.1
  refine norm_eq_of_steps (P := P) Q ?_ (nbad N b) N N'
    ⟨hP, hP', hN, hN', A, A', hA, hA', hr, b, hb, hh, le_rfl⟩
  rintro k N N' ⟨hP, hP', hN, hN', A, A', hA, hA', hr, b, hb, hh, hk⟩
  by_cases hd : N.Desc b
  · left
    obtain ⟨b', hb', hd'⟩ := desc_transfer N N' A A' hA hA' hr b hb hh hd
    obtain ⟨i, -⟩ := hr
    refine ⟨value_desc ih hsw hind N hN hP b hb hd,
      value_desc ih hsw hind N' hN' hP' b' hb' hd', ?_⟩
    rw [← ncomp_erase N A.cross, ← ncomp_erase N' A'.cross]
    exact ncomp_oiso _ _ i
  · right
    obtain ⟨c, hc⟩ := not_forall_not.1 hd
    have hcA : c ∉ A.cross := fun h => not_bad_of_top N A hA b hb hh c h hc
    obtain ⟨i, hi⟩ := hr
    set c' : N'.M.C := (i.e ⟨c, hcA⟩).1 with hc'
    have hcA' : c' ∉ A'.cross := (i.e ⟨c, hcA⟩).2
    have hsg : N.sign c = N'.sign c' := by
      rw [hc', ← sign_erase N' A'.cross _ hcA', ← sign_erase N A.cross c hcA]
      exact (sign_oiso _ _ i _).symm
    have hself : N'.Self c' ↔ N.Self c := by
      rw [← self_erase N' A'.cross _ hcA', ← self_erase N A.cross c hcA]
      exact self_oiso _ _ i _
    refine ⟨c, c', ⟨nbad (N.switch c) (N.bswitch b c),
      lt_of_lt_of_le (nbad_switch N b hb c hc) hk, planar_switch N c hP,
      planar_switch N' c' hP', hN, hN', aswitch A c, aswitch A' c',
      isTop_switch N A hA c hcA, isTop_switch N' A' hA' c' hcA', arcRel_switch N N' A A' i hi c hcA,
      N.bswitch b c, valid_bswitch N b c hb, head_bswitch N A b hh c, le_rfl⟩,
      skein_le ih hsw hind N hN hP c, skein_le ih hsw hind N' hN' hP' c', hsg, ?_, ?_⟩
    · rw [sw_switch, sw_switch, ← hsg]
      by_cases h : N.Self c
      · rw [if_pos h, if_pos (hself.2 h)]; ring
      · rw [if_neg h, if_neg (mt hself.1 h)]; ring
    · rw [sw_smooth_top N N' hP hP' A A' hA hA' i hi c hcA]
      congr 1
      have hl : (N.smooth c).card < n := lt_of_lt_of_le (card_smooth_lt N c) hN
      have hl' : (N'.smooth c').card < n := lt_of_lt_of_le (card_smooth_lt N' c') hN'
      have hs := planar_smooth N c hP
      have hs' := planar_smooth N' c' hP'
      rcases arc_smooth N N' A A' hA hA' i hi c hcA with
        ⟨B, B', hB, hB', hr'⟩ | ⟨U, hU, hC, ⟨e⟩⟩ | ⟨U, hU, hC, ⟨e⟩⟩ | he
      · exact ih.top _ _ hl hl' hs hs' B B' hB hB' hr'
      · rw [ih.ctop _ hl' hs' U hU hC]
        exact (norm_oiso ih _ _ (lt_of_le_of_lt (card_erase_le _ _) hl')
          (planar_erase_closed _ hs' U hU hC) hs e).symm
      · rw [ih.ctop _ hl hs U hU hC]
        exact norm_oiso ih _ _ (lt_of_le_of_lt (card_erase_le _ _) hl)
          (planar_erase_closed _ hs U hU hC) hs' e
      · exact norm_oiso ih _ _ hl hs hs' he.some

open P4A in
/-- Closed top components up to level `n`. -/
theorem ctop_step {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hind : ∀ t : OCode, t.card = n → P.IndepAt t) (N : OCode) (hN : N.card ≤ n) :
    P.ClosedTopAt N := by
  intro hP U hU hC
  let Q : ℕ → OCode → OCode → Prop := fun k N T => N.M.Planar ∧ T.M.Planar ∧
    N.card ≤ n ∧ T.card ≤ n ∧ ∃ U : N.Arc, U.IsTop ∧ U.Closed ∧
      Nonempty (OIso (N.erase U.cross).o T.o) ∧
      ∃ b, N.Valid b ∧ b.head? = some U.start ∧ nbad N b ≤ k
  obtain ⟨b, hb, hh⟩ := exists_first N U hU.1
  refine norm_eq_of_steps (P := P) Q ?_ (nbad N b) N _
    ⟨hP, planar_erase_closed N hP U hU hC, hN, le_trans (card_erase_le _ _) hN, U, hU, hC,
      ⟨OIso.refl _⟩, b, hb, hh, le_rfl⟩
  rintro k N T ⟨hP, hT, hN, hNT, U, hU, hC, ⟨j⟩, b, hb, hh, hk⟩
  by_cases hd : N.Desc b
  · left
    obtain ⟨b', hb', hd'⟩ := desc_transfer_closed N T U hU hC j b hb hh hd
    refine ⟨value_desc ih hsw hind N hN hP b hb hd,
      value_desc ih hsw hind T hNT hT b' hb' hd', ?_⟩
    rw [← ncomp_erase N U.cross]
    exact ncomp_oiso _ _ j
  · right
    obtain ⟨c, hc⟩ := not_forall_not.1 hd
    have hcU : c ∉ U.cross := fun h => not_bad_of_top N U hU b hb hh c h hc
    set c' : T.M.C := j.e ⟨c, hcU⟩ with hc'
    have hsg : N.sign c = T.sign c' := by
      rw [hc', ← sign_erase N U.cross c hcU]
      exact (sign_oiso _ _ j _).symm
    have hself : T.Self c' ↔ N.Self c := by
      rw [← self_erase N U.cross c hcU]
      exact self_oiso _ _ j _
    refine ⟨c, c', ⟨nbad (N.switch c) (N.bswitch b c),
      lt_of_lt_of_le (nbad_switch N b hb c hc) hk, planar_switch N c hP,
      planar_switch T c' hT, hN, hNT, aswitch U c, isTop_switch N U hU c hcU,
      closed_switch N U hC c hcU, erase_switch N T U j c hcU,
      N.bswitch b c, valid_bswitch N b c hb, head_bswitch N U b hh c, le_rfl⟩,
      skein_le ih hsw hind N hN hP c, skein_le ih hsw hind T hNT hT c', hsg, ?_, ?_⟩
    · rw [sw_switch, sw_switch, ← hsg]
      by_cases h : N.Self c
      · rw [if_pos h, if_pos (hself.2 h)]; ring
      · rw [if_neg h, if_neg (mt hself.1 h)]; ring
    · rw [sw_smooth_closed N T U hU hC j c hcU]
      congr 1
      have hl : (N.smooth c).card < n := lt_of_lt_of_le (card_smooth_lt N c) hN
      have hs := planar_smooth N c hP
      have hs' := planar_smooth T c' hT
      rcases closed_smooth N T U hU hC j c hcU with ⟨V, hV, hCV, ⟨e⟩⟩ | he
      · rw [ih.ctop _ hl hs V hV hCV]
        exact norm_oiso ih _ _ (lt_of_le_of_lt (card_erase_le _ _) hl)
          (planar_erase_closed _ hs V hV hCV) hs' e
      · exact norm_oiso ih _ _ hl hs hs' he.some

end Params

end Khovanov.Code
