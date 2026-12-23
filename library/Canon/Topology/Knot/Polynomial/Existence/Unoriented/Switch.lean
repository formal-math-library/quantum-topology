import Canon.Topology.Knot.Polynomial.Existence.Unoriented.Orientations
import Canon.Topology.Knot.Polynomial.Existence.Unoriented.Iso

namespace Khovanov.Code
open LinkCode

namespace KParams
variable {R : Type*} [CommRing R] (P : KParams R)

namespace SwitchRule

/-- Unoriented smoothings at different crossings commute. -/
theorem smooth_smooth_iso (M : LinkCode) (c g : M.C) (hgc : g ≠ c) (x y : Bool) :
    Nonempty (Iso ((M.smooth c x).smooth ⟨g, by simpa using hgc⟩ y)
      ((M.smooth g y).smooth ⟨c, by simpa using Ne.symm hgc⟩ x)) := by
  have hg : g ∉ ({c} : Finset M.C) := by simpa using hgc
  have hc : c ∉ ({g} : Finset M.C) := by simpa using Ne.symm hgc
  have A := M.spliceSplice {c} (fun d => (d.1, smoothConn x d.2)) {⟨g, hg⟩}
    (fun d => (d.1, smoothConn y d.2))
  have B := M.spliceSplice {g} (fun d => (d.1, smoothConn y d.2)) {⟨c, hc⟩}
    (fun d => (d.1, smoothConn x d.2))
  refine ⟨A.trans ((Iso.ofSplice (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
    (fun z => (mem_joinSet_single M g _ ⟨c, hc⟩ z).trans
      (or_comm.trans (mem_joinSet_single M c _ ⟨g, hg⟩ z).symm)) (fun d => ?_)
    (fun _ _ => rfl) (fun _ _ => Or.inl rfl) rfl).trans B.symm)⟩
  refine (effConn_join _ _ _ _ _ d).trans ((joinConn_smooth_smooth _ _ _ _ _ d).trans
    (Eq.trans ?_ ((joinConn_smooth_smooth _ _ _ _ _ d).symm.trans
      (effConn_join _ _ _ _ _ d).symm)))
  change (if d.1 = g then (d.1, smoothConn y d.2) else
      if d.1 = c then (d.1, smoothConn x d.2) else d) =
    (if d.1 = c then (d.1, smoothConn x d.2) else
      if d.1 = g then (d.1, smoothConn y d.2) else d)
  by_cases h1 : d.1 = c
  · rw [if_neg (fun h => hgc (h.symm.trans h1)), if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]

/-- A crossing change and a smoothing at different crossings commute. -/
theorem switch_smooth_iso (M : LinkCode) (c g : M.C) (hgc : g ≠ c) (x : Bool) :
    Nonempty (Iso ((M.switch g).smooth c x) ((M.smooth c x).switch ⟨g, by simpa using hgc⟩)) := by
  have hg : g ∉ ({c} : Finset M.C) := by simpa using hgc
  have hconn := Params.P2.effConn_switch_turn M c g hgc x
  have hcj := splice_α_conj (M := M) (M' := M.switch g) (Equiv.refl _)
    (M.turnEquiv g 1) (M.turn_fst g 1) (M.switch_α_turn g) (S := {c}) (S' := {c})
    (fun _ => Iff.rfl) hconn
  have hleg : ∀ d, spliceLeg (M := M) (M' := M.switch g) (Equiv.refl _)
      (M.turnEquiv g 1) (M.turn_fst g 1) (S := {c}) (S' := {c}) (fun _ => Iff.rfl)
      (fun d => (d.1, smoothConn x d.2)) (fun d => (d.1, smoothConn x d.2)) d =
      (M.splice {c} fun d => (d.1, smoothConn x d.2)).turn ⟨g, hg⟩ 1 d := by
    intro d
    have := Params.P2.turn_splice M {c} (fun d => (d.1, smoothConn x d.2)) g hg 1 d
    exact Prod.ext (Subtype.ext (congrArg Prod.fst this).symm) (congrArg Prod.snd this).symm
  refine ⟨Iso.ofLegEquiv (Equiv.refl _) (fun d => ?_) (fun _ _ => rfl) (fun _ => Or.inl rfl)
    ?_⟩
  · have := hcj ((M.splice {c} fun d => (d.1, smoothConn x d.2)).turn ⟨g, hg⟩ (-1) d)
    rw [hleg, hleg] at this
    exact this.symm.trans
      (congrArg ((M.switch g).splice {c} fun d => (d.1, smoothConn x d.2)).α
      (turn_turn_neg (M.splice {c} fun d => (d.1, smoothConn x d.2)) ⟨g, hg⟩ 1 d))
  · change M.free + _ = M.free + _
    exact congrArg (fun t => M.free + t / 2) (loopOrbits_conj (M := M) (M' := M.switch g)
      (Equiv.refl _) (M.turnEquiv g 1) (M.turn_fst g 1) (M.switch_α_turn g) (S := {c})
      (S' := {c}) (fun _ => Iff.rfl) hconn)

theorem card_smooth_lt (M : LinkCode) (c : M.C) (x : Bool) : (M.smooth c x).card < M.card := by
  have hpos : 0 < M.card := Fintype.card_pos_iff.2 ⟨c⟩
  have : (M.smooth c x).card = M.card - 1 := LinkCode.card_smooth M c x
  omega

/-- The skein terms are carried by isomorphisms, given invariance below. -/
theorem terms_iso {n : ℕ} (ih : P.IH n) (M M' : LinkCode) (φ : Iso M M') (hM : M.card = n)
    (hP : M.Planar) (g : M.C) : P.terms P.value M g = P.terms P.value M' (φ.e g) := by
  have h : ∀ x, P.value (M.smooth g x) = P.value (M'.smooth (φ.e g) x) := fun x =>
    value_iso_lt P ih _ _ (hM ▸ card_smooth_lt M g x) (Params.P3.planar_smooth_code M g x hP)
      (Params.P3.planar_smooth_code M' _ x (φ.planar hP)) (φ.smooth g x)
  rw [terms, terms, h, h]

/-- The value along a base is carried by oriented isomorphisms at level `n`. -/
theorem valueAtN_oiso {n : ℕ} (ih : P.IH n) :
    ∀ (k : ℕ) (s t : OCode) (φ : OIso s.o t.o) (b : s.Starts), s.card = n → s.M.Planar →
      s.Valid b → P.valueAtN P.value s b k =
        P.valueAtN P.value t (b.map (Params.P2.oisoConj φ).L) k := by
  intro k
  induction k with
  | zero =>
    intro s t φ b _ _ _
    exact (ArcRepl.stacked_oiso P φ).symm
  | succ k ihk =>
    intro s t φ b hs hP hb
    simp only [valueAtN]
    rw [Params.P2.firstBad_oiso φ b hb]
    cases hg : s.firstBad b with
    | none => exact (ArcRepl.stacked_oiso P φ).symm
    | some g =>
      simp only [Option.map_some]
      rw [Params.P2.bswitch_oiso, ← ihk (s.switch g) (t.switch (φ.e g))
        (Params.P2.oisoSwitch φ g) (s.bswitch b g) hs (LinkCode.planar_switch _ _ hP)
        ((Params.P2.switchConj s g).valid_map b hb), terms_iso P ih s.M t.M φ.toIso hs hP g]

theorem valueAt_oiso {n : ℕ} (ih : P.IH n) (s t : OCode) (φ : OIso s.o t.o) (b : s.Starts)
    (hs : s.card = n) (hP : s.M.Planar) (hb : s.Valid b) :
    P.valueAt s b = P.valueAt t (b.map (Params.P2.oisoConj φ).L) := by
  unfold valueAt
  rw [(Params.P2.oisoConj φ).card_eq]
  exact valueAtN_oiso P ih _ s t φ b hs hP hb

/-- The unoriented skein relation below level `n`. -/
theorem skein_lt {n : ℕ} (ih : P.IH n) (u : LinkCode) (hu : u.card < n) (hP : u.Planar)
    (x : u.C) : P.value u = P.κ * P.value (u.switch x) + P.terms P.value u x := by
  obtain ⟨o⟩ := orientation_nonempty u
  have hb := Params.P2.stdBase_valid (⟨u, o⟩ : OCode)
  rw [← ih.indep u hu hP o _ hb, ih.switch ⟨u, o⟩ hu hP _ hb x]
  exact congrArg (fun v => P.κ * v + P.terms P.value u x)
    (ih.indep (u.switch x) hu (LinkCode.planar_switch u x hP) (o.switch x) _
      (Params.valid_bswitch ⟨u, o⟩ _ x hb))

/-- The switch rule at a crossing that turns into the first bad one. -/
theorem switch_self {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card = n) (hP : s.M.Planar)
    (b : s.Starts) (hb : s.Valid b) (c : s.M.C)
    (hcase : (s.switch c).firstBad (s.bswitch b c) = some c) :
    P.valueAt s b = P.κ * P.valueAt (s.switch c) (s.bswitch b c) + P.terms P.value s.M c := by
  have hbc : (s.switch c).Valid (s.bswitch b c) := (Params.P2.switchConj s c).valid_map b hb
  have h1 := valueAt_bad P (s.switch c) (s.bswitch b c) hbc c hcase
  rw [Params.P2.bswitch_switch,
    ← valueAt_oiso P ih s _ (Params.P2.oisoSwitchSwitch s c) b hs hP hb] at h1
  have hv : ∀ x, P.value ((s.M.switch c).smooth c x) = P.value (s.M.smooth c (!x)) := fun x =>
    (value_iso_lt P ih _ _ (lt_of_lt_of_eq (card_smooth_lt s.M c (!x)) hs)
      (Params.P3.planar_smooth_code _ c _ hP)
      (Params.P3.planar_smooth_code (s.M.switch c) c x (LinkCode.planar_switch _ _ hP))
      (s.M.smoothSwitch c x)).symm
  have ht : P.terms P.value (s.switch c).M c =
      P.z * (P.value (s.M.smooth c true) - P.κ * P.value (s.M.smooth c false)) :=
    congrArg₂ (fun u v => P.z * (u - P.κ * v)) (hv false) (hv true)
  rw [h1, ht]
  unfold terms
  linear_combination (P.z * P.value (s.M.smooth c false) - P.valueAt s b) * P.κκ

/-- The terms of two crossings, each taken after switching the other. -/
theorem terms_comm {n : ℕ} (ih : P.IH n) (M : LinkCode) (hM : M.card = n) (hP : M.Planar)
    (c g : M.C) (hgc : g ≠ c) :
    P.κ * P.terms P.value (M.switch g) c + P.terms P.value M g =
      P.κ * P.terms P.value (M.switch c) g + P.terms P.value M c := by
  have hg : g ∉ ({c} : Finset M.C) := by simpa using hgc
  have hc : c ∉ ({g} : Finset M.C) := by simpa using Ne.symm hgc
  have hsw : ∀ (c g : M.C) (hgc : g ≠ c) (x : Bool), P.value ((M.switch g).smooth c x) =
      P.value ((M.smooth c x).switch ⟨g, by simpa using hgc⟩) := fun c g hgc x =>
    value_iso_lt P ih _ _ (lt_of_lt_of_eq (card_smooth_lt (M.switch g) c x) hM)
      (Params.P3.planar_smooth_code (M.switch g) c x (LinkCode.planar_switch _ _ hP))
      (LinkCode.planar_switch _ _ (Params.P3.planar_smooth_code _ c x hP))
      (switch_smooth_iso M c g hgc x).some
  have hsk : ∀ (c g : M.C) (hgc : g ≠ c) (x : Bool), P.value (M.smooth c x) =
      P.κ * P.value ((M.smooth c x).switch ⟨g, by simpa using hgc⟩) +
        P.terms P.value (M.smooth c x) ⟨g, by simpa using hgc⟩ := fun c g hgc x =>
    skein_lt P ih _ (lt_of_lt_of_eq (card_smooth_lt M c x) hM)
      (Params.P3.planar_smooth_code _ c x hP) _
  have hA : ∀ x y, P.value ((M.smooth c x).smooth ⟨g, hg⟩ y) =
      P.value ((M.smooth g y).smooth ⟨c, hc⟩ x) := fun x y =>
    value_iso_lt P ih _ _
      (lt_of_lt_of_le (card_smooth_lt _ _ y) (le_of_lt (lt_of_lt_of_eq (card_smooth_lt M c x) hM)))
      (Params.P3.planar_smooth_code _ _ y (Params.P3.planar_smooth_code _ c x hP))
      (Params.P3.planar_smooth_code _ _ x (Params.P3.planar_smooth_code _ g y hP))
      (smooth_smooth_iso M c g hgc x y).some
  have hCf := hsk c g hgc false
  have hCt := hsk c g hgc true
  have hGf := hsk g c (Ne.symm hgc) false
  have hGt := hsk g c (Ne.symm hgc) true
  unfold terms at hCf hCt hGf hGt ⊢
  rw [hA, hA] at hCf hCt
  rw [hsw c g hgc, hsw c g hgc, hsw g c (Ne.symm hgc), hsw g c (Ne.symm hgc)]
  linear_combination P.z * hGf - P.κ * P.z * hGt - P.z * hCf + P.κ * P.z * hCt

/-- If `c` is not the first bad crossing after switching it, the first bad crossing `g` stays
first bad after switching `c`. -/
theorem firstBad_switch_ne (s : OCode) (b : s.Starts) (hb : s.Valid b) (c g : s.M.C)
    (hcase : (s.switch c).firstBad (s.bswitch b c) ≠ some c) (hg : s.firstBad b = some g)
    (hgc : g ≠ c) : (s.switch c).firstBad (s.bswitch b c) = some g := by
  have hbc : (s.switch c).Valid (s.bswitch b c) := (Params.P2.switchConj s c).valid_map b hb
  have hgs := (Params.P2.firstBad_eq_some s b hb g).1 hg
  have hbad' : (s.switch c).Bad (s.bswitch b c) g :=
    (Params.P2.bad_switch s b hb c g).2 (by rw [if_neg hgc]; exact hgs.1)
  cases hg' : (s.switch c).firstBad (s.bswitch b c) with
  | none => exact absurd hbad' ((Params.P2.firstBad_eq_none _ _).1 hg' g)
  | some g' =>
    have hg'c : g' ≠ c := fun h => hcase (h ▸ hg')
    have hgs' := (Params.P2.firstBad_eq_some _ _ hbc g').1 hg'
    have hb' : s.Bad b g' := by
      have := (Params.P2.bad_switch s b hb c g').1 hgs'.1
      split_ifs at this with h
      · exact absurd h hg'c
      · exact this
    have e1 := hgs.2 g' hb'
    have e2 := hgs'.2 g hbad'
    rw [Params.P2.rank_switch_underIn s b c g' hg'c,
      Params.P2.rank_switch_underIn s b c g hgc] at e2
    exact congrArg some (Params.P2.underIn_inj s (Params.P2.rank_inj s b hb _ _
      (Params.P2.inc_underIn s _) (Params.P2.inc_underIn s _) (le_antisymm e2 e1)))

/-- The switch rule, by induction on the number of bad crossings. -/
theorem switch_main {n : ℕ} (ih : P.IH n) : ∀ k, ∀ s : OCode, s.card = n → s.M.Planar →
    ∀ b, s.Valid b → Params.P2.badCount s b = k → ∀ c, P.valueAt s b =
      P.κ * P.valueAt (s.switch c) (s.bswitch b c) + P.terms P.value s.M c := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IHk =>
  intro s hs hP b hb hk c
  have hbc : (s.switch c).Valid (s.bswitch b c) := (Params.P2.switchConj s c).valid_map b hb
  by_cases hcase : (s.switch c).firstBad (s.bswitch b c) = some c
  · exact switch_self P ih s hs hP b hb c hcase
  cases hg : s.firstBad b with
  | none =>
    exfalso
    apply hcase
    rw [Params.P2.firstBad_eq_none] at hg
    refine (Params.P2.firstBad_eq_some (s.switch c) _ hbc c).2
      ⟨(Params.P2.bad_switch s b hb c c).2 (by rw [if_pos rfl]; exact hg c), fun x hx => ?_⟩
    have := (Params.P2.bad_switch s b hb c x).1 hx
    split_ifs at this with hxc
    · rw [hxc]
    · exact absurd this (hg x)
  | some g =>
    by_cases hgc : g = c
    · rw [← hgc]; exact valueAt_bad P s b hb g hg
    have hgs := (Params.P2.firstBad_eq_some s b hb g).1 hg
    have hg2 := firstBad_switch_ne s b hb c g hcase hg hgc
    have hPg := LinkCode.planar_switch _ g hP
    have hIH := IHk _ (hk ▸ Params.P2.badCount_lt s b hb g hgs.1) (s.switch g) hs hPg
      (s.bswitch b g) ((Params.P2.switchConj s g).valid_map b hb) rfl c
    have hcomm := valueAt_oiso P ih ((s.switch g).switch c) ((s.switch c).switch g)
      (Params.P2.oisoSwitchComm s c g) ((s.switch g).bswitch (s.bswitch b g) c) hs
      (LinkCode.planar_switch (s.M.switch g) c hPg)
      ((Params.P2.switchConj (s.switch g) c).valid_map _
        ((Params.P2.switchConj s g).valid_map b hb))
    rw [Params.P2.bswitch_comm] at hcomm
    rw [valueAt_bad P s b hb g hg, hIH, hcomm, valueAt_bad P (s.switch c) (s.bswitch b c) hbc g hg2]
    have ht := terms_comm P ih s.M hs hP c g hgc
    change P.κ * P.terms P.value (s.switch g).M c + P.terms P.value s.M g =
      P.κ * P.terms P.value (s.switch c).M g + P.terms P.value s.M c at ht
    linear_combination ht

end SwitchRule

/-- The switch rule at level `n`. -/
theorem switch_step {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card = n) : P.SwitchAt s :=
  fun hP b hb c => SwitchRule.switch_main P ih _ s hs hP b hb rfl c

end KParams

end Khovanov.Code
