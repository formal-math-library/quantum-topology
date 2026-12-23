import Canon.Topology.Knot.Polynomial.Existence.Defs
import Mathlib.Data.List.GetD

namespace Khovanov.Code.Params
open LinkCode OCode

variable {R : Type*} [CommRing R] (P : Params R)

namespace P1

variable (s : OCode)

/-- Turning the legs at `c` by one: legs of `s` to legs of the crossing change. -/
def T (c : s.M.C) : s.Leg ≃ (s.switch c).Leg := s.M.turnEquiv c 1

theorem T_apply (c : s.M.C) (d : s.Leg) : T s c d = s.M.turn c 1 d := rfl

theorem next_switch_apply (c : s.M.C) (d : s.Leg) :
    (s.switch c).next (T s c d) = T s c (s.next d) := by
  show (s.M.switch c).α ((s.M.turn c 1 d).1, (s.M.turn c 1 d).2 + 2) =
    s.M.turn c 1 (s.M.α (d.1, d.2 + 2))
  rw [← switch_α_turn]
  congr 1
  simp only [turn_eq, add_right_comm]
  rfl

theorem next_switch (c : s.M.C) : (s.switch c).next = (T s c).permCongr s.next := by
  ext1 d
  obtain ⟨e, rfl⟩ := (T s c).surjective d
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, next_switch_apply]

theorem next_switch_zpow (c : s.M.C) (k : ℤ) (d : s.Leg) :
    ((s.switch c).next ^ k) (T s c d) = T s c ((s.next ^ k) d) := by
  rw [next_switch, ← Equiv.permCongrHom_coe, ← map_zpow, Equiv.permCongrHom_coe,
    Equiv.permCongr_apply, Equiv.symm_apply_apply]

theorem next_switch_pow (c : s.M.C) (k : ℕ) (d : s.Leg) :
    ((s.switch c).next ^ k) (T s c d) = T s c ((s.next ^ k) d) := by
  simpa using next_switch_zpow s c k d

theorem sameCycle_switch (c : s.M.C) (d e : s.Leg) :
    (s.switch c).next.SameCycle (T s c d) (T s c e) ↔ s.next.SameCycle d e := by
  unfold Equiv.Perm.SameCycle
  simp only [next_switch_zpow, (T s c).apply_eq_iff_eq]

theorem inc_switch (c : s.M.C) (d : s.Leg) : (s.switch c).Inc (T s c d) ↔ s.Inc d := by
  show s.o.out (s.M.turn c (-1) (s.M.turn c 1 d)) = false ↔ _
  rw [turn_neg_turn]; rfl

theorem underIn_switch (g c : s.M.C) :
    (s.switch g).underIn c = T s g (if c = g then s.overIn c else s.underIn c) := by
  have h3 : s.o.out (c, 3) = !s.o.out (c, 1) := s.o.opp c 1
  have h2 : s.o.out (c, 2) = !s.o.out (c, 0) := s.o.opp c 0
  show (if s.o.out (s.M.turn g (-1) (c, 0)) then ((c, 2) : s.Leg) else (c, 0)) = _
  by_cases h : c = g
  · subst h
    have e : (0 : ZMod 4) + -1 = 3 := by decide
    simp only [OCode.overIn, T_apply, turn_eq, if_true, e, h3]
    cases hv : s.o.out (c, 1) <;> simp <;> decide
  · simp only [OCode.underIn, T_apply, turn_eq, h, if_false, add_zero]
    split_ifs <;> simp

theorem overIn_switch (g c : s.M.C) :
    (s.switch g).overIn c = T s g (if c = g then s.underIn c else s.overIn c) := by
  have h3 : s.o.out (c, 3) = !s.o.out (c, 1) := s.o.opp c 1
  have h2 : s.o.out (c, 2) = !s.o.out (c, 0) := s.o.opp c 0
  show (if s.o.out (s.M.turn g (-1) (c, 1)) then ((c, 3) : s.Leg) else (c, 1)) = _
  by_cases h : c = g
  · subst h
    have e : (1 : ZMod 4) + -1 = 0 := by decide
    simp only [OCode.underIn, T_apply, turn_eq, if_true, e]
    cases hv : s.o.out (c, 0) <;> simp; decide
  · simp only [OCode.overIn, T_apply, turn_eq, h, if_false, add_zero]
    split_ifs <;> simp

theorem rank_switch (g : s.M.C) (b : s.Starts) (d : s.Leg) :
    (s.switch g).rank (s.bswitch b g) (T s g d) = s.rank b d := by
  have hb : s.bswitch b g = b.map (T s g) := rfl
  have hi : (b.map (T s g)).findIdx (fun e => decide ((s.switch g).next.SameCycle e (T s g d))) =
      b.findIdx fun e => decide (s.next.SameCycle e d) := by
    rw [List.findIdx_map]
    congr 1
    funext e
    simp only [Function.comp_apply, sameCycle_switch]
  unfold rank
  simp only [hb, hi, List.getD_map, next_switch_pow, (T s g).apply_eq_iff_eq]
  rfl

theorem bad_switch (g c : s.M.C) (b : s.Starts) :
    (s.switch g).Bad (s.bswitch b g) c ↔
      if c = g then s.rank b (s.overIn c) < s.rank b (s.underIn c) else s.Bad b c := by
  unfold OCode.Bad
  rw [underIn_switch, overIn_switch, rank_switch, rank_switch]
  split_ifs <;> rfl

/-- The number of bad crossings. -/
def nbad (b : s.Starts) : ℕ := (Finset.univ.filter (s.Bad b)).card

theorem nbad_le (b : s.Starts) : nbad s b ≤ s.card := Finset.card_filter_le _ _

theorem card_filter_lt {α : Type*} [Fintype α] (p q : α → Prop) [DecidablePred p]
    [DecidablePred q] (h : ∀ c, p c → q c) (g : α) (hq : q g) (hp : ¬ p g) :
    (Finset.univ.filter p).card < (Finset.univ.filter q).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨g, by simpa using hq, by simpa using hp⟩
  · intro c; simpa using h c

theorem nbad_switch_lt (g : s.M.C) (b : s.Starts) (hg : s.Bad b g) :
    nbad (s.switch g) (s.bswitch b g) < nbad s b := by
  unfold nbad
  refine @card_filter_lt _ _ ((s.switch g).Bad (s.bswitch b g)) (s.Bad b) _
    (fun c : s.M.C => (inferInstance : Decidable (s.Bad b c))) (fun (c : s.M.C) => ?_) g hg ?_
  · rw [bad_switch]
    split_ifs with h
    · subst h
      intro h'
      unfold OCode.Bad at hg
      omega
    · exact id
  · rw [bad_switch, if_pos rfl]
    unfold OCode.Bad at hg
    omega

theorem firstBad_bad (b : s.Starts) (g : s.M.C) (h : s.firstBad b = some g) : s.Bad b g := by
  unfold OCode.firstBad at h
  split_ifs at h with hn
  cases h
  have := (Classical.choose_spec (Finset.exists_min_image _
    (fun c => s.rank b (s.underIn c)) hn)).1
  simpa using this

theorem firstBad_none (b : s.Starts) (h : s.firstBad b = none) : s.Desc b := by
  unfold OCode.firstBad at h
  split_ifs at h with hn
  intro c hc
  exact hn ⟨c, by simpa using hc⟩

theorem firstBad_desc (b : s.Starts) (h : s.Desc b) : s.firstBad b = none := by
  unfold OCode.firstBad
  rw [dif_neg]
  rintro ⟨c, hc⟩
  exact h c (by simpa using hc)

theorem nbad_zero (b : s.Starts) (h : nbad s b = 0) : s.Desc b := by
  intro c hc
  have : c ∈ Finset.univ.filter (s.Bad b) := by simpa using hc
  rw [nbad, Finset.card_eq_zero] at h
  simp [h] at this

end P1

section Fuel

theorem P1.valueAtN_succ (L : OCode → R) :
    ∀ (k : ℕ) (t : OCode) (b : t.Starts), P1.nbad t b ≤ k →
      P.valueAtN L t b (k + 1) = P.valueAtN L t b k := by
  intro k
  induction k with
  | zero =>
    intro t b h
    rw [valueAtN.eq_2, firstBad_desc t b (P1.nbad_zero t b (by omega))]
    rfl
  | succ k ih =>
    intro t b h
    rw [valueAtN.eq_2, valueAtN.eq_2]
    cases hg : t.firstBad b with
    | none => rfl
    | some g =>
      simp only
      rw [ih _ _ (by have := P1.nbad_switch_lt t g b (P1.firstBad_bad t b g hg); omega)]

theorem P1.valueAtN_stable (L : OCode → R) (t : OCode) (b : t.Starts) (k : ℕ)
    (h : P1.nbad t b ≤ k) : ∀ m, k ≤ m → P.valueAtN L t b m = P.valueAtN L t b k := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [P1.valueAtN_succ P L m t b (by omega), ih]

theorem P1.valueAtN_congr (L L' : OCode → R) (n : ℕ)
    (hL : ∀ u : OCode, u.card = n → L u = L' u) :
    ∀ (k : ℕ) (t : OCode) (b : t.Starts), t.card = n + 1 →
      P.valueAtN L t b k = P.valueAtN L' t b k := by
  intro k
  induction k with
  | zero => intro t b _; rfl
  | succ k ih =>
    intro t b ht
    rw [valueAtN.eq_2, valueAtN.eq_2]
    cases hg : t.firstBad b with
    | none => rfl
    | some g =>
      simp only
      have hc : (t.smooth g).card = n := by
        show Fintype.card (t.M.smooth g _).C = n
        rw [card_smooth]
        exact (Nat.sub_eq_of_eq_add ht)
      rw [ih (t.switch g) _ ht, hL _ hc]

end Fuel

/-- A crossing change carries valid bases to valid bases. -/
theorem valid_bswitch (s : OCode) (b : s.Starts) (c : s.M.C) (h : s.Valid b) :
    (s.switch c).Valid (s.bswitch b c) := by
  have hb : s.bswitch b c = b.map (P1.T s c) := rfl
  rw [hb]
  refine ⟨fun d hd => ?_, ?_, fun d hd => ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
    exact (P1.inc_switch s c e).2 (h.1 e he)
  · rw [List.pairwise_map]
    exact h.2.1.imp fun hde => by rwa [P1.sameCycle_switch]
  · obtain ⟨d, rfl⟩ := (P1.T s c).surjective d
    obtain ⟨e, he, hed⟩ := h.2.2 d ((P1.inc_switch s c d).1 hd)
    exact ⟨P1.T s c e, List.mem_map_of_mem he, (P1.sameCycle_switch s c e d).2 hed⟩

/-- The value is the value along the fixed base. -/
theorem value_eq_std (s : OCode) : P.value s = P.valueAt s s.stdBase := by
  unfold value valueAt
  generalize hn : s.card = n
  cases n with
  | zero => rfl
  | succ n =>
    rw [valN, hn]
    exact P1.valueAtN_congr P (P.valN n) P.value n
      (fun u hu => by show _ = P.valN u.card u; rw [hu]) _ s _ hn

/-- One recursion step along a valid base. -/
theorem valueAt_bad (s : OCode) (b : s.Starts) (hb : s.Valid b) (g : s.M.C)
    (hg : s.firstBad b = some g) : P.valueAt s b =
      P.valueAt (s.switch g) (s.bswitch b g) + (s.sign g : ℤ) * P.z * P.value (s.smooth g) := by
  clear hb
  have hlt := P1.nbad_switch_lt s g b (P1.firstBad_bad s b g hg)
  have hle := P1.nbad_le s b
  obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by omega⟩
  unfold valueAt
  rw [hk, valueAtN.eq_2, hg]
  simp only
  rw [show (s.switch g).card = k + 1 from hk,
    P1.valueAtN_stable P _ _ _ k (by omega) (k + 1) (by omega)]

/-- A descending base gives the stacked value. -/
theorem valueAt_desc (s : OCode) (b : s.Starts) (hb : s.Desc b) :
    P.valueAt s b = P.stacked s := by
  unfold valueAt
  generalize s.card = k
  cases k with
  | zero => rfl
  | succ k => rw [valueAtN.eq_2, P1.firstBad_desc s b hb]

namespace P1

variable (s : OCode)

theorem inc_next (d : s.Leg) (h : s.Inc d) : s.Inc (s.next d) := by
  have h1 := s.o.edge (d.1, d.2 + 2)
  have h2 := s.o.opp d.1 d.2
  unfold OCode.Inc at h ⊢
  show s.o.out (s.M.α (d.1, d.2 + 2)) = false
  rw [h1, h2, h]; rfl

theorem inc_next_pow (d : s.Leg) (h : s.Inc d) (m : ℕ) : s.Inc ((s.next ^ m) d) := by
  induction m with
  | zero => exact h
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact inc_next s _ ih

theorem valid_perm {l l' : s.Starts} (hp : l.Perm l') (h : s.Valid l) : s.Valid l' :=
  ⟨fun d hd => h.1 d (hp.symm.subset hd),
    (hp.pairwise_iff fun hde hed => hde hed.symm).1 h.2.1,
    fun d hd => by
      obtain ⟨e, he, hed⟩ := h.2.2 d hd
      exact ⟨e, hp.subset he, hed⟩⟩

theorem valid_replace (l₁ l₂ : s.Starts) (x y : s.Leg) (h : s.Valid (l₁ ++ x :: l₂))
    (hxy : s.next.SameCycle x y) (hy : s.Inc y) : s.Valid (l₁ ++ y :: l₂) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun d hd => ?_, ?_, fun d hd => ?_⟩
  · rcases List.mem_append.1 hd with hd | hd
    · exact h1 d (List.mem_append_left _ hd)
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact hy
      · exact h1 d (List.mem_append_right _ (List.mem_cons_of_mem _ hd))
  · rw [List.pairwise_append, List.pairwise_cons] at h2 ⊢
    obtain ⟨ha, ⟨hb1, hb2⟩, hc⟩ := h2
    refine ⟨ha, ⟨fun e he hye => hb1 e he (hxy.trans hye), hb2⟩, fun a ha' e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact fun hae => hc a ha' x (List.mem_cons_self ..) (hae.trans hxy.symm)
    · exact hc a ha' e (List.mem_cons_of_mem _ he)
  · obtain ⟨e, he, hed⟩ := h3 d hd
    rcases List.mem_append.1 he with he | he
    · exact ⟨e, List.mem_append_left _ he, hed⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact ⟨y, by simp, hxy.symm.trans hed⟩
      · exact ⟨e, List.mem_append_right _ (List.mem_cons_of_mem _ he), hed⟩

section Connect

variable {X : Type*} (F : s.Starts → X)
  (hm : ∀ b, s.Valid b → ∀ j (h : j < b.length), F b = F (b.set j (s.next b[j])))
  (hs : ∀ l₁ d e l₂, s.Valid (l₁ ++ d :: e :: l₂) →
      F (l₁ ++ d :: e :: l₂) = F (l₁ ++ e :: d :: l₂))

include hm in
theorem rot_pow (l₁ l₂ : s.Starts) (x : s.Leg) (h : s.Valid (l₁ ++ x :: l₂)) (m : ℕ) :
    F (l₁ ++ x :: l₂) = F (l₁ ++ (s.next ^ m) x :: l₂) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hv : s.Valid (l₁ ++ (s.next ^ m) x :: l₂) :=
      valid_replace s l₁ l₂ x _ h ⟨m, by simp⟩
        (inc_next_pow s x (h.1 x (by simp)) m)
    rw [ih, hm _ hv l₁.length (by simp)]
    congr 1
    simp [List.set_append_right, pow_succ', Equiv.Perm.mul_apply]

include hm in
theorem rot (l₁ l₂ : s.Starts) (x y : s.Leg) (h : s.Valid (l₁ ++ x :: l₂))
    (hxy : s.next.SameCycle x y) : F (l₁ ++ x :: l₂) = F (l₁ ++ y :: l₂) := by
  obtain ⟨m, rfl⟩ := hxy.exists_nat_pow_eq
  exact rot_pow s F hm l₁ l₂ x h m

include hm in
theorem rot_all (pre l l' : s.Starts) (hl : List.Forall₂ s.next.SameCycle l l')
    (hinc : ∀ y ∈ l', s.Inc y) (h : s.Valid (pre ++ l)) : F (pre ++ l) = F (pre ++ l') := by
  induction hl generalizing pre with
  | nil => rfl
  | @cons x y l l' hxy _ ih =>
    have hv : s.Valid (pre ++ y :: l) := valid_replace s pre l x y h hxy (hinc y (by simp))
    rw [rot s F hm pre l x y h hxy]
    have := ih (pre ++ [y]) (fun z hz => hinc z (List.mem_cons_of_mem _ hz)) (by simpa using hv)
    simpa using this

include hs in
theorem perm_all (pre l l' : s.Starts) (hp : l.Perm l') (h : s.Valid (pre ++ l)) :
    F (pre ++ l) = F (pre ++ l') := by
  induction hp generalizing pre with
  | nil => rfl
  | cons x _ ih =>
    have := ih (pre ++ [x]) (by simpa using h)
    simpa using this
  | swap x y l => exact hs pre y x l h
  | trans p₁ _ ih₁ ih₂ =>
    exact (ih₁ pre h).trans (ih₂ pre (valid_perm s (p₁.append_left pre) h))

end Connect

end P1

/-- Every code has a valid base. -/
theorem valid_exists (s : OCode) : ∃ b, s.Valid b := by
  let l := (Finset.univ.filter s.Inc).toList
  have hnt : ∀ {x y z : s.Leg}, ¬ s.next.SameCycle x z →
      ¬ s.next.SameCycle x y ∨ ¬ s.next.SameCycle y z := by
    intro x y z hxz
    by_contra hc
    exact hxz ((not_not.1 (not_or.1 hc).1).trans (not_not.1 (not_or.1 hc).2))
  refine ⟨l.pwFilter (fun d e => ¬ s.next.SameCycle d e), fun d hd => ?_,
    List.pairwise_pwFilter _, fun d hd => ?_⟩
  · have := List.pwFilter_subset _ hd
    simpa [l] using this
  · by_contra hne
    have h := (List.forall_mem_pwFilter
      (R := fun d e : s.Leg => ¬ s.next.SameCycle d e) hnt d l).1
      (fun e he (h' : s.next.SameCycle d e) => hne ⟨e, he, h'.symm⟩)
    exact h d (by simpa [l] using hd) (Equiv.Perm.SameCycle.refl _ _)

/-- Valid bases are connected by start moves and adjacent swaps. -/
theorem starts_connected {X : Type*} (s : OCode) (F : s.Starts → X)
    (hm : ∀ b, s.Valid b → ∀ j (h : j < b.length), F b = F (b.set j (s.next b[j])))
    (hs : ∀ l₁ d e l₂, s.Valid (l₁ ++ d :: e :: l₂) →
      F (l₁ ++ d :: e :: l₂) = F (l₁ ++ e :: d :: l₂))
    (b b' : s.Starts) (hb : s.Valid b) (hb' : s.Valid b') : F b = F b' := by
  classical
  let pick : s.Leg → s.Leg := fun e =>
    if h : ∃ x ∈ b, s.next.SameCycle x e then Classical.choose h else e
  have hpick : ∀ e ∈ b', pick e ∈ b ∧ s.next.SameCycle (pick e) e := by
    intro e he
    have h := hb.2.2 e (hb'.1 e he)
    simp only [pick, dif_pos h]
    exact Classical.choose_spec h
  have huniq : ∀ x ∈ b, ∀ y ∈ b, s.next.SameCycle x y → x = y := by
    intro x hx y hy hxy
    by_contra hne
    have : Std.Symm (fun d e : s.Leg => ¬ s.next.SameCycle d e) := ⟨fun _ _ h h' => h h'.symm⟩
    exact hb.2.1.forall hx hy hne hxy
  have hnd : b.Nodup :=
    hb.2.1.imp fun {a c} h (he : a = c) => h (he ▸ Equiv.Perm.SameCycle.refl _ _)
  have hnd'' : (b'.map pick).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine hb'.2.1.imp_of_mem fun {e₁ e₂} h₁ h₂ h12 heq => h12 ?_
    exact (hpick e₁ h₁).2.symm.trans (heq ▸ (hpick e₂ h₂).2)
  have hp : b.Perm (b'.map pick) := by
    rw [List.perm_ext_iff_of_nodup hnd hnd'']
    intro a
    constructor
    · intro ha
      obtain ⟨e, he, hea⟩ := hb'.2.2 a (hb.1 a ha)
      refine List.mem_map.2 ⟨e, he, huniq _ (hpick e he).1 a ha ((hpick e he).2.trans hea)⟩
    · intro ha
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
      exact (hpick e he).1
  have h1 : F b = F (b'.map pick) := P1.perm_all s F hs [] b _ hp hb
  have h2 : F (b'.map pick) = F b' := by
    refine P1.rot_all s F hm [] _ b' ?_ hb'.1 (P1.valid_perm s hp hb)
    rw [List.forall₂_map_left_iff, List.forall₂_same]
    exact fun e he => (hpick e he).2
  exact h1.trans h2

namespace P1

variable (s : OCode)

theorem ocode_free (M : LinkCode) (o : M.Orientation) (m n : ℕ) (h : m = n) :
    (⟨{ M with free := m }, ⟨o.out, o.opp, o.edge⟩⟩ : OCode) =
      ⟨{ M with free := n }, ⟨o.out, o.opp, o.edge⟩⟩ := by
  subst h; rfl

theorem smooth_addFree (g : s.M.C) : s.addFree.smooth g = (s.smooth g).addFree :=
  ocode_free (s.M.smooth g (decide (s.M.sign s.o g = -1))) (s.o.smooth g) _ _
    (Nat.add_right_comm _ _ _)

theorem switch_addFree (g : s.M.C) : s.addFree.switch g = (s.switch g).addFree := rfl

theorem stdBase_addFree : s.addFree.stdBase = s.stdBase := rfl

theorem firstBad_addFree (b : s.Starts) : s.addFree.firstBad b = s.firstBad b := rfl

theorem ncomp_pos (c : s.M.C) : 0 < s.ncomp := by
  have h2 : s.o.out (c, 2) = !s.o.out (c, 0) := s.o.opp c 0
  have hinc : ∃ d, s.Inc d := by
    cases h : s.o.out (c, 0)
    · exact ⟨(c, 0), h⟩
    · exact ⟨(c, 2), by unfold OCode.Inc; rw [h2, h]; rfl⟩
  obtain ⟨d, hd⟩ := hinc
  unfold OCode.ncomp OCode.ncycles
  have : 0 < ((Finset.univ.filter s.Inc).image fun d =>
      Finset.univ.filter fun e => s.next.SameCycle d e).card :=
    Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (by simpa using hd)⟩
  omega

theorem out_smoothConn (g : s.M.C) (i : ZMod 4) :
    s.o.out (g, smoothConn (decide (s.M.sign s.o g = -1)) i) = !s.o.out (g, i) := by
  have h2 : s.o.out (g, 2) = !s.o.out (g, 0) := s.o.opp g 0
  have h3 : s.o.out (g, 3) = !s.o.out (g, 1) := s.o.opp g 1
  set u := s.o.out (g, 0) with hu
  set v := s.o.out (g, 1) with hv
  have hF : ∀ j, s.o.out (g, j) = crossF u v j := by
    intro j; fin_cases j
    · exact hu.symm
    · exact hv.symm
    · exact h2
    · exact h3
  simp only [LinkCode.sign, hF]
  have key : ∀ (u v : Bool) (i : ZMod 4), crossF u v (smoothConn (decide
      ((if crossF u v (if crossF u v 0 = true then 3 else 1) = true then 1 else -1 : ℤˣ) = -1))
      i) = !crossF u v i := by decide
  exact key u v i

theorem ncomp_smooth_pos (g : s.M.C) : 0 < (s.smooth g).ncomp := by
  by_cases hc : Nonempty (s.smooth g).M.C
  · obtain ⟨c⟩ := hc
    exact ncomp_pos _ c
  have hall : ∀ c : s.M.C, c = g := by
    intro c
    by_contra hne
    exact hc ⟨(⟨c, by simpa using hne⟩ : {c // c ∉ ({g} : Finset s.M.C)})⟩
  set b := decide (s.M.sign s.o g = -1)
  set conn : s.Leg → s.Leg := fun d => (d.1, smoothConn b d.2)
  suffices h2 : 2 ≤ s.M.loopOrbits {g} conn by
    show 0 < _ + (s.M.free + _ / 2)
    have e : s.M.loopOrbits {g} conn = s.M.loopOrbits {g}
      (fun d => (d.1, smoothConn (decide (s.M.sign s.o g = -1)) d.2)) := rfl
    omega
  have hw : ∀ x, s.o.out (s.M.walk {g} conn x) = s.o.out x := by
    intro x
    obtain ⟨c, i⟩ := x
    obtain rfl := hall c
    rw [walk_apply, effConn_of_mem _ _ _ (connOK_smooth _ c b) _ (by simp), s.o.edge]
    simp only [b, out_smoothConn, Bool.not_not]
  have hwn : ∀ (m : ℕ) x, s.o.out ((s.M.walk {g} conn ^ m) x) = s.o.out x := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, hw, ih]
  have hsc : ∀ x y, (s.M.walk {g} conn).SameCycle x y → s.o.out x = s.o.out y := by
    intro x y h
    obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
    exact (hwn m x).symm
  unfold loopOrbits
  apply Finset.one_lt_card.2
  have hmem : ∀ x : s.Leg, (Finset.univ.filter fun e => (s.M.walk {g} conn).SameCycle x e) ∈
      (Finset.univ.filter fun d : s.Leg => ∀ e, (s.M.walk {g} conn).SameCycle d e →
        e.1 ∈ ({g} : Finset s.M.C)).image
        fun d => Finset.univ.filter fun e => (s.M.walk {g} conn).SameCycle d e := by
    intro x
    refine Finset.mem_image_of_mem _ ?_
    simp [hall]
  refine ⟨_, hmem (g, 0), _, hmem (g, 2), fun heq => ?_⟩
  have h0 : ((g, 0) : s.Leg) ∈ Finset.univ.filter fun e =>
      (s.M.walk {g} conn).SameCycle (g, 0) e :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl _ _⟩
  rw [heq, Finset.mem_filter] at h0
  have := hsc _ _ h0.2
  have h2 : s.o.out (g, 2) = !s.o.out (g, 0) := s.o.opp g 0
  rw [h2] at this
  cases h : s.o.out (g, 0) <;> simp [h] at this

end P1

theorem P1.stacked_addFree (t : OCode) (h : 0 < t.ncomp) :
    P.stacked t.addFree = P.δ * P.stacked t := by
  unfold stacked
  have hsw : t.addFree.sw = t.sw := rfl
  have hn : t.addFree.ncomp = t.ncomp + 1 := rfl
  obtain ⟨m, hm⟩ : ∃ m, t.ncomp = m + 1 := ⟨t.ncomp - 1, by omega⟩
  rw [hsw, hn, hm, Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ]
  ring

theorem P1.valueAtN_addFree (L : OCode → R) (n : ℕ)
    (hL : ∀ u : OCode, u.card = n → 0 < u.ncomp → L u.addFree = P.δ * L u) :
    ∀ (k : ℕ) (t : OCode) (b : t.Starts), t.card = n + 1 →
      P.valueAtN L t.addFree b k = P.δ * P.valueAtN L t b k := by
  intro k
  induction k with
  | zero =>
    intro t b ht
    obtain ⟨c⟩ : Nonempty t.M.C := Fintype.card_pos_iff.1 (by unfold OCode.card at ht; omega)
    exact P1.stacked_addFree P t (P1.ncomp_pos t c)
  | succ k ih =>
    intro t b ht
    rw [valueAtN.eq_2]
    erw [valueAtN.eq_2 P L t.addFree b k]
    rw [P1.firstBad_addFree]
    cases hg : t.firstBad b with
    | none =>
      obtain ⟨c⟩ : Nonempty t.M.C := Fintype.card_pos_iff.1 (by unfold OCode.card at ht; omega)
      exact P1.stacked_addFree P t (P1.ncomp_pos t c)
    | some g =>
      simp only
      have e1 : P.valueAtN L (t.addFree.switch g) (t.addFree.bswitch b g) k =
          P.valueAtN L (t.switch g).addFree (t.bswitch b g) k := rfl
      have hc : (t.smooth g).card = n := by
        show Fintype.card (t.M.smooth g _).C = n
        rw [card_smooth]
        exact Nat.sub_eq_of_eq_add ht
      rw [e1, ih (t.switch g) _ ht, P1.smooth_addFree,
        hL _ hc (P1.ncomp_smooth_pos t g)]
      rw [show ((t.addFree.sign g : ℤ) : R) = ((t.sign g : ℤ) : R) from rfl]
      ring

theorem P1.value_addFree_aux (n : ℕ) :
    ∀ t : OCode, t.card = n → 0 < t.ncomp → P.value t.addFree = P.δ * P.value t := by
  induction n with
  | zero =>
    intro t ht h
    unfold value
    show P.valN t.card t.addFree = _
    rw [ht]
    exact P1.stacked_addFree P t h
  | succ n ih =>
    intro t ht _
    unfold value
    show P.valN t.card t.addFree = _
    rw [ht, valN, valN]
    show P.valueAtN (P.valN n) t.addFree t.stdBase t.card = _
    refine P1.valueAtN_addFree P _ n (fun u hu hpos => ?_) _ t _ ht
    have := ih u hu hpos
    unfold value at this
    rwa [show u.addFree.card = n from hu, hu] at this

/-- A free circle added to a nonempty code multiplies the value by `δ`. -/
theorem value_addFree (s : OCode) (h : 0 < s.ncomp) :
    P.value s.addFree = P.δ * P.value s :=
  P1.value_addFree_aux P _ s rfl h

end Khovanov.Code.Params
