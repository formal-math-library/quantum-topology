import Canon.Topology.Knot.Polynomial.Existence.Splice

namespace Khovanov.Code.Params
open LinkCode

variable {R : Type*} [CommRing R] (P : Params R)

end Khovanov.Code.Params

namespace Khovanov.Code.Params
open LinkCode OCode

namespace P2

/-- An equivalence of legs conjugating the strand successors. -/
structure Conj (s t : OCode) where
  L : s.Leg ≃ t.Leg
  next_L : ∀ d, t.next (L d) = L (s.next d)
  card_eq : t.card = s.card
  inc_L : ∀ d, t.o.out (L d) = s.o.out d

namespace Conj
variable {s t : OCode} (φ : Conj s t)

theorem perm_eq : t.next = φ.L.permCongr s.next := by
  ext1 x
  obtain ⟨d, rfl⟩ := φ.L.surjective x
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, φ.next_L]

theorem zpow_L (n : ℤ) (d : s.Leg) : (t.next ^ n) (φ.L d) = φ.L ((s.next ^ n) d) := by
  rw [φ.perm_eq, ← Equiv.permCongrHom_coe, ← map_zpow, Equiv.permCongrHom_coe,
    Equiv.permCongr_apply, Equiv.symm_apply_apply]

theorem pow_L (n : ℕ) (d : s.Leg) : (t.next ^ n) (φ.L d) = φ.L ((s.next ^ n) d) := by
  simpa using φ.zpow_L n d

theorem sameCycle_iff (x y : s.Leg) :
    t.next.SameCycle (φ.L x) (φ.L y) ↔ s.next.SameCycle x y := by
  unfold Equiv.Perm.SameCycle
  simp only [φ.zpow_L, φ.L.apply_eq_iff_eq]

theorem rank_map (b : s.Starts) (d : s.Leg) : t.rank (b.map φ.L) (φ.L d) = s.rank b d := by
  unfold OCode.rank
  simp only [List.findIdx_map, Function.comp_def, φ.sameCycle_iff, List.getD_map, φ.pow_L,
    φ.L.apply_eq_iff_eq, φ.card_eq]

theorem valid_map (b : s.Starts) (hb : s.Valid b) : t.Valid (b.map φ.L) := by
  refine ⟨fun d hd => ?_, ?_, fun d hd => ?_⟩
  · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    unfold OCode.Inc; rw [φ.inc_L]; exact hb.1 d' hd'
  · rw [List.pairwise_map]
    exact hb.2.1.imp fun h => by rwa [φ.sameCycle_iff]
  · obtain ⟨d', rfl⟩ := φ.L.surjective d
    have hd' : s.Inc d' := by unfold OCode.Inc at hd ⊢; rwa [φ.inc_L] at hd
    obtain ⟨e, he, hed⟩ := hb.2.2 d' hd'
    exact ⟨φ.L e, List.mem_map_of_mem he, (φ.sameCycle_iff e d').2 hed⟩

include φ in
theorem ncycles_eq : t.ncycles = s.ncycles := by
  unfold OCode.ncycles
  have hP : (Finset.univ.filter t.Inc) = (Finset.univ.filter s.Inc).map φ.L.toEmbedding := by
    ext x
    obtain ⟨d, rfl⟩ := φ.L.surjective x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_apply_apply, OCode.Inc, φ.inc_L]
  have hf : ∀ d, (Finset.univ.filter fun x => t.next.SameCycle (φ.L d) x) =
      (Finset.univ.filter fun x => s.next.SameCycle d x).map φ.L.toEmbedding := by
    intro d
    ext x
    obtain ⟨z, rfl⟩ := φ.L.surjective x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_apply_apply, φ.sameCycle_iff]
  rw [hP, Finset.map_eq_image, Finset.image_image]
  simp only [Function.comp_def, Equiv.coe_toEmbedding, hf]
  rw [← Finset.card_image_of_injective _ (Finset.map_injective φ.L.toEmbedding),
    Finset.image_image]
  rfl

end Conj

/-- The first power reaching a point of the same cycle is below the number of legs. -/
theorem exists_pow_lt (s : OCode) (e d : s.Leg) (h : s.next.SameCycle e d) :
    ∃ j < 4 * s.card + 1, (s.next ^ j) e = d := by
  classical
  have hex := h.exists_nat_pow_eq
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  by_contra hlt
  push Not at hlt
  set k := Nat.find hex
  have hcard : Fintype.card s.Leg = 4 * s.card := by
    simp [OCode.Leg, Fintype.card_prod, OCode.card, mul_comm]
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (4 * s.card + 1) => (s.next ^ (i : ℕ)) e) (by simp [hcard])
  wlog hlt' : (i : ℕ) < j generalizing i j
  · exact this j i hij.symm hf.symm
      (lt_of_le_of_ne (not_lt.1 hlt') (fun h => hij (Fin.ext h.symm)))
  have hj : (j : ℕ) ≤ k := by omega
  have hper : (s.next ^ ((j : ℕ) - i)) e = e := by
    have : (s.next ^ (i : ℕ)) ((s.next ^ ((j : ℕ) - i)) e) = (s.next ^ (i : ℕ)) e := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt'.le]; exact hf.symm
    exact (s.next ^ (i : ℕ)).injective this
  have hmin := Nat.find_min hex (m := k - ((j : ℕ) - i)) (by omega)
  have h2 : (s.next ^ (k - ((j : ℕ) - i) + ((j : ℕ) - i))) e =
      (s.next ^ (k - ((j : ℕ) - i))) e := by
    rw [pow_add, Equiv.Perm.mul_apply, hper]
  rw [Nat.sub_add_cancel (by omega)] at h2
  exact hmin (h2 ▸ Nat.find_spec hex)

/-- Decomposition of the rank of a pass along a valid base. -/
theorem rank_spec (s : OCode) (b : s.Starts) (hb : s.Valid b) (d : s.Leg) (hd : s.Inc d) :
    ∃ i, ∃ hi : i < b.length, ∃ j < 4 * s.card + 1,
      s.rank b d = i * (4 * s.card + 1) + j ∧ (s.next ^ j) b[i] = d := by
  obtain ⟨e, he, hed⟩ := hb.2.2 d hd
  have hi : b.findIdx (fun e => decide (s.next.SameCycle e d)) < b.length :=
    List.findIdx_lt_length.2 ⟨e, he, by simpa using hed⟩
  have hpi : s.next.SameCycle b[b.findIdx (fun e => decide (s.next.SameCycle e d))] d := by
    have := List.findIdx_getElem (w := hi); simpa using this
  obtain ⟨j0, hj0, hj0'⟩ := exists_pow_lt s _ _ hpi
  have hj : (List.range (4 * s.card + 1)).findIdx (fun k => decide ((s.next ^ k)
      b[b.findIdx (fun e => decide (s.next.SameCycle e d))] = d)) <
      (List.range (4 * s.card + 1)).length :=
    List.findIdx_lt_length.2 ⟨j0, List.mem_range.2 hj0, by simpa using hj0'⟩
  have hqj := List.findIdx_getElem (w := hj)
  rw [List.getElem_range] at hqj
  refine ⟨_, hi, _, by simpa using hj, ?_, by simpa using hqj⟩
  unfold OCode.rank
  simp only [List.getD_eq_getElem _ _ hi]

/-- Ranks of passes along a valid base are distinct. -/
theorem rank_inj (s : OCode) (b : s.Starts) (hb : s.Valid b) (d d' : s.Leg) (hd : s.Inc d)
    (hd' : s.Inc d') (h : s.rank b d = s.rank b d') : d = d' := by
  obtain ⟨i, hi, j, hj, hr, hd⟩ := rank_spec s b hb d hd
  obtain ⟨i', hi', j', hj', hr', hd'⟩ := rank_spec s b hb d' hd'
  rw [hr, hr'] at h
  have key : ∀ x y, y < 4 * s.card + 1 → (x * (4 * s.card + 1) + y) / (4 * s.card + 1) = x := by
    intro x y hy
    rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hy, zero_add]
  have h1 : i = i' := by rw [← key i j hj, ← key i' j' hj', h]
  subst h1
  have h2 : j = j' := by omega
  subst h2
  rw [← hd, ← hd']

end P2
end Khovanov.Code.Params

namespace Khovanov.Code.Params
open LinkCode OCode

namespace P2

theorem underIn_fst (s : OCode) (c : s.M.C) : (s.underIn c).1 = c := by
  unfold OCode.underIn; split_ifs <;> rfl

theorem overIn_fst (s : OCode) (c : s.M.C) : (s.overIn c).1 = c := by
  unfold OCode.overIn; split_ifs <;> rfl

theorem crossF_eq (s : OCode) (c : s.M.C) (j : ZMod 4) :
    s.o.out (c, j) = crossF (s.o.out (c, 0)) (s.o.out (c, 1)) j := by
  have h2 : s.o.out (c, 2) = !s.o.out (c, 0) := s.o.opp c 0
  have h3 : s.o.out (c, 3) = !s.o.out (c, 1) := s.o.opp c 1
  fin_cases j
  · rfl
  · rfl
  · exact h2
  · exact h3

theorem inc_underIn (s : OCode) (c : s.M.C) : s.Inc (s.underIn c) := by
  have h2 : s.o.out (c, 2) = !s.o.out (c, 0) := s.o.opp c 0
  unfold OCode.Inc OCode.underIn
  split_ifs with h <;> simp_all

theorem inc_overIn (s : OCode) (c : s.M.C) : s.Inc (s.overIn c) := by
  have h3 : s.o.out (c, 3) = !s.o.out (c, 1) := s.o.opp c 1
  unfold OCode.Inc OCode.overIn
  split_ifs with h <;> simp_all

theorem underIn_ne_overIn (s : OCode) (c x : s.M.C) : s.underIn c ≠ s.overIn x := by
  intro h
  have := congrArg Prod.snd h
  unfold OCode.underIn OCode.overIn at this
  split_ifs at this <;> simp only at this <;> exact absurd this (by decide)

theorem underIn_inj (s : OCode) {c x : s.M.C} (h : s.underIn c = s.underIn x) : c = x := by
  rw [← underIn_fst s c, h, underIn_fst]

/-- Characterisation of the first bad crossing along a valid base. -/
theorem firstBad_eq_some (s : OCode) (b : s.Starts) (hb : s.Valid b) (g : s.M.C) :
    s.firstBad b = some g ↔
      s.Bad b g ∧ ∀ x, s.Bad b x → s.rank b (s.underIn g) ≤ s.rank b (s.underIn x) := by
  unfold OCode.firstBad
  constructor
  · intro h
    split_ifs at h with hne
    obtain ⟨h1, h2⟩ := Classical.choose_spec
      (Finset.exists_min_image _ (fun c => s.rank b (s.underIn c)) hne)
    cases h
    exact ⟨(Finset.mem_filter.1 h1).2,
      fun x hx => h2 x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)⟩
  · rintro ⟨hg, hmin⟩
    have hne : (Finset.univ.filter (s.Bad b)).Nonempty :=
      ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩⟩
    rw [dif_pos hne]
    obtain ⟨h1, h2⟩ := Classical.choose_spec
      (Finset.exists_min_image _ (fun c => s.rank b (s.underIn c)) hne)
    congr 1
    apply underIn_inj s
    apply rank_inj s b hb _ _ (inc_underIn s _) (inc_underIn s _)
    exact le_antisymm (h2 g (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩))
      (hmin _ (Finset.mem_filter.1 h1).2)

theorem firstBad_eq_none (s : OCode) (b : s.Starts) :
    s.firstBad b = none ↔ ∀ x, ¬ s.Bad b x := by
  unfold OCode.firstBad
  constructor
  · intro h x hx
    rw [dif_pos ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩] at h
    cases h
  · intro h
    rw [dif_neg]
    rintro ⟨x, hx⟩
    exact h x (Finset.mem_filter.1 hx).2

end P2
end Khovanov.Code.Params

namespace Khovanov.Code.Params
open LinkCode OCode

namespace P2

theorem next_apply (s : OCode) (d : s.Leg) : s.next d = s.M.α (d.1, d.2 + 2) := rfl

/-- The leg conjugacy of an oriented isomorphism. -/
def oisoConj {s t : OCode} (φ : OIso s.o t.o) : Conj s t where
  L := φ.toIso.legEquiv
  next_L d := by
    rw [next_apply, next_apply, Iso.legEquiv_apply, Iso.legEquiv_apply, ← Iso.leg_add_two,
      Iso.α_leg]
  card_eq := (Fintype.card_congr φ.e).symm
  inc_L d := φ.out_eq d.1 d.2

theorem oisoConj_L {s t : OCode} (φ : OIso s.o t.o) (d : s.Leg) :
    (oisoConj φ).L d = (φ.e d.1, d.2 + φ.r d.1) := rfl

theorem turn_add_two (M : LinkCode) (c : M.C) (k : ZMod 4) (d : M.C × ZMod 4) :
    M.turn c k (d.1, d.2 + 2) = ((M.turn c k d).1, (M.turn c k d).2 + 2) := by
  unfold turn; split_ifs <;> simp [add_right_comm]

/-- The leg conjugacy of a crossing change. -/
def switchConj (s : OCode) (c : s.M.C) : Conj s (s.switch c) where
  L := s.M.turnEquiv c 1
  next_L d := by
    show (s.M.switch c).α ((s.M.turn c 1 d).1, (s.M.turn c 1 d).2 + 2) =
      s.M.turn c 1 (s.M.α (d.1, d.2 + 2))
    have := s.M.switch_α_turn c (d.1, d.2 + 2)
    rw [turn_add_two] at this
    exact this
  card_eq := rfl
  inc_L d := by
    change s.o.out (s.M.turn c (-1) (s.M.turn c 1 d)) = _
    rw [turn_neg_turn]

theorem switchConj_L (s : OCode) (c : s.M.C) (d : s.Leg) :
    (switchConj s c).L d = s.M.turn c 1 d := rfl

theorem bswitch_eq (s : OCode) (b : s.Starts) (c : s.M.C) :
    s.bswitch b c = b.map (switchConj s c).L := rfl

theorem out_oiso {s t : OCode} (φ : OIso s.o t.o) (c : s.M.C) (j : ZMod 4) :
    t.o.out (φ.e c, j) = s.o.out (c, j - φ.r c) := by
  have := φ.out_eq c (j - φ.r c)
  rwa [sub_add_cancel] at this

theorem underIn_oiso {s t : OCode} (φ : OIso s.o t.o) (c : s.M.C) :
    t.underIn (φ.e c) = (oisoConj φ).L (s.underIn c) := by
  have h2 : s.o.out (c, 2) = !s.o.out (c, 0) := s.o.opp c 0
  unfold OCode.underIn
  rw [out_oiso]
  rcases φ.r_even c with h | h
  · rw [h, sub_zero]; cases s.o.out (c, 0) <;> simp [oisoConj_L, h]
  · rw [h, show (0 : ZMod 4) - 2 = 2 by decide, h2]
    cases s.o.out (c, 0) <;> simp [oisoConj_L, h] <;> decide

theorem overIn_oiso {s t : OCode} (φ : OIso s.o t.o) (c : s.M.C) :
    t.overIn (φ.e c) = (oisoConj φ).L (s.overIn c) := by
  have h3 : s.o.out (c, 3) = !s.o.out (c, 1) := s.o.opp c 1
  unfold OCode.overIn
  rw [out_oiso]
  rcases φ.r_even c with h | h
  · rw [h, sub_zero]; cases s.o.out (c, 1) <;> simp [oisoConj_L, h]
  · rw [h, show (1 : ZMod 4) - 2 = 3 by decide, h3]
    cases s.o.out (c, 1) <;> simp [oisoConj_L, h] <;> decide

theorem underIn_switch (s : OCode) (c x : s.M.C) :
    (s.switch c).underIn x = (switchConj s c).L (if x = c then s.overIn x else s.underIn x) := by
  have h3 : s.o.out (c, 3) = !s.o.out (c, 1) := s.o.opp c 1
  unfold OCode.underIn OCode.overIn
  change (if s.o.out (s.M.turn c (-1) (x, 0)) = true then _ else _) = _
  by_cases hx : x = c
  · subst hx
    rw [if_pos rfl, switchConj_L]
    simp only [turn_eq, if_true]
    rw [show (0 : ZMod 4) + -1 = 3 by decide, h3]
    cases s.o.out (x, 1) <;> simp <;> rfl
  · rw [if_neg hx, switchConj_L, show s.M.turn c (-1) (x, 0) = (x, 0) by simp [turn_eq, hx]]
    split_ifs <;> simp [turn_eq, hx] <;> rfl

theorem overIn_switch (s : OCode) (c x : s.M.C) :
    (s.switch c).overIn x = (switchConj s c).L (if x = c then s.underIn x else s.overIn x) := by
  have h2 : s.o.out (c, 2) = !s.o.out (c, 0) := s.o.opp c 0
  unfold OCode.underIn OCode.overIn
  change (if s.o.out (s.M.turn c (-1) (x, 1)) = true then _ else _) = _
  by_cases hx : x = c
  · subst hx
    rw [if_pos rfl, switchConj_L]
    simp only [turn_eq, if_true]
    rw [show (1 : ZMod 4) + -1 = 0 by decide]
    cases h : s.o.out (x, 0) <;> simp [h] <;> rfl
  · rw [if_neg hx, switchConj_L, show s.M.turn c (-1) (x, 1) = (x, 1) by simp [turn_eq, hx]]
    split_ifs <;> simp [turn_eq, hx] <;> rfl

end P2
end Khovanov.Code.Params

namespace Khovanov.Code.Params
open LinkCode OCode

namespace P2

theorem bad_oiso {s t : OCode} (φ : OIso s.o t.o) (b : s.Starts) (c : s.M.C) :
    t.Bad (b.map (oisoConj φ).L) (φ.e c) ↔ s.Bad b c := by
  unfold OCode.Bad
  rw [underIn_oiso, overIn_oiso, Conj.rank_map, Conj.rank_map]

theorem firstBad_oiso {s t : OCode} (φ : OIso s.o t.o) (b : s.Starts) (hb : s.Valid b) :
    t.firstBad (b.map (oisoConj φ).L) = (s.firstBad b).map φ.e := by
  have hb' := (oisoConj φ).valid_map b hb
  cases h : s.firstBad b with
  | none =>
    rw [firstBad_eq_none] at h
    rw [Option.map_none, firstBad_eq_none]
    intro x hx
    obtain ⟨x, rfl⟩ := φ.e.surjective x
    exact h x ((bad_oiso φ b x).1 hx)
  | some g =>
    rw [firstBad_eq_some s b hb] at h
    rw [Option.map_some, firstBad_eq_some t _ hb']
    refine ⟨(bad_oiso φ b g).2 h.1, fun x hx => ?_⟩
    obtain ⟨x, rfl⟩ := φ.e.surjective x
    rw [underIn_oiso, underIn_oiso, Conj.rank_map, Conj.rank_map]
    exact h.2 x ((bad_oiso φ b x).1 hx)

theorem rank_ne (s : OCode) (b : s.Starts) (hb : s.Valid b) (c : s.M.C) :
    s.rank b (s.underIn c) ≠ s.rank b (s.overIn c) := fun h =>
  underIn_ne_overIn s c c (rank_inj s b hb _ _ (inc_underIn s c) (inc_overIn s c) h)

theorem bad_switch (s : OCode) (b : s.Starts) (hb : s.Valid b) (c x : s.M.C) :
    (s.switch c).Bad (s.bswitch b c) x ↔ if x = c then ¬ s.Bad b c else s.Bad b x := by
  unfold OCode.Bad
  rw [underIn_switch, overIn_switch, bswitch_eq, Conj.rank_map, Conj.rank_map]
  split_ifs with h
  · subst h
    have := rank_ne s b hb x
    omega
  · exact Iff.rfl

/-- Number of bad crossings. -/
def badCount (s : OCode) (b : s.Starts) : ℕ :=
  (Finset.univ.filter fun c => s.rank b (s.underIn c) < s.rank b (s.overIn c)).card

theorem badCount_lt (s : OCode) (b : s.Starts) (hb : s.Valid b) (g : s.M.C)
    (hg : s.Bad b g) : badCount (s.switch g) (s.bswitch b g) < badCount s b := by
  unfold badCount
  show (Finset.univ.filter (fun x : s.M.C => (s.switch g).rank (s.bswitch b g)
    ((s.switch g).underIn x) < (s.switch g).rank (s.bswitch b g) ((s.switch g).overIn x))).card < _
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := (bad_switch s b hb g g).not
    rw [if_pos rfl, not_not] at this
    exact this.2 hg
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hx := (bad_switch s b hb g x).1 hx
    split_ifs at hx with h
    · subst h; exact absurd hg hx
    · exact hx

theorem self_oiso {s t : OCode} (φ : OIso s.o t.o) (c : s.M.C) : t.Self (φ.e c) ↔ s.Self c := by
  unfold OCode.Self
  rw [underIn_oiso, overIn_oiso, Conj.sameCycle_iff]

theorem sw_oiso {s t : OCode} (φ : OIso s.o t.o) : t.sw = s.sw := by
  unfold OCode.sw
  rw [Finset.sum_filter, Finset.sum_filter]
  refine (Fintype.sum_equiv φ.e _ _ fun c => ?_).symm
  simp only [self_oiso, OCode.sign, φ.sign_eq]

theorem ncomp_oiso {s t : OCode} (φ : OIso s.o t.o) : t.ncomp = s.ncomp := by
  unfold OCode.ncomp
  rw [(oisoConj φ).ncycles_eq, φ.free_eq]

variable {R : Type*} [CommRing R] (P : Params R)

theorem stacked_oiso {s t : OCode} (φ : OIso s.o t.o) : P.stacked t = P.stacked s := by
  unfold stacked
  rw [sw_oiso φ, ncomp_oiso φ]

end P2
end Khovanov.Code.Params

namespace Khovanov.Code.Params
open LinkCode OCode

namespace P2

/-- An oriented isomorphism carried along a crossing change. -/
def oisoSwitch {s t : OCode} (φ : OIso s.o t.o) (c : s.M.C) :
    OIso (s.switch c).o (t.switch (φ.e c)).o where
  toIso := φ.toIso.switch c
  out_eq c' i := by
    change t.o.out (t.M.turn (φ.e c) (-1) (φ.toIso.leg (c', i))) =
      s.o.out (s.M.turn c (-1) (c', i))
    rw [← Iso.leg_turn]
    exact φ.out_eq _ _

theorem bswitch_oiso {s t : OCode} (φ : OIso s.o t.o) (b : s.Starts) (c : s.M.C) :
    t.bswitch (b.map (oisoConj φ).L) (φ.e c) =
      (s.bswitch b c).map (oisoConj (oisoSwitch φ c)).L := by
  unfold OCode.bswitch
  induction b with
  | nil => rfl
  | cons d b ih => exact congrArg₂ List.cons (φ.toIso.leg_turn c 1 d).symm ih

/-- Oriented isomorphism of splices from an equivalence of legs. -/
def oisoSplice {M M' : LinkCode} {o : M.Orientation} {o' : M'.Orientation} (e : M.C ≃ M'.C)
    (L : M.C × ZMod 4 ≃ M'.C × ZMod 4)
    (hL : ∀ d, (L d).1 = e d.1) (hα : ∀ d, M'.α (L d) = L (M.α d))
    {S : Finset M.C} {S' : Finset M'.C} (hS : ∀ c, e c ∈ S' ↔ c ∈ S)
    {conn : M.C × ZMod 4 → M.C × ZMod 4} {conn' : M'.C × ZMod 4 → M'.C × ZMod 4}
    (hconn : ∀ d, M'.effConn S' conn' (L d) = L (M.effConn S conn d))
    (hrot : ∀ c i, L (c, i + 1) = ((L (c, i)).1, (L (c, i)).2 + 1))
    (heven : ∀ c ∉ S, (L (c, 0)).2 = 0 ∨ (L (c, 0)).2 = 2) (hfree : M.free = M'.free)
    {h : ∀ d, d.1 ∈ S → o.out (conn d) = !o.out d}
    {h' : ∀ d, d.1 ∈ S' → o'.out (conn' d) = !o'.out d}
    (hout : ∀ d, o'.out (L d) = o.out d) : OIso (o.splice S conn h) (o'.splice S' conn' h') :=
  OIso.ofLegEquiv (spliceLeg e L hL hS conn conn') (splice_α_conj e L hL hα hS hconn)
    (fun c i => Prod.ext (Subtype.ext (by simp [spliceLeg, hrot])) (by simp [spliceLeg, hrot]))
    (fun c => heven c.1 c.2)
    (by simp only [splice]; rw [hfree, loopOrbits_conj e L hL hα hS hconn])
    (fun d => hout (d.1.1, d.2))

theorem smoothConn_add (b : Bool) (i r : ZMod 4) (hr : r = 0 ∨ r = 2) :
    smoothConn b (i + r) = smoothConn b i + r := by
  revert b i r; decide

theorem smooth_out_ok (M : LinkCode) (o : M.Orientation) (c : M.C) (d : M.C × ZMod 4)
    (hc : d.1 ∈ ({c} : Finset M.C)) :
    o.out (d.1, smoothConn (decide (M.sign o c = -1)) d.2) = !o.out d := by
  obtain ⟨c', i⟩ := d
  rw [Finset.mem_singleton] at hc
  subst hc
  have h2 : o.out (c', 2) = !o.out (c', 0) := o.opp c' 0
  have h3 : o.out (c', 3) = !o.out (c', 1) := o.opp c' 1
  set u := o.out (c', 0) with hu
  set v := o.out (c', 1) with hv
  have hF : ∀ j, o.out (c', j) = crossF u v j := by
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

/-- Oriented isomorphisms carry oriented smoothings. -/
theorem smooth_oiso {s t : OCode} (φ : OIso s.o t.o) (c : s.M.C) :
    Nonempty (OIso (s.smooth c).o (t.smooth (φ.e c)).o) := by
  have hS : ∀ c', φ.e c' ∈ ({φ.e c} : Finset t.M.C) ↔ c' ∈ ({c} : Finset s.M.C) := by simp
  have key : ∀ (b b' : Bool), b = b' → ∀ h h', Nonempty (OIso
      (s.o.splice {c} (fun d => (d.1, smoothConn b d.2)) h)
      (t.o.splice {φ.e c} (fun d => (d.1, smoothConn b' d.2)) h')) := by
    rintro b _ rfl h h'
    exact ⟨oisoSplice φ.e φ.toIso.legEquiv (fun _ => rfl) φ.toIso.α_leg hS
      (φ.toIso.effConn_leg hS fun d _ => by
        simp only [Iso.leg, smoothConn_add b d.2 _ (φ.r_even d.1)])
      φ.toIso.leg_rot (fun c _ => φ.toIso.leg_even c) φ.free_eq
      (fun d => φ.out_eq d.1 d.2)⟩
  exact key _ _ (by rw [OIso.sign_eq]) (smooth_out_ok s.M s.o c) (smooth_out_ok t.M t.o (φ.e c))

end P2
end Khovanov.Code.Params

namespace Khovanov.Code.Params
open LinkCode OCode

variable {R : Type*} [CommRing R] (P : Params R)

namespace P2

theorem stdBase_valid (s : OCode) : s.Valid s.stdBase :=
  Classical.epsilon_spec (valid_exists s)

theorem card_smooth_lt (s : OCode) (c : s.M.C) : (s.smooth c).card < s.card := by
  have hpos : 0 < s.card := Fintype.card_pos_iff.2 ⟨c⟩
  have : (s.smooth c).card = s.card - 1 := LinkCode.card_smooth s.M c _
  omega

/-- The value along a base is carried by oriented isomorphisms, given invariance below. -/
theorem valueAtN_oiso {m : ℕ} (H : ∀ u v : OCode, u.card < m → u.M.Planar → v.M.Planar →
    Nonempty (OIso u.o v.o) → P.value u = P.value v) :
    ∀ (k : ℕ) (s t : OCode) (φ : OIso s.o t.o) (b : s.Starts), s.card = m → s.M.Planar →
      s.Valid b → P.valueAtN P.value s b k = P.valueAtN P.value t (b.map (oisoConj φ).L) k := by
  intro k
  induction k with
  | zero =>
    intro s t φ b _ _ _
    exact (stacked_oiso P φ).symm
  | succ k ih =>
    intro s t φ b hs hP hb
    simp only [valueAtN]
    rw [firstBad_oiso φ b hb]
    cases hg : s.firstBad b with
    | none => exact (stacked_oiso P φ).symm
    | some g =>
      simp only [Option.map_some]
      rw [bswitch_oiso, ← ih (s.switch g) (t.switch (φ.e g)) (oisoSwitch φ g) (s.bswitch b g) hs
        (LinkCode.planar_switch _ _ hP) ((switchConj s g).valid_map b hb)]
      have hv := H (s.smooth g) (t.smooth (φ.e g)) (hs ▸ card_smooth_lt s g)
        (planar_smooth s g hP) (planar_smooth t _ (φ.toIso.planar hP)) (smooth_oiso φ g)
      rw [hv, OCode.sign, OCode.sign, φ.sign_eq]

end P2

/-- Oriented isomorphism invariance below level `n`. -/
theorem value_oiso_lt {n : ℕ} (ih : P.IH n) (s t : OCode) (hs : s.card < n)
    (hsP : s.M.Planar) (htP : t.M.Planar) (e : OIso s.o t.o) : P.value s = P.value t := by
  suffices H : ∀ m, m < n → ∀ s t : OCode, s.card = m → s.M.Planar → t.M.Planar →
      Nonempty (OIso s.o t.o) → P.value s = P.value t from H _ hs s t rfl hsP htP ⟨e⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro hm s t hs hsP htP ⟨φ⟩
  have hb := P2.stdBase_valid s
  have hc := (P2.oisoConj φ).card_eq
  rw [value_eq_std, valueAt, P2.valueAtN_oiso P (m := m)
    (fun u v hu hu' hv' huv => IH _ hu (by omega) u v rfl hu' hv' huv) s.card s t φ _ hs hsP hb,
    ← ih.indep t (by omega) htP _ ((P2.oisoConj φ).valid_map _ hb), valueAt, hc]

end Khovanov.Code.Params

namespace Khovanov.Code.Params
open LinkCode OCode

namespace P2

theorem turn_comm (M : LinkCode) (c g : M.C) (k l : ZMod 4) (d : M.C × ZMod 4) :
    M.turn c k (M.turn g l d) = M.turn g l (M.turn c k d) := by
  simp only [turn_eq]
  ext
  · rfl
  · simp only [add_assoc]; split_ifs <;> simp [add_comm]

theorem turn_ne (M : LinkCode) (c x : M.C) (h : x ≠ c) (k i : ZMod 4) :
    M.turn c k (x, i) = (x, i) := by
  simp [turn_eq, h]

/-- Crossing changes at two crossings commute (identity on legs). -/
def oisoSwitchComm (s : OCode) (c g : s.M.C) :
    OIso ((s.switch g).switch c).o ((s.switch c).switch g).o where
  e := Equiv.refl _
  r _ := 0
  r_even _ := Or.inl rfl
  comm c' i := by
    simp only [add_zero]
    change s.M.turn g 1 (s.M.turn c 1 (s.M.α (s.M.turn c (-1) (s.M.turn g (-1) (c', i))))) =
      s.M.turn c 1 (s.M.turn g 1 (s.M.α (s.M.turn g (-1) (s.M.turn c (-1) (c', i)))))
    rw [turn_comm s.M g c 1 1, turn_comm s.M c g (-1) (-1)]
  free_eq := rfl
  out_eq c' i := by
    simp only [add_zero]
    change s.o.out (s.M.turn c (-1) (s.M.turn g (-1) (c', i))) =
      s.o.out (s.M.turn g (-1) (s.M.turn c (-1) (c', i)))
    rw [turn_comm]

theorem bswitch_comm (s : OCode) (b : s.Starts) (c g : s.M.C) :
    ((s.switch g).bswitch (s.bswitch b g) c).map (oisoConj (oisoSwitchComm s c g)).L =
      (s.switch c).bswitch (s.bswitch b c) g := by
  unfold OCode.bswitch
  induction b with
  | nil => rfl
  | cons d b ih =>
    refine congrArg₂ List.cons ?_ ih
    change ((s.M.turn c 1 (s.M.turn g 1 d)).1, (s.M.turn c 1 (s.M.turn g 1 d)).2 + 0) =
      s.M.turn g 1 (s.M.turn c 1 d)
    rw [add_zero, turn_comm]

/-- A double crossing change turns the crossing by two. -/
def oisoSwitchSwitch (s : OCode) (c : s.M.C) : OIso s.o ((s.switch c).switch c).o where
  toIso := s.M.switchSwitch c
  out_eq c' i := by
    change s.o.out (s.M.turn c (-1) (s.M.turn c (-1) (c', i + if c' = c then 2 else 0))) = _
    by_cases h : c' = c
    · subst h
      simp only [turn_eq, if_true]
      congr 2
      ring
    · simp only [h, if_false, add_zero, turn_ne s.M c c' h]

theorem bswitch_switch (s : OCode) (b : s.Starts) (c : s.M.C) :
    (s.switch c).bswitch (s.bswitch b c) c = b.map (oisoConj (oisoSwitchSwitch s c)).L := by
  unfold OCode.bswitch
  induction b with
  | nil => rfl
  | cons d b ih =>
    refine congrArg₂ List.cons ?_ ih
    rw [oisoConj_L]
    change s.M.turn c 1 (s.M.turn c 1 d) = (d.1, d.2 + if d.1 = c then 2 else 0)
    rw [turn_turn, ← turn_eq]
    rfl

theorem sign_switch_ne (s : OCode) (c x : s.M.C) (h : x ≠ c) :
    (s.switch c).sign x = s.sign x := by
  show (if s.o.out (s.M.turn c (-1) (x, if s.o.out (s.M.turn c (-1) (x, 0)) then 3 else 1))
    then (1 : ℤˣ) else -1) = _
  simp only [turn_ne s.M c x h]
  rfl

theorem sign_switch_self (s : OCode) (c : s.M.C) : (s.switch c).sign c = -s.sign c := by
  show (if s.o.out (s.M.turn c (-1) (c, if s.o.out (s.M.turn c (-1) (c, 0)) then 3 else 1))
    then (1 : ℤˣ) else -1) = -(if s.o.out (c, if s.o.out (c, 0) then 3 else 1) then 1 else -1)
  have t1 : ∀ k, s.M.turn c (-1) (c, k) = (c, k - 1) := by
    intro k; simp [turn_eq, sub_eq_add_neg]
  simp only [t1]
  have h2 : s.o.out (c, 2) = !s.o.out (c, 0) := s.o.opp c 0
  have h3 : s.o.out (c, 3) = !s.o.out (c, 1) := s.o.opp c 1
  set u := s.o.out (c, 0) with hu
  set v := s.o.out (c, 1) with hv
  have hF : ∀ j, s.o.out (c, j) = crossF u v j := by
    intro j; fin_cases j
    · exact hu.symm
    · exact hv.symm
    · exact h2
    · exact h3
  simp only [hF]
  have key : ∀ u v : Bool,
      (if crossF u v ((if crossF u v (0 - 1) = true then 3 else 1) - 1) = true
      then (1 : ℤˣ) else -1) =
      -(if crossF u v (if crossF u v 0 = true then 3 else 1) = true then 1 else -1) := by decide
  exact key u v

theorem sign_smooth (s : OCode) (c : s.M.C) (x : (s.smooth c).M.C) :
    (s.smooth c).sign x = s.sign x.1 := rfl

theorem decide_neg (ε : ℤˣ) : decide (ε = -1) = !decide (-ε = -1) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> decide

/-- Smoothing after a crossing change at the same crossing. -/
theorem smooth_switch_oiso (s : OCode) (c : s.M.C) :
    Nonempty (OIso (s.smooth c).o ((s.switch c).smooth c).o) := by
  have key : ∀ (b b' : Bool), b = !b' → ∀ h h', Nonempty (OIso
      (s.o.splice {c} (fun d => (d.1, smoothConn b d.2)) h)
      ((s.o.switch c).splice {c} (fun d => (d.1, smoothConn b' d.2)) h')) := by
    rintro _ b' rfl h h'
    exact ⟨oisoSplice (M := s.M) (M' := s.M.switch c) (Equiv.refl s.M.C) (s.M.turnEquiv c 1)
      (s.M.turn_fst c 1)
      (s.M.switch_α_turn c) (fun _ => Iff.rfl) (fun d => s.M.effConn_smooth_turn c b' d)
      (s.M.turn_rot c 1)
      (fun c' hc' => Or.inl (by
        show (s.M.turn c 1 (c', 0)).2 = 0
        rw [turn_eq, if_neg (fun h => hc' (Finset.mem_singleton.2 h))]
        simp))
      rfl (fun d => by
        change s.o.out (s.M.turn c (-1) (s.M.turn c 1 d)) = _
        rw [turn_neg_turn])⟩
  exact key _ _ (by
      have := sign_switch_self s c
      change (s.M.switch c).sign (s.o.switch c) c = -s.M.sign s.o c at this
      rw [this]; exact decide_neg _)
    (smooth_out_ok s.M s.o c) (smooth_out_ok (s.M.switch c) (s.o.switch c) c)

end P2
end Khovanov.Code.Params

namespace Khovanov.Code.Params
open LinkCode OCode

namespace P2

theorem turn_splice (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4)
    (g : M.C) (hg : g ∉ S) (k : ZMod 4) (d : (M.splice S conn).C × ZMod 4) :
    (((M.splice S conn).turn ⟨g, hg⟩ k d).1.1, ((M.splice S conn).turn ⟨g, hg⟩ k d).2) =
      M.turn g k (d.1.1, d.2) := by
  obtain ⟨⟨x, hx⟩, i⟩ := d
  unfold LinkCode.turn
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (congrArg Subtype.val h1) h2
  · exact absurd (Subtype.ext h2) h1
  · rfl

theorem effConn_switch_turn (M : LinkCode) (c g : M.C) (hgc : g ≠ c) (b : Bool)
    (d : M.C × ZMod 4) :
    (M.switch g).effConn {c} (fun d => (d.1, smoothConn b d.2)) (M.turn g 1 d) =
      M.turn g 1 (M.effConn {c} (fun d => (d.1, smoothConn b d.2)) d) := by
  show M.effConn {c} (fun d : M.C × ZMod 4 => (d.1, smoothConn b d.2)) (M.turn g 1 d) =
    M.turn g 1 (M.effConn {c} (fun d : M.C × ZMod 4 => (d.1, smoothConn b d.2)) d)
  obtain ⟨x, i⟩ := d
  by_cases hx : x = c
  · subst hx
    rw [turn_ne M g x (Ne.symm hgc)]
    rw [effConn_of_mem _ _ _ (connOK_smooth M x b) _ (Finset.mem_singleton_self _)]
    exact (turn_ne M g x (Ne.symm hgc) _ _).symm
  · have h1 : (M.turn g 1 (x, i)).1 ∉ ({c} : Finset M.C) := by
      rw [turn_fst]; simpa using hx
    rw [effConn_of_not_mem _ _ _ _ h1, effConn_of_not_mem _ _ _ _ (by simpa using hx)]

/-- A crossing change and a smoothing at different crossings commute. -/
theorem switch_smooth_oiso (s : OCode) (c g : s.M.C) (hgc : g ≠ c) :
    Nonempty (OIso ((s.switch g).smooth c).o
      ((s.smooth c).switch ⟨g, by simpa using hgc⟩).o) := by
  have hg : g ∉ ({c} : Finset s.M.C) := by simpa using hgc
  have key : ∀ (b b' : Bool), b = b' → ∀ h h', Nonempty (OIso
      ((s.o.switch g).splice {c} (fun d => (d.1, smoothConn b d.2)) h)
      ((s.o.splice {c} (fun d => (d.1, smoothConn b' d.2)) h').switch ⟨g, hg⟩)) := by
    rintro b _ rfl h h'
    have hconn := effConn_switch_turn s.M c g hgc b
    have hcj := splice_α_conj (M := s.M) (M' := s.M.switch g) (Equiv.refl _)
      (s.M.turnEquiv g 1) (s.M.turn_fst g 1) (s.M.switch_α_turn g) (S := {c}) (S' := {c})
      (fun _ => Iff.rfl) hconn
    have hleg : ∀ d, spliceLeg (M := s.M) (M' := s.M.switch g) (Equiv.refl _)
        (s.M.turnEquiv g 1) (s.M.turn_fst g 1) (S := {c}) (S' := {c}) (fun _ => Iff.rfl)
        (fun d => (d.1, smoothConn b d.2)) (fun d => (d.1, smoothConn b d.2)) d =
        (s.M.splice {c} fun d => (d.1, smoothConn b d.2)).turn ⟨g, hg⟩ 1 d := by
      intro d
      have := turn_splice s.M {c} (fun d => (d.1, smoothConn b d.2)) g hg 1 d
      exact Prod.ext (Subtype.ext (congrArg Prod.fst this).symm) (congrArg Prod.snd this).symm
    refine ⟨OIso.ofLegEquiv (Equiv.refl _) (fun d => ?_) (fun _ _ => rfl) (fun _ => Or.inl rfl)
      ?_ (fun d => ?_)⟩
    · have := hcj ((s.M.splice {c} fun d => (d.1, smoothConn b d.2)).turn ⟨g, hg⟩ (-1) d)
      rw [hleg, hleg] at this
      exact this.symm.trans
        (congrArg ((s.M.switch g).splice {c} fun d => (d.1, smoothConn b d.2)).α
        (turn_turn_neg (s.M.splice {c} fun d => (d.1, smoothConn b d.2)) ⟨g, hg⟩ 1 d))
    · change s.M.free + _ = s.M.free + _
      rw [loopOrbits_conj (M := s.M) (M' := s.M.switch g) (Equiv.refl _) (s.M.turnEquiv g 1)
        (s.M.turn_fst g 1) (s.M.switch_α_turn g) (S := {c}) (S' := {c}) (fun _ => Iff.rfl) hconn]
    · change s.o.out
        (((s.M.splice {c} fun d => (d.1, smoothConn b d.2)).turn ⟨g, hg⟩ (-1) d).1.1,
        ((s.M.splice {c} fun d => (d.1, smoothConn b d.2)).turn ⟨g, hg⟩ (-1) d).2) =
        s.o.out (s.M.turn g (-1) (d.1.1, d.2))
      exact congrArg s.o.out (turn_splice s.M {c} _ g hg (-1) d)
  refine key _ _ ?_ (smooth_out_ok (s.M.switch g) (s.o.switch g) c) (smooth_out_ok s.M s.o c)
  have := sign_switch_ne s g c (Ne.symm hgc)
  change (s.M.switch g).sign (s.o.switch g) c = s.M.sign s.o c at this
  rw [this]

end P2
end Khovanov.Code.Params

namespace Khovanov.Code.Params
open LinkCode OCode

variable {R : Type*} [CommRing R] (P : Params R)

namespace P2

/-- Smoothings at different crossings commute. -/
theorem smooth_smooth_oiso (s : OCode) (c g : s.M.C) (hgc : g ≠ c) :
    Nonempty (OIso ((s.smooth c).smooth ⟨g, by simpa using hgc⟩).o
      ((s.smooth g).smooth ⟨c, by simpa using Ne.symm hgc⟩).o) :=
  OCode.oiso_smooth_smooth s c g hgc

theorem rank_switch_underIn (s : OCode) (b : s.Starts) (c x : s.M.C) (hx : x ≠ c) :
    (s.switch c).rank (s.bswitch b c) ((s.switch c).underIn x) = s.rank b (s.underIn x) := by
  rw [underIn_switch, if_neg hx, bswitch_eq, Conj.rank_map]

theorem switch_main {n : ℕ} (ih : P.IH n) : ∀ k, ∀ s : OCode, s.card = n → s.M.Planar →
    ∀ b, s.Valid b → badCount s b = k → ∀ c, P.valueAt s b =
      P.valueAt (s.switch c) (s.bswitch b c) + (s.sign c : ℤ) * P.z * P.value (s.smooth c) := by
  have hoiso : ∀ u v : OCode, u.card < n → u.M.Planar → v.M.Planar →
      Nonempty (OIso u.o v.o) → P.value u = P.value v :=
    fun u v hu hu' hv' ⟨φ⟩ => value_oiso_lt P ih u v hu hu' hv' φ
  have htr : ∀ (s' t' : OCode) (φ : OIso s'.o t'.o) (b' : s'.Starts), s'.card = n →
      s'.M.Planar → s'.Valid b' → P.valueAt s' b' = P.valueAt t' (b'.map (oisoConj φ).L) := by
    intro s' t' φ b' h1 h2 h3
    unfold valueAt
    rw [(oisoConj φ).card_eq]
    exact valueAtN_oiso P (m := n) hoiso _ s' t' φ b' h1 h2 h3
  have hskein : ∀ u : OCode, u.card < n → u.M.Planar → ∀ x,
      P.value u = P.value (u.switch x) + (u.sign x : ℤ) * P.z * P.value (u.smooth x) := by
    intro u hu huP x
    have hb := stdBase_valid u
    rw [← ih.indep u hu huP _ hb, ih.switch u hu huP _ hb x,
      ih.indep (u.switch x) hu (LinkCode.planar_switch _ _ huP) (u.bswitch u.stdBase x)
        ((switchConj u x).valid_map _ hb)]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IHk =>
  intro s hs hP b hb hk c
  have hbc : (s.switch c).Valid (s.bswitch b c) := (switchConj s c).valid_map b hb
  by_cases hcase : (s.switch c).firstBad (s.bswitch b c) = some c
  · have h1 := valueAt_bad P (s.switch c) (s.bswitch b c) hbc c hcase
    rw [bswitch_switch, ← htr s _ (oisoSwitchSwitch s c) b hs hP hb, sign_switch_self] at h1
    have hv : P.value ((s.switch c).smooth c) = P.value (s.smooth c) :=
      (hoiso _ _ (hs ▸ card_smooth_lt s c) (planar_smooth s c hP)
        (planar_smooth (s.switch c) c (LinkCode.planar_switch _ _ hP))
        (smooth_switch_oiso s c)).symm
    rw [hv] at h1
    rw [h1, Units.val_neg, Int.cast_neg]
    ring
  cases hg : s.firstBad b with
  | none =>
    exfalso
    apply hcase
    rw [firstBad_eq_none] at hg
    refine (firstBad_eq_some (s.switch c) _ hbc c).2
      ⟨(bad_switch s b hb c c).2 (by rw [if_pos rfl]; exact hg c), fun x hx => ?_⟩
    have := (bad_switch s b hb c x).1 hx
    split_ifs at this with hxc
    · rw [hxc]
    · exact absurd this (hg x)
  | some g =>
    by_cases hgc : g = c
    · rw [← hgc]; exact valueAt_bad P s b hb g hg
    have hgs := (firstBad_eq_some s b hb g).1 hg
    have hg2 : (s.switch c).firstBad (s.bswitch b c) = some g := by
      have hbad' : (s.switch c).Bad (s.bswitch b c) g :=
        (bad_switch s b hb c g).2 (by rw [if_neg hgc]; exact hgs.1)
      cases hg' : (s.switch c).firstBad (s.bswitch b c) with
      | none => exact absurd hbad' ((firstBad_eq_none _ _).1 hg' g)
      | some g' =>
        have hg'c : g' ≠ c := fun h => hcase (h ▸ hg')
        have hgs' := (firstBad_eq_some _ _ hbc g').1 hg'
        have hb' : s.Bad b g' := by
          have := (bad_switch s b hb c g').1 hgs'.1
          split_ifs at this with h
          · exact absurd h hg'c
          · exact this
        have e1 := hgs.2 g' hb'
        have e2 := hgs'.2 g hbad'
        rw [rank_switch_underIn s b c g' hg'c, rank_switch_underIn s b c g hgc] at e2
        exact congrArg some (underIn_inj s (rank_inj s b hb _ _ (inc_underIn s _)
          (inc_underIn s _) (le_antisymm e2 e1)))
    have hPg := LinkCode.planar_switch _ g hP
    have hPc := LinkCode.planar_switch _ c hP
    have hbad_s := valueAt_bad P s b hb g hg
    have hbad_sc := valueAt_bad P (s.switch c) (s.bswitch b c) hbc g hg2
    have hIH := IHk _ (hk ▸ badCount_lt s b hb g hgs.1) (s.switch g) hs hPg (s.bswitch b g)
      ((switchConj s g).valid_map b hb) rfl c
    have hcomm := htr ((s.switch g).switch c) ((s.switch c).switch g) (oisoSwitchComm s c g)
      ((s.switch g).bswitch (s.bswitch b g) c) hs (LinkCode.planar_switch (s.M.switch g) c hPg)
      ((switchConj (s.switch g) c).valid_map _ ((switchConj s g).valid_map b hb))
    rw [bswitch_comm] at hcomm
    have hgc' : g ∉ ({c} : Finset s.M.C) := by simpa using hgc
    have hcg' : c ∉ ({g} : Finset s.M.C) := by simpa using Ne.symm hgc
    have hlt_c := hs ▸ card_smooth_lt s c
    have hlt_g := hs ▸ card_smooth_lt s g
    have hPsc := planar_smooth s c hP
    have hPsg := planar_smooth s g hP
    have hsk1 := hskein (s.smooth c) hlt_c hPsc ⟨g, hgc'⟩
    have hsk2 := hskein (s.smooth g) hlt_g hPsg ⟨c, hcg'⟩
    have hO2a : P.value ((s.smooth c).switch ⟨g, hgc'⟩) = P.value ((s.switch g).smooth c) :=
      (hoiso _ _ (hs ▸ card_smooth_lt (s.switch g) c) (planar_smooth (s.switch g) c hPg)
        (LinkCode.planar_switch _ _ hPsc)
        (switch_smooth_oiso s c g hgc)).symm
    have hO2b : P.value ((s.smooth g).switch ⟨c, hcg'⟩) = P.value ((s.switch c).smooth g) :=
      (hoiso _ _ (hs ▸ card_smooth_lt (s.switch c) g) (planar_smooth (s.switch c) g hPc)
        (LinkCode.planar_switch _ _ hPsg)
        (switch_smooth_oiso s g c (Ne.symm hgc))).symm
    have hO3 : P.value ((s.smooth c).smooth ⟨g, hgc'⟩) =
        P.value ((s.smooth g).smooth ⟨c, hcg'⟩) :=
      hoiso _ _ ((card_smooth_lt _ _).trans hlt_c) (planar_smooth _ _ hPsc)
        (planar_smooth _ _ hPsg) (smooth_smooth_oiso s c g hgc)
    rw [hbad_s, hIH, hcomm, hbad_sc, sign_switch_ne s g c (Ne.symm hgc),
      sign_switch_ne s c g hgc, hsk1, hsk2, hO2a, hO2b, hO3]
    have e1 : (s.smooth g).sign ⟨c, hcg'⟩ = s.sign c := rfl
    have e2 : (s.smooth c).sign ⟨g, hgc'⟩ = s.sign g := rfl
    rw [e1, e2]
    ring

end P2

/-- The switch rule at level `n`. -/
theorem switch_step {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card = n) : P.SwitchAt s :=
  fun hP b hb c => P2.switch_main P ih _ s hs hP b hb rfl c

end Khovanov.Code.Params
