import Canon.Topology.Knot.Polynomial.Existence.SwapLobe

namespace Khovanov.Code.Params
open OCode

variable {R : Type*} [CommRing R] (P : Params R)

namespace P5B

theorem valid_swap (s : OCode) {l₁ : s.Starts} {d e : s.Leg} {l₂ : s.Starts}
    (h : s.Valid (l₁ ++ d :: e :: l₂)) : s.Valid (l₁ ++ e :: d :: l₂) := by
  have hp : (l₁ ++ d :: e :: l₂).Perm (l₁ ++ e :: d :: l₂) :=
    List.Perm.append_left l₁ (List.Perm.swap e d l₂)
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x hx => h1 x (hp.mem_iff.2 hx),
    (hp.pairwise_iff (by intro a b h hab; exact h hab.symm)).1 h2, fun x hx => ?_⟩
  obtain ⟨y, hy, hs⟩ := h3 x hx
  exact ⟨y, hp.mem_iff.1 hy, hs⟩

theorem bad_swList : ∀ k (s : OCode) (xs : List s.M.C) (b : s.Starts), xs.length ≤ k →
    xs.Nodup → s.Valid b → ∀ y : s.M.C,
      ((swList k s xs).Bad (bswList k s xs b) (crEquiv k s xs y) ↔ (s.Bad b y ↔ y ∉ xs))
  | k + 1, s, x :: xs, b, hl, hn, hv, y => by
    have hx := (List.nodup_cons.1 hn).1
    have ih := bad_swList k (s.switch x) xs (s.bswitch b x)
      (Nat.le_of_succ_le_succ hl) (List.nodup_cons.1 hn).2
      (valid_bswitch s b x hv) y
    change (swList k (s.switch x) xs).Bad (bswList k (s.switch x) xs (s.bswitch b x))
      (crEquiv k (s.switch x) xs y) ↔ _
    rw [ih, bad_switch s b hv x y]
    by_cases h : y = x
    · subst h; simp [hx]; tauto
    · simp [h]; exact Iff.rfl
  | 0, _, [], _, _, _, _, _ => by simp [swList, bswList, crEquiv]; exact Iff.rfl
  | 0, _, _ :: _, _, hl, _, _, _ => by simp at hl
  | _ + 1, _, [], _, _, _, _, _ => by simp [swList, bswList, crEquiv]; exact Iff.rfl

theorem stacked_swList : ∀ k (s : OCode) (xs : List s.M.C), (∀ x ∈ xs, ¬ s.Self x) →
    P.stacked (swList k s xs) = P.stacked s
  | k + 1, s, x :: xs, h => by
    have ih := stacked_swList k (s.switch x) xs fun y hy =>
      (self_switch s x y).not.2 (h y (List.mem_cons_of_mem _ hy))
    change P.stacked (swList k (s.switch x) xs) = _
    rw [ih]
    unfold stacked
    rw [sw_switch s x (h x (by simp)), ncomp_switch]
  | 0, _, _, _ => rfl
  | _ + 1, _, [], _ => rfl

/-- Reduction of the swap to codes descending for the first base. -/
theorem swap_of_desc {n : ℕ} (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hdesc : ∀ t : OCode, t.card = n → t.M.Planar → ∀ (l₁ : t.Starts) (d e : t.Leg) l₂,
      t.Valid (l₁ ++ d :: e :: l₂) → t.Desc (l₁ ++ d :: e :: l₂) →
        P.valueAt t (l₁ ++ e :: d :: l₂) = P.stacked t)
    (s : OCode) (hs : s.card = n) : P.SwapAt s := by
  intro hP l₁ d e l₂ hb
  set xs := (Finset.univ.filter (s.Bad (l₁ ++ d :: e :: l₂))).toList with hxs
  have hv := valid_bswList xs.length s xs _ hb
  have hD : (swList xs.length s xs).Desc (bswList xs.length s xs (l₁ ++ d :: e :: l₂)) :=
    fun x' hx => by
      obtain ⟨x, rfl⟩ := (crEquiv xs.length s xs).surjective x'
      have := (bad_swList xs.length s xs _ le_rfl (Finset.nodup_toList _) hb x).1 hx
      simp [hxs] at this
  rw [valueAt_swList P hsw xs.length s xs _ hs hP hb,
    valueAt_swList P hsw xs.length s xs _ hs hP (valid_swap s hb), P.valueAt_desc _ _ hD]
  obtain ⟨f, hf⟩ := bswList_map xs.length s xs
  rw [hf] at hv hD
  rw [hf]
  simp only [List.map_append, List.map_cons] at hv hD ⊢
  rw [hdesc _ ((card_swList _ _ _).trans hs) (planar_swList _ _ _ hP) _ _ _ _ hv hD]

theorem sign_swList : ∀ i (s : OCode) (xs : List s.M.C), xs.Nodup → ∀ (hi : i < xs.length),
    (swList i s xs).sign (crEquiv i s xs xs[i]) = s.sign xs[i]
  | i + 1, s, x :: xs, hn, hi => by
    have := sign_swList i (s.switch x) xs (List.nodup_cons.1 hn).2 (Nat.lt_of_succ_lt_succ hi)
    refine this.trans (sign_switch_ne s x _ ?_)
    intro h
    exact (List.nodup_cons.1 hn).1 (h ▸ List.getElem_mem _)
  | 0, _, _ :: _, _, _ => rfl
  | _, _, [], _, hi => absurd hi (Nat.not_lt_zero _)

theorem self_swList : ∀ k (s : OCode) (xs : List s.M.C) (y : s.M.C),
    (swList k s xs).Self (crEquiv k s xs y) ↔ s.Self y
  | k + 1, s, x :: xs, y => (self_swList k (s.switch x) xs y).trans (self_switch s x y)
  | 0, _, _, _ => Iff.rfl
  | _ + 1, _, [], _ => Iff.rfl

theorem ncomp_swList : ∀ k (s : OCode) (xs : List s.M.C), (swList k s xs).ncomp = s.ncomp
  | k + 1, s, x :: xs => (ncomp_swList k (s.switch x) xs).trans (ncomp_switch s x)
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl

theorem not_self_of_bad_swap (s : OCode) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
    (hb : s.Valid (l₁ ++ d :: e :: l₂)) (hd : s.Desc (l₁ ++ d :: e :: l₂)) (x : s.M.C)
    (hx : s.Bad (l₁ ++ e :: d :: l₂) x) : ¬ s.Self x := by
  intro hS
  obtain ⟨h1, h2⟩ := (bad_swap_iff s l₁ d e l₂ hb hd x).1 hx
  exact not_sameCycle_de s hb (h1.trans (hS.symm.trans h2.symm))

theorem revList_perm (s : OCode) (b b' : s.Starts) :
    (revList s b b').Perm (Finset.univ.filter (s.Bad b')).toList :=
  List.mergeSort_perm _ _

theorem revList_nodup (s : OCode) (b b' : s.Starts) : (revList s b b').Nodup :=
  (revList_perm s b b').nodup_iff.2 (Finset.nodup_toList _)

theorem mem_revList (s : OCode) (b b' : s.Starts) (x : s.M.C) :
    x ∈ revList s b b' ↔ s.Bad b' x := by
  rw [(revList_perm s b b').mem_iff]
  simp

/-- The signs of the crossings between the swapped components sum to zero. -/
theorem sum_revList (s : OCode) (hP : s.M.Planar) (l₁ : s.Starts) (d e : s.Leg)
    (l₂ : s.Starts) (hb : s.Valid (l₁ ++ d :: e :: l₂)) (hd : s.Desc (l₁ ++ d :: e :: l₂)) :
    ((revList s (l₁ ++ d :: e :: l₂) (l₁ ++ e :: d :: l₂)).map
      fun x => (s.sign x : ℤ)).sum = 0 := by
  rw [((revList_perm s _ _).map _).sum_eq, Finset.sum_map_toList,
    Finset.filter_congr fun x _ => bad_swap_iff s l₁ d e l₂ hb hd x,
    intersection_zero s hP d e (not_sameCycle_de s hb)]
  refine Finset.sum_eq_zero fun x hx => ?_
  exact absurd (Finset.mem_filter.1 hx).2 (desc_not_over s l₁ d e l₂ hb hd x)

/-- The terms along a list, when each has the telescoping form. -/
theorem termSum_eq_tel (A : R) : ∀ k (t : OCode) (xs : List t.M.C) (εs : List ℤˣ) (T : ℤ),
    xs.length ≤ k → εs.length = xs.length →
    (∀ i (hi : i < xs.length) (hε : i < εs.length),
      (swList i t xs).sign (crEquiv i t xs xs[i]) = εs[i] ∧
      P.value ((swList i t xs).smooth (crEquiv i t xs xs[i])) = A * ((P.a ^
        (-(T + ((εs.take i).map fun e : ℤˣ => (e : ℤ)).sum) -
          (T + ((εs.take (i + 1)).map fun e : ℤˣ => (e : ℤ)).sum)) : Rˣ) : R)) →
    termSum P k t xs = P.z * A * tel P.a T εs
  | k + 1, t, x :: xs, ε :: εs, T, hl, he, h => by
    have h0 := h 0 (Nat.succ_pos _) (Nat.succ_pos _)
    have h1 : t.sign x = ε := h0.1
    have h2 : P.value (t.smooth x) = A * ((P.a ^ (-(T + 0) - (T + ((ε : ℤ) + 0))) : Rˣ) : R) :=
      h0.2
    have ih := termSum_eq_tel A k (t.switch x) xs εs (T + ε) (Nat.le_of_succ_le_succ hl)
      (Nat.succ_injective he) fun i hi hε => by
        have hh := h (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hε)
        refine ⟨hh.1, hh.2.trans ?_⟩
        rw [List.take_succ_cons, List.take_succ_cons]
        simp only [List.map_cons, List.sum_cons, add_assoc]
    change (t.sign x : ℤ) * P.z * P.value (t.smooth x) + termSum P k (t.switch x) xs = _
    rw [ih, h1, h2, tel]
    simp only [add_zero]
    ring
  | 0, _, [], [], _, _, _, _ => by show (0 : R) = P.z * A * 0; ring
  | _ + 1, _, [], [], _, _, _, _ => by show (0 : R) = P.z * A * 0; ring
  | _, _, [], _ :: _, _, _, he, _ => absurd he (by simp)
  | _, _, _ :: _, [], _, _, he, _ => absurd he (by simp)
  | 0, _, _ :: _, _ :: _, _, hl, _, _ => absurd hl (by simp)

/-- The simple case: the second swapped component has no self-crossing. -/
theorem termSum_simple {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card = n)
    (hP : s.M.Planar) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
    (hb : s.Valid (l₁ ++ d :: e :: l₂)) (hd : s.Desc (l₁ ++ d :: e :: l₂))
    (hC : ∀ x, ¬ (s.next.SameCycle e (s.underIn x) ∧ s.next.SameCycle e (s.overIn x))) :
    let Y := revList s (l₁ ++ d :: e :: l₂) (l₁ ++ e :: d :: l₂)
    termSum P Y.length s Y = 0 := by
  intro Y
  have hn : Y.Nodup := revList_nodup _ _ _
  have hS : ∀ j, (((Y.map s.sign).take j).map fun e : ℤˣ => (e : ℤ)).sum =
      ((Y.take j).map fun x => (s.sign x : ℤ)).sum := by
    intro j
    rw [← List.map_take, List.map_map]
    rfl
  rw [termSum_eq_tel P (((P.a ^ s.sw : Rˣ) : R) * P.δ ^ (s.ncomp - 2)) Y.length s Y
    (Y.map s.sign) 0 le_rfl (List.length_map _) ?_, tel_zero, mul_zero]
  · rw [List.map_map]
    exact sum_revList s hP l₁ d e l₂ hb hd
  intro i hi hε
  refine ⟨by rw [List.getElem_map]; exact sign_swList i s Y hn hi, ?_⟩
  obtain ⟨β, hβ, hβd⟩ := desc_term s l₁ d e l₂ hb hd hC i hi
  have hx := not_self_of_bad_swap s l₁ d e l₂ hb hd _
    ((mem_revList _ _ _ _).1 (List.getElem_mem hi))
  have hnS := (self_swList i s Y Y[i]).not.2 hx
  have hcard : ((swList i s Y).smooth (crEquiv i s Y Y[i])).card < n := by
    have h1 : ((swList i s Y).smooth (crEquiv i s Y Y[i])).card = (swList i s Y).card - 1 :=
      LinkCode.card_smooth _ _ _
    have h2 : (swList i s Y).card = n := (card_swList i s Y).trans hs
    have h3 : 0 < (swList i s Y).card := Fintype.card_pos_iff.2 ⟨crEquiv i s Y Y[i]⟩
    omega
  have hPt := planar_smooth _ (crEquiv i s Y Y[i]) (planar_swList i s Y hP)
  have hc := ncomp_smooth _ _ hnS
  rw [ncomp_swList] at hc
  have hc' : ((swList i s Y).smooth (crEquiv i s Y Y[i])).ncomp - 1 = s.ncomp - 2 := by
    have : ((swList i s Y).smooth (crEquiv i s Y Y[i])).ncomp + 1 = s.ncomp := hc
    omega
  rw [← ih.indep _ hcard hPt β hβ, P.valueAt_desc _ _ hβd, stacked,
    sw_term s hP l₁ d e l₂ hb hd i hi, hc', hS, hS]
  set S₁ := ((Y.take i).map fun x => (s.sign x : ℤ)).sum
  set S₂ := ((Y.take (i + 1)).map fun x => (s.sign x : ℤ)).sum
  rw [show s.sw - S₁ - S₂ = s.sw + (-(0 + S₁) - (0 + S₂)) by ring, zpow_add, Units.val_mul]
  ring

/-- The descending case, from a list of the new bad crossings whose terms sum to zero. -/
theorem swap_desc_of {n : ℕ} (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t) (s : OCode)
    (hs : s.card = n) (hP : s.M.Planar) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
    (hb : s.Valid (l₁ ++ d :: e :: l₂)) (hd : s.Desc (l₁ ++ d :: e :: l₂))
    (X : List s.M.C) (hn : X.Nodup) (hX : ∀ x, x ∈ X ↔ s.Bad (l₁ ++ e :: d :: l₂) x)
    (h0 : termSum P X.length s X = 0) :
    P.valueAt s (l₁ ++ e :: d :: l₂) = P.stacked s := by
  have hD : (swList X.length s X).Desc (bswList X.length s X (l₁ ++ e :: d :: l₂)) :=
    fun x' hx => by
      obtain ⟨x, rfl⟩ := (crEquiv X.length s X).surjective x'
      have := (bad_swList X.length s X _ le_rfl hn (valid_swap s hb) x).1 hx
      rw [hX] at this
      exact iff_not_self this
  rw [valueAt_swList P hsw X.length s X _ hs hP (valid_swap s hb), h0, add_zero,
    P.valueAt_desc _ _ hD, stacked_swList P]
  intro x hx
  exact not_self_of_bad_swap s l₁ d e l₂ hb hd x ((hX x).1 hx)

end P5B

namespace U2
open P5B

theorem inc_cases (s : OCode) (d : s.Leg) (hd : s.Inc d) :
    d = s.underIn d.1 ∨ d = s.overIn d.1 := by
  obtain ⟨c, i⟩ := d
  unfold OCode.Inc at hd
  have h2 : s.o.out (c, 2) = !s.o.out (c, 0) := s.o.opp c 0
  have h3 : s.o.out (c, 3) = !s.o.out (c, 1) := s.o.opp c 1
  simp only [OCode.underIn, OCode.overIn]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    have : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    exact this i
  rcases h0 : s.o.out (c, 0) <;> rcases h1 : s.o.out (c, 1) <;>
    simp only [h0, h1, Bool.not_false, Bool.not_true] at h2 h3 <;>
    rcases hi with rfl | rfl | rfl | rfl <;> simp_all

theorem inc_pow (s : OCode) (k : ℕ) (d : s.Leg) : s.Inc ((s.next ^ k) d) ↔ s.Inc d := by
  unfold OCode.Inc
  rw [P3.out_pow]

theorem periodic (s : OCode) (x : s.Leg) : 0 < Function.minimalPeriod s.next x := by
  refine Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos s.next) ?_
  show s.next^[orderOf s.next] x = x
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

theorem pow_period (s : OCode) (x : s.Leg) :
    (s.next ^ Function.minimalPeriod s.next x) x = x := by
  rw [Equiv.Perm.coe_pow]
  exact Function.iterate_minimalPeriod

theorem pow_inj (s : OCode) (x : s.Leg) {i j : ℕ} (hi : i < Function.minimalPeriod s.next x)
    (hj : j < Function.minimalPeriod s.next x) (h : (s.next ^ i) x = (s.next ^ j) x) :
    i = j := by
  rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow] at h
  exact Function.iterate_injOn_Iio_minimalPeriod hi hj h

theorem exists_lt_period (s : OCode) (x y : s.Leg) (h : s.next.SameCycle x y) :
    ∃ k < Function.minimalPeriod s.next x, (s.next ^ k) x = y := by
  obtain ⟨i, -, hi⟩ := h.exists_pow_eq'
  refine ⟨i % Function.minimalPeriod s.next x, Nat.mod_lt _ (periodic s x), ?_⟩
  rw [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hi]

theorem period_le (s : OCode) (x : s.Leg) :
    Function.minimalPeriod s.next x < 4 * s.card + 1 := by
  have hN : Fintype.card s.Leg < 4 * s.card + 1 := by
    rw [Fintype.card_prod, ZMod.card]
    show Fintype.card s.M.C * 4 < 4 * Fintype.card s.M.C + 1
    omega
  refine lt_of_le_of_lt ?_ hN
  exact Function.minimalPeriod_le_card

theorem sc_pow (t : OCode) (x : t.Leg) (k : ℕ) : t.next.SameCycle x ((t.next ^ k) x) :=
  Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)

theorem idx_of_sameCycle (t : OCode) (b : t.Starts) (hb : t.Valid b) (i : ℕ)
    (hi : i < b.length) (x : t.Leg) (hx : t.next.SameCycle b[i] x) :
    b.findIdx (fun e => decide (t.next.SameCycle e x)) = i := by
  refine (List.findIdx_eq hi).2 ⟨decide_eq_true hx, fun j hj => decide_eq_false fun h => ?_⟩
  exact (List.pairwise_iff_getElem.1 hb.2.1) j i (by omega) hi hj (h.trans hx.symm)

theorem rank_pow (t : OCode) (b : t.Starts) (hb : t.Valid b) (i : ℕ) (hi : i < b.length)
    (k : ℕ) (hk : k < Function.minimalPeriod t.next b[i]) :
    t.rank b ((t.next ^ k) b[i]) = i * (4 * t.card + 1) + k := by
  have hN := period_le t b[i]
  unfold OCode.rank
  simp only
  rw [idx_of_sameCycle t b hb i hi _ (sc_pow t _ k), List.getD_eq_getElem _ _ hi]
  congr 1
  refine (List.findIdx_eq (by simp; omega)).2 ⟨by simp, fun j hj => ?_⟩
  simp only [List.getElem_range, decide_eq_false_iff_not]
  intro h
  exact absurd (pow_inj t _ (by omega) hk h) (by omega)

theorem rank_lb (t : OCode) (b : t.Starts) (hb : t.Valid b) (y : t.Leg) (hy : t.Inc y)
    (i₀ : ℕ) (h : ∀ i (hi : i < b.length), t.next.SameCycle b[i] y → i₀ ≤ i) :
    i₀ * (4 * t.card + 1) ≤ t.rank b y := by
  obtain ⟨i, hi, k, hk, hr, he⟩ := rank_spec t b hb y hy
  have := h i hi (he ▸ sc_pow t _ k)
  rw [hr]
  exact le_trans (Nat.mul_le_mul_right _ this) (Nat.le_add_right _ _)

theorem rank_ub (t : OCode) (b : t.Starts) (hb : t.Valid b) (y : t.Leg) (hy : t.Inc y)
    (i₀ : ℕ) (h : ∀ i (hi : i < b.length), t.next.SameCycle b[i] y → i < i₀) :
    t.rank b y < i₀ * (4 * t.card + 1) := by
  obtain ⟨i, hi, k, hk, hr, he⟩ := rank_spec t b hb y hy
  have := h i hi (he ▸ sc_pow t _ k)
  rw [hr]
  have : (i + 1) * (4 * t.card + 1) ≤ i₀ * (4 * t.card + 1) := Nat.mul_le_mul_right _ this
  rw [Nat.add_mul, one_mul] at this
  omega

theorem mem_cross (t : OCode) (A : t.Arc) (c : t.M.C) :
    c ∈ A.cross ↔ ∃ k < A.len, ((t.next ^ k) A.start).1 = c := by
  simp [OCode.Arc.cross, OCode.Arc.passes, OCode.Arc.pass]

/-- An arc at the start of the first component, meeting no bad crossing, is a top arc. -/
theorem top_of_first (t : OCode) (e : t.Leg) (l : t.Starts) (hb : t.Valid (e :: l)) (m : ℕ)
    (hm : m ≤ Function.minimalPeriod t.next e)
    (hbad : ∀ c ∈ (⟨e, m⟩ : t.Arc).cross, ¬ t.Bad (e :: l) c) :
    (⟨e, m⟩ : t.Arc).IsTop := by
  have hN := period_le t e
  have hr : ∀ k < Function.minimalPeriod t.next e,
      t.rank (e :: l) ((t.next ^ k) e) = k := fun k hk => by
    have := rank_pow t (e :: l) hb 0 (by simp) k hk
    simpa using this
  refine ⟨⟨hb.1 e (by simp), fun i hi j hj h =>
    pow_inj t e (lt_of_lt_of_le hi hm) (lt_of_lt_of_le hj hm) h⟩, fun c hc => ?_⟩
  obtain ⟨k, hk, hkc⟩ := (mem_cross t _ c).1 hc
  have hnb := hbad c hc
  unfold OCode.Bad at hnb
  have hinc : t.Inc ((t.next ^ k) e) := (inc_pow t k e).2 (hb.1 e (by simp))
  simp only at hk
  rcases inc_cases t _ hinc with hu | ho
  · rw [hkc] at hu
    by_cases hsc : t.next.SameCycle e (t.overIn c)
    · obtain ⟨q, hq, hqe⟩ := exists_lt_period t _ _ hsc
      rw [← hu, hr k (by omega), ← hqe, hr q hq] at hnb
      have hqk : q ≠ k := fun h => overIn_ne_underIn t c (by rw [← hqe, ← hu, h])
      refine ⟨q, (show q < m by omega), hqe, fun j (hj : j < m) hju => ?_⟩
      have : j = k := pow_inj t e (by omega) (by omega) (hju.trans hu.symm)
      omega
    · have h1 := rank_lb t (e :: l) hb _ (inc_overIn t c) 1 fun i hi hs => by
        rcases i with _ | i
        · exact absurd hs hsc
        · omega
      rw [← hu, hr k (by omega)] at hnb
      omega
  · rw [hkc] at ho
    refine ⟨k, hk, ho, fun j (hj : j < m) hju => ?_⟩
    change (t.next ^ j) e = _ at hju
    rw [← ho, hr k (by omega), ← hju, hr j (by omega)] at hnb
    have : j ≠ k := fun h => overIn_ne_underIn t c (by rw [← ho, ← hju, h])
    omega

/-- An arc at the end of the last component, meeting no bad crossing, is a bottom arc. -/
theorem bot_of_last (t : OCode) (l : t.Starts) (e : t.Leg) (hb : t.Valid (l ++ [e])) (m : ℕ)
    (hm : m ≤ Function.minimalPeriod t.next e)
    (hbad : ∀ c ∈ (⟨(t.next ^ (Function.minimalPeriod t.next e - m)) e, m⟩ : t.Arc).cross,
      ¬ t.Bad (l ++ [e]) c) :
    (⟨(t.next ^ (Function.minimalPeriod t.next e - m)) e, m⟩ : t.Arc).IsBottom := by
  set p := Function.minimalPeriod t.next e with hp
  have hN := period_le t e
  have hL : l.length < (l ++ [e]).length := by simp
  have hbL : (l ++ [e])[l.length] = e := by simp
  have hr : ∀ k < p, t.rank (l ++ [e]) ((t.next ^ k) e) =
      l.length * (4 * t.card + 1) + k := fun k hk => by
    have := rank_pow t (l ++ [e]) hb l.length hL k (by rw [hbL]; exact hk)
    rwa [hbL] at this
  have hpa : ∀ j, (t.next ^ j) ((t.next ^ (p - m)) e) = (t.next ^ (j + (p - m))) e := by
    intro j; rw [pow_add, Equiv.Perm.mul_apply]
  refine ⟨⟨(inc_pow t _ e).2 (hb.1 e (by simp)), fun i hi j hj h => ?_⟩, fun c hc => ?_⟩
  · simp only [OCode.Arc.pass, hpa] at h hi hj
    have := pow_inj t e (by omega) (by omega) h
    omega
  obtain ⟨k, hk, hkc⟩ := (mem_cross t _ c).1 hc
  have hnb := hbad c hc
  unfold OCode.Bad at hnb
  simp only at hk hkc
  rw [hpa] at hkc
  have hinc : t.Inc ((t.next ^ (k + (p - m))) e) := (inc_pow t _ e).2 (hb.1 e (by simp))
  simp only [OCode.Arc.pass, hpa]
  rcases inc_cases t _ hinc with hu | ho
  · rw [hkc] at hu
    refine ⟨k, hk, hu, fun i hi hio => ?_⟩
    rw [← hu, hr _ (by omega), ← hio, hr _ (by omega)] at hnb
    have : i ≠ k := fun h => overIn_ne_underIn t c (by rw [← hio, ← hu, h])
    omega
  · rw [hkc] at ho
    by_cases hsc : t.next.SameCycle e (t.underIn c)
    · obtain ⟨q, hq, hqe⟩ := exists_lt_period t _ _ hsc
      rw [← ho, hr _ (by omega), ← hqe, hr q hq] at hnb
      have hqk : q ≠ k + (p - m) := fun h => overIn_ne_underIn t c (by rw [← hqe, ← ho, h])
      refine ⟨q - (p - m), by omega, ?_, fun i hi hio => ?_⟩
      · rw [← hqe]; congr 2; omega
      · have : i = k := by
          have := pow_inj t e (by omega) (by omega) (hio.trans ho.symm)
          omega
        omega
    · have h1 := rank_ub t (l ++ [e]) hb _ (inc_underIn t c) l.length fun i hi hs => by
        rcases Nat.lt_or_ge i l.length with h | h
        · exact h
        · have : i = l.length := by simp at hi; omega
          subst this
          rw [hbL] at hs
          exact absurd hs hsc
      rw [← ho, hr _ (by omega)] at hnb
      omega

/-- The number of strand cycles is the length of any valid base. -/
theorem ncycles_valid (t : OCode) (b : t.Starts) (hb : t.Valid b) : t.ncycles = b.length := by
  unfold OCode.ncycles
  set F : t.Leg → Finset t.Leg := fun d => Finset.univ.filter fun e => t.next.SameCycle d e
  have hF : ∀ d d', t.next.SameCycle d d' → F d = F d' := fun d d' h => by
    ext x; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
  have himg : (Finset.univ.filter t.Inc).image F = (b.map F).toFinset := by
    ext S
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨e, he, hed⟩ := hb.2.2 d hd
      exact ⟨e, he, hF e d hed⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, hb.1 e he, rfl⟩
  rw [himg, List.toFinset_card_of_nodup, List.length_map]
  refine List.Nodup.map_on (fun x hx y hy hxy => ?_) ?_
  · by_contra hne
    have hy' : y ∈ F x := by
      rw [hxy]; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Equiv.Perm.SameCycle.refl _ _
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hy'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rcases lt_trichotomy i j with h | h | h
    · exact (List.pairwise_iff_getElem.1 hb.2.1) i j hi hj h hy'
    · exact hne (by subst h; rfl)
    · exact (List.pairwise_iff_getElem.1 hb.2.1) j i hj hi h hy'.symm
  · exact hb.2.1.imp fun {a c} h (heq : a = c) => h (heq ▸ Equiv.Perm.SameCycle.refl _ _)

/-- A leg of an erasure as a leg of the code. -/
def emb (s : OCode) (S : Finset s.M.C) (d : (s.erase S).Leg) : s.Leg := (d.1.1, d.2)

theorem emb_inj (s : OCode) (S : Finset s.M.C) : Function.Injective (emb s S) := by
  rintro ⟨⟨x, hx⟩, i⟩ ⟨⟨y, hy⟩, j⟩ h
  simp only [emb, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem walk_erase (s : OCode) (S : Finset s.M.C) (x : s.Leg) (hx : x.1 ∉ S) :
    ∀ k, (∀ j < k, ((((s.M.walk S fun d => (d.1, d.2 + 2)) ^ (j + 1)) (x.1, x.2 + 2)).1 ∈ S)) →
      ((s.M.walk S fun d => (d.1, d.2 + 2)) ^ (k + 1)) (x.1, x.2 + 2) = (s.next ^ (k + 1)) x
  | 0, _ => by
    rw [pow_one, pow_one, LinkCode.walk_apply, LinkCode.effConn_of_not_mem _ _ _ (x.1, x.2 + 2)
      hx]
    rfl
  | k + 1, h => by
    rw [pow_succ', Equiv.Perm.mul_apply, walk_erase s S x hx k fun j hj => h j (by omega),
      LinkCode.walk_apply, LinkCode.effConn_of_mem _ _ _ (LinkCode.connOK_erase _ _)]
    · rw [pow_succ' s.next (k + 1), Equiv.Perm.mul_apply]
      rfl
    · have := h k (by omega)
      rwa [walk_erase s S x hx k fun j hj => h j (by omega)] at this

/-- The strand successor of an erasure is the first return of the strand successor. -/
theorem next_erase (s : OCode) (S : Finset s.M.C) (d : (s.erase S).Leg) :
    ∃ n, emb s S ((s.erase S).next d) = (s.next ^ (n + 1)) (emb s S d) ∧
      ∀ j < n, ((s.next ^ (j + 1)) (emb s S d)).1 ∈ S := by
  obtain ⟨n, hn, hk⟩ := (LinkCode.spliceα_eq_iff s.M S (fun d => (d.1, d.2 + 2))
    (d.1, d.2 + 2) _).1 rfl
  have hk' : ∀ j < n, ((s.next ^ (j + 1)) (emb s S d)).1 ∈ S := by
    intro j hj
    rw [← walk_erase s S (emb s S d) d.1.2 j fun i hi => hk i (by omega)]
    exact hk j hj
  exact ⟨n, hn.symm.trans (walk_erase s S (emb s S d) d.1.2 n fun i hi => hk i hi), hk'⟩

theorem sameCycle_erase (s : OCode) (S : Finset s.M.C) (d d' : (s.erase S).Leg) :
    (s.erase S).next.SameCycle d d' ↔ s.next.SameCycle (emb s S d) (emb s S d') := by
  constructor
  · intro h
    obtain ⟨k, -, rfl⟩ := h.exists_pow_eq'
    clear h
    induction k with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ k ih =>
      obtain ⟨n, hn, -⟩ := next_erase s S (((s.erase S).next ^ k) d)
      rw [pow_succ', Equiv.Perm.mul_apply, hn]
      exact ih.trans (sc_pow s _ _)
  · intro h
    obtain ⟨k, -, hk⟩ := h.exists_pow_eq'
    clear h
    induction k using Nat.strong_induction_on generalizing d with
    | _ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [emb_inj s S hk]
      · obtain ⟨n, hn, hS⟩ := next_erase s S d
        have hnk : n + 1 ≤ k := by
          by_contra hlt
          have := hS (k - 1) (by omega)
          rw [Nat.sub_add_cancel hk0, hk] at this
          exact d'.1.2 this
        have h2 : (s.next ^ (k - (n + 1))) (emb s S ((s.erase S).next d)) = emb s S d' := by
          rw [hn, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hnk, hk]
        exact (Equiv.Perm.SameCycle.refl _ _).apply_right.trans
          (ih _ (by omega) _ h2)

theorem emb_underIn (s : OCode) (S : Finset s.M.C) (x : (s.erase S).M.C) :
    emb s S ((s.erase S).underIn x) = s.underIn x.1 := by
  have h : (s.erase S).o.out (x, 0) = s.o.out (x.1, 0) := rfl
  unfold OCode.underIn
  rw [h]
  split_ifs <;> rfl

theorem emb_overIn (s : OCode) (S : Finset s.M.C) (x : (s.erase S).M.C) :
    emb s S ((s.erase S).overIn x) = s.overIn x.1 := by
  have h : (s.erase S).o.out (x, 1) = s.o.out (x.1, 1) := rfl
  unfold OCode.overIn
  rw [h]
  split_ifs <;> rfl

/-- Erasure keeps self-crossings. -/
theorem self_erase (s : OCode) (S : Finset s.M.C) (x : (s.erase S).M.C) :
    (s.erase S).Self x ↔ s.Self x.1 := by
  unfold OCode.Self
  rw [sameCycle_erase, emb_underIn, emb_overIn]

/-- Below the level, switching non-self crossings between two codes with descending bases adds
no terms. -/
theorem termSum_zero_lt {n : ℕ} (ih : P.IH n) (t : OCode) (ht : t.card < n) (hP : t.M.Planar)
    (X : List t.M.C) (hS : ∀ x ∈ X, ¬ t.Self x) (β : t.Starts) (hβ : t.Valid β)
    (hd : t.Desc β) (β₂ : (swList X.length t X).Starts) (hβ₂ : (swList X.length t X).Valid β₂)
    (hd₂ : (swList X.length t X).Desc β₂) : termSum P X.length t X = 0 := by
  have hsw : ∀ t' : OCode, t'.card = t.card → P.SwitchAt t' := fun t' h => ih.switch t' (h ▸ ht)
  have h1 := valueAt_swList P hsw X.length t X β rfl hP hβ
  have hc : (swList X.length t X).card < n := (card_swList _ _ _).trans_lt ht
  rw [P.valueAt_desc t β hd, ih.indep _ hc (planar_swList _ _ _ hP) _ (valid_bswList _ _ _ _ hβ),
    ← ih.indep _ hc (planar_swList _ _ _ hP) _ hβ₂, P.valueAt_desc _ _ hd₂,
    stacked_swList P _ _ _ hS] at h1
  linear_combination -h1

/-- The terms of a list of switches avoiding a top or bottom arc vanish, when the code has a
base whose bad crossings lie on the arc, before and after the switches. -/
theorem erase_step {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card ≤ n) (hP : s.M.Planar)
    (B : s.Arc) (hB : B.IsTop ∨ B.IsBottom) (hlen : 0 < B.len)
    (hE : (s.erase B.cross).M.Planar) (X : List s.M.C) (hX : X.Nodup)
    (hXB : ∀ x ∈ X, x ∉ B.cross) (hS : ∀ x ∈ X, ¬ s.Self x) (hk : B.Closed ∨ s.ncycles = 2)
    (β₀ : s.Starts) (h₀ : s.Valid β₀) (hb₀ : ∀ x, s.Bad β₀ x → x ∈ B.cross)
    (β₁ : s.Starts) (h₁ : s.Valid β₁)
    (hb₁ : ∀ x, (swList X.length s X).Bad (bswList X.length s X β₁) (crEquiv X.length s X x) →
      x ∈ B.cross) :
    termSum P X.length s X = 0 := by
  obtain ⟨X', rfl⟩ : ∃ X' : List {c // c ∉ B.cross}, X'.map Subtype.val = X :=
    ⟨X.pmap Subtype.mk hXB, by rw [List.map_pmap]; simp [List.pmap_eq_map]⟩
  have hX' : X'.Nodup := hX.of_map _
  obtain ⟨k, hk'⟩ := termSum_erase P ih s hs hP B hB hlen hE X' hX'
    (hk.imp id fun h => ⟨h, fun x hx => hS x.1 (List.mem_map_of_mem hx)⟩)
  rw [List.length_map, hk']
  have hpos : 0 < B.cross.card := Finset.card_pos.2 ⟨_, (mem_cross s B _).2 ⟨0, hlen, rfl⟩⟩
  have hcard : (s.erase B.cross).card < n := by
    have h1 : (s.erase B.cross).card = s.card - B.cross.card := LinkCode.card_erase _ _
    have h2 : B.cross.card ≤ s.card := Finset.card_le_univ _
    omega
  obtain ⟨γ₀, hγ₀, hd₀⟩ := erase_swList_bad s B.cross [] β₀ h₀
  obtain ⟨γ₁, hγ₁, hd₁⟩ := erase_swList_bad s B.cross X' β₁ h₁
  have hz : termSum P X'.length (s.erase B.cross) X' = 0 :=
    termSum_zero_lt P ih (s.erase B.cross) hcard hE X'
      (fun x hx => (self_erase s B.cross x).not.2 (hS x.1 (List.mem_map_of_mem hx)))
      γ₀ hγ₀ (fun x hx => x.2 (hb₀ x.1 ((hd₀ x).1 hx))) γ₁ hγ₁ (fun x' hx => ?_)
  · rw [hz, mul_zero]
  obtain ⟨x, rfl⟩ := (crEquiv X'.length (s.erase B.cross) X').surjective x'
  rw [List.length_map] at hb₁
  exact x.2 (hb₁ x.1 ((hd₁ x).1 hx))

/-- Legs of `s` as legs of `swList k s xs`. -/
def legMap : (k : ℕ) → (s : OCode) → (xs : List s.M.C) → s.Leg → (swList k s xs).Leg
  | k + 1, s, x :: xs, d => legMap k (s.switch x) xs (s.M.turn x 1 d)
  | 0, _, _, d => d
  | _ + 1, _, [], d => d

theorem bswList_eq : ∀ k (s : OCode) (xs : List s.M.C) (β : s.Starts),
    bswList k s xs β = β.map (legMap k s xs)
  | k + 1, s, x :: xs, β => by
    change bswList k (s.switch x) xs (s.bswitch β x) = _
    exact (bswList_eq k (s.switch x) xs _).trans (by rw [bswitch]; exact List.map_map ..)
  | 0, _, _, β => (List.map_id β).symm
  | _ + 1, _, [], β => (List.map_id β).symm

theorem legMap_fst : ∀ k (s : OCode) (xs : List s.M.C) (d : s.Leg),
    (legMap k s xs d).1 = crEquiv k s xs d.1
  | k + 1, s, x :: xs, d => by
    change (legMap k (s.switch x) xs (s.M.turn x 1 d)).1 = crEquiv k (s.switch x) xs d.1
    refine (legMap_fst k (s.switch x) xs _).trans (congrArg _ ?_)
    rw [LinkCode.turn_eq]
  | 0, _, _, _ => rfl
  | _ + 1, _, [], _ => rfl

theorem legMap_pow : ∀ k (s : OCode) (xs : List s.M.C) (j : ℕ) (d : s.Leg),
    ((swList k s xs).next ^ j) (legMap k s xs d) = legMap k s xs ((s.next ^ j) d)
  | k + 1, s, x :: xs, j, d => by
    change ((swList k (s.switch x) xs).next ^ j) (legMap k (s.switch x) xs (σ s x d)) =
      legMap k (s.switch x) xs (σ s x ((s.next ^ j) d))
    exact (legMap_pow k (s.switch x) xs j _).trans (congrArg _ (pow_nextSw s x j d))
  | 0, _, _, _, _ => rfl
  | _ + 1, _, [], _, _ => rfl

theorem legMap_inj : ∀ k (s : OCode) (xs : List s.M.C), Function.Injective (legMap k s xs)
  | k + 1, s, x :: xs => fun _ _ h => (σ s x).injective (legMap_inj k (s.switch x) xs h)
  | 0, _, _ => fun _ _ h => h
  | _ + 1, _, [] => fun _ _ h => h

/-- The terms of a concatenated list of switches. -/
theorem termSum_append : ∀ (s : OCode) (X₁ X₂ : List s.M.C),
    termSum P (X₁ ++ X₂).length s (X₁ ++ X₂) = termSum P X₁.length s X₁ +
      termSum P X₂.length (swList X₁.length s X₁) (X₂.map (crEquiv X₁.length s X₁))
  | s, [], X₂ => by
    change _ = 0 + termSum P X₂.length s (X₂.map (Equiv.refl _))
    rw [zero_add]
    simp
  | s, x :: X₁, X₂ => by
    change (s.sign x : ℤ) * P.z * P.value (s.smooth x) +
        termSum P (X₁ ++ X₂).length (s.switch x) (X₁ ++ X₂) =
      ((s.sign x : ℤ) * P.z * P.value (s.smooth x) + termSum P X₁.length (s.switch x) X₁) +
        termSum P X₂.length (swList X₁.length (s.switch x) X₁)
          (X₂.map (crEquiv X₁.length (s.switch x) X₁))
    rw [add_assoc]
    exact congrArg (fun y => _ + y) (termSum_append (s.switch x) X₁ X₂)
termination_by _ X₁ => X₁.length
decreasing_by
  all_goals simp_wf
  all_goals exact Nat.le_refl _

theorem valid_set (s : OCode) (b : s.Starts) (hb : s.Valid b) (j : ℕ) (h : j < b.length) :
    s.Valid (b.set j (s.next b[j])) := by
  have hsc : ∀ x, s.next.SameCycle x (s.next x) := fun x =>
    (Equiv.Perm.SameCycle.refl _ _).apply_right
  refine ⟨fun d hd => ?_, ?_, fun d hd => ?_⟩
  · rcases List.mem_or_eq_of_mem_set hd with hd | rfl
    · exact hb.1 d hd
    · exact (inc_pow s 1 _).2 (hb.1 _ (List.getElem_mem h))
  · refine List.pairwise_iff_getElem.2 fun i i' hi hi' hii => ?_
    simp only [List.length_set] at hi hi'
    have key : ∀ i (hi : i < b.length), s.next.SameCycle
        ((b.set j (s.next b[j]))[i]'(by simpa)) b[i] := fun i hi => by
      rw [List.getElem_set]
      split_ifs with hij
      · subst hij; exact (hsc _).symm
      · exact Equiv.Perm.SameCycle.refl _ _
    intro hs
    exact (List.pairwise_iff_getElem.1 hb.2.1) i i' hi hi' hii
      (((key i hi).symm.trans hs).trans (key i' hi'))
  · obtain ⟨e, he, hed⟩ := hb.2.2 d hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    refine ⟨(b.set j (s.next b[j]))[i]'(by simpa), List.getElem_mem _, ?_⟩
    rw [List.getElem_set]
    split_ifs with hij
    · subst hij; exact (hsc _).symm.trans hed
    · exact hed

/-- Iterated start moves. -/
theorem valueAt_move_pow {n : ℕ} (hmv : ∀ t : OCode, t.card = n → P.MoveAt t) (s : OCode)
    (hs : s.card = n) (hP : s.M.Planar) (j : ℕ) :
    ∀ (k : ℕ) (b : s.Starts) (_ : s.Valid b) (h : j < b.length),
      P.valueAt s b = P.valueAt s (b.set j ((s.next ^ k) b[j]))
  | 0, b, _, h => by simp
  | k + 1, b, hb, h => by
    rw [hmv s hs hP b hb j h, valueAt_move_pow hmv s hs hP j k _ (valid_set s b hb j h)
      (by simpa using h)]
    simp [pow_succ, Equiv.Perm.mul_apply]

theorem underIn_fst (s : OCode) (c : s.M.C) : (s.underIn c).1 = c := by
  unfold OCode.underIn; split_ifs <;> rfl

theorem overIn_fst (s : OCode) (c : s.M.C) : (s.overIn c).1 = c := by
  unfold OCode.overIn; split_ifs <;> rfl

theorem not_mem_cross (s : OCode) (B : s.Arc) (hinc : s.Inc B.start) (g : s.Leg)
    (hg : s.next.SameCycle g B.start) (x : s.M.C) (hu : ¬ s.next.SameCycle g (s.underIn x))
    (ho : ¬ s.next.SameCycle g (s.overIn x)) : x ∉ B.cross := by
  intro hc
  obtain ⟨k, -, hkc⟩ := (mem_cross s B x).1 hc
  have hsc := hg.trans (sc_pow s B.start k)
  rcases inc_cases s _ ((inc_pow s k _).2 hinc) with h | h
  · rw [hkc] at h; exact hu (h ▸ hsc)
  · rw [hkc] at h; exact ho (h ▸ hsc)

theorem bad_revList_swList (s : OCode) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
    (hb : s.Valid (l₁ ++ d :: e :: l₂)) (x : s.M.C) :
    let Y := revList s (l₁ ++ d :: e :: l₂) (l₁ ++ e :: d :: l₂)
    ¬ (swList Y.length s Y).Bad (bswList Y.length s Y (l₁ ++ e :: d :: l₂))
      (crEquiv Y.length s Y x) := by
  intro Y h
  have := (bad_swList Y.length s Y _ le_rfl (revList_nodup _ _ _) (valid_swap s hb) x).1 h
  rw [mem_revList] at this
  exact iff_not_self this

/-- Case of a component before the swapped pair: it is a closed top arc. -/
theorem termSum_first {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card = n) (hP : s.M.Planar)
    (u : s.Leg) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
    (hb : s.Valid ((u :: l₁) ++ d :: e :: l₂)) (hd : s.Desc ((u :: l₁) ++ d :: e :: l₂)) :
    let Y := revList s ((u :: l₁) ++ d :: e :: l₂) ((u :: l₁) ++ e :: d :: l₂)
    termSum P Y.length s Y = 0 := by
  intro Y
  have hb' : s.Valid (u :: (l₁ ++ d :: e :: l₂)) := hb
  have hT := top_of_first s u (l₁ ++ d :: e :: l₂) hb' _ le_rfl (fun c _ => hd c)
  have hcl : (⟨u, Function.minimalPeriod s.next u⟩ : s.Arc).Closed := pow_period s u
  have hR := (List.pairwise_cons.1 hb'.2.1).1
  have hud : ¬ s.next.SameCycle u d := hR d (by simp)
  have hue : ¬ s.next.SameCycle u e := hR e (by simp)
  refine erase_step P ih s hs.le hP _ (Or.inl hT) (periodic s u)
    (P3.planar_erase_closed _ hP hcl) Y (revList_nodup _ _ _) (fun x hx => ?_)
    (fun x hx => not_self_of_bad_swap s (u :: l₁) d e l₂ hb hd x ((mem_revList _ _ _ _).1 hx))
    (Or.inl hcl) _ hb (fun x hx => absurd hx (hd x)) _ (valid_swap s hb)
    (fun x hx => absurd hx (bad_revList_swList s (u :: l₁) d e l₂ hb x))
  obtain ⟨h1, h2⟩ := (bad_swap_iff s _ d e l₂ hb hd x).1 ((mem_revList _ _ _ _).1 hx)
  exact not_mem_cross s _ (hb.1 u (by simp)) u (Equiv.Perm.SameCycle.refl _ _) x
    (fun h => hue (h.trans h2.symm)) (fun h => hud (h.trans h1.symm))

/-- Case of a component after the swapped pair: the last one is a closed bottom arc. -/
theorem termSum_last {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card = n) (hP : s.M.Planar)
    (d e : s.Leg) (l₂ : s.Starts) (v : s.Leg)
    (hb : s.Valid ([] ++ d :: e :: (l₂ ++ [v]))) (hd : s.Desc ([] ++ d :: e :: (l₂ ++ [v]))) :
    let Y := revList s ([] ++ d :: e :: (l₂ ++ [v])) ([] ++ e :: d :: (l₂ ++ [v]))
    termSum P Y.length s Y = 0 := by
  intro Y
  have hb' : s.Valid ((d :: e :: l₂) ++ [v]) := hb
  set p := Function.minimalPeriod s.next v
  have hB := bot_of_last s (d :: e :: l₂) v hb' p le_rfl (fun c _ => hd c)
  have hcl : (⟨(s.next ^ (p - p)) v, p⟩ : s.Arc).Closed := by
    show (s.next ^ p) ((s.next ^ (p - p)) v) = (s.next ^ (p - p)) v
    rw [Nat.sub_self, pow_zero, Equiv.Perm.one_apply]
    exact pow_period s v
  have hR := (List.pairwise_append.1 hb'.2.1).2.2
  have hvd : ¬ s.next.SameCycle v d := fun h => hR d (by simp) v (by simp) h.symm
  have hve : ¬ s.next.SameCycle v e := fun h => hR e (by simp) v (by simp) h.symm
  refine erase_step P ih s hs.le hP _ (Or.inr hB) (periodic s v)
    (P3.planar_erase_closed _ hP hcl) Y (revList_nodup _ _ _) (fun x hx => ?_)
    (fun x hx => not_self_of_bad_swap s [] d e _ hb hd x ((mem_revList _ _ _ _).1 hx))
    (Or.inl hcl) _ hb (fun x hx => absurd hx (hd x)) _ (valid_swap s hb)
    (fun x hx => absurd hx (bad_revList_swList s [] d e _ hb x))
  obtain ⟨h1, h2⟩ := (bad_swap_iff s [] d e _ hb hd x).1 ((mem_revList _ _ _ _).1 hx)
  exact not_mem_cross s _ ((inc_pow s _ v).2 (hb.1 v (by simp))) v (sc_pow s v _) x
    (fun h => hve (h.trans h2.symm)) (fun h => hvd (h.trans h1.symm))

/-- Two components, the second starting at the over pass of a self-crossing `w`: the swap
terms vanish in two arc stages (bottom lobe after `w`, then top lobe from `w`). -/
theorem swap_two {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (s : OCode) (hs : s.card = n) (hP : s.M.Planar) (d : s.Leg) (w : s.M.C)
    (hwu : s.next.SameCycle (s.overIn w) (s.underIn w))
    (hb : s.Valid [d, s.overIn w]) (hd : s.Desc [d, s.overIn w]) :
    P.valueAt s [s.overIn w, d] = P.stacked s := by
  set w₁ := s.overIn w with hw₁
  set p := Function.minimalPeriod s.next w₁ with hp
  have hpp : (s.next ^ p) w₁ = w₁ := pow_period s w₁
  obtain ⟨m, hmp, hmw⟩ := exists_lt_period s w₁ (s.underIn w) hwu
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      exact absurd (by simpa using hmw) (overIn_ne_underIn s w)
    · exact h
  have hb0 : s.Valid ([] ++ d :: w₁ :: []) := hb
  have hd0 : s.Desc ([] ++ d :: w₁ :: []) := hd
  have hdw : ¬ s.next.SameCycle d w₁ := not_sameCycle_de s hb0
  set B₂ : s.Arc := ⟨w₁, m⟩ with hB₂
  set B₁ : s.Arc := ⟨(s.next ^ (p - (p - m))) w₁, p - m⟩ with hB₁
  set Y := revList s ([] ++ d :: w₁ :: []) ([] ++ w₁ :: d :: []) with hY
  have hYm : ∀ x, x ∈ Y ↔ s.next.SameCycle d (s.overIn x) ∧
      s.next.SameCycle w₁ (s.underIn x) :=
    fun x => (mem_revList _ _ _ x).trans (bad_swap_iff s [] d w₁ [] hb0 hd0 x)
  have hpm : p - (p - m) = m := by omega
  have hs1 : (s.next ^ (p - (p - m))) w₁ = s.underIn w := by rw [hpm, hmw]
  have hunder : ∀ x ∈ Y, ∀ k, ((s.next ^ k) w₁).1 = x → (s.next ^ k) w₁ = s.underIn x := by
    intro x hx k hk
    rcases inc_cases s _ ((inc_pow s k w₁).2 (inc_overIn s w)) with h | h
    · rw [hk] at h; exact h
    · rw [hk] at h
      exact absurd (((hYm x).1 hx).1.trans (h ▸ sc_pow s w₁ k).symm) hdw
  have hB₂m : ∀ x ∈ Y, x ∈ B₂.cross ↔ ∃ j < m, (s.next ^ j) w₁ = s.underIn x := by
    intro x hx
    rw [mem_cross]
    constructor
    · rintro ⟨k, hk, hkx⟩; exact ⟨k, hk, hunder x hx k hkx⟩
    · rintro ⟨j, hj, hjx⟩
      exact ⟨j, hj, by show ((s.next ^ j) w₁).1 = x; rw [hjx, underIn_fst]⟩
  have hpos : ∀ j, (s.next ^ j) ((s.next ^ (p - (p - m))) w₁) = (s.next ^ (j + m)) w₁ := by
    intro j; rw [hpm, pow_add, Equiv.Perm.mul_apply]
  have hB₁m : ∀ x ∈ Y, x ∉ B₂.cross → x ∈ B₁.cross := by
    intro x hx hn
    obtain ⟨j, hj, hjx⟩ := exists_lt_period s w₁ _ ((hYm x).1 hx).2
    have hjm : m ≤ j := by
      by_contra h
      exact hn ((hB₂m x hx).2 ⟨j, by omega, hjx⟩)
    rw [mem_cross]
    refine ⟨j - m, show j - m < p - m by omega, ?_⟩
    show ((s.next ^ (j - m)) ((s.next ^ (p - (p - m))) w₁)).1 = x
    rw [hpos, Nat.sub_add_cancel hjm, hjx, underIn_fst]
  have hdisj : ∀ x ∈ Y, x ∈ B₂.cross → x ∉ B₁.cross := by
    intro x hx h2 h1
    obtain ⟨j, hj, hjx⟩ := (hB₂m x hx).1 h2
    obtain ⟨k, hk, hkx⟩ := (mem_cross s B₁ x).1 h1
    have hk2 : k < p - m := hk
    have hk' : ((s.next ^ (k + m)) w₁).1 = x := by rw [← hpos]; exact hkx
    have h3 := hunder x hx _ hk'
    have := pow_inj s w₁ (by omega) (show k + m < p by omega) (hjx.trans h3.symm)
    omega
  set X₁ := Y.filter (fun x => decide (x ∈ B₂.cross)) with hX₁
  set X₂ := Y.filter (fun x => !decide (x ∈ B₂.cross)) with hX₂
  have hperm : (X₁ ++ X₂).Perm Y := List.filter_append_perm _ _
  have hYn : Y.Nodup := revList_nodup _ _ _
  have hn₁ : X₁.Nodup := hYn.filter _
  have hn₂ : X₂.Nodup := hYn.filter _
  have hm₁ : ∀ x, x ∈ X₁ ↔ x ∈ Y ∧ x ∈ B₂.cross := fun x => by simp [hX₁]
  have hm₂ : ∀ x, x ∈ X₂ ↔ x ∈ Y ∧ x ∉ B₂.cross := fun x => by simp [hX₂]
  have hSY : ∀ x ∈ Y, ¬ s.Self x := fun x hx =>
    not_self_of_bad_swap s [] d w₁ [] hb0 hd0 x ((mem_revList _ _ _ _).1 hx)
  have hnc : s.ncycles = 2 := ncycles_valid s [d, w₁] hb
  have hbadY : ∀ x, s.Bad [w₁, d] x ↔ x ∈ Y := fun x => (mem_revList _ _ _ x).symm
  have hbot : B₁.IsBottom := bot_of_last s [d] w₁ hb (p - m) (by omega) (fun c _ => hd c)
  have hE₁ : (s.erase B₁.cross).M.Planar := by
    refine planar_erase_lobe s hP B₁ hbot.1 ?_ ?_
    · show ((s.next ^ (p - m)) ((s.next ^ (p - (p - m))) w₁)).1 =
        ((s.next ^ (p - (p - m))) w₁).1
      rw [hpos, Nat.sub_add_cancel hmp.le, hpp, hs1, underIn_fst]
      exact overIn_fst s w
    · show (s.next ^ (p - m)) ((s.next ^ (p - (p - m))) w₁) ≠ (s.next ^ (p - (p - m))) w₁
      rw [hpos, Nat.sub_add_cancel hmp.le, hpp, hs1]
      exact overIn_ne_underIn s w
  have stage1 : termSum P X₁.length s X₁ = 0 := by
    refine erase_step P ih s hs.le hP B₁ (Or.inr hbot) (show 0 < p - m by omega) hE₁ X₁ hn₁
      (fun x hx => hdisj x ((hm₁ x).1 hx).1 ((hm₁ x).1 hx).2)
      (fun x hx => hSY x ((hm₁ x).1 hx).1) (Or.inr hnc) [d, w₁] hb
      (fun x hx => absurd hx (hd x)) [w₁, d] (valid_swap s hb0) (fun x hx => ?_)
    have h := (bad_swList X₁.length s X₁ [w₁, d] le_rfl hn₁ (valid_swap s hb0) x).1 hx
    rw [hbadY] at h
    by_cases hxY : x ∈ Y
    · have hx1 : x ∉ X₁ := h.1 hxY
      exact hB₁m x hxY (fun h2 => hx1 ((hm₁ x).2 ⟨hxY, h2⟩))
    · exact absurd (h.2 (fun h1 => hxY ((hm₁ x).1 h1).1)) hxY
  set s₂ := swList X₁.length s X₁ with hs₂
  set f := legMap X₁.length s X₁ with hf
  set cr := crEquiv X₁.length s X₁ with hcr
  have hβ1 : bswList X₁.length s X₁ [w₁, d] = [f w₁, f d] := by rw [bswList_eq]; rfl
  have hβ0 : bswList X₁.length s X₁ [d, w₁] = [f d, f w₁] := by rw [bswList_eq]; rfl
  have hv1 : s₂.Valid [f w₁, f d] := hβ1 ▸ valid_bswList _ _ _ _ (valid_swap s hb0)
  have hv0 : s₂.Valid [f d, f w₁] := hβ0 ▸ valid_bswList _ _ _ _ hb
  have hbad₂ : ∀ x, s₂.Bad [f w₁, f d] (cr x) ↔ (x ∈ Y ↔ x ∉ X₁) := fun x => by
    rw [← hβ1, bad_swList X₁.length s X₁ [w₁, d] le_rfl hn₁ (valid_swap s hb0) x, hbadY]
  have hbad₀ : ∀ x, s₂.Bad [f d, f w₁] (cr x) ↔ x ∈ X₁ := fun x => by
    rw [← hβ0, bad_swList X₁.length s X₁ [d, w₁] le_rfl hn₁ hb x]
    have := hd x
    tauto
  set B₂' : s₂.Arc := ⟨f w₁, m⟩ with hB₂'
  have hcr' : ∀ k x, ((s₂.next ^ k) (f w₁)).1 = cr x ↔ ((s.next ^ k) w₁).1 = x := by
    intro k x
    rw [legMap_pow, legMap_fst]
    exact cr.injective.eq_iff
  have hcross : ∀ x, cr x ∈ B₂'.cross ↔ x ∈ B₂.cross := fun x => by
    rw [mem_cross, mem_cross]
    exact exists_congr fun k => and_congr_right fun _ => hcr' k x
  have hper : p ≤ Function.minimalPeriod s₂.next (f w₁) := by
    refine Function.IsPeriodicPt.minimalPeriod_le (periodic s₂ (f w₁)) ?_
    have h := pow_period s₂ (f w₁)
    rw [legMap_pow] at h
    have h' := legMap_inj _ _ _ h
    show s.next^[_] w₁ = w₁
    rw [← Equiv.Perm.coe_pow]
    exact h'
  have hTop : B₂'.IsTop := by
    refine top_of_first s₂ (f w₁) [f d] hv1 m (by omega) (fun c hc => ?_)
    obtain ⟨x, rfl⟩ := cr.surjective c
    rw [hbad₂]
    intro h
    have hx2 := (hcross x).1 hc
    by_cases hxY : x ∈ Y
    · exact h.1 hxY ((hm₁ x).2 ⟨hxY, hx2⟩)
    · exact hxY (h.2 (fun h1 => hxY ((hm₁ x).1 h1).1))
  have hE₂ : (s₂.erase B₂'.cross).M.Planar := by
    refine planar_erase_lobe s₂ (planar_swList _ _ _ hP) B₂' hTop.1 ?_ ?_
    · show ((s₂.next ^ m) (f w₁)).1 = (f w₁).1
      rw [legMap_pow, legMap_fst, legMap_fst, hmw, underIn_fst]
      exact congrArg _ (overIn_fst s w).symm
    · show (s₂.next ^ m) (f w₁) ≠ f w₁
      rw [legMap_pow, hmw]
      exact fun h => overIn_ne_underIn s w (legMap_inj _ _ _ h).symm
  have hmem : ∀ x, cr x ∈ X₂.map cr ↔ x ∈ X₂ := fun x =>
    ⟨fun h => by
      obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h
      rwa [cr.injective hyx] at hy, fun h => List.mem_map_of_mem h⟩
  have stage2 : termSum P (X₂.map cr).length s₂ (X₂.map cr) = 0 := by
    refine erase_step P ih s₂ (by rw [card_swList]; exact hs.le) (planar_swList _ _ _ hP) B₂'
      (Or.inl hTop) hm0 hE₂ (X₂.map cr) (hn₂.map cr.injective) (fun x' hx' => ?_)
      (fun x' hx' => ?_) (Or.inr (ncycles_valid s₂ _ hv1)) [f d, f w₁] hv0 (fun c hc => ?_)
      [f w₁, f d] hv1 (fun c hc => ?_)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
      exact (hcross x).not.2 ((hm₂ x).1 hx).2
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
      exact (self_swList _ _ _ x).not.2 (hSY x ((hm₂ x).1 hx).1)
    · obtain ⟨x, rfl⟩ := cr.surjective c
      exact (hcross x).2 ((hm₁ x).1 ((hbad₀ x).1 hc)).2
    · obtain ⟨x, rfl⟩ := cr.surjective c
      have h := (bad_swList (X₂.map cr).length s₂ (X₂.map cr) [f w₁, f d] le_rfl
        (hn₂.map cr.injective) hv1 (cr x)).1 hc
      rw [hbad₂, hmem, hm₂, hm₁] at h
      exfalso
      tauto
  refine swap_desc_of P hsw s hs hP [] d w₁ [] hb0 hd0 (X₁ ++ X₂) (hperm.nodup_iff.2 hYn)
    (fun x => hperm.mem_iff.trans (mem_revList _ _ _ x)) ?_
  rw [termSum_append, stage1, zero_add]
  rw [List.length_map] at stage2
  exact stage2

theorem valid_pair (s : OCode) (d e x : s.Leg) (hb : s.Valid [d, e])
    (hx : s.next.SameCycle e x) : s.Valid [d, x] := by
  have hde : ¬ s.next.SameCycle d e := List.pairwise_pair.1 hb.2.1
  refine ⟨fun y hy => ?_, ?_, fun y hy => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hb.1 y (by simp)
    · exact P3.inc_of_sameCycle s hx.symm (hb.1 e (by simp))
  · refine List.pairwise_pair.2 fun h => hde (h.trans hx.symm)
  · obtain ⟨z, hz, hzy⟩ := hb.2.2 y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨z, by simp, hzy⟩
    · exact ⟨x, by simp, hx.symm.trans hzy⟩

/-- Moving the start of the second of two components to the over pass of its first
self-crossing keeps a descending base descending. -/
theorem desc_move (s : OCode) (d e : s.Leg) (hb : s.Valid [d, e]) (hd : s.Desc [d, e])
    (hC : ∃ x, s.next.SameCycle e (s.underIn x) ∧ s.next.SameCycle e (s.overIn x)) :
    ∃ w, s.next.SameCycle e (s.underIn w) ∧ s.next.SameCycle e (s.overIn w) ∧
      s.Desc [d, s.overIn w] := by
  obtain ⟨w, hwT, hwmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun x => s.next.SameCycle e (s.underIn x) ∧
      s.next.SameCycle e (s.overIn x)) (fun x => s.rank [d, e] (s.overIn x))
    (by obtain ⟨x, hx⟩ := hC; exact ⟨x, by simp [hx]⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwT
  refine ⟨w, hwT.1, hwT.2, fun c hbad => ?_⟩
  obtain ⟨m, hm, hmw⟩ := exists_lt_period s e _ hwT.2
  have hb' : s.Valid [d, s.overIn w] := valid_pair s d e _ hb hwT.2
  have hper : Function.minimalPeriod s.next (s.overIn w) = Function.minimalPeriod s.next e := by
    rw [← hmw, Equiv.Perm.coe_pow]
    exact Function.minimalPeriod_apply_iterate
      (Function.minimalPeriod_pos_iff_mem_periodicPts.1 (periodic s e)) m
  have rd : ∀ x, s.Valid [d, x] → ∀ j < Function.minimalPeriod s.next d,
      s.rank [d, x] ((s.next ^ j) d) = j := fun x hv j hj => by
    simpa using rank_pow s [d, x] hv 0 (by simp) j hj
  have re : ∀ k < Function.minimalPeriod s.next e,
      s.rank [d, e] ((s.next ^ k) e) = 4 * s.card + 1 + k := fun k hk => by
    simpa using rank_pow s [d, e] hb 1 (by simp) k hk
  have rw₁ : ∀ k < Function.minimalPeriod s.next e,
      s.rank [d, s.overIn w] ((s.next ^ k) (s.overIn w)) = 4 * s.card + 1 + k := fun k hk => by
    simpa using rank_pow s [d, s.overIn w] hb' 1 (by simp) k
      (show k < Function.minimalPeriod s.next (s.overIn w) by rw [hper]; exact hk)
  have hcyc : ∀ y, s.Inc y → s.next.SameCycle d y ∨ s.next.SameCycle e y := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := hb.2.2 y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    exacts [Or.inl hzy, Or.inr hzy]
  have hlt : Function.minimalPeriod s.next d < 4 * s.card + 1 := period_le s d
  unfold OCode.Bad at hbad
  have hdc := hd c
  unfold OCode.Bad at hdc
  rcases hcyc _ (inc_overIn s c) with ho | ho
  · obtain ⟨jo, hjo, hjoe⟩ := exists_lt_period s d _ ho
    rcases hcyc _ (inc_underIn s c) with hu | hu
    · obtain ⟨ju, hju, hjue⟩ := exists_lt_period s d _ hu
      rw [← hjoe, ← hjue, rd _ hb jo hjo, rd _ hb ju hju] at hdc
      rw [← hjoe, ← hjue, rd _ hb' jo hjo, rd _ hb' ju hju] at hbad
      exact hdc hbad
    · obtain ⟨ku, hku, hkue⟩ := exists_lt_period s _ _ (hwT.2.symm.trans hu)
      rw [← hjoe, rd _ hb' jo hjo, ← hkue, rw₁ ku (hper ▸ hku)] at hbad
      omega
  · obtain ⟨ko, hko, hkoe⟩ := exists_lt_period s e _ ho
    rcases hcyc _ (inc_underIn s c) with hu | hu
    · obtain ⟨ju, hju, hjue⟩ := exists_lt_period s d _ hu
      rw [← hjue, rd _ hb ju hju, ← hkoe, re ko hko] at hdc
      omega
    · obtain ⟨ku, hku, hkue⟩ := exists_lt_period s e _ hu
      have hmin := hwmin c (by simp [hu, ho])
      rw [← hmw, re m hm, ← hkoe, re ko hko] at hmin
      rw [← hkoe, re ko hko, ← hkue, re ku hku] at hdc
      have hne : ku ≠ ko := fun h => overIn_ne_underIn s c (by rw [← hkoe, ← hkue, h])
      have e1 : (s.next ^ ko) e = (s.next ^ (ko - m)) (s.overIn w) := by
        rw [← hmw, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
      have e2 : (s.next ^ ku) e = (s.next ^ (ku - m)) (s.overIn w) := by
        rw [← hmw, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
      rw [← hkoe, e1, rw₁ _ (by omega), ← hkue, e2, rw₁ _ (by omega)] at hbad
      omega

/-- The descending case of the swap. -/
theorem swap_desc {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hmv : ∀ t : OCode, t.card = n → P.MoveAt t) (s : OCode) (hs : s.card = n)
    (hP : s.M.Planar) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
    (hb : s.Valid (l₁ ++ d :: e :: l₂)) (hd : s.Desc (l₁ ++ d :: e :: l₂)) :
    P.valueAt s (l₁ ++ e :: d :: l₂) = P.stacked s := by
  by_cases hC : ∃ x, s.next.SameCycle e (s.underIn x) ∧ s.next.SameCycle e (s.overIn x)
  swap
  · exact swap_desc_of P hsw s hs hP l₁ d e l₂ hb hd _ (revList_nodup _ _ _)
      (mem_revList _ _ _) (termSum_simple P ih s hs hP l₁ d e l₂ hb hd fun x hx => hC ⟨x, hx⟩)
  rcases l₁ with _ | ⟨u, l₁⟩
  · rcases List.eq_nil_or_concat' l₂ with rfl | ⟨l₂, v, rfl⟩
    · obtain ⟨w, hwu, hwo, hdw⟩ := desc_move s d e hb hd hC
      obtain ⟨k, -, hk⟩ := exists_lt_period s e (s.overIn w) hwo
      have hmove := valueAt_move_pow P hmv s hs hP 0 k [e, d] (valid_swap s hb) (by simp)
      simp only [List.getElem_cons_zero, List.set_cons_zero] at hmove
      rw [hk] at hmove
      show P.valueAt s [e, d] = _
      rw [hmove]
      exact swap_two P ih hsw s hs hP d w (hwo.symm.trans hwu) (valid_pair s d e _ hb hwo) hdw
    · exact swap_desc_of P hsw s hs hP [] d e _ hb hd _ (revList_nodup _ _ _)
        (mem_revList _ _ _) (termSum_last P ih s hs hP d e l₂ v hb hd)
  · exact swap_desc_of P hsw s hs hP _ d e l₂ hb hd _ (revList_nodup _ _ _)
      (mem_revList _ _ _) (termSum_first P ih s hs hP u l₁ d e l₂ hb hd)

end U2

/-- Swapping adjacent components does not change the value. -/
theorem swap_step {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hmv : ∀ t : OCode, t.card = n → P.MoveAt t) (s : OCode) (hs : s.card = n) :
    P.SwapAt s :=
  P5B.swap_of_desc P hsw (fun t ht hP l₁ d e l₂ hb hd =>
    U2.swap_desc P ih hsw hmv t ht hP l₁ d e l₂ hb hd) s hs

end Khovanov.Code.Params
