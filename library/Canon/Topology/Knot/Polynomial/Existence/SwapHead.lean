import Canon.Topology.Knot.Polynomial.Existence.Move

namespace Khovanov.Code.Params
open OCode

variable {R : Type*} [CommRing R] (P : Params R)

namespace P5B

/-- The turn at `c` as a permutation of the legs. -/
def σ (s : OCode) (c : s.M.C) : Equiv.Perm s.Leg := s.M.turnEquiv c 1

theorem σ_apply (s : OCode) (c : s.M.C) (d : s.Leg) : σ s c d = s.M.turn c 1 d := rfl

theorem σ_symm_apply (s : OCode) (c : s.M.C) (d : s.Leg) :
    (σ s c)⁻¹ d = s.M.turn c (-1) d := rfl

/-- The strand successor of the switched code, as a permutation of the legs of `s`. -/
def nextSw (s : OCode) (c : s.M.C) : Equiv.Perm s.Leg := (s.switch c).next

theorem next_switch (s : OCode) (c : s.M.C) :
    nextSw s c = σ s c * s.next * (σ s c)⁻¹ := by
  ext1 ⟨x, i⟩
  show s.M.turn c 1 (s.M.α (s.M.turn c (-1) (x, i + 2))) =
    s.M.turn c 1 (s.M.α ((s.M.turn c (-1) (x, i)).1, (s.M.turn c (-1) (x, i)).2 + 2))
  by_cases h : x = c <;> simp [LinkCode.turn_eq, h, add_right_comm]

theorem sameCycle_switch (s : OCode) (c : s.M.C) (x y : s.Leg) :
    (s.switch c).next.SameCycle (σ s c x) (σ s c y) ↔ s.next.SameCycle x y := by
  show (nextSw s c).SameCycle (σ s c x) (σ s c y) ↔ _
  rw [next_switch, Equiv.Perm.sameCycle_conj]
  simp

theorem out_switch (s : OCode) (c : s.M.C) (d : s.Leg) :
    (s.switch c).o.out (σ s c d) = s.o.out d := by
  show s.o.out (s.M.turn c (-1) (s.M.turn c 1 d)) = _
  rw [LinkCode.turn_neg_turn]

theorem underIn_switch (s : OCode) (c x : s.M.C) :
    (s.switch c).underIn x = σ s c (if x = c then s.overIn x else s.underIn x) := by
  by_cases h : x = c
  · subst h
    have h3 : s.o.out (x, 3) = !s.o.out (x, 1) := s.o.opp x 1
    have h2 : s.o.out (x, 2) = !s.o.out (x, 0) := s.o.opp x 0
    have e0 : (s.switch x).o.out (x, 0) = s.o.out (x, 3) := by
      show s.o.out (s.M.turn x (-1) (x, 0)) = _
      simp only [LinkCode.turn_eq, if_true]; rfl
    simp only [OCode.underIn, OCode.overIn, e0, h3, if_true, σ_apply]
    cases s.o.out (x, 1) <;> simp [LinkCode.turn_eq] <;> rfl
  · have e0 : (s.switch c).o.out (x, 0) = s.o.out (x, 0) := by
      show s.o.out (s.M.turn c (-1) (x, 0)) = _
      simp [LinkCode.turn_eq, h]
    simp only [OCode.underIn, e0, h, if_false, σ_apply]
    split_ifs <;> simp [LinkCode.turn_eq, h] <;> rfl

theorem overIn_switch (s : OCode) (c x : s.M.C) :
    (s.switch c).overIn x = σ s c (if x = c then s.underIn x else s.overIn x) := by
  by_cases h : x = c
  · subst h
    have h3 : s.o.out (x, 3) = !s.o.out (x, 1) := s.o.opp x 1
    have h2 : s.o.out (x, 2) = !s.o.out (x, 0) := s.o.opp x 0
    have e1 : (s.switch x).o.out (x, 1) = s.o.out (x, 0) := by
      show s.o.out (s.M.turn x (-1) (x, 1)) = _
      simp only [LinkCode.turn_eq, if_true]; rfl
    simp only [OCode.underIn, OCode.overIn, e1, if_true, σ_apply]
    cases s.o.out (x, 0) <;> simp [LinkCode.turn_eq] <;> rfl
  · have e1 : (s.switch c).o.out (x, 1) = s.o.out (x, 1) := by
      show s.o.out (s.M.turn c (-1) (x, 1)) = _
      simp [LinkCode.turn_eq, h]
    simp only [OCode.overIn, e1, h, if_false, σ_apply]
    split_ifs <;> simp [LinkCode.turn_eq, h] <;> rfl

theorem self_switch (s : OCode) (c x : s.M.C) : (s.switch c).Self x ↔ s.Self x := by
  unfold OCode.Self
  rw [underIn_switch, overIn_switch, sameCycle_switch]
  split_ifs with h
  · exact ⟨fun h' => h'.symm, fun h' => h'.symm⟩
  · exact Iff.rfl

theorem sign_switch_ne (s : OCode) (c x : s.M.C) (h : x ≠ c) :
    (s.switch c).sign x = s.sign x := by
  simp [OCode.switch, OCode.sign, LinkCode.sign, LinkCode.Orientation.switch, LinkCode.turn, h]
  rfl

theorem sw_switch (s : OCode) (c : s.M.C) (h : ¬ s.Self c) : (s.switch c).sw = s.sw := by
  unfold OCode.sw
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : s.Self x
  · have hx' : (s.switch c).Self x := (self_switch s c x).2 hx
    rw [if_pos hx', if_pos hx, sign_switch_ne s c x fun hxc => h (hxc ▸ hx)]
  · have hx' : ¬ (s.switch c).Self x := (self_switch s c x).not.2 hx
    rw [if_neg hx', if_neg hx]

theorem inc_switch (s : OCode) (c : s.M.C) (d : s.Leg) :
    (s.switch c).Inc (σ s c d) ↔ s.Inc d := by
  unfold OCode.Inc
  rw [out_switch]

theorem card_cycles_conj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (σ : α ≃ β) (f : Equiv.Perm α) (g : Equiv.Perm β)
    (hg : ∀ x y, g.SameCycle (σ x) (σ y) ↔ f.SameCycle x y)
    (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q] (hq : ∀ d, q (σ d) ↔ p d) :
    ((Finset.univ.filter q).image fun d => Finset.univ.filter fun e => g.SameCycle d e).card =
      ((Finset.univ.filter p).image fun d => Finset.univ.filter fun e => f.SameCycle d e).card := by
  have hF : ∀ d, (Finset.univ.filter fun e => g.SameCycle (σ d) e) =
      (Finset.univ.filter fun e => f.SameCycle d e).map σ.toEmbedding := by
    intro d
    ext e
    obtain ⟨e, rfl⟩ := σ.surjective e
    simp [hg]
  have himg : ((Finset.univ.filter q).image fun d =>
        Finset.univ.filter fun e => g.SameCycle d e) =
      ((Finset.univ.filter p).image fun d =>
        Finset.univ.filter fun e => f.SameCycle d e).image (Finset.map σ.toEmbedding) := by
    rw [Finset.image_image]
    ext S
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply]
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨d, rfl⟩ := σ.surjective d
      exact ⟨d, (hq d).1 hd, (hF d).symm⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨σ d, (hq d).2 hd, hF d⟩
  rw [himg, Finset.card_image_of_injective _ (Finset.map_injective _)]

theorem ncycles_switch (s : OCode) (c : s.M.C) : (s.switch c).ncycles = s.ncycles :=
  card_cycles_conj (α := s.Leg) (β := (s.switch c).Leg) (σ s c) s.next (s.switch c).next
    (sameCycle_switch s c) s.Inc (s.switch c).Inc (inc_switch s c)

theorem ncomp_switch (s : OCode) (c : s.M.C) : (s.switch c).ncomp = s.ncomp := by
  unfold OCode.ncomp
  rw [ncycles_switch]
  rfl

/-- The leg of a valid base's traversal: `rank` is `i * N + k` with `next ^ k` of the `i`-th
start equal to the leg, `k < N`. -/
theorem rank_spec (s : OCode) (b : s.Starts) (hb : s.Valid b) (x : s.Leg) (hx : s.Inc x) :
    ∃ i, ∃ hi : i < b.length, ∃ k < 4 * s.card + 1,
      s.rank b x = i * (4 * s.card + 1) + k ∧ (s.next ^ k) b[i] = x := by
  obtain ⟨e, he, hex⟩ := hb.2.2 x hx
  have hlt : b.findIdx (fun e => decide (s.next.SameCycle e x)) < b.length :=
    List.findIdx_lt_length_of_exists ⟨e, he, by simpa using hex⟩
  have hp : s.next.SameCycle b[b.findIdx (fun e => decide (s.next.SameCycle e x))] x := by
    simpa using List.findIdx_getElem (w := hlt)
  set i := b.findIdx (fun e => decide (s.next.SameCycle e x)) with hi
  have hN : Fintype.card s.Leg < 4 * s.card + 1 := by
    rw [Fintype.card_prod, ZMod.card]
    show Fintype.card s.M.C * 4 < 4 * Fintype.card s.M.C + 1
    omega
  obtain ⟨k0, hk0, hk0e⟩ : ∃ k < 4 * s.card + 1, (s.next ^ k) b[i] = x := by
    by_cases hs : b[i] ∈ s.next.support
    · obtain ⟨k, hk, h⟩ := hp.exists_pow_eq_of_mem_support hs
      exact ⟨k, lt_of_lt_of_le hk ((Finset.card_le_univ _).trans hN.le), h⟩
    · exact ⟨0, by omega, by simpa using hp.eq_of_left (Equiv.Perm.notMem_support.1 hs)⟩
  have hklt : (List.range (4 * s.card + 1)).findIdx (fun k => decide ((s.next ^ k) b[i] = x)) <
      (List.range (4 * s.card + 1)).length :=
    List.findIdx_lt_length_of_exists ⟨k0, List.mem_range.2 hk0, by simpa using hk0e⟩
  have hke := List.findIdx_getElem (w := hklt)
  rw [List.getElem_range] at hke
  refine ⟨i, hlt, _, by simpa using hklt, ?_, by simpa using hke⟩
  simp only [OCode.rank]
  rw [List.getD_eq_getElem _ _ hlt]

theorem rank_inj (s : OCode) (b : s.Starts) (hb : s.Valid b) (x y : s.Leg) (hx : s.Inc x)
    (hy : s.Inc y) (h : s.rank b x = s.rank b y) : x = y := by
  obtain ⟨i, hi, k, hk, hr, he⟩ := rank_spec s b hb x hx
  obtain ⟨i', hi', k', hk', hr', he'⟩ := rank_spec s b hb y hy
  rw [hr, hr'] at h
  have hN0 : 0 < 4 * s.card + 1 := Nat.succ_pos _
  have e1 : (k + i * (4 * s.card + 1)) / (4 * s.card + 1) = i := by
    rw [Nat.add_mul_div_right _ _ hN0, Nat.div_eq_of_lt hk, zero_add]
  have e2 : (k' + i' * (4 * s.card + 1)) / (4 * s.card + 1) = i' := by
    rw [Nat.add_mul_div_right _ _ hN0, Nat.div_eq_of_lt hk', zero_add]
  have hii : i = i' := by
    rw [← e1, ← e2, Nat.add_comm k, Nat.add_comm k', h]
  subst hii
  have hkk : k = k' := by omega
  subst hkk
  rw [← he, ← he']

theorem inc_underIn (s : OCode) (x : s.M.C) : s.Inc (s.underIn x) := by
  unfold OCode.Inc OCode.underIn
  have h2 : s.o.out (x, 2) = !s.o.out (x, 0) := s.o.opp x 0
  split_ifs with h <;> simp_all

theorem inc_overIn (s : OCode) (x : s.M.C) : s.Inc (s.overIn x) := by
  unfold OCode.Inc OCode.overIn
  have h3 : s.o.out (x, 3) = !s.o.out (x, 1) := s.o.opp x 1
  split_ifs with h <;> simp_all

theorem overIn_ne_underIn (s : OCode) (x : s.M.C) : s.overIn x ≠ s.underIn x := by
  unfold OCode.overIn OCode.underIn
  split_ifs <;> simp only [ne_eq, Prod.mk.injEq, true_and] <;> decide

theorem nextSw_σ (s : OCode) (c : s.M.C) (x : s.Leg) :
    nextSw s c (σ s c x) = σ s c (s.next x) := by
  rw [next_switch]
  simp [Equiv.Perm.mul_apply]

theorem pow_nextSw (s : OCode) (c : s.M.C) (k : ℕ) (x : s.Leg) :
    (nextSw s c ^ k) (σ s c x) = σ s c ((s.next ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, nextSw_σ, pow_succ',
      Equiv.Perm.mul_apply]

theorem rank_conj {α : Type*} [Fintype α] [DecidableEq α] (f g σ : Equiv.Perm α)
    (hg : g = σ * f * σ⁻¹) (b : List α) (d : α) (N : ℕ) :
    (b.map σ).findIdx (fun e => decide (g.SameCycle e (σ d))) * N +
      (List.range N).findIdx (fun k => decide ((g ^ k) ((b.map σ).getD
        ((b.map σ).findIdx fun e => decide (g.SameCycle e (σ d))) (σ d)) = σ d)) =
    b.findIdx (fun e => decide (f.SameCycle e d)) * N +
      (List.range N).findIdx (fun k => decide ((f ^ k) (b.getD
        (b.findIdx fun e => decide (f.SameCycle e d)) d) = d)) := by
  subst hg
  simp [List.findIdx_map, Function.comp_def, Equiv.Perm.sameCycle_conj, conj_pow]

theorem rank_switch (s : OCode) (c : s.M.C) (b : s.Starts) (d : s.Leg) :
    (s.switch c).rank (s.bswitch b c) (s.M.turn c 1 d) = s.rank b d := by
  simp only [OCode.rank, OCode.bswitch]
  exact rank_conj s.next (nextSw s c) (σ s c) (next_switch s c) b d (4 * s.card + 1)

theorem bad_switch (s : OCode) (b : s.Starts) (hb : s.Valid b) (c x : s.M.C) :
    (s.switch c).Bad (s.bswitch b c) x ↔ (s.Bad b x ↔ x ≠ c) := by
  unfold OCode.Bad
  rw [underIn_switch, overIn_switch]
  by_cases h : x = c
  · subst h
    simp only [if_true, σ_apply, rank_switch, ne_eq, not_true_eq_false, iff_false, not_lt]
    have hne : s.rank b (s.overIn x) ≠ s.rank b (s.underIn x) := fun he => by
      have := rank_inj s b hb _ _ (inc_overIn s x) (inc_underIn s x) he
      exact overIn_ne_underIn s x this
    omega
  · simp only [h, if_false, σ_apply, rank_switch, ne_eq, not_false_eq_true, iff_true]

/-- `q (m + 1) - q m = a ^ (-(2 m + 1))` on `ℕ`. -/
noncomputable def qpos (a : Rˣ) : ℕ → R
  | 0 => 0
  | m + 1 => qpos a m + ((a ^ (-(2 * (m : ℤ) + 1)) : Rˣ) : R)

/-- `qneg m = q (-m)`. -/
noncomputable def qneg (a : Rˣ) : ℕ → R
  | 0 => 0
  | m + 1 => qneg a m - ((a ^ (2 * (m : ℤ) + 1) : Rˣ) : R)

/-- A Laurent sum with `q (m + 1) - q m = a ^ (-(2 m + 1))`, no division. -/
noncomputable def q (a : Rˣ) : ℤ → R
  | Int.ofNat m => qpos a m
  | Int.negSucc m => qneg a (m + 1)

theorem q_succ (a : Rˣ) (m : ℤ) :
    q a (m + 1) - q a m = ((a ^ (-(2 * m + 1)) : Rˣ) : R) := by
  rcases m with k | k
  · change qpos a (k + 1) - qpos a k = _
    simp only [qpos, add_sub_cancel_left]
    rfl
  · rcases k with _ | k
    · change qpos a 0 - qneg a 1 = _
      simp only [qpos, qneg, zero_sub, sub_neg_eq_add, zero_add]
      rw [show -(2 * Int.negSucc 0 + 1) = 2 * ((0 : ℕ) : ℤ) + 1 by decide]
    · change qneg a (k + 1) - qneg a (k + 2) = _
      simp only [qneg, sub_sub_cancel]
      rw [show -(2 * Int.negSucc (k + 1) + 1) = 2 * ((k + 1 : ℕ) : ℤ) + 1 by
        simp only [Int.negSucc_eq]; push_cast; ring]

/-- The telescoping sum `Σ ε_i a ^ (-S_i - S_{i+1})`, `S` the prefix sums from `T`. -/
noncomputable def tel (a : Rˣ) : ℤ → List ℤˣ → R
  | _, [] => 0
  | T, ε :: εs => ((ε : ℤ) : R) * ((a ^ (-T - (T + ε)) : Rˣ) : R) + tel a (T + ε) εs

theorem tel_eq (a : Rˣ) :
    ∀ (T : ℤ) (εs : List ℤˣ), tel a T εs = q a (T + (εs.map (fun e : ℤˣ => (e : ℤ))).sum) - q a T
  | T, [] => by simp [tel]
  | T, ε :: εs => by
    rw [tel, tel_eq a (T + ε) εs, List.map_cons, List.sum_cons, ← add_assoc]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · have := q_succ a T
      simp only [Units.val_one, Int.cast_one, one_mul] at this ⊢
      rw [show -T - (T + 1) = -(2 * T + 1) by ring, ← this]
      ring
    · have := q_succ a (T + -1)
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
        one_mul] at this ⊢
      rw [show -T - (T + -1) = -(2 * (T + -1) + 1) by ring, ← this,
        show T + -1 + 1 = T by ring]
      ring

/-- Signs with zero sum telescope to zero. -/
theorem tel_zero (a : Rˣ) (εs : List ℤˣ) (h : (εs.map (fun e : ℤˣ => (e : ℤ))).sum = 0) :
    tel a 0 εs = 0 := by
  rw [tel_eq, h, add_zero, sub_self]

/-- Switch the first `k` crossings of a list in turn. -/
def swList : ℕ → (s : OCode) → List s.M.C → OCode
  | k + 1, s, x :: xs => swList k (s.switch x) xs
  | _, s, _ => s

/-- A base carried along `swList`. -/
def bswList : (k : ℕ) → (s : OCode) → (xs : List s.M.C) → s.Starts → (swList k s xs).Starts
  | k + 1, s, x :: xs, β => bswList k (s.switch x) xs (s.bswitch β x)
  | 0, _, _, β => β
  | _ + 1, _, [], β => β

/-- The smoothing terms met along `swList`. -/
noncomputable def termSum : ℕ → (s : OCode) → List s.M.C → R
  | k + 1, s, x :: xs =>
    (s.sign x : ℤ) * P.z * P.value (s.smooth x) + termSum k (s.switch x) xs
  | _, _, _ => 0

theorem card_swList : ∀ k (s : OCode) (xs : List s.M.C), (swList k s xs).card = s.card
  | k + 1, s, x :: xs => card_swList k (s.switch x) xs
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl

theorem planar_swList : ∀ k (s : OCode) (xs : List s.M.C), s.M.Planar →
    (swList k s xs).M.Planar
  | k + 1, s, x :: xs, h => planar_swList k (s.switch x) xs (planar_switch s x h)
  | 0, _, _, h => h
  | _ + 1, _, [], h => h

theorem valid_bswList : ∀ k (s : OCode) (xs : List s.M.C) (β : s.Starts), s.Valid β →
    (swList k s xs).Valid (bswList k s xs β)
  | k + 1, s, x :: xs, β, h => valid_bswList k (s.switch x) xs _ (valid_bswitch s β x h)
  | 0, _, _, _, h => h
  | _ + 1, _, [], _, h => h

theorem bswList_map : ∀ k (s : OCode) (xs : List s.M.C), ∃ f : s.Leg → (swList k s xs).Leg,
    ∀ β : s.Starts, bswList k s xs β = β.map f
  | k + 1, s, x :: xs => by
    obtain ⟨f, hf⟩ := bswList_map k (s.switch x) xs
    exact ⟨fun d => f (s.M.turn x 1 d), fun β => by
      change bswList k (s.switch x) xs (s.bswitch β x) = _
      rw [hf, bswitch]; exact List.map_map ..⟩
  | 0, _, _ => ⟨id, fun β => (List.map_id β).symm⟩
  | _ + 1, _, [] => ⟨id, fun β => (List.map_id β).symm⟩

/-- The switch rule iterated along a list of crossings. -/
theorem valueAt_swList {n : ℕ} (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t) :
    ∀ k (s : OCode) (xs : List s.M.C) (β : s.Starts), s.card = n → s.M.Planar → s.Valid β →
      P.valueAt s β = P.valueAt (swList k s xs) (bswList k s xs β) + termSum P k s xs
  | k + 1, s, x :: xs, β, hc, hP, hv => by
    rw [hsw s hc hP β hv x, valueAt_swList hsw k (s.switch x) xs (s.bswitch β x) hc
      (planar_switch s x hP) (valid_bswitch s β x hv)]
    have e1 : P.valueAt (swList (k + 1) s (x :: xs)) (bswList (k + 1) s (x :: xs) β) =
      P.valueAt (swList k (s.switch x) xs) (bswList k (s.switch x) xs (s.bswitch β x)) := rfl
    have e2 : termSum P (k + 1) s (x :: xs) =
      (s.sign x : ℤ) * P.z * P.value (s.smooth x) + termSum P k (s.switch x) xs := rfl
    rw [e1, e2]
    ring
  | 0, _, _, _, _, _, _ => (add_zero _).symm
  | _ + 1, _, [], _, _, _, _ => (add_zero _).symm

/-- Crossings of `s` as crossings of `swList k s xs`. -/
def crEquiv : (k : ℕ) → (s : OCode) → (xs : List s.M.C) → s.M.C ≃ (swList k s xs).M.C
  | k + 1, s, x :: xs => crEquiv k (s.switch x) xs
  | 0, _, _ => Equiv.refl _
  | _ + 1, _, [] => Equiv.refl _

/-- The crossings that are bad for `b'`, in decreasing order of their over pass for `b`. -/
noncomputable def revList (s : OCode) (b b' : s.Starts) : List s.M.C :=
  (Finset.univ.filter (s.Bad b')).toList.mergeSort
    fun x y => decide (s.rank b (s.overIn y) ≤ s.rank b (s.overIn x))

theorem idx_swap {α : Type*} (p : α → Bool) (l₁ l₂ : List α) (a b y : α)
    (hab : ¬ (p a = true ∧ p b = true)) :
    (l₁ ++ b :: a :: l₂).findIdx p = (if (l₁ ++ a :: b :: l₂).findIdx p = l₁.length then
      l₁.length + 1 else if (l₁ ++ a :: b :: l₂).findIdx p = l₁.length + 1 then l₁.length
      else (l₁ ++ a :: b :: l₂).findIdx p) ∧
    (l₁ ++ b :: a :: l₂).getD ((l₁ ++ b :: a :: l₂).findIdx p) y =
      (l₁ ++ a :: b :: l₂).getD ((l₁ ++ a :: b :: l₂).findIdx p) y ∧
    ((l₁ ++ a :: b :: l₂).findIdx p = l₁.length ↔ l₁.findIdx p = l₁.length ∧ p a = true) ∧
    ((l₁ ++ a :: b :: l₂).findIdx p = l₁.length + 1 ↔
      l₁.findIdx p = l₁.length ∧ p a = false ∧ p b = true) := by
  have hle : l₁.findIdx p ≤ l₁.length := List.findIdx_le_length
  simp only [List.findIdx_append, List.findIdx_cons]
  by_cases h1 : l₁.findIdx p < l₁.length
  · simp only [h1, if_true]
    refine ⟨by split_ifs <;> omega, by rw [List.getD_append _ _ _ _ h1,
      List.getD_append _ _ _ _ h1], by omega, by omega⟩
  · simp only [h1, if_false]
    have hL : l₁.findIdx p = l₁.length := by omega
    cases ha : p a <;> cases hb : p b <;> simp only [cond_true, cond_false, hL, true_and,
      and_true, Bool.false_eq_true, and_false, iff_true, iff_false]
    · refine ⟨by split_ifs <;> omega, ?_, by omega, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
        show List.findIdx p l₂ + 1 + 1 + l₁.length - l₁.length = List.findIdx p l₂ + 1 + 1 by
          omega]
      rfl
    · refine ⟨by split_ifs <;> omega, ?_, by omega, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
        show 0 + 1 + l₁.length - l₁.length = 1 by omega, show 0 + l₁.length - l₁.length = 0 by
          omega]
      rfl
    · refine ⟨by split_ifs <;> omega, ?_, by omega, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
        show 0 + 1 + l₁.length - l₁.length = 1 by omega, show 0 + l₁.length - l₁.length = 0 by
          omega]
      rfl
    · exact absurd ⟨ha, hb⟩ hab

/-- The position of a pass along the cycle of its start is below `4 * card + 1`. -/
theorem K_lt (s : OCode) (b : s.Starts) (hb : s.Valid b) (x : s.Leg) (hx : s.Inc x) :
    (List.range (4 * s.card + 1)).findIdx (fun k => decide ((s.next ^ k)
      (b.getD (b.findIdx fun e => decide (s.next.SameCycle e x)) x) = x)) < 4 * s.card + 1 := by
  obtain ⟨e, he, hex⟩ := hb.2.2 x hx
  have hlt : b.findIdx (fun e => decide (s.next.SameCycle e x)) < b.length :=
    List.findIdx_lt_length_of_exists ⟨e, he, by simpa using hex⟩
  have hp : s.next.SameCycle b[b.findIdx (fun e => decide (s.next.SameCycle e x))] x := by
    simpa using List.findIdx_getElem (w := hlt)
  set i := b.findIdx (fun e => decide (s.next.SameCycle e x)) with hi
  have hN : Fintype.card s.Leg < 4 * s.card + 1 := by
    rw [Fintype.card_prod, ZMod.card]
    show Fintype.card s.M.C * 4 < 4 * Fintype.card s.M.C + 1
    omega
  obtain ⟨k0, hk0, hk0e⟩ : ∃ k < 4 * s.card + 1, (s.next ^ k) b[i] = x := by
    by_cases hs : b[i] ∈ s.next.support
    · obtain ⟨k, hk, h⟩ := hp.exists_pow_eq_of_mem_support hs
      exact ⟨k, lt_of_lt_of_le hk ((Finset.card_le_univ _).trans hN.le), h⟩
    · exact ⟨0, by omega, by simpa using hp.eq_of_left (Equiv.Perm.notMem_support.1 hs)⟩
  have hklt : (List.range (4 * s.card + 1)).findIdx (fun k => decide ((s.next ^ k) b[i] = x)) <
      (List.range (4 * s.card + 1)).length :=
    List.findIdx_lt_length_of_exists ⟨k0, List.mem_range.2 hk0, by simpa using hk0e⟩
  rw [List.getD_eq_getElem _ _ hlt]
  simpa using hklt

theorem lex_lt {N i j k k' : ℕ} (hk : k < N) (hk' : k' < N) :
    i * N + k < j * N + k' ↔ i < j ∨ (i = j ∧ k < k') := by
  constructor
  · intro h
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact Or.inl hij
    · exact Or.inr ⟨rfl, by omega⟩
    · have : (j + 1) * N ≤ i * N := Nat.mul_le_mul_right _ hij
      rw [Nat.add_mul, one_mul] at this
      omega
  · rintro (hij | ⟨rfl, hkk⟩)
    · have : (i + 1) * N ≤ j * N := Nat.mul_le_mul_right _ hij
      rw [Nat.add_mul, one_mul] at this
      omega
    · omega

theorem not_sameCycle_de (s : OCode) {l₁ : s.Starts} {d e : s.Leg} {l₂ : s.Starts}
    (hb : s.Valid (l₁ ++ d :: e :: l₂)) : ¬ s.next.SameCycle d e :=
  (List.pairwise_cons.1 (List.pairwise_append.1 hb.2.1).2.1).1 e (by simp)

/-- The index of the start of a pass, and its position, for a base and its swap. -/
theorem rank_swap (s : OCode) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
    (hb : s.Valid (l₁ ++ d :: e :: l₂)) (y : s.Leg) (hy : s.Inc y) :
    ∃ A K, K < 4 * s.card + 1 ∧ s.rank (l₁ ++ d :: e :: l₂) y = A * (4 * s.card + 1) + K ∧
      s.rank (l₁ ++ e :: d :: l₂) y = (if A = l₁.length then l₁.length + 1 else
        if A = l₁.length + 1 then l₁.length else A) * (4 * s.card + 1) + K ∧
      (A = l₁.length ↔ s.next.SameCycle d y) ∧ (A = l₁.length + 1 ↔ s.next.SameCycle e y) := by
  have hab : ¬ (decide (s.next.SameCycle d y) = true ∧ decide (s.next.SameCycle e y) = true) :=
    fun ⟨h1, h2⟩ => not_sameCycle_de s hb
      ((of_decide_eq_true h1).trans (of_decide_eq_true h2).symm)
  obtain ⟨h1, h2, h3, h4⟩ := idx_swap (fun x => decide (s.next.SameCycle x y)) l₁ l₂ d e y hab
  have hl₁ : s.next.SameCycle d y ∨ s.next.SameCycle e y →
      l₁.findIdx (fun x => decide (s.next.SameCycle x y)) = l₁.length := by
    intro h
    refine le_antisymm List.findIdx_le_length (not_lt.1 fun hlt => ?_)
    obtain ⟨z, hz, hzy⟩ := List.findIdx_lt_length.1 hlt
    have hR := (List.pairwise_append.1 hb.2.1).2.2 z hz
    rcases h with h | h
    · exact hR d (by simp) ((of_decide_eq_true hzy).trans h.symm)
    · exact hR e (by simp) ((of_decide_eq_true hzy).trans h.symm)
  refine ⟨_, _, K_lt s _ hb y hy, rfl, ?_, ?_, ?_⟩
  · simp only [OCode.rank]
    rw [h2, h1]
  · rw [h3]
    constructor
    · exact fun h => of_decide_eq_true h.2
    · exact fun h => ⟨hl₁ (Or.inl h), decide_eq_true h⟩
  · rw [h4]
    constructor
    · exact fun h => of_decide_eq_true h.2.2
    · intro h
      refine ⟨hl₁ (Or.inr h), ?_, decide_eq_true h⟩
      exact decide_eq_false fun h' => not_sameCycle_de s hb (h'.trans h.symm)

/-- For a base descending before the swap, the swap makes bad exactly the crossings where the
first swapped component is over the second. -/
theorem bad_swap_iff (s : OCode) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
    (hb : s.Valid (l₁ ++ d :: e :: l₂)) (hd : s.Desc (l₁ ++ d :: e :: l₂)) (x : s.M.C) :
    s.Bad (l₁ ++ e :: d :: l₂) x ↔
      s.next.SameCycle d (s.overIn x) ∧ s.next.SameCycle e (s.underIn x) := by
  obtain ⟨A, Ku, hKu, hu, hu', hAd, hAe⟩ := rank_swap s l₁ d e l₂ hb _ (inc_underIn s x)
  obtain ⟨B, Ko, hKo, ho, ho', hBd, hBe⟩ := rank_swap s l₁ d e l₂ hb _ (inc_overIn s x)
  have h := hd x
  unfold OCode.Bad at h ⊢
  rw [hu, ho, lex_lt hKu hKo] at h
  rw [hu', ho', lex_lt hKu hKo, ← hBd, ← hAe]
  split_ifs <;> omega

/-- For a base descending before the swap, the second swapped component is never over the
first. -/
theorem desc_not_over (s : OCode) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
    (hb : s.Valid (l₁ ++ d :: e :: l₂)) (hd : s.Desc (l₁ ++ d :: e :: l₂)) (x : s.M.C) :
    ¬ (s.next.SameCycle e (s.overIn x) ∧ s.next.SameCycle d (s.underIn x)) := by
  rintro ⟨h1, h2⟩
  obtain ⟨A, Ku, hKu, hu, -, hAd, -⟩ := rank_swap s l₁ d e l₂ hb _ (inc_underIn s x)
  obtain ⟨B, Ko, hKo, ho, -, -, hBe⟩ := rank_swap s l₁ d e l₂ hb _ (inc_overIn s x)
  apply hd x
  unfold OCode.Bad
  rw [hu, ho, lex_lt hKu hKo]
  have := hAd.2 h2
  have := hBe.2 h1
  omega

end P5B

end Khovanov.Code.Params
