import Canon.Topology.Knot.Polynomial.Existence.Unoriented.Flip

namespace Khovanov.Code
open LinkCode

namespace KParams
variable {R : Type*} [CommRing R] (P : KParams R)

namespace CompFlip

/-- Two incoming legs on different strand cycles are on different components. -/
theorem not_onComp_inc (s : OCode) {g v : s.Leg} (hg : s.Inc g) (hv : s.Inc v)
    (h : ¬ s.next.SameCycle g v) : ¬ s.M.OnComp g v := by
  rintro (h' | h')
  · exact h h'
  · have h1 : s.o.out v = s.o.out (g.1, g.2 + 2) :=
      Params.P3.out_of_sameCycle s (show s.next.SameCycle (g.1, g.2 + 2) v from h')
    have h2 := s.o.opp g.1 g.2
    unfold OCode.Inc at hg hv
    rw [hv, h2, hg] at h1
    exact absurd h1 (by decide)

theorem onComp_underIn {M : LinkCode} (o : M.Orientation) (d : M.C × ZMod 4) (c : M.C) :
    M.OnComp d ((⟨M, o⟩ : OCode).underIn c) ↔ M.OnComp d (c, 0) := by
  unfold OCode.underIn
  split
  · exact onComp_opp2 o d (c, 0)
  · rfl

theorem onComp_overIn {M : LinkCode} (o : M.Orientation) (d : M.C × ZMod 4) (c : M.C) :
    M.OnComp d ((⟨M, o⟩ : OCode).overIn c) ↔ M.OnComp d (c, 1) := by
  unfold OCode.overIn
  split
  · exact onComp_opp2 o d (c, 1)
  · rfl

section Flip2
variable {M : LinkCode} {o o' : M.Orientation} {d : M.C × ZMod 4} (hr : M.Reversed o o' d)
include hr

/-- Without self-crossings on the reversed component, the reversed base has the same bad
crossings. -/
theorem bad_flip (b : (⟨M, o⟩ : OCode).Starts) (hb : (⟨M, o⟩ : OCode).Valid b)
    (hns : ∀ c, (⟨M, o⟩ : OCode).Self c → ¬ M.OnComp d ((⟨M, o⟩ : OCode).underIn c)) (c : M.C) :
    (⟨M, o'⟩ : OCode).Bad (b.map (flipLeg d)) c ↔ (⟨M, o⟩ : OCode).Bad b c := by
  by_cases hs : (⟨M, o⟩ : OCode).Self c
  · have hu := hns c hs
    have hv : ¬ M.OnComp d ((⟨M, o⟩ : OCode).overIn c) := fun h =>
      hu (onComp_of_sc d h hs.symm)
    have h1 := hb.2.2 _ (Params.O1.inc_underIn (⟨M, o⟩ : OCode) c)
    have h2 := hb.2.2 _ (Params.P4B.inc_overIn (⟨M, o⟩ : OCode) c)
    unfold OCode.Bad
    rw [underIn_flip hr, overIn_flip hr, flipLeg_of_not d hu, flipLeg_of_not d hv,
      rank_flip_off (o' := o') b _ h1 hu, rank_flip_off (o' := o') b _ h2 hv]
  · have hs' : ¬ (⟨M, o'⟩ : OCode).Self c := fun h => hs ((self_flip hr c).1 h)
    rw [bad_iff_idx _ _ (valid_flip hr b hb) c hs', underIn_flip hr, overIn_flip hr,
      idx_flip (o := o) (o' := o') (d := d), idx_flip (o := o) (o' := o') (d := d),
      bad_iff_idx _ b hb c hs]

/-- Reversing exactly one of the two strands at a crossing changes its sign. -/
theorem sign_flip_ne (c : M.C) (h : M.OnComp d (c, 0) ↔ ¬ M.OnComp d (c, 1)) :
    M.sign o' c = -M.sign o c := by
  have h3 : M.OnComp d (c, 3) ↔ M.OnComp d (c, 1) := onComp_opp2 o d (c, 1)
  have o3 : o.out (c, 3) = !o.out (c, 1) := o.opp c 1
  have e0 := hr (c, 0)
  have e1 := hr (c, 1)
  have e3 := hr (c, 3)
  unfold LinkCode.sign
  by_cases hp : M.OnComp d (c, 0) <;> by_cases ho : o.out (c, 0) = true <;>
    by_cases ho1 : o.out (c, 1) = true <;> simp_all

/-- Reversing both or none of the two strands at a crossing keeps its sign. -/
theorem sign_flip_eq (c : M.C) (h : M.OnComp d (c, 0) ↔ M.OnComp d (c, 1)) :
    M.sign o' c = M.sign o c := by
  have h3 : M.OnComp d (c, 3) ↔ M.OnComp d (c, 1) := onComp_opp2 o d (c, 1)
  have o3 : o.out (c, 3) = !o.out (c, 1) := o.opp c 1
  have e0 := hr (c, 0)
  have e1 := hr (c, 1)
  have e3 := hr (c, 3)
  unfold LinkCode.sign
  by_cases hp : M.OnComp d (c, 0) <;> by_cases ho : o.out (c, 0) = true <;>
    by_cases ho1 : o.out (c, 1) = true <;> simp_all

end Flip2

end CompFlip

open OCode Params.P5B

namespace CompSwap

/-- The `κ`-weighted skein terms met along `swList`. -/
noncomputable def kSum : ℕ → (s : OCode) → List s.M.C → R
  | k + 1, s, x :: xs => P.terms P.value s.M x + P.κ * kSum k (s.switch x) xs
  | _, _, _ => 0

/-- The switch rule iterated along a list of crossings. -/
theorem valueAt_swList {n : ℕ} (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t) :
    ∀ k (s : OCode) (xs : List s.M.C) (β : s.Starts), xs.length ≤ k → s.card = n →
      s.M.Planar → s.Valid β →
      P.valueAt s β = P.κ ^ xs.length * P.valueAt (swList k s xs) (bswList k s xs β) +
        kSum P k s xs
  | k + 1, s, x :: xs, β, hl, hc, hP, hv => by
    rw [hsw s hc hP β hv x, valueAt_swList hsw k (s.switch x) xs (s.bswitch β x)
      (Nat.le_of_succ_le_succ hl) hc (Params.planar_switch s x hP)
      (Params.valid_bswitch s β x hv)]
    have e1 : P.valueAt (swList (k + 1) s (x :: xs)) (bswList (k + 1) s (x :: xs) β) =
      P.valueAt (swList k (s.switch x) xs) (bswList k (s.switch x) xs (s.bswitch β x)) := rfl
    have e2 : kSum P (k + 1) s (x :: xs) =
      P.terms P.value s.M x + P.κ * kSum P k (s.switch x) xs := rfl
    rw [e1, e2, List.length_cons]
    have key : ∀ (V K T : R) (m : ℕ),
        P.κ * (P.κ ^ m * V + K) + T = P.κ ^ (m + 1) * V + (T + P.κ * K) := fun _ _ _ _ => by
      ring
    exact key _ _ _ _
  | 0, _, [], _, _, _, _, _ => by simp [kSum, swList, bswList]
  | 0, _, _ :: _, _, hl, _, _, _ => absurd hl (by simp)
  | _ + 1, _, [], _, _, _, _, _ => by simp [kSum, swList, bswList]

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
  rw [valueAt_swList P hsw xs.length s xs _ le_rfl hs hP hb,
    valueAt_swList P hsw xs.length s xs _ le_rfl hs hP (valid_swap s hb),
    P.valueAt_desc _ _ hD]
  obtain ⟨f, hf⟩ := bswList_map xs.length s xs
  rw [hf] at hv hD
  rw [hf]
  simp only [List.map_append, List.map_cons] at hv hD ⊢
  rw [hdesc _ ((card_swList _ _ _).trans hs) (planar_swList _ _ _ hP) _ _ _ _ hv hD]

/-- A list of signs with zero sum has even length, so `κ` to its length is `1`. -/
theorem pow_len_eq_one (εs : List ℤ) (hε : ∀ e ∈ εs, e = 1 ∨ e = -1) (h : εs.sum = 0) :
    P.κ ^ εs.length = 1 := by
  have hpar : ∀ l : List ℤ, (∀ e ∈ l, e = 1 ∨ e = -1) → (l.sum - l.length) % 2 = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
      intro hl
      have h1 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      rcases hl e (by simp) with rfl | rfl <;> simp <;> omega
  have he := hpar εs hε
  rw [h] at he
  obtain ⟨m, hm⟩ : ∃ m, εs.length = 2 * m := ⟨εs.length / 2, by omega⟩
  rw [hm, pow_mul, sq, P.κκ, one_pow]

/-- The descending case, from a list of the new bad crossings whose terms sum to zero. -/
theorem swap_desc_of {n : ℕ} (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t) (s : OCode)
    (hs : s.card = n) (hP : s.M.Planar) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
    (hb : s.Valid (l₁ ++ d :: e :: l₂)) (hd : s.Desc (l₁ ++ d :: e :: l₂))
    (X : List s.M.C) (hn : X.Nodup) (hX : ∀ x, x ∈ X ↔ s.Bad (l₁ ++ e :: d :: l₂) x)
    (hk : P.κ ^ X.length = 1) (h0 : kSum P X.length s X = 0) :
    P.valueAt s (l₁ ++ e :: d :: l₂) = P.stacked s := by
  have hD : (swList X.length s X).Desc (bswList X.length s X (l₁ ++ e :: d :: l₂)) :=
    fun x' hx => by
      obtain ⟨x, rfl⟩ := (crEquiv X.length s X).surjective x'
      have := (bad_swList X.length s X _ le_rfl hn (valid_swap s hb) x).1 hx
      rw [hX] at this
      exact iff_not_self this
  rw [valueAt_swList P hsw X.length s X _ le_rfl hs hP (valid_swap s hb), h0, add_zero,
    P.valueAt_desc _ _ hD, stacked_swList P, hk, one_mul]
  intro x hx
  exact not_self_of_bad_swap s l₁ d e l₂ hb hd x ((hX x).1 hx)

/-- The new bad crossings of a swap come in even number. -/
theorem pow_revList {s : OCode} (hP : s.M.Planar) {l₁ : s.Starts} {d e : s.Leg}
    {l₂ : s.Starts} (hb : s.Valid (l₁ ++ d :: e :: l₂)) (hd : s.Desc (l₁ ++ d :: e :: l₂)) :
    P.κ ^ (revList s (l₁ ++ d :: e :: l₂) (l₁ ++ e :: d :: l₂)).length = 1 := by
  have h := pow_len_eq_one P _ (fun e he => ?_) (sum_revList s hP l₁ d e l₂ hb hd)
  · rwa [List.length_map] at h
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
  rcases Int.units_eq_one_or (s.sign x) with h | h <;> simp [h]

/-- `W m` for `m : ℕ`, with `W m - W (m + 1) = κ ^ m (a ^ (-(2 m + 1)) - κ a ^ (2 m + 1))`. -/
noncomputable def wpos : ℕ → R
  | 0 => 0
  | m + 1 => wpos m - P.κ ^ m * (((P.a ^ (-(2 * (m : ℤ) + 1)) : Rˣ) : R) -
      P.κ * ((P.a ^ (2 * (m : ℤ) + 1) : Rˣ) : R))

/-- `W (-m)` for `m : ℕ`. -/
noncomputable def wneg : ℕ → R
  | 0 => 0
  | m + 1 => wneg m + P.κ ^ (m + 1) * (((P.a ^ (2 * (m : ℤ) + 1) : Rˣ) : R) -
      P.κ * ((P.a ^ (-(2 * (m : ℤ) + 1)) : Rˣ) : R))

/-- A Laurent sum with `κ`-weighted differences, defined by recursion (no division). -/
noncomputable def W : ℤ → R
  | Int.ofNat m => wpos P m
  | Int.negSucc m => wneg P (m + 1)

/-- The weighted term `κ ^ |T| (a ^ (-(2 T + 1)) - κ a ^ (2 T + 1))`. -/
noncomputable def wt (T : ℤ) : R :=
  P.κ ^ T.natAbs * (((P.a ^ (-(2 * T + 1)) : Rˣ) : R) - P.κ * ((P.a ^ (2 * T + 1) : Rˣ) : R))

theorem W_step (T : ℤ) : W P T - W P (T + 1) = wt P T := by
  rcases T with k | k
  · change wpos P k - wpos P (k + 1) = _
    simp only [wpos, wt, Int.ofNat_eq_natCast, Int.natAbs_natCast]
    ring
  · rcases k with _ | k
    · change wneg P 1 - wpos P 0 = _
      simp only [wneg, wpos, wt]
      rw [show (Int.negSucc 0).natAbs = 1 from rfl,
        show -(2 * Int.negSucc 0 + 1) = 2 * ((0 : ℕ) : ℤ) + 1 by decide,
        show 2 * Int.negSucc 0 + 1 = -(2 * ((0 : ℕ) : ℤ) + 1) by decide]
      ring
    · change wneg P (k + 2) - wneg P (k + 1) = _
      simp only [wneg, wt]
      rw [show (Int.negSucc (k + 1)).natAbs = k + 2 from rfl,
        show -(2 * Int.negSucc (k + 1) + 1) = 2 * ((k + 1 : ℕ) : ℤ) + 1 by
          simp only [Int.negSucc_eq]; push_cast; ring,
        show 2 * Int.negSucc (k + 1) + 1 = -(2 * ((k + 1 : ℕ) : ℤ) + 1) by
          simp only [Int.negSucc_eq]; push_cast; ring]
      ring

/-- The factor of a term: `1` at a positive crossing, `-κ` at a negative one. -/
def gsign (ε : ℤˣ) : R := if ε = 1 then 1 else -P.κ

/-- The term at a crossing of sign `ε` after prefix sum `T`. -/
noncomputable def term (T : ℤ) (ε : ℤˣ) : R :=
  gsign P ε * (((P.a ^ (-(T + (T + ε))) : Rˣ) : R) - P.κ * ((P.a ^ (T + (T + ε)) : Rˣ) : R))

/-- The `κ`-weighted sum of terms along a list of signs, starting at prefix sum `T`. -/
noncomputable def telK (T : ℤ) : List ℤˣ → R
  | [] => 0
  | ε :: εs => term P T ε + P.κ * telK (T + ε) εs

theorem kpow_natAbs (T : ℤ) (ε : ℤˣ) : P.κ ^ (T + ε).natAbs = P.κ * P.κ ^ T.natAbs := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rcases le_or_gt 0 T with h | h
    · rw [show (T + ((1 : ℤˣ) : ℤ)).natAbs = T.natAbs + 1 by simp; omega, pow_succ, mul_comm]
    · rw [show T.natAbs = (T + ((1 : ℤˣ) : ℤ)).natAbs + 1 by simp; omega, ← pow_succ',
        pow_succ, pow_succ, mul_assoc, P.κκ, mul_one]
  · rcases le_or_gt T 0 with h | h
    · rw [show (T + ((-1 : ℤˣ) : ℤ)).natAbs = T.natAbs + 1 by simp; omega, pow_succ, mul_comm]
    · rw [show T.natAbs = (T + ((-1 : ℤˣ) : ℤ)).natAbs + 1 by simp; omega, ← pow_succ',
        pow_succ, pow_succ, mul_assoc, P.κκ, mul_one]

theorem term_eq (T : ℤ) (ε : ℤˣ) :
    P.κ ^ T.natAbs * term P T ε = W P T - W P (T + ε) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [Units.val_one, W_step, wt, term, gsign, if_pos rfl]
    rw [show T + (T + ((1 : ℤˣ) : ℤ)) = 2 * T + 1 by simp; ring]
    ring
  · have h := W_step P (T + ((-1 : ℤˣ) : ℤ))
    rw [show T + ((-1 : ℤˣ) : ℤ) + 1 = T by simp] at h
    rw [← neg_sub, h, wt, term, gsign, if_neg (by decide), kpow_natAbs,
      show T + (T + ((-1 : ℤˣ) : ℤ)) = 2 * (T + ((-1 : ℤˣ) : ℤ)) + 1 by simp; ring]
    ring

/-- The weighted telescope. -/
theorem telK_eq : ∀ (T : ℤ) (εs : List ℤˣ),
    P.κ ^ T.natAbs * telK P T εs = W P T - W P (T + (εs.map (fun e : ℤˣ => (e : ℤ))).sum)
  | T, [] => by simp [telK]
  | T, ε :: εs => by
    have ih := telK_eq (T + ε) εs
    rw [kpow_natAbs] at ih
    rw [telK, List.map_cons, List.sum_cons, ← add_assoc, mul_add, term_eq]
    linear_combination ih

/-- Signs with zero sum telescope to zero. -/
theorem telK_zero (εs : List ℤˣ) (h : (εs.map (fun e : ℤˣ => (e : ℤ))).sum = 0) :
    telK P 0 εs = 0 := by
  have := telK_eq P 0 εs
  rwa [h, add_zero, sub_self, Int.natAbs_zero, pow_zero, one_mul] at this

/-- The terms along a list, when each has the telescoping form. -/
theorem kSum_eq_telK (A : R) : ∀ k (t : OCode) (xs : List t.M.C) (εs : List ℤˣ) (T : ℤ),
    xs.length ≤ k → εs.length = xs.length →
    (∀ i (hi : i < xs.length) (hε : i < εs.length),
      P.terms P.value (swList i t xs).M (crEquiv i t xs xs[i]) =
        P.z * A * term P (T + ((εs.take i).map fun e : ℤˣ => (e : ℤ)).sum) εs[i]) →
    kSum P k t xs = P.z * A * telK P T εs
  | k + 1, t, x :: xs, ε :: εs, T, hl, he, h => by
    have h0 : P.terms P.value t.M x = P.z * A * term P (T + 0) ε :=
      h 0 (Nat.succ_pos _) (Nat.succ_pos _)
    have ih := kSum_eq_telK A k (t.switch x) xs εs (T + ε) (Nat.le_of_succ_le_succ hl)
      (Nat.succ_injective he) fun i hi hε => by
        have hh := h (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hε)
        refine hh.trans ?_
        rw [List.take_succ_cons]
        simp only [List.map_cons, List.sum_cons, add_assoc]
        rfl
    change P.terms P.value t.M x + P.κ * kSum P k (t.switch x) xs = _
    rw [ih, h0, telK, add_zero]
    ring
  | 0, _, [], [], _, _, _, _ => by simp [kSum, telK]
  | _ + 1, _, [], [], _, _, _, _ => by simp [kSum, telK]
  | _, _, [], _ :: _, _, _, he, _ => absurd he (by simp)
  | _, _, _ :: _, [], _, _, he, _ => absurd he (by simp)
  | 0, _, _ :: _, _ :: _, _, hl, _, _ => absurd hl (by simp)

/-- Iterated start moves. -/
theorem valueAt_move_pow {n : ℕ} (hmv : ∀ t : OCode, t.card = n → P.MoveAt t) (s : OCode)
    (hs : s.card = n) (hP : s.M.Planar) (j : ℕ) :
    ∀ (k : ℕ) (b : s.Starts) (_ : s.Valid b) (h : j < b.length),
      P.valueAt s b = P.valueAt s (b.set j ((s.next ^ k) b[j]))
  | 0, b, _, h => by simp
  | k + 1, b, hb, h => by
    rw [hmv s hs hP b hb j h, valueAt_move_pow hmv s hs hP j k _
      (Params.U2.valid_set s b hb j h) (by simpa using h)]
    simp [pow_succ, Equiv.Perm.mul_apply]

/-- Simple case: the oriented smoothing of the `i`-th term is descending. -/
theorem value_smooth_or {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card = n)
    (hP : s.M.Planar) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
    (hb : s.Valid (l₁ ++ d :: e :: l₂)) (hd : s.Desc (l₁ ++ d :: e :: l₂))
    (hC : ∀ x, ¬ (s.next.SameCycle e (s.underIn x) ∧ s.next.SameCycle e (s.overIn x))) :
    let Y := revList s (l₁ ++ d :: e :: l₂) (l₁ ++ e :: d :: l₂)
    ∀ i (hi : i < Y.length),
      P.value (((swList i s Y).smooth (crEquiv i s Y Y[i])).M) =
        ((P.a ^ s.sw : Rˣ) : R) * P.δ ^ (s.ncomp - 2) * ((P.a ^ (-(((Y.take i).map
          fun x => (s.sign x : ℤ)).sum + ((Y.take (i + 1)).map fun x => (s.sign x : ℤ)).sum)) :
            Rˣ) : R) := by
  intro Y i hi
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
  have hPt := Params.planar_smooth _ (crEquiv i s Y Y[i]) (planar_swList i s Y hP)
  have hc := ncomp_smooth _ _ hnS
  rw [ncomp_swList] at hc
  have hc' : ((swList i s Y).smooth (crEquiv i s Y Y[i])).ncomp - 1 = s.ncomp - 2 := by
    omega
  rw [← ih.indep _ hcard hPt _ β hβ]
  refine (P.valueAt_desc _ _ hβd).trans ?_
  rw [stacked, sw_term s hP l₁ d e l₂ hb hd i hi, hc', sub_sub, sub_eq_add_neg, zpow_add,
    Units.val_mul, mul_right_comm]

/-- Below the level, an even number of switches between two descending codes adds no
`κ`-weighted terms. -/
theorem kSum_zero_lt {n : ℕ} (ih : P.IH n) (t : OCode) (ht : t.card < n) (hP : t.M.Planar)
    (X : List t.M.C) (hS : ∀ x ∈ X, ¬ t.Self x) (hk : P.κ ^ X.length = 1) (β : t.Starts)
    (hβ : t.Valid β) (hd : t.Desc β) (β₂ : (swList X.length t X).Starts)
    (hβ₂ : (swList X.length t X).Valid β₂) (hd₂ : (swList X.length t X).Desc β₂) :
    kSum P X.length t X = 0 := by
  have hsw : ∀ t' : OCode, t'.card = t.card → P.SwitchAt t' := fun t' h =>
    ih.switch t' (h ▸ ht)
  have h1 := valueAt_swList P hsw X.length t X β le_rfl rfl hP hβ
  have hc : (swList X.length t X).card < n := (card_swList _ _ _).trans_lt ht
  rw [P.valueAt_desc t β hd,
    ih.indep _ hc (planar_swList _ _ _ hP) _ _ (valid_bswList _ _ _ _ hβ),
    ← ih.indep _ hc (planar_swList _ _ _ hP) _ β₂ hβ₂, P.valueAt_desc _ _ hd₂,
    stacked_swList P _ _ _ hS, hk, one_mul] at h1
  linear_combination -h1

/-- The terms at a crossing off a closed top or bottom arc are those of the erasure, times
`a ^ kval`. -/
theorem terms_erase_closed {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card ≤ n)
    (hP : s.M.Planar) (B : s.Arc) (hB : B.IsTop ∨ B.IsBottom) (hC : B.Closed) (x : s.M.C)
    (hx : x ∉ B.cross) :
    P.terms P.value s.M x =
      ((P.a ^ Params.U1.kval s B : Rˣ) : R) * P.terms P.value (s.erase B.cross).M ⟨x, hx⟩ := by
  have hE : (s.erase B.cross).M.Planar := Params.P3.planar_erase_closed B hP hC
  have hk : Params.U1.kval s B = s.sw - (s.erase B.cross).sw := by
    have he := Params.U1.sw_erase s B.cross
    unfold Params.U1.kval
    rw [if_pos hC]
    omega
  have key : ∀ b, P.value (s.M.smooth x b) = ((P.a ^ Params.U1.kval s B : Rˣ) : R) *
      P.value ((s.erase B.cross).M.smooth ⟨x, hx⟩ b) := fun b => by
    have h := ClosedComp.term_closed P ih s (s.erase B.cross) hP hE hs B hB (hB.elim (·.1) (·.1)) hC
      (OIso.refl _) x hx b
    rw [ClosedComp.tw_eq, ClosedComp.tw_eq] at h
    change _ = _ * P.value ((s.erase B.cross).M.smooth ⟨x, hx⟩ b) at h
    have e1 : ((P.a ^ s.sw : Rˣ) : R) * ((P.a ^ (-s.sw) : Rˣ) : R) = 1 := by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    have e2 : ((P.a ^ Params.U1.kval s B : Rˣ) : R) =
        ((P.a ^ s.sw : Rˣ) : R) * ((P.a ^ (-(s.erase B.cross).sw) : Rˣ) : R) := by
      rw [hk, ← Units.val_mul, ← zpow_add, sub_eq_add_neg]
    rw [e2, mul_assoc, ← h, ← mul_assoc, e1, one_mul]
  unfold terms
  rw [key false, key true]
  ring

theorem kSum_congr {T T' : OCode} (h : T = T') (k : ℕ) (X : List T.M.C) (X' : List T'.M.C)
    (hX : HEq X X') : kSum P k T X = kSum P k T' X' := by
  subst h
  cases hX
  rfl

/-- The terms along crossings off a closed top or bottom arc are those of its erasure, times
`a ^ kval`. -/
theorem kSum_erase_closed {n : ℕ} (ih : P.IH n) : ∀ (m : ℕ) (s : OCode) (S : Finset s.M.C)
    (B : s.Arc) (X : List {c // c ∉ S}), X.length = m → s.card ≤ n → s.M.Planar →
    (B.IsTop ∨ B.IsBottom) → 0 < B.len → B.cross = S → B.Closed →
    kSum P m s (X.map Subtype.val) =
      ((P.a ^ Params.U1.kval s B : Rˣ) : R) * kSum P m (s.erase S) X
  | 0, s, S, B, X, hm, _, _, _, _, _, _ => by
    rw [List.length_eq_zero_iff.1 hm]
    simp [kSum]
  | m + 1, s, S, B, [], hm, _, _, _, _, _, _ => by simp at hm
  | m + 1, s, S, B, x :: X, hm, hs, hP, hB, hlen, hS, hC => by
    subst hS
    have hx : x.1 ∉ B.cross := x.2
    have hm' : X.length = m := by simpa using hm
    have ih' := kSum_erase_closed ih m (s.switch x.1) B.cross (Params.U1.Sw.swArc x.1 B) X hm'
      hs (Params.planar_switch s x.1 hP)
      (hB.imp (Params.U1.Sw.swArc_top hx hlen) (Params.U1.Sw.swArc_bot hx hlen)) hlen
      (Params.U1.Sw.swArc_cross hx hlen)
      ((Params.U1.Sw.swArc_closed (Params.U1.Sm.start_ne B hx hlen)).2 hC)
    rw [Params.U1.kval_switch B hx hlen] at ih'
    have e1 : kSum P (m + 1) s ((x :: X).map Subtype.val) =
        P.terms P.value s.M x.1 + P.κ * kSum P m (s.switch x.1) (X.map Subtype.val) := rfl
    have e2 : kSum P (m + 1) (s.erase B.cross) (x :: X) =
        P.terms P.value (s.erase B.cross).M x +
          P.κ * kSum P m ((s.erase B.cross).switch x) X := rfl
    have e3 : kSum P m ((s.switch x.1).erase B.cross) X =
        kSum P m ((s.erase B.cross).switch x) X :=
      kSum_congr P (Params.U1.Sw.switch_erase B.cross hx) m X X HEq.rfl
    have e5 := terms_erase_closed P ih s hs hP B hB hC x.1 hx
    have ih'' : kSum P m (s.switch x.1) (X.map Subtype.val) =
        ((P.a ^ Params.U1.kval s B : Rˣ) : R) * kSum P m ((s.switch x.1).erase B.cross) X :=
      ih'
    refine e1.trans (Eq.trans ?_
      (congrArg (fun r => ((P.a ^ Params.U1.kval s B : Rˣ) : R) * r) e2).symm)
    rw [ih'', e3, e5]
    ring

/-- The `κ`-weighted terms of an even number of switches off a closed top or bottom arc
vanish, when the code has a base whose bad crossings lie on the arc, before and after the
switches. -/
theorem kErase_closed {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card ≤ n) (hP : s.M.Planar)
    (B : s.Arc) (hB : B.IsTop ∨ B.IsBottom) (hlen : 0 < B.len) (hC : B.Closed)
    (X : List s.M.C) (hX : X.Nodup) (hXB : ∀ x ∈ X, x ∉ B.cross) (hS : ∀ x ∈ X, ¬ s.Self x)
    (hk : P.κ ^ X.length = 1)
    (β₀ : s.Starts) (h₀ : s.Valid β₀) (hb₀ : ∀ x, s.Bad β₀ x → x ∈ B.cross)
    (β₁ : s.Starts) (h₁ : s.Valid β₁)
    (hb₁ : ∀ x, (swList X.length s X).Bad (bswList X.length s X β₁) (crEquiv X.length s X x) →
      x ∈ B.cross) :
    kSum P X.length s X = 0 := by
  obtain ⟨X', rfl⟩ : ∃ X' : List {c // c ∉ B.cross}, X'.map Subtype.val = X :=
    ⟨X.pmap Subtype.mk hXB, by rw [List.map_pmap]; simp [List.pmap_eq_map]⟩
  have hX' : X'.Nodup := hX.of_map _
  rw [List.length_map] at hk hb₁ ⊢
  rw [kSum_erase_closed P ih X'.length s B.cross B X' rfl hs hP hB hlen rfl hC]
  have hE : (s.erase B.cross).M.Planar := Params.P3.planar_erase_closed B hP hC
  have hpos : 0 < B.cross.card :=
    Finset.card_pos.2 ⟨_, (Params.U2.mem_cross s B _).2 ⟨0, hlen, rfl⟩⟩
  have hcard : (s.erase B.cross).card < n := by
    have h1 : (s.erase B.cross).card = s.card - B.cross.card := LinkCode.card_erase _ _
    have h2 : B.cross.card ≤ s.card := Finset.card_le_univ _
    omega
  obtain ⟨γ₀, hγ₀, hd₀⟩ := erase_swList_bad s B.cross [] β₀ h₀
  obtain ⟨γ₁, hγ₁, hd₁⟩ := erase_swList_bad s B.cross X' β₁ h₁
  have hz : kSum P X'.length (s.erase B.cross) X' = 0 :=
    kSum_zero_lt P ih (s.erase B.cross) hcard hE X'
      (fun x hx => (Params.U2.self_erase s B.cross x).not.2 (hS x.1 (List.mem_map_of_mem hx)))
      hk γ₀ hγ₀ (fun x hx => x.2 (hb₀ x.1 ((hd₀ x).1 hx))) γ₁ hγ₁ (fun x' hx => ?_)
  · rw [hz, mul_zero]
  obtain ⟨x, rfl⟩ := (crEquiv X'.length (s.erase B.cross) X').surjective x'
  exact x.2 (hb₁ x.1 ((hd₁ x).1 hx))

/-- A component before the swapped pair: the terms vanish. -/
theorem kSum_first {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card = n) (hP : s.M.Planar)
    (u : s.Leg) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
    (hb : s.Valid ((u :: l₁) ++ d :: e :: l₂)) (hd : s.Desc ((u :: l₁) ++ d :: e :: l₂)) :
    let Y := revList s ((u :: l₁) ++ d :: e :: l₂) ((u :: l₁) ++ e :: d :: l₂)
    kSum P Y.length s Y = 0 := by
  intro Y
  have hb' : s.Valid (u :: (l₁ ++ d :: e :: l₂)) := hb
  have hT := Params.U2.top_of_first s u (l₁ ++ d :: e :: l₂) hb' _ le_rfl (fun c _ => hd c)
  have hcl : (⟨u, Function.minimalPeriod s.next u⟩ : s.Arc).Closed :=
    Params.U2.pow_period s u
  have hR := (List.pairwise_cons.1 hb'.2.1).1
  have hud : ¬ s.next.SameCycle u d := hR d (by simp)
  have hue : ¬ s.next.SameCycle u e := hR e (by simp)
  refine kErase_closed P ih s hs.le hP _ (Or.inl hT) (Params.U2.periodic s u) hcl Y
    (revList_nodup _ _ _) (fun x hx => ?_)
    (fun x hx => not_self_of_bad_swap s (u :: l₁) d e l₂ hb hd x ((mem_revList _ _ _ _).1 hx))
    (pow_revList P hP hb hd) _ hb (fun x hx => absurd hx (hd x)) _ (valid_swap s hb)
    (fun x hx => absurd hx (Params.U2.bad_revList_swList s (u :: l₁) d e l₂ hb x))
  obtain ⟨h1, h2⟩ := (bad_swap_iff s _ d e l₂ hb hd x).1 ((mem_revList _ _ _ _).1 hx)
  exact Params.U2.not_mem_cross s _ (hb.1 u (by simp)) u (Equiv.Perm.SameCycle.refl _ _) x
    (fun h => hue (h.trans h2.symm)) (fun h => hud (h.trans h1.symm))

/-- A component after the swapped pair: the terms vanish. -/
theorem kSum_last {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card = n) (hP : s.M.Planar)
    (d e : s.Leg) (l₂ : s.Starts) (v : s.Leg)
    (hb : s.Valid ([] ++ d :: e :: (l₂ ++ [v]))) (hd : s.Desc ([] ++ d :: e :: (l₂ ++ [v]))) :
    let Y := revList s ([] ++ d :: e :: (l₂ ++ [v])) ([] ++ e :: d :: (l₂ ++ [v]))
    kSum P Y.length s Y = 0 := by
  intro Y
  have hb' : s.Valid ((d :: e :: l₂) ++ [v]) := hb
  set p := Function.minimalPeriod s.next v
  have hB := Params.U2.bot_of_last s (d :: e :: l₂) v hb' p le_rfl (fun c _ => hd c)
  have hcl : (⟨(s.next ^ (p - p)) v, p⟩ : s.Arc).Closed := by
    show (s.next ^ p) ((s.next ^ (p - p)) v) = (s.next ^ (p - p)) v
    rw [Nat.sub_self, pow_zero, Equiv.Perm.one_apply]
    exact Params.U2.pow_period s v
  have hR := (List.pairwise_append.1 hb'.2.1).2.2
  have hvd : ¬ s.next.SameCycle v d := fun h => hR d (by simp) v (by simp) h.symm
  have hve : ¬ s.next.SameCycle v e := fun h => hR e (by simp) v (by simp) h.symm
  refine kErase_closed P ih s hs.le hP _ (Or.inr hB) (Params.U2.periodic s v) hcl Y
    (revList_nodup _ _ _) (fun x hx => ?_)
    (fun x hx => not_self_of_bad_swap s [] d e _ hb hd x ((mem_revList _ _ _ _).1 hx))
    (pow_revList P hP hb hd) _ hb (fun x hx => absurd hx (hd x)) _ (valid_swap s hb)
    (fun x hx => absurd hx (Params.U2.bad_revList_swList s [] d e _ hb x))
  obtain ⟨h1, h2⟩ := (bad_swap_iff s [] d e _ hb hd x).1 ((mem_revList _ _ _ _).1 hx)
  exact Params.U2.not_mem_cross s _ ((Params.U2.inc_pow s _ v).2 (hb.1 v (by simp))) v
    (Params.U2.sc_pow s v _) x (fun h => hve (h.trans h2.symm)) (fun h => hvd (h.trans h1.symm))

section lobe
variable {s : OCode} (B : s.Arc)

open Classical in
/-- The flow of an arc: `1` on the legs opposite its passes `0, …, len - 1`, `-1` on its passes
`1, …, len`. -/
noncomputable def lflow (u : s.Leg) : ℝ :=
  (if (u.1, u.2 + 2) ∈ B.passes then 1 else 0) - (if s.next.symm u ∈ B.passes then 1 else 0)

theorem lflow_alpha (u : s.Leg) : lflow B (s.M.α u) = - lflow B u := by
  have h1 : s.next.symm (s.M.α u) = (u.1, u.2 + 2) := by
    rw [Equiv.symm_apply_eq, Params.P3.next_apply]
    simp only [add_assoc, show (2 : ZMod 4) + 2 = 0 by decide, add_zero, Prod.mk.eta]
  have h2 : s.next.symm u = ((s.M.α u).1, (s.M.α u).2 + 2) := by
    rw [Equiv.symm_apply_eq, Params.P3.next_apply]
    simp only [add_assoc, show (2 : ZMod 4) + 2 = 0 by decide, add_zero, Prod.mk.eta,
      s.M.α_α]
  unfold lflow
  rw [h1, h2]
  ring

theorem sum_range_shift (n : ℕ) (h : ℕ → ℝ) (hn : h n = h 0) :
    ∑ j ∈ Finset.range n, h (j + 1) = ∑ j ∈ Finset.range n, h j := by
  have a := Finset.sum_range_succ h n
  have b := Finset.sum_range_succ' h n
  linarith

theorem sum_legs_at (c : s.M.C) (Q : Finset s.Leg) :
    ∑ i, (if (c, i) ∈ Q then (1 : ℝ) else 0) = ∑ v ∈ Q, (if v.1 = c then (1 : ℝ) else 0) := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  refine Finset.card_bij (fun i _ => (c, i)) (fun i hi => ?_) (fun _ _ _ _ h => ?_)
    (fun v hv => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simpa using hi
  · exact (Prod.mk.injEq _ _ _ _ ▸ h).2
  · obtain ⟨v1, v2⟩ := v
    simp only [Finset.mem_filter] at hv
    obtain ⟨hv, rfl⟩ := hv
    exact ⟨v2, by simpa using hv, rfl⟩

theorem lflow_vertex (hOK : B.OK) (hw : (B.pass B.len).1 = B.start.1) (c : s.M.C) :
    ∑ i, lflow B (c, i) = 0 := by
  classical
  have hinj : Set.InjOn B.pass (Finset.range B.len) := fun i hi j hj h =>
    hOK.2 i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) h
  have e1 : ∑ i : ZMod 4, (if ((c, i + 2) : s.Leg) ∈ B.passes then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.range B.len, (if (B.pass j).1 = c then (1 : ℝ) else 0) := by
    rw [show (∑ i : ZMod 4, (if ((c, i + 2) : s.Leg) ∈ B.passes then (1 : ℝ) else 0)) =
        ∑ i : ZMod 4, (if ((c, i) : s.Leg) ∈ B.passes then (1 : ℝ) else 0) from
      Fintype.sum_equiv (Equiv.addRight (2 : ZMod 4)) _ _ (fun i => rfl),
      sum_legs_at, Arc.passes, Finset.sum_image hinj]
  have e2 : ∑ i : ZMod 4, (if s.next.symm ((c, i) : s.Leg) ∈ B.passes then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.range B.len, (if (B.pass (j + 1)).1 = c then (1 : ℝ) else 0) := by
    have : ∀ i : ZMod 4, (s.next.symm ((c, i) : s.Leg) ∈ B.passes ↔
        ((c, i) : s.Leg) ∈ B.passes.image s.next) := fun i => by
      rw [Finset.mem_image]
      constructor
      · intro h; exact ⟨_, h, s.next.apply_symm_apply _⟩
      · rintro ⟨v, hv, h⟩; rw [← h, Equiv.symm_apply_apply]; exact hv
    simp only [this]
    rw [sum_legs_at, Finset.sum_image (fun a _ b _ h => s.next.injective h), Arc.passes,
      Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Arc.pass, pow_succ', Equiv.Perm.mul_apply]
    exact if_congr Iff.rfl rfl rfl
  unfold lflow
  rw [Finset.sum_sub_distrib, e1, e2,
    sum_range_shift B.len (fun j => if (B.pass j).1 = c then (1 : ℝ) else 0) (by
      simp only [hw]; rfl), sub_self]

theorem lflow_cycle (hOK : B.OK) (hw : (B.pass B.len).1 = B.start.1) :
    s.M.IsCycle (lflow B) :=
  ⟨lflow_alpha B, lflow_vertex B hOK hw⟩

theorem mem_passes_iff (u : s.Leg) : u ∈ B.passes ↔ ∃ j < B.len, B.pass j = u := by
  unfold Arc.passes
  simp [Finset.mem_image]

theorem sc_pass (j : ℕ) : s.next.SameCycle B.start (B.pass j) :=
  Params.U2.sc_pow s B.start j

variable {B} (hOK : B.OK) (hw : (B.pass B.len).1 = B.start.1) (hne : B.pass B.len ≠ B.start)
include hOK hw hne

omit hOK hne in
/-- Off the first crossing, the arrival and departure passes of the arc agree. -/
theorem symm_mem_iff (u : s.Leg) (hu : u.1 ≠ B.start.1) :
    s.next.symm u ∈ B.passes ↔ u ∈ B.passes := by
  rw [mem_passes_iff, mem_passes_iff]
  constructor
  · rintro ⟨j, hj, hju⟩
    have h1 : B.pass (j + 1) = u := by
      rw [Arc.pass, pow_succ', Equiv.Perm.mul_apply]
      exact (Equiv.eq_symm_apply _).1 hju
    rcases Nat.lt_or_ge (j + 1) B.len with h | h
    · exact ⟨j + 1, h, h1⟩
    · have : j + 1 = B.len := by omega
      rw [this] at h1
      exact absurd (h1 ▸ hw) hu
  · rintro ⟨j, hj, hju⟩
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · exact absurd (hju ▸ rfl : (B.pass 0).1 = u.1) (fun h => hu (h ▸ rfl))
    · refine ⟨j - 1, by omega, ?_⟩
      rw [Equiv.eq_symm_apply, ← hju, Arc.pass, Arc.pass, ← Equiv.Perm.mul_apply, ← pow_succ',
        Nat.sub_add_cancel hpos]

/-- The incoming legs at the first crossing are the first and the last pass. -/
theorem inc_at_start (u : s.Leg) (hu : s.Inc u) (hu1 : u.1 = B.start.1) :
    s.next.SameCycle B.start u := by
  have h0 : s.Inc B.start := hOK.1
  have hl : s.Inc (B.pass B.len) := (Params.U2.inc_pow s _ _).2 hOK.1
  have c0 := Params.U2.inc_cases s _ h0
  have cl := Params.U2.inc_cases s _ hl
  have cu := Params.U2.inc_cases s _ hu
  rw [hw] at cl
  rw [hu1] at cu
  have hsl := sc_pass B B.len
  rcases cu with hu' | hu' <;> rcases c0 with h0' | h0' <;> rcases cl with hl' | hl'
  all_goals first
    | exact absurd (hl'.trans h0'.symm) hne
    | (rw [hu', ← h0']) | (rw [hu', ← hl']; exact hsl)

/-- The jumps of the lobe potential along another cycle at one crossing. -/
theorem lobe_key (e : s.Leg) (he : s.Inc e) (hse : ¬ s.next.SameCycle B.start e) (c : s.M.C) :
    ∑ i : ZMod 4, (if s.next.SameCycle e (c, i) then -lflow B (c, i - 1) else 0) =
      (if s.overIn c ∈ B.passes ∧ s.next.SameCycle e (s.underIn c) then
        (((s.sign c : ℤˣ) : ℤ) : ℝ) else 0) -
      (if s.next.SameCycle e (s.overIn c) ∧ s.underIn c ∈ B.passes then
        (((s.sign c : ℤˣ) : ℤ) : ℝ) else 0) := by
  classical
  by_cases hc : c = B.start.1
  · have hno : ∀ u : s.Leg, u.1 = c → ¬ s.next.SameCycle e u := fun u hu h => by
      have hinc : s.Inc u := Params.P3.inc_of_sameCycle s h.symm he
      exact hse ((inc_at_start hOK hw hne u hinc (hu.trans hc)).trans h.symm)
    rw [Finset.sum_eq_zero fun i _ => if_neg (hno _ rfl),
      if_neg fun h => hno _ (Params.U2.underIn_fst s c) h.2,
      if_neg fun h => hno _ (Params.U2.overIn_fst s c) h.1, sub_self]
  · set p : ZMod 4 → ℝ := fun i => if s.next.SameCycle e (c, i) then 1 else 0 with hpdef
    set q : ZMod 4 → ℝ := fun i => if ((c, i) : s.Leg) ∈ B.passes then 1 else 0 with hqdef
    have hz : ∀ i, s.o.out (c, i) = true → p i = 0 := fun i hi => if_neg fun h => by
      have h1 := Params.P3.out_of_sameCycle s h
      unfold OCode.Inc at he
      rw [h1, he] at hi
      exact absurd hi (by decide)
    have hzq : ∀ i, s.o.out (c, i) = true → q i = 0 := fun i hi => if_neg fun h => by
      obtain ⟨j, -, hj⟩ := (mem_passes_iff B _).1 h
      have : s.Inc (B.pass j) := (Params.U2.inc_pow s _ _).2 hOK.1
      unfold OCode.Inc at this
      rw [hj, hi] at this
      exact absurd this (by decide)
    have hx := Params.P3.cross_sum (fun i => s.o.out (c, i)) (fun i => s.o.opp c i) p q hz hzq
    have lhs : ∑ i : ZMod 4, (if s.next.SameCycle e (c, i) then -lflow B (c, i - 1) else 0) =
        -∑ i, p i * (q (i + 1) - q (i - 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [lflow, p, q]
      rw [show i - 1 + 2 = i + 1 by ring]
      simp only [symm_mem_iff hw ((c, i - 1) : s.Leg) hc]
      split_ifs <;> ring
    rw [lhs, hx, Params.P3.overIn_eq, Params.P3.underIn_eq, Params.P3.ite_and_mul,
      Params.P3.ite_and_mul, Params.P3.sign_real]
    simp only [p, q]
    ring

/-- A lobe against another strand cycle: the signed crossings with the lobe over equal those
with the lobe under. -/
theorem lobe_cross (hP : s.M.Planar) (e : s.Leg) (he : s.Inc e)
    (hse : ¬ s.next.SameCycle B.start e) :
    ∑ c ∈ Finset.univ.filter (fun c => s.overIn c ∈ B.passes ∧
        s.next.SameCycle e (s.underIn c)), (s.sign c : ℤ) =
      ∑ c ∈ Finset.univ.filter (fun c => s.next.SameCycle e (s.overIn c) ∧
        s.underIn c ∈ B.passes), (s.sign c : ℤ) := by
  have hcyc := lflow_cycle B hOK hw
  obtain ⟨W, hW1, hW2⟩ := hP (lflow B) hcyc
  have htel := Params.P3.sum_cycle s e (fun u => W (u.1, u.2 - 1))
  rw [Finset.sum_congr rfl (fun u _ => Params.P3.jump s _ hcyc W hW1 hW2 u),
    Finset.sum_filter, Fintype.sum_prod_type] at htel
  simp only [lobe_key hOK hw hne e he hse, Finset.sum_sub_distrib, sub_eq_zero] at htel
  have : (((∑ c ∈ Finset.univ.filter (fun c => s.overIn c ∈ B.passes ∧
        s.next.SameCycle e (s.underIn c)), (s.sign c : ℤ)) : ℤ) : ℝ) =
      (((∑ c ∈ Finset.univ.filter (fun c => s.next.SameCycle e (s.overIn c) ∧
        s.underIn c ∈ B.passes), (s.sign c : ℤ)) : ℤ) : ℝ) := by
    push_cast
    rw [Finset.sum_filter, Finset.sum_filter]
    exact htel
  exact_mod_cast this

end lobe

/-- Two components: an arc returning to its first crossing on the other strand, over at all its
crossings with the other component or under at all of them, meets it with signs summing to
zero. -/
theorem lobe_sum_zero (s : OCode) (hP : s.M.Planar) (B : s.Arc) (hOK : B.OK)
    (hw : (B.pass B.len).1 = B.start.1) (hne : B.pass B.len ≠ B.start) (h2 : s.ncycles = 2)
    (hu : (∀ c ∈ B.cross, ¬ s.Self c → ∃ i < B.len, B.pass i = s.overIn c) ∨
      (∀ c ∈ B.cross, ¬ s.Self c → ∃ i < B.len, B.pass i = s.underIn c)) :
    ∑ c ∈ B.cross.filter (fun c => ¬ s.Self c), (s.sign c : ℤ) = 0 := by
  obtain ⟨e, he, hse⟩ : ∃ e, s.Inc e ∧ ¬ s.next.SameCycle B.start e := by
    by_contra hcon
    push Not at hcon
    have : s.ncycles ≤ 1 := by
      unfold OCode.ncycles
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
      have hx' := hcon x (by simpa using hx)
      have hy' := hcon y (by simpa using hy)
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => (hy'.symm.trans hx').trans h, fun h => (hx'.symm.trans hy').trans h⟩
    omega
  have key := lobe_cross hOK hw hne hP e he hse
  have hmem : ∀ c, (s.overIn c ∈ B.passes ∨ s.underIn c ∈ B.passes) → c ∈ B.cross := by
    intro c h
    rw [Params.U2.mem_cross]
    rcases h with h | h <;> obtain ⟨j, hj, hjc⟩ := (mem_passes_iff B _).1 h
    · exact ⟨j, hj, by show (B.pass j).1 = c; rw [hjc, Params.U2.overIn_fst]⟩
    · exact ⟨j, hj, by show (B.pass j).1 = c; rw [hjc, Params.U2.underIn_fst]⟩
  have hsc : ∀ u, u ∈ B.passes → s.next.SameCycle B.start u := fun u hu => by
    obtain ⟨j, -, rfl⟩ := (mem_passes_iff B _).1 hu
    exact sc_pass B j
  have hinP : ∀ u, (∃ i < B.len, B.pass i = u) → u ∈ B.passes := fun u h =>
    (mem_passes_iff B _).2 h
  have hcontra : ∀ u, s.next.SameCycle B.start u → s.next.SameCycle e u → False :=
    fun u h1 h2 => hse (h1.trans h2.symm)
  have two : ∀ v, s.Inc v → s.next.SameCycle B.start v ∨ s.next.SameCycle e v := fun v hv =>
    Params.U1.Sm.two_cycles h2 B.start e v hOK.1 he hv hse
  unfold OCode.Self at hu ⊢
  rcases hu with hu | hu
  · have hR : ∑ c ∈ Finset.univ.filter (fun c => s.next.SameCycle e (s.overIn c) ∧
        s.underIn c ∈ B.passes), (s.sign c : ℤ) = 0 := Finset.sum_eq_zero fun c hc => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hns : ¬ s.next.SameCycle (s.underIn c) (s.overIn c) := fun h =>
        hcontra _ (hsc _ hc.2) (hc.1.trans h.symm)
      exact (hcontra _ (hsc _ (hinP _ (hu c (hmem c (Or.inr hc.2)) hns))) hc.1).elim
    rw [hR] at key
    refine Eq.trans ?_ key
    refine Finset.sum_congr (Finset.ext fun c => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hc, hns⟩
      refine ⟨hinP _ (hu c hc hns), ?_⟩
      rcases two _ (Params.P5B.inc_underIn s c) with h | h
      · exact (hns (h.symm.trans (hsc _ (hinP _ (hu c hc hns))))).elim
      · exact h
    · rintro ⟨h1, h2'⟩
      exact ⟨hmem c (Or.inl h1), fun h => hcontra _ (hsc _ h1) (h2'.trans h)⟩
  · have hL : ∑ c ∈ Finset.univ.filter (fun c => s.overIn c ∈ B.passes ∧
        s.next.SameCycle e (s.underIn c)), (s.sign c : ℤ) = 0 :=
      Finset.sum_eq_zero fun c hc => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        have hns : ¬ s.next.SameCycle (s.underIn c) (s.overIn c) := fun h =>
          hcontra _ (hsc _ hc.1) (hc.2.trans h)
        exact (hcontra _ (hsc _ (hinP _ (hu c (hmem c (Or.inl hc.1)) hns))) hc.2).elim
    rw [hL] at key
    refine Eq.trans ?_ key.symm
    refine Finset.sum_congr (Finset.ext fun c => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hc, hns⟩
      refine ⟨?_, hinP _ (hu c hc hns)⟩
      rcases two _ (Params.P5B.inc_overIn s c) with h | h
      · exact (hns ((hsc _ (hinP _ (hu c hc hns))).symm.trans h)).elim
      · exact h
    · rintro ⟨h1, h2'⟩
      exact ⟨hmem c (Or.inr h2'), fun h => hcontra _ (hsc _ h2') (h1.trans h.symm)⟩

/-- A bottom arc can be erased, up to the normalisation. -/
theorem norm_erase_botU {n : ℕ} (ih : P.IH n) (N : OCode) (hN : N.card < n) (A : N.Arc)
    (hA : A.IsBottom) (hP : N.M.Planar) (he : (N.erase A.cross).M.Planar) :
    P.norm N.M = P.norm (N.M.erase A.cross) := by
  cases hm : A.mark with
  | none =>
    obtain ⟨U, hU, hC, hUc⟩ := Params.U1.closed_of_mark_none_bot N A hA hm
    have := ih.cbot N hN hP U hU hC
    rwa [hUc] at this
  | some d =>
    have hN' : (N.erase A.cross).card < n := by
      show Fintype.card (N.M.erase A.cross).C < _
      rw [LinkCode.card_erase]; exact lt_of_le_of_lt (Nat.sub_le _ _) hN
    let A' : (N.erase A.cross).Arc := ⟨d, 0⟩
    have hA'c : ∀ c, c ∉ A'.cross := fun c hc => by
      obtain ⟨j, hj, _⟩ := (Params.U1.mem_cross _ A' c).1 hc
      exact absurd hj (Nat.not_lt_zero _)
    refine ih.bot N (N.erase A.cross) hN hN' hP he A A' hA
      ⟨⟨?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, fun c hc => absurd hc (hA'c c)⟩
      ⟨(Params.U1.eraseNil _ A'.cross hA'c).toIso, ?_⟩
    · obtain ⟨j, hj⟩ := Params.U1.mark_some N A d hm
      show N.o.out (d.1.1, d.2) = false
      rw [hj]; exact (Params.U1.inc_pow N A.start j).2 hA.1.1
    · rw [hm, Params.U1.mark_len_zero _ A' rfl (hA'c _)]
      simp only [Params.U1.eraseNil, OIso.ofLegEquiv, Iso.ofLegEquiv, A']
      exact congrArg some (Prod.ext rfl (add_zero d.2))

/-- The oriented smoothing off a top or bottom arc is that of the erasure, times `a ^ kval`. -/
theorem kterm_or {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card ≤ n) (hP : s.M.Planar)
    (B : s.Arc) (hB : B.IsTop ∨ B.IsBottom) (hlen : 0 < B.len)
    (hE : (s.erase B.cross).M.Planar) (x : s.M.C) (hx : x ∉ B.cross)
    (hk : B.Closed ∨ (s.ncycles = 2 ∧ ¬ s.Self x)) :
    P.value (s.smooth x).M =
      ((P.a ^ Params.U1.kval s B : Rˣ) : R) * P.value ((s.erase B.cross).smooth ⟨x, hx⟩).M := by
  have h0 := Params.U1.Sm.start_ne B hx hlen
  set B' := Params.U1.Sm.liftArc s x B h0 with hB'
  have hcard : (s.smooth x).card < n := by
    show Fintype.card (s.M.smooth x _).C < n
    rw [LinkCode.card_smooth]
    have h1 : 0 < Fintype.card s.M.C := Fintype.card_pos_iff.2 ⟨x⟩
    change Fintype.card s.M.C ≤ n at hs
    omega
  have htP : (s.smooth x).M.Planar := Params.planar_smooth s x hP
  have hES : ((s.erase B.cross).smooth ⟨x, hx⟩).M.Planar := Params.planar_smooth _ _ hE
  obtain ⟨i⟩ := Params.U1.smooth_erase_oiso s B.cross x hx B'.cross
    (Params.U1.Sm.mem_liftArc_cross B hx hlen)
  have hTE : ((s.smooth x).erase B'.cross).M.Planar := (OIso.symm i).toIso.planar hES
  have hcardE : ((s.smooth x).erase B'.cross).card < n := by
    show Fintype.card ((s.smooth x).M.erase B'.cross).C < _
    rw [LinkCode.card_erase]; exact lt_of_le_of_lt (Nat.sub_le _ _) hcard
  have hnorm : P.norm (s.smooth x).M = P.norm ((s.smooth x).erase B'.cross).M := by
    rcases hB with h | h
    · exact BaseMove.norm_erase_topU P ih _ hcard B' (Params.U1.Sm.liftArc_top B hx hlen h) htP hTE
    · exact norm_erase_botU P ih _ hcard B' (Params.U1.Sm.liftArc_bot B hx hlen h) htP hTE
  have hv := P.value_iso_lt ih _ _ hcardE hTE hES i.toIso
  have hsw := Params.U1.sw_erase (s.smooth x) B'.cross
  have hsum := Params.U1.sum_self_lift B (hB.elim (·.1) (·.1)) hx hlen hk
  rw [← hB'] at hsum
  have h1 : (s.smooth x).M.swU = (s.smooth x).sw := (sw_eq_swU _ _).symm
  have h2 : ((s.smooth x).erase B'.cross).M.swU = ((s.smooth x).erase B'.cross).sw :=
    (sw_eq_swU _ _).symm
  unfold norm at hnorm
  rw [h1, h2] at hnorm
  have e1 : ((P.a ^ (s.smooth x).sw : Rˣ) : R) * ((P.a ^ (-(s.smooth x).sw) : Rˣ) : R) = 1 := by
    rw [ClosedComp.zpow_mul, add_neg_cancel, zpow_zero, Units.val_one]
  have hk' : Params.U1.kval s B = (s.smooth x).sw + -((s.smooth x).erase B'.cross).sw := by
    linarith
  calc P.value (s.smooth x).M
      = ((P.a ^ (s.smooth x).sw : Rˣ) : R) *
          (((P.a ^ (-(s.smooth x).sw) : Rˣ) : R) * P.value (s.smooth x).M) := by
        rw [← mul_assoc, e1, one_mul]
    _ = ((P.a ^ (s.smooth x).sw : Rˣ) : R) * (((P.a ^
          (-((s.smooth x).erase B'.cross).sw) : Rˣ) : R) *
            P.value ((s.smooth x).erase B'.cross).M) := by rw [hnorm]
    _ = _ := by rw [← mul_assoc, ClosedComp.zpow_mul, ← hk', hv]

section FlipArc
variable {s : OCode} (g : s.Leg) (B : s.Arc)

/-- The arc, in the code with the component of `g` reversed. -/
def flipArc : (⟨s.M, ClosedComp.flipO s.o g⟩ : OCode).Arc := ⟨B.start, B.len⟩

theorem flipArc_cross : (flipArc g B).cross = B.cross := rfl

variable {g B} (hg : s.Inc g) (hOK : B.OK) (hgB : ¬ s.next.SameCycle B.start g)
include hg hOK hgB

/-- The passes of the arc are off the reversed component. -/
theorem pass_off (j : ℕ) : ¬ s.M.OnComp g (B.pass j) :=
  CompFlip.not_onComp_inc s hg ((Params.U2.inc_pow s _ _).2 hOK.1) fun h =>
    hgB ((sc_pass B j).trans h.symm)

theorem pass_eq_flipLeg (j : ℕ) (v : s.Leg) : B.pass j = CompFlip.flipLeg g v ↔ B.pass j = v := by
  have hj := pass_off hg hOK hgB j
  constructor
  · intro h
    have h' := congrArg (CompFlip.flipLeg g) h
    rw [CompFlip.flipLeg_flipLeg s.o g, CompFlip.flipLeg_of_not g hj] at h'
    exact h'
  · intro h
    rw [← h, CompFlip.flipLeg_of_not g hj]

theorem flipArc_ok : (flipArc g B).OK := by
  refine ⟨?_, hOK.2⟩
  have h := CompFlip.out_flipLeg (CompFlip.reversed_flipO s.o g) B.start
  have h0 : ¬ s.M.OnComp g B.start := pass_off hg hOK hgB 0
  rw [CompFlip.flipLeg_of_not g h0] at h
  exact h.trans hOK.1

omit hOK in
theorem flipArc_top (hB : B.IsTop) : (flipArc g B).IsTop := by
  have hr := CompFlip.reversed_flipO s.o g
  refine ⟨flipArc_ok hg hB.1 hgB, fun c hc => ?_⟩
  obtain ⟨i, hi, h1, h2⟩ := hB.2 c hc
  refine ⟨i, hi, ?_, fun j hj h => h2 j hj ?_⟩
  · rw [CompFlip.overIn_flip hr]
    exact (pass_eq_flipLeg hg hB.1 hgB i _).2 h1
  · rw [CompFlip.underIn_flip hr] at h
    exact (pass_eq_flipLeg hg hB.1 hgB j _).1 h

omit hOK in
theorem flipArc_bot (hB : B.IsBottom) : (flipArc g B).IsBottom := by
  have hr := CompFlip.reversed_flipO s.o g
  refine ⟨flipArc_ok hg hB.1 hgB, fun c hc => ?_⟩
  obtain ⟨j, hj, h1, h2⟩ := hB.2 c hc
  refine ⟨j, hj, ?_, fun i hi h => h2 i hi ?_⟩
  · rw [CompFlip.underIn_flip hr]
    exact (pass_eq_flipLeg hg hB.1 hgB j _).2 h1
  · rw [CompFlip.overIn_flip hr] at h
    exact (pass_eq_flipLeg hg hB.1 hgB i _).1 h

/-- Two components: at a crossing between them, exactly one strand is on the reversed one. -/
theorem onComp_xor (h2 : s.ncycles = 2) (c : s.M.C) (hc : ¬ s.Self c) :
    s.M.OnComp g (c, 0) ↔ ¬ s.M.OnComp g (c, 1) := by
  rw [← CompFlip.onComp_underIn s.o g c, ← CompFlip.onComp_overIn s.o g c]
  have hu := inc_underIn s c
  have hv := inc_overIn s c
  have hgB' : ¬ s.next.SameCycle g B.start := fun h => hgB h.symm
  have two : ∀ v, s.Inc v → s.next.SameCycle g v ∨ s.next.SameCycle B.start v := fun v hv =>
    Params.U1.Sm.two_cycles h2 g B.start v hg hOK.1 hv hgB'
  have off : ∀ v, s.Inc v → s.next.SameCycle B.start v → ¬ s.M.OnComp g v := fun v hv h =>
    CompFlip.not_onComp_inc s hg hv fun h' => hgB (h.trans h'.symm)
  unfold OCode.Self at hc
  rcases two _ hu with h | h <;> rcases two _ hv with h' | h'
  · exact absurd (h.symm.trans h') hc
  · exact ⟨fun _ => off _ hv h', fun _ => Or.inl h⟩
  · exact ⟨fun hh => absurd hh (off _ hu h), fun hh => absurd (Or.inl h') hh⟩
  · exact absurd (h.symm.trans h') hc

omit hg hOK hgB in
/-- At a self-crossing, both strands are on the reversed component or none is. -/
theorem onComp_self (c : s.M.C) (hc : s.Self c) :
    s.M.OnComp g (c, 0) ↔ s.M.OnComp g (c, 1) := by
  rw [← CompFlip.onComp_underIn s.o g c, ← CompFlip.onComp_overIn s.o g c]
  exact ⟨fun h => CompFlip.onComp_of_sc g h hc, fun h => CompFlip.onComp_of_sc g h hc.symm⟩

/-- Reversing the other component keeps the exponent, when the signs of the arc against it
sum to zero. -/
theorem kval_flip (h2 : s.ncycles = 2) (hC : ¬ B.Closed)
    (hz : ∑ c ∈ B.cross.filter (fun c => ¬ s.Self c), (s.sign c : ℤ) = 0) :
    Params.U1.kval ⟨s.M, ClosedComp.flipO s.o g⟩ (flipArc g B) = Params.U1.kval s B := by
  have hr := CompFlip.reversed_flipO s.o g
  have hC' : ¬ (flipArc g B).Closed := hC
  unfold Params.U1.kval
  rw [if_neg hC', if_neg hC]
  have key : ∀ c ∈ B.cross, (((⟨s.M, ClosedComp.flipO s.o g⟩ : OCode).sign c : ℤˣ) : ℤ) =
      (s.sign c : ℤ) - 2 * (if ¬ s.Self c then (s.sign c : ℤ) else 0) := fun c _ => by
    by_cases hc : s.Self c
    · rw [if_neg (not_not.2 hc)]
      have := CompFlip.sign_flip_eq hr c (onComp_self c hc)
      show ((s.M.sign (ClosedComp.flipO s.o g) c : ℤˣ) : ℤ) = _
      rw [this]
      show (s.sign c : ℤ) = _
      ring
    · rw [if_pos hc]
      have := CompFlip.sign_flip_ne hr c (onComp_xor hg hOK hgB h2 c hc)
      show ((s.M.sign (ClosedComp.flipO s.o g) c : ℤˣ) : ℤ) = _
      rw [this, Units.val_neg]
      show -(s.sign c : ℤ) = _
      ring
  refine (Finset.sum_congr (flipArc_cross g B) key).trans ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, hz]
  ring

end FlipArc

/-- Two components: the other smoothing at a crossing joining them, off an open top or bottom
arc whose signs against the other component sum to zero, is that of the erasure, times
`a ^ kval`. -/
theorem kterm_other {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card ≤ n) (hP : s.M.Planar)
    (B : s.Arc) (hB : B.IsTop ∨ B.IsBottom) (hlen : 0 < B.len)
    (hE : (s.erase B.cross).M.Planar) (h2 : s.ncycles = 2) (hC : ¬ B.Closed)
    (hz : ∑ c ∈ B.cross.filter (fun c => ¬ s.Self c), (s.sign c : ℤ) = 0)
    (x : s.M.C) (hx : x ∉ B.cross) (hxs : ¬ s.Self x) :
    P.value (s.M.smooth x (!decide (s.sign x = -1))) =
      ((P.a ^ Params.U1.kval s B : Rˣ) : R) *
        P.value ((s.erase B.cross).M.smooth ⟨x, hx⟩ (!decide (s.sign x = -1))) := by
  have hOK : B.OK := hB.elim (·.1) (·.1)
  obtain ⟨g, hg, hgB⟩ : ∃ g, s.Inc g ∧ ¬ s.next.SameCycle B.start g := by
    by_contra hcon
    push Not at hcon
    have : s.ncycles ≤ 1 := by
      unfold OCode.ncycles
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hb
      have hu' := hcon u (by simpa using hu)
      have hv' := hcon v (by simpa using hv)
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => (hv'.symm.trans hu').trans h, fun h => (hu'.symm.trans hv').trans h⟩
    omega
  have hr := CompFlip.reversed_flipO s.o g
  obtain ⟨b, hb⟩ := Params.valid_exists s
  have h2' : (⟨s.M, ClosedComp.flipO s.o g⟩ : OCode).ncycles = 2 := by
    rw [Params.U2.ncycles_valid _ _ (CompFlip.valid_flip hr b hb), List.length_map,
      ← Params.U2.ncycles_valid s b hb, h2]
  have hxs' : ¬ (⟨s.M, ClosedComp.flipO s.o g⟩ : OCode).Self x :=
    fun h => hxs ((CompFlip.self_flip hr x).1 h)
  have hsign : (⟨s.M, ClosedComp.flipO s.o g⟩ : OCode).sign x = -s.sign x :=
    CompFlip.sign_flip_ne hr x (onComp_xor hg hOK hgB h2 x hxs)
  have hbit : decide ((⟨s.M, ClosedComp.flipO s.o g⟩ : OCode).sign x = -1) =
      !decide (s.sign x = -1) := by
    rw [hsign]
    rcases Int.units_eq_one_or (s.sign x) with h | h <;> rw [h] <;> decide
  have key : P.value (s.M.smooth x (decide ((⟨s.M, ClosedComp.flipO s.o g⟩ : OCode).sign x = -1))) =
      ((P.a ^ Params.U1.kval ⟨s.M, ClosedComp.flipO s.o g⟩ (flipArc g B) : Rˣ) : R) *
        P.value ((s.erase B.cross).M.smooth ⟨x, hx⟩
          (decide ((⟨s.M, ClosedComp.flipO s.o g⟩ : OCode).sign x = -1))) :=
    kterm_or P ih ⟨s.M, ClosedComp.flipO s.o g⟩ hs hP (flipArc g B)
      (hB.imp (flipArc_top hg hgB) (flipArc_bot hg hgB)) hlen hE x hx (Or.inr ⟨h2', hxs'⟩)
  rw [kval_flip hg hOK hgB h2 hC hz, hbit] at key
  exact key

/-- Two components: the terms at a crossing joining them, off a top or bottom arc whose
crossings with the other component have signs summing to zero, are those of the erasure, times
`a ^ kval`. -/
theorem terms_erase_two {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card ≤ n)
    (hP : s.M.Planar) (B : s.Arc) (hB : B.IsTop ∨ B.IsBottom) (hlen : 0 < B.len)
    (hE : (s.erase B.cross).M.Planar) (h2 : s.ncycles = 2)
    (hz : ∑ c ∈ B.cross.filter (fun c => ¬ s.Self c), (s.sign c : ℤ) = 0)
    (x : s.M.C) (hx : x ∉ B.cross) (hxs : ¬ s.Self x) :
    P.terms P.value s.M x =
      ((P.a ^ Params.U1.kval s B : Rˣ) : R) * P.terms P.value (s.erase B.cross).M ⟨x, hx⟩ := by
  by_cases hC : B.Closed
  · exact terms_erase_closed P ih s hs hP B hB hC x hx
  have key : ∀ b, P.value (s.M.smooth x b) = ((P.a ^ Params.U1.kval s B : Rˣ) : R) *
      P.value ((s.erase B.cross).M.smooth ⟨x, hx⟩ b) := fun b => by
    by_cases hb : b = decide (s.sign x = -1)
    · subst hb
      exact kterm_or P ih s hs hP B hB hlen hE x hx (Or.inr ⟨h2, hxs⟩)
    · have hb' : b = !decide (s.sign x = -1) := by
        cases b <;> cases h : decide (s.sign x = -1) <;> simp_all
      subst hb'
      exact kterm_other P ih s hs hP B hB hlen hE h2 hC hz x hx hxs
  unfold terms
  rw [key false, key true]
  ring

/-- Switching along a list does not depend on the orientation. -/
theorem swList_M : ∀ (k : ℕ) (s : OCode) (o' : s.M.Orientation) (xs : List s.M.C),
    (swList k ⟨s.M, o'⟩ xs).M = (swList k s xs).M
  | k + 1, s, o', x :: xs => swList_M k (s.switch x) (o'.switch x) xs
  | 0, _, _, _ => rfl
  | _ + 1, _, _, [] => rfl

theorem crEquiv_heq : ∀ (k : ℕ) (s : OCode) (o' : s.M.Orientation) (xs : List s.M.C)
    (y : s.M.C), HEq (crEquiv k ⟨s.M, o'⟩ xs y) (crEquiv k s xs y)
  | k + 1, s, o', x :: xs, y => crEquiv_heq k (s.switch x) (o'.switch x) xs y
  | 0, _, _, _, _ => HEq.rfl
  | _ + 1, _, _, [], _ => HEq.rfl

/-- Transport of a property of a smoothing along an equality of codes. -/
theorem smooth_transport {M M' : LinkCode} (h : M = M') (c : M.C) (c' : M'.C) (hc : HEq c c')
    (b : Bool) (F : LinkCode → Prop) (hF : F (M.smooth c b)) : F (M'.smooth c' b) := by
  subst h
  cases hc
  exact hF

/-- The list of a swap is sorted by decreasing rank of the over passes. -/
theorem revList_sorted (s : OCode) (b b' : s.Starts) :
    (revList s b b').Pairwise fun a c => s.rank b (s.overIn c) ≤ s.rank b (s.overIn a) := by
  have hs : (revList s b b').Pairwise fun a c =>
      decide (s.rank b (s.overIn c) ≤ s.rank b (s.overIn a)) = true :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp at *; omega)
      (fun a b => by simp; omega) _
  exact hs.imp fun h => of_decide_eq_true h

/-- Two lists without repetition, with the same members, sorted for a relation that is
antisymmetric on them, are equal. -/
theorem eq_of_sorted_mem {α : Type*} (r : α → α → Prop) (l l' : List α) (h : l.Nodup)
    (h' : l'.Nodup) (hmem : ∀ c, c ∈ l ↔ c ∈ l')
    (ha : ∀ a b, a ∈ l → b ∈ l' → r a b → r b a → a = b) (hs : l.Pairwise r)
    (hs' : l'.Pairwise r) : l = l' :=
  List.Perm.eq_of_pairwise ha hs hs' ((List.perm_ext_iff_of_nodup h h').2 hmem)

section RevTerm
variable (s : OCode) (o' : s.M.Orientation) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
  (hr : s.M.Reversed s.o o' e) (hb : s.Valid (l₁ ++ d :: e :: l₂))
  (hC : ∀ x, ¬ (s.next.SameCycle e (s.underIn x) ∧ s.next.SameCycle e (s.overIn x)))
include hb hC

/-- Without self-crossings on the component of `e`, self-crossings are off it. -/
theorem noSelf_onComp (c : s.M.C) (hc : s.Self c) : ¬ s.M.OnComp e (s.underIn c) := by
  intro hon
  have he : s.Inc e := hb.1 e (by simp)
  have h : s.next.SameCycle e (s.underIn c) := by
    by_contra h
    exact CompFlip.not_onComp_inc s he (inc_underIn s c) h hon
  exact hC c ⟨h, h.trans hc⟩

include hr

omit hC in
/-- The over passes on the first swapped component keep their rank under the reversal. -/
theorem rank_over_flip (hd : s.Desc (l₁ ++ d :: e :: l₂)) (c : s.M.C)
    (hc : c ∈ revList s (l₁ ++ d :: e :: l₂) (l₁ ++ e :: d :: l₂)) :
    (⟨s.M, o'⟩ : OCode).rank ((l₁ ++ d :: e :: l₂).map (CompFlip.flipLeg e))
        ((⟨s.M, o'⟩ : OCode).overIn c) =
      s.rank (l₁ ++ d :: e :: l₂) (s.overIn c) := by
  obtain ⟨h1, -⟩ := (bad_swap_iff s l₁ d e l₂ hb hd c).1 ((mem_revList _ _ _ c).1 hc)
  have he : s.Inc e := hb.1 e (List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_cons_self ..)))
  have hoff : ¬ s.M.OnComp e (s.overIn c) :=
    CompFlip.not_onComp_inc s he (inc_overIn s c) fun h => not_sameCycle_de s hb (h1.trans h.symm)
  rw [CompFlip.overIn_flip hr, CompFlip.flipLeg_of_not e hoff]
  exact CompFlip.rank_flip_off (o := s.o) (o' := o') (d := e) _ _ (hb.2.2 _ (inc_overIn s c)) hoff

/-- Reversing the second swapped component keeps the crossings of the swap. -/
theorem mem_revList_flip (c : s.M.C) :
    c ∈ revList ⟨s.M, o'⟩ ((l₁ ++ d :: e :: l₂).map (CompFlip.flipLeg e))
        ((l₁ ++ e :: d :: l₂).map (CompFlip.flipLeg e)) ↔
      c ∈ revList s (l₁ ++ d :: e :: l₂) (l₁ ++ e :: d :: l₂) := by
  rw [mem_revList, mem_revList]
  exact CompFlip.bad_flip hr _ (valid_swap s hb) (noSelf_onComp s l₁ d e l₂ hb hC) c

/-- Reversing the second swapped component keeps the list of the swap. -/
theorem revList_flip (hd : s.Desc (l₁ ++ d :: e :: l₂)) :
    revList ⟨s.M, o'⟩ ((l₁ ++ d :: e :: l₂).map (CompFlip.flipLeg e))
        ((l₁ ++ e :: d :: l₂).map (CompFlip.flipLeg e)) =
      revList s (l₁ ++ d :: e :: l₂) (l₁ ++ e :: d :: l₂) := by
  have hmem := mem_revList_flip s o' l₁ d e l₂ hr hb hC
  refine eq_of_sorted_mem (fun a c => s.rank (l₁ ++ d :: e :: l₂) (s.overIn c) ≤
    s.rank (l₁ ++ d :: e :: l₂) (s.overIn a)) _ _ (revList_nodup _ _ _) (revList_nodup _ _ _)
    hmem (fun a c _ _ h1 h2 => ?_) ?_ (revList_sorted s _ _)
  · have h1' : s.rank (l₁ ++ d :: e :: l₂) (s.overIn c) ≤
        s.rank (l₁ ++ d :: e :: l₂) (s.overIn a) := h1
    have h2' : s.rank (l₁ ++ d :: e :: l₂) (s.overIn a) ≤
        s.rank (l₁ ++ d :: e :: l₂) (s.overIn c) := h2
    have h := rank_inj s (l₁ ++ d :: e :: l₂) hb (s.overIn a) (s.overIn c) (inc_overIn s a)
      (inc_overIn s c) (Nat.le_antisymm h2' h1')
    exact (Params.U2.overIn_fst s a).symm.trans ((congrArg Prod.fst h).trans
      (Params.U2.overIn_fst s c))
  · refine (revList_sorted ⟨s.M, o'⟩ _ _).imp_of_mem fun {a c} ha hc h => ?_
    rw [rank_over_flip s o' l₁ d e l₂ hr hb hd a ((hmem a).1 ha),
      rank_over_flip s o' l₁ d e l₂ hr hb hd c ((hmem c).1 hc)] at h
    exact h

/-- Simple case: the oriented smoothing of the `i`-th term of the code with the second
component reversed is the other smoothing; it has a descending base, the opposite signs
between the two components, and one component fewer. -/
theorem rev_term_flip (hP : s.M.Planar) (hd : s.Desc (l₁ ++ d :: e :: l₂)) :
    let Y := revList s (l₁ ++ d :: e :: l₂) (l₁ ++ e :: d :: l₂)
    ∀ i (hi : i < Y.length),
      ∃ (o : ((swList i s Y).M.smooth (crEquiv i s Y Y[i])
          (!decide ((swList i s Y).sign (crEquiv i s Y Y[i]) = -1))).Orientation)
        (β : OCode.Starts ⟨_, o⟩), (⟨_, o⟩ : OCode).Valid β ∧ (⟨_, o⟩ : OCode).Desc β ∧
        (⟨_, o⟩ : OCode).sw = s.sw + ((Y.take i).map fun x => (s.sign x : ℤ)).sum +
          ((Y.take (i + 1)).map fun x => (s.sign x : ℤ)).sum ∧
        (⟨_, o⟩ : OCode).ncomp + 1 = s.ncomp := by
  intro Y i hi
  have hns := noSelf_onComp s l₁ d e l₂ hb hC
  have hYn : Y.Nodup := revList_nodup _ _ _
  have hb' : (⟨s.M, o'⟩ : OCode).Valid (l₁.map (CompFlip.flipLeg e) ++
      CompFlip.flipLeg e d :: CompFlip.flipLeg e e :: l₂.map (CompFlip.flipLeg e)) := by
    have := CompFlip.valid_flip hr _ hb
    simpa only [List.map_append, List.map_cons] using this
  have hd' : (⟨s.M, o'⟩ : OCode).Desc (l₁.map (CompFlip.flipLeg e) ++
      CompFlip.flipLeg e d :: CompFlip.flipLeg e e :: l₂.map (CompFlip.flipLeg e)) := by
    intro c hc
    have : (⟨s.M, o'⟩ : OCode).Bad ((l₁ ++ d :: e :: l₂).map (CompFlip.flipLeg e)) c := by
      simpa only [List.map_append, List.map_cons] using hc
    exact hd c ((CompFlip.bad_flip hr _ hb hns c).1 this)
  have hC' : ∀ x, ¬ ((⟨s.M, o'⟩ : OCode).next.SameCycle (CompFlip.flipLeg e e)
      ((⟨s.M, o'⟩ : OCode).underIn x) ∧ (⟨s.M, o'⟩ : OCode).next.SameCycle (CompFlip.flipLeg e e)
        ((⟨s.M, o'⟩ : OCode).overIn x)) := by
    rintro x ⟨h1, h2⟩
    rw [CompFlip.underIn_flip hr] at h1
    rw [CompFlip.overIn_flip hr] at h2
    exact hC x ⟨(CompFlip.sc_flipLeg s.o e _ _).1 h1, (CompFlip.sc_flipLeg s.o e _ _).1 h2⟩
  have hY' : revList ⟨s.M, o'⟩ (l₁.map (CompFlip.flipLeg e) ++
      CompFlip.flipLeg e d :: CompFlip.flipLeg e e :: l₂.map (CompFlip.flipLeg e))
      (l₁.map (CompFlip.flipLeg e) ++
      CompFlip.flipLeg e e :: CompFlip.flipLeg e d :: l₂.map (CompFlip.flipLeg e)) = Y := by
    have := revList_flip s o' l₁ d e l₂ hr hb hC hd
    simpa only [List.map_append, List.map_cons] using this
  have hβ := desc_term ⟨s.M, o'⟩ _ _ _ _ hb' hd' hC'
  have hsw := sw_term ⟨s.M, o'⟩ hP _ _ _ _ hb' hd'
  rw [hY'] at hβ hsw
  obtain ⟨β, hβv, hβd⟩ := hβ i hi
  have hsw' := hsw i hi
  have hnS : ¬ s.Self Y[i] := not_self_of_bad_swap s l₁ d e l₂ hb hd _
    ((mem_revList _ _ _ _).1 (List.getElem_mem hi))
  have hsgn : ∀ y ∈ Y, (⟨s.M, o'⟩ : OCode).sign y = -s.sign y := fun y hy => by
    obtain ⟨h1, h2⟩ := (bad_swap_iff s l₁ d e l₂ hb hd y).1 ((mem_revList _ _ _ y).1 hy)
    have hoff : ¬ s.M.OnComp e (s.overIn y) :=
      CompFlip.not_onComp_inc s (hb.1 e (by simp)) (inc_overIn s y) fun h =>
        not_sameCycle_de s hb (h1.trans h.symm)
    refine CompFlip.sign_flip_ne hr y ?_
    rw [← CompFlip.onComp_underIn s.o e y, ← CompFlip.onComp_overIn s.o e y]
    exact ⟨fun _ => hoff, fun _ => Or.inl h2⟩
  have hsg1 : (swList i ⟨s.M, o'⟩ Y).sign (crEquiv i ⟨s.M, o'⟩ Y Y[i]) = -s.sign Y[i] :=
    (sign_swList i ⟨s.M, o'⟩ Y hYn hi).trans (hsgn _ (List.getElem_mem hi))
  have hsg2 : (swList i s Y).sign (crEquiv i s Y Y[i]) = s.sign Y[i] :=
    sign_swList i s Y hYn hi
  have hbit : decide ((swList i ⟨s.M, o'⟩ Y).sign (crEquiv i ⟨s.M, o'⟩ Y Y[i]) = -1) =
      !decide ((swList i s Y).sign (crEquiv i s Y Y[i]) = -1) := by
    rw [hsg1, hsg2]
    rcases Int.units_eq_one_or (s.sign Y[i]) with h | h <;> rw [h] <;> decide
  have hsum : ∀ L : List s.M.C, (∀ y ∈ L, y ∈ Y) →
      (L.map fun x => ((⟨s.M, o'⟩ : OCode).sign x : ℤ)).sum =
        -(L.map fun x => (s.sign x : ℤ)).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a L ih =>
      intro h
      simp only [List.map_cons, List.sum_cons]
      rw [ih fun y hy => h y (List.mem_cons_of_mem _ hy), hsgn a (h a (by simp)),
        Units.val_neg]
      ring
  have hsw0 : (⟨s.M, o'⟩ : OCode).sw = s.sw :=
    (sw_eq_swU s.M o').trans (sw_eq_swU s.M s.o).symm
  have hnc0 : (⟨s.M, o'⟩ : OCode).ncomp = s.ncomp := by
    unfold OCode.ncomp
    rw [Params.U2.ncycles_valid _ _ (CompFlip.valid_flip hr _ hb), List.length_map,
      ← Params.U2.ncycles_valid s _ hb]
  have hxS : ¬ (swList i ⟨s.M, o'⟩ Y).Self (crEquiv i ⟨s.M, o'⟩ Y Y[i]) :=
    (self_swList i ⟨s.M, o'⟩ Y Y[i]).not.2 fun h => hnS ((CompFlip.self_flip hr _).1 h)
  have hnc := ncomp_smooth _ _ hxS
  rw [ncomp_swList, hnc0] at hnc
  have main : ∃ (o : ((swList i ⟨s.M, o'⟩ Y).M.smooth (crEquiv i ⟨s.M, o'⟩ Y Y[i])
      (!decide ((swList i s Y).sign (crEquiv i s Y Y[i]) = -1))).Orientation)
      (β : OCode.Starts ⟨_, o⟩), (⟨_, o⟩ : OCode).Valid β ∧ (⟨_, o⟩ : OCode).Desc β ∧
      (⟨_, o⟩ : OCode).sw = s.sw + ((Y.take i).map fun x => (s.sign x : ℤ)).sum +
        ((Y.take (i + 1)).map fun x => (s.sign x : ℤ)).sum ∧
      (⟨_, o⟩ : OCode).ncomp + 1 = s.ncomp := by
    rw [← hbit]
    refine ⟨((swList i ⟨s.M, o'⟩ Y).smooth (crEquiv i ⟨s.M, o'⟩ Y Y[i])).o, β, hβv, hβd, ?_,
      hnc⟩
    refine hsw'.trans ?_
    rw [hsw0, hsum _ fun y hy => List.mem_of_mem_take hy,
      hsum _ fun y hy => List.mem_of_mem_take hy]
    ring
  exact smooth_transport (swList_M i s o' Y) _ _ (crEquiv_heq i s o' Y Y[i]) _
    (fun N => ∃ (o : N.Orientation) (β : OCode.Starts ⟨N, o⟩), (⟨N, o⟩ : OCode).Valid β ∧
      (⟨N, o⟩ : OCode).Desc β ∧
      (⟨N, o⟩ : OCode).sw = s.sw + ((Y.take i).map fun x => (s.sign x : ℤ)).sum +
        ((Y.take (i + 1)).map fun x => (s.sign x : ℤ)).sum ∧
      (⟨N, o⟩ : OCode).ncomp + 1 = s.ncomp) main

end RevTerm

/-- Simple case: the other smoothing of the `i`-th term has an orientation (the second
component reversed) with a descending base, the opposite signs between the two components, and
one component fewer. -/
theorem rev_term_desc (s : OCode) (hP : s.M.Planar) (l₁ : s.Starts) (d e : s.Leg)
    (l₂ : s.Starts) (hb : s.Valid (l₁ ++ d :: e :: l₂)) (hd : s.Desc (l₁ ++ d :: e :: l₂))
    (hC : ∀ x, ¬ (s.next.SameCycle e (s.underIn x) ∧ s.next.SameCycle e (s.overIn x))) :
    let Y := revList s (l₁ ++ d :: e :: l₂) (l₁ ++ e :: d :: l₂)
    ∀ i (hi : i < Y.length),
      ∃ (o : ((swList i s Y).M.smooth (crEquiv i s Y Y[i])
          (!decide ((swList i s Y).sign (crEquiv i s Y Y[i]) = -1))).Orientation)
        (β : OCode.Starts ⟨_, o⟩), (⟨_, o⟩ : OCode).Valid β ∧ (⟨_, o⟩ : OCode).Desc β ∧
        (⟨_, o⟩ : OCode).sw = s.sw + ((Y.take i).map fun x => (s.sign x : ℤ)).sum +
          ((Y.take (i + 1)).map fun x => (s.sign x : ℤ)).sum ∧
        (⟨_, o⟩ : OCode).ncomp + 1 = s.ncomp :=
  rev_term_flip s (ClosedComp.flipO s.o e) l₁ d e l₂ (CompFlip.reversed_flipO s.o e) hb hC hP hd

/-- Two components: the terms along crossings joining them, off a top or bottom arc whose
crossings with the other component have zero sign sum, are those of the erasure, times
`a ^ kval`. -/
theorem kSum_erase_two {n : ℕ} (ih : P.IH n) : ∀ (m : ℕ) (s : OCode) (S : Finset s.M.C)
    (B : s.Arc) (X : List {c // c ∉ S}), X.length = m → s.card ≤ n → s.M.Planar →
    (B.IsTop ∨ B.IsBottom) → 0 < B.len → B.cross = S → (s.erase S).M.Planar →
    s.ncycles = 2 → (∀ x ∈ X, ¬ s.Self x.1) →
    ∑ c ∈ B.cross, (if ¬ s.Self c then (s.sign c : ℤ) else 0) = 0 →
    kSum P m s (X.map Subtype.val) =
      ((P.a ^ Params.U1.kval s B : Rˣ) : R) * kSum P m (s.erase S) X
  | 0, s, S, B, X, hm, _, _, _, _, _, _, _, _, _ => by
    rw [List.length_eq_zero_iff.1 hm]
    simp [kSum]
  | m + 1, s, S, B, [], hm, _, _, _, _, _, _, _, _, _ => by simp at hm
  | m + 1, s, S, B, x :: X, hm, hs, hP, hB, hlen, hS, hE, h2, hX, hz => by
    subst hS
    have hx : x.1 ∉ B.cross := x.2
    have hm' : X.length = m := by simpa using hm
    have hz' : ∑ c ∈ (Params.U1.Sw.swArc x.1 B).cross, (if ¬ (s.switch x.1).Self c then
        ((s.switch x.1).sign c : ℤ) else 0) = 0 := by
      refine Eq.trans (Finset.sum_congr (Params.U1.Sw.swArc_cross hx hlen) fun c hc => ?_) hz
      by_cases h : s.Self c
      · rw [if_neg (not_not.2 ((self_switch s x.1 c).2 h)), if_neg (not_not.2 h)]
      · rw [if_pos ((self_switch s x.1 c).not.2 h), if_pos h,
          sign_switch_ne s x.1 c (Params.U1.Sw.mem_ne hx hc)]
    have ih' := kSum_erase_two ih m (s.switch x.1) B.cross (Params.U1.Sw.swArc x.1 B) X hm'
      hs (Params.planar_switch s x.1 hP)
      (hB.imp (Params.U1.Sw.swArc_top hx hlen) (Params.U1.Sw.swArc_bot hx hlen)) hlen
      (Params.U1.Sw.swArc_cross hx hlen)
      (by rw [Params.U1.Sw.switch_erase B.cross hx]; exact Params.planar_switch _ _ hE)
      ((ncycles_switch s x.1).trans h2)
      (fun y hy => (self_switch s x.1 y.1).not.2 (hX y (List.mem_cons_of_mem _ hy))) hz'
    rw [Params.U1.kval_switch B hx hlen] at ih'
    have e1 : kSum P (m + 1) s ((x :: X).map Subtype.val) =
        P.terms P.value s.M x.1 + P.κ * kSum P m (s.switch x.1) (X.map Subtype.val) := rfl
    have e2 : kSum P (m + 1) (s.erase B.cross) (x :: X) =
        P.terms P.value (s.erase B.cross).M x +
          P.κ * kSum P m ((s.erase B.cross).switch x) X := rfl
    have e3 : kSum P m ((s.switch x.1).erase B.cross) X =
        kSum P m ((s.erase B.cross).switch x) X :=
      kSum_congr P (Params.U1.Sw.switch_erase B.cross hx) m X X HEq.rfl
    have e5 := terms_erase_two P ih s hs hP B hB hlen hE h2 (by rw [Finset.sum_filter]; exact hz)
      x.1 hx (hX x (by simp))
    have ih'' : kSum P m (s.switch x.1) (X.map Subtype.val) =
        ((P.a ^ Params.U1.kval s B : Rˣ) : R) * kSum P m ((s.switch x.1).erase B.cross) X :=
      ih'
    refine e1.trans (Eq.trans ?_
      (congrArg (fun r => ((P.a ^ Params.U1.kval s B : Rˣ) : R) * r) e2).symm)
    rw [ih'', e3, e5]
    ring

/-- Two components: the `κ`-weighted terms of an even number of switches joining them, off a
top or bottom arc with zero sign sum against the other component, vanish when the code has a
base whose bad crossings lie on the arc, before and after the switches. -/
theorem kErase_two {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card ≤ n) (hP : s.M.Planar)
    (B : s.Arc) (hB : B.IsTop ∨ B.IsBottom) (hlen : 0 < B.len)
    (hE : (s.erase B.cross).M.Planar) (h2 : s.ncycles = 2)
    (hz : ∑ c ∈ B.cross.filter (fun c => ¬ s.Self c), (s.sign c : ℤ) = 0)
    (X : List s.M.C) (hX : X.Nodup) (hXB : ∀ x ∈ X, x ∉ B.cross) (hS : ∀ x ∈ X, ¬ s.Self x)
    (hk : P.κ ^ X.length = 1)
    (β₀ : s.Starts) (h₀ : s.Valid β₀) (hb₀ : ∀ x, s.Bad β₀ x → x ∈ B.cross)
    (β₁ : s.Starts) (h₁ : s.Valid β₁)
    (hb₁ : ∀ x, (swList X.length s X).Bad (bswList X.length s X β₁) (crEquiv X.length s X x) →
      x ∈ B.cross) :
    kSum P X.length s X = 0 := by
  obtain ⟨X', rfl⟩ : ∃ X' : List {c // c ∉ B.cross}, X'.map Subtype.val = X :=
    ⟨X.pmap Subtype.mk hXB, by rw [List.map_pmap]; simp [List.pmap_eq_map]⟩
  rw [List.length_map] at hk hb₁ ⊢
  rw [kSum_erase_two P ih X'.length s B.cross B X' rfl hs hP hB hlen rfl hE h2
    (fun x hx => hS x.1 (List.mem_map_of_mem hx)) (by rw [← Finset.sum_filter]; exact hz)]
  have hpos : 0 < B.cross.card :=
    Finset.card_pos.2 ⟨_, (Params.U2.mem_cross s B _).2 ⟨0, hlen, rfl⟩⟩
  have hcard : (s.erase B.cross).card < n := by
    have h1 : (s.erase B.cross).card = s.card - B.cross.card := LinkCode.card_erase _ _
    have h2 : B.cross.card ≤ s.card := Finset.card_le_univ _
    omega
  obtain ⟨γ₀, hγ₀, hd₀⟩ := erase_swList_bad s B.cross [] β₀ h₀
  obtain ⟨γ₁, hγ₁, hd₁⟩ := erase_swList_bad s B.cross X' β₁ h₁
  have hz : kSum P X'.length (s.erase B.cross) X' = 0 :=
    kSum_zero_lt P ih (s.erase B.cross) hcard hE X'
      (fun x hx => (Params.U2.self_erase s B.cross x).not.2 (hS x.1 (List.mem_map_of_mem hx)))
      hk γ₀ hγ₀ (fun x hx => x.2 (hb₀ x.1 ((hd₀ x).1 hx))) γ₁ hγ₁ (fun x' hx => ?_)
  · rw [hz, mul_zero]
  obtain ⟨x, rfl⟩ := (crEquiv X'.length (s.erase B.cross) X').surjective x'
  exact x.2 (hb₁ x.1 ((hd₁ x).1 hx))

/-- The `κ`-weighted terms of a concatenated list of switches. -/
theorem kSum_append : ∀ (s : OCode) (X₁ X₂ : List s.M.C),
    kSum P (X₁ ++ X₂).length s (X₁ ++ X₂) = kSum P X₁.length s X₁ +
      P.κ ^ X₁.length *
        kSum P X₂.length (swList X₁.length s X₁) (X₂.map (crEquiv X₁.length s X₁))
  | s, [], X₂ => by
    rw [List.length_nil, pow_zero, one_mul]
    change _ = 0 + kSum P X₂.length s (X₂.map (Equiv.refl _))
    rw [zero_add]
    simp
  | s, x :: X₁, X₂ => by
    change P.terms P.value s.M x + P.κ * kSum P (X₁ ++ X₂).length (s.switch x) (X₁ ++ X₂) =
      (P.terms P.value s.M x + P.κ * kSum P X₁.length (s.switch x) X₁) +
        P.κ ^ (X₁.length + 1) * kSum P X₂.length (swList X₁.length (s.switch x) X₁)
          (X₂.map (crEquiv X₁.length (s.switch x) X₁))
    refine (congrArg (fun y => P.terms P.value s.M x + P.κ * y)
      (kSum_append (s.switch x) X₁ X₂)).trans ?_
    rw [pow_succ', mul_add, ← mul_assoc, add_assoc]
    rfl
termination_by _ X₁ => X₁.length
decreasing_by
  all_goals simp_wf
  all_goals exact Nat.le_refl _

/-- Two components, descending with the first over: a crossing that is not a self-crossing
has its over pass on the first and its under pass on the second. -/
theorem over_under_of_not_self (s : OCode) (d e : s.Leg) (hb : s.Valid [d, e])
    (hd : s.Desc [d, e]) (x : s.M.C) (hx : ¬ s.Self x) :
    s.next.SameCycle d (s.overIn x) ∧ s.next.SameCycle e (s.underIn x) := by
  have hcyc : ∀ y, s.Inc y → s.next.SameCycle d y ∨ s.next.SameCycle e y := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := hb.2.2 y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    exacts [Or.inl hzy, Or.inr hzy]
  have hb0 : s.Valid ([] ++ d :: e :: []) := hb
  have hd0 : s.Desc ([] ++ d :: e :: []) := hd
  have hno := desc_not_over s [] d e [] hb0 hd0 x
  unfold OCode.Self at hx
  rcases hcyc _ (inc_overIn s x) with ho | ho <;>
    rcases hcyc _ (inc_underIn s x) with hu | hu
  · exact absurd (hu.symm.trans ho) hx
  · exact ⟨ho, hu⟩
  · exact absurd ⟨ho, hu⟩ hno
  · exact absurd (hu.symm.trans ho) hx

open Params.U2 in
/-- Two components, the second starting at the over pass of a self-crossing `w`: the swap
terms vanish in two lobe stages (bottom lobe after `w`, then top lobe from `w`). -/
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
  have hYS : ∀ x, ¬ s.Self x → x ∈ Y := fun x hx =>
    (hYm x).2 (over_under_of_not_self s d w₁ hb hd x hx)
  have hnc : s.ncycles = 2 := ncycles_valid s [d, w₁] hb
  have hbadY : ∀ x, s.Bad [w₁, d] x ↔ x ∈ Y := fun x => (mem_revList _ _ _ x).symm
  have hsum₁ : (X₁.map fun x => (s.sign x : ℤ)).sum = 0 := by
    have hfin : X₁.toFinset = B₂.cross.filter (fun c => ¬ s.Self c) := by
      ext x
      rw [List.mem_toFinset, hm₁, Finset.mem_filter]
      exact ⟨fun h => ⟨h.2, hSY x h.1⟩, fun h => ⟨hYS x h.2, h.1⟩⟩
    rw [← List.sum_toFinset _ hn₁, hfin]
    refine lobe_sum_zero s hP B₂
      ⟨inc_overIn s w, fun i hi j hj h => pow_inj s w₁
        (by have : B₂.len = m := rfl; omega) (by have : B₂.len = m := rfl; omega) h⟩ ?_ ?_ hnc
      (Or.inr fun c hc hcs => ?_)
    · show ((s.next ^ m) w₁).1 = w₁.1
      rw [hmw, underIn_fst]
      exact (overIn_fst s w).symm
    · show (s.next ^ m) w₁ ≠ w₁
      rw [hmw]
      exact fun h => overIn_ne_underIn s w h.symm
    · obtain ⟨j, hj, hjx⟩ := (hB₂m c (hYS c hcs)).1 hc
      exact ⟨j, hj, hjx⟩
  have hsumY : (Y.map fun x => (s.sign x : ℤ)).sum = 0 := sum_revList s hP [] d w₁ [] hb0 hd0
  have hsum₂ : (X₂.map fun x => (s.sign x : ℤ)).sum = 0 := by
    have h := (hperm.map fun x => (s.sign x : ℤ)).sum_eq
    rw [List.map_append, List.sum_append, hsum₁, zero_add, hsumY] at h
    exact h
  have hsgn : ∀ x, ((s.sign x : ℤ) = 1 ∨ (s.sign x : ℤ) = -1) := fun x => by
    rcases Int.units_eq_one_or (s.sign x) with h | h <;> simp [h]
  have hk₁ : P.κ ^ X₁.length = 1 := by
    have h := pow_len_eq_one P _ (fun e he => ?_) hsum₁
    · rwa [List.length_map] at h
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
    exact hsgn x
  have hk₂ : P.κ ^ X₂.length = 1 := by
    have h := pow_len_eq_one P _ (fun e he => ?_) hsum₂
    · rwa [List.length_map] at h
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
    exact hsgn x
  have hbot : B₁.IsBottom := bot_of_last s [d] w₁ hb (p - m) (by omega) (fun c _ => hd c)
  have hw₁' : (B₁.pass B₁.len).1 = B₁.start.1 := by
    show ((s.next ^ (p - m)) ((s.next ^ (p - (p - m))) w₁)).1 =
      ((s.next ^ (p - (p - m))) w₁).1
    rw [hpos, Nat.sub_add_cancel hmp.le, hpp, hs1, underIn_fst]
    exact overIn_fst s w
  have hne₁ : B₁.pass B₁.len ≠ B₁.start := by
    show (s.next ^ (p - m)) ((s.next ^ (p - (p - m))) w₁) ≠ (s.next ^ (p - (p - m))) w₁
    rw [hpos, Nat.sub_add_cancel hmp.le, hpp, hs1]
    exact overIn_ne_underIn s w
  have hE₁ : (s.erase B₁.cross).M.Planar := by
    exact planar_erase_lobe s hP B₁ hbot.1 hw₁' hne₁
  have hz₁ := lobe_sum_zero s hP B₁ hbot.1 hw₁' hne₁ hnc (Or.inr fun c hc _ => by
    obtain ⟨j, hj, hjc, -⟩ := hbot.2 c hc
    exact ⟨j, hj, hjc⟩)
  have stage1 : kSum P X₁.length s X₁ = 0 := by
    refine kErase_two P ih s hs.le hP B₁ (Or.inr hbot) (show 0 < p - m by omega) hE₁ hnc hz₁
      X₁ hn₁ (fun x hx => hdisj x ((hm₁ x).1 hx).1 ((hm₁ x).1 hx).2)
      (fun x hx => hSY x ((hm₁ x).1 hx).1) hk₁ [d, w₁] hb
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
  have hTop : B₂'.IsTop := by
    refine top_of_first s₂ (f w₁) [f d] hv1 m (by
      have hper : p ≤ Function.minimalPeriod s₂.next (f w₁) := by
        refine Function.IsPeriodicPt.minimalPeriod_le (periodic s₂ (f w₁)) ?_
        have h := pow_period s₂ (f w₁)
        rw [legMap_pow] at h
        have h' := legMap_inj _ _ _ h
        show s.next^[_] w₁ = w₁
        rw [← Equiv.Perm.coe_pow]
        exact h'
      omega) (fun c hc => ?_)
    obtain ⟨x, rfl⟩ := cr.surjective c
    rw [hbad₂]
    intro h
    have hx2 := (hcross x).1 hc
    by_cases hxY : x ∈ Y
    · exact h.1 hxY ((hm₁ x).2 ⟨hxY, hx2⟩)
    · exact hxY (h.2 (fun h1 => hxY ((hm₁ x).1 h1).1))
  have hw₂ : (B₂'.pass B₂'.len).1 = B₂'.start.1 := by
    show ((s₂.next ^ m) (f w₁)).1 = (f w₁).1
    rw [legMap_pow, legMap_fst, legMap_fst, hmw, underIn_fst]
    exact congrArg _ (overIn_fst s w).symm
  have hne₂ : B₂'.pass B₂'.len ≠ B₂'.start := by
    show (s₂.next ^ m) (f w₁) ≠ f w₁
    rw [legMap_pow, hmw]
    exact fun h => overIn_ne_underIn s w (legMap_inj _ _ _ h).symm
  have hE₂ : (s₂.erase B₂'.cross).M.Planar := by
    exact planar_erase_lobe s₂ (planar_swList _ _ _ hP) B₂' hTop.1 hw₂ hne₂
  have hnc₂ : s₂.ncycles = 2 := ncycles_valid s₂ _ hv1
  have hz₂ := lobe_sum_zero s₂ (planar_swList _ _ _ hP) B₂' hTop.1 hw₂ hne₂ hnc₂
    (Or.inl fun c hc _ => by
      obtain ⟨i, hi, hic, -⟩ := hTop.2 c hc
      exact ⟨i, hi, hic⟩)
  have hmem : ∀ x, cr x ∈ X₂.map cr ↔ x ∈ X₂ := fun x =>
    ⟨fun h => by
      obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h
      rwa [cr.injective hyx] at hy, fun h => List.mem_map_of_mem h⟩
  have stage2 : kSum P (X₂.map cr).length s₂ (X₂.map cr) = 0 := by
    refine kErase_two P ih s₂ (by rw [card_swList]; exact hs.le) (planar_swList _ _ _ hP) B₂'
      (Or.inl hTop) hm0 hE₂ hnc₂ hz₂ (X₂.map cr) (hn₂.map cr.injective) (fun x' hx' => ?_)
      (fun x' hx' => ?_) (by rw [List.length_map]; exact hk₂) [f d, f w₁] hv0
      (fun c hc => ?_) [f w₁, f d] hv1 (fun c hc => ?_)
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
    (fun x => hperm.mem_iff.trans (mem_revList _ _ _ x)) ?_ ?_
  · rw [hperm.length_eq]
    exact pow_revList P hP hb0 hd0
  · rw [kSum_append, stage1, zero_add]
    rw [List.length_map] at stage2
    rw [stage2, mul_zero]

/-- A code below the level with a descending base has the stacked value. -/
theorem value_of_desc {n : ℕ} (ih : P.IH n) (N : LinkCode) (hN : N.card < n) (hP : N.Planar)
    (o : N.Orientation) (β : OCode.Starts ⟨N, o⟩) (hβ : (⟨N, o⟩ : OCode).Valid β)
    (hd : (⟨N, o⟩ : OCode).Desc β) : P.value N = P.stacked ⟨N, o⟩ := by
  rw [← ih.indep N hN hP o β hβ, P.valueAt_desc _ _ hd]

/-- Simple case: the other smoothing of the `i`-th term has the stacked value with the opposite
signs between the two components. -/
theorem value_smooth_rev {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card = n)
    (hP : s.M.Planar) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
    (hb : s.Valid (l₁ ++ d :: e :: l₂)) (hd : s.Desc (l₁ ++ d :: e :: l₂))
    (hC : ∀ x, ¬ (s.next.SameCycle e (s.underIn x) ∧ s.next.SameCycle e (s.overIn x))) :
    let Y := revList s (l₁ ++ d :: e :: l₂) (l₁ ++ e :: d :: l₂)
    ∀ i (hi : i < Y.length),
      P.value ((swList i s Y).M.smooth (crEquiv i s Y Y[i])
          (!decide ((swList i s Y).sign (crEquiv i s Y Y[i]) = -1))) =
        ((P.a ^ s.sw : Rˣ) : R) * P.δ ^ (s.ncomp - 2) * ((P.a ^ (((Y.take i).map
          fun x => (s.sign x : ℤ)).sum + ((Y.take (i + 1)).map fun x => (s.sign x : ℤ)).sum) :
            Rˣ) : R) := by
  intro Y i hi
  obtain ⟨o, β, hβ, hβd, hsw, hnc⟩ := rev_term_desc s hP l₁ d e l₂ hb hd hC i hi
  have h1 := LinkCode.card_smooth (swList i s Y).M (crEquiv i s Y Y[i])
    (!decide ((swList i s Y).sign (crEquiv i s Y Y[i]) = -1))
  have h2 : (swList i s Y).card = n := (card_swList i s Y).trans hs
  have h3 : 0 < (swList i s Y).card := Fintype.card_pos_iff.2 ⟨crEquiv i s Y Y[i]⟩
  have hcard : ((swList i s Y).M.smooth (crEquiv i s Y Y[i])
      (!decide ((swList i s Y).sign (crEquiv i s Y Y[i]) = -1))).card < n := by
    change Fintype.card _ < n
    change Fintype.card (swList i s Y).M.C = n at h2
    change 0 < Fintype.card (swList i s Y).M.C at h3
    omega
  have hPt := Params.P3.planar_smooth_code _ (crEquiv i s Y Y[i])
    (!decide ((swList i s Y).sign (crEquiv i s Y Y[i]) = -1)) (planar_swList i s Y hP)
  rw [value_of_desc P ih _ hcard hPt o β hβ hβd, stacked, hsw,
    show (⟨_, o⟩ : OCode).ncomp - 1 = s.ncomp - 2 by omega, add_assoc, zpow_add, Units.val_mul]
  ring

/-- Simple case: each term is `z a ^ sw δ ^ (ncomp - 2)` times the telescope term. -/
theorem terms_simple {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card = n)
    (hP : s.M.Planar) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
    (hb : s.Valid (l₁ ++ d :: e :: l₂)) (hd : s.Desc (l₁ ++ d :: e :: l₂))
    (hC : ∀ x, ¬ (s.next.SameCycle e (s.underIn x) ∧ s.next.SameCycle e (s.overIn x))) :
    let Y := revList s (l₁ ++ d :: e :: l₂) (l₁ ++ e :: d :: l₂)
    ∀ i (hi : i < Y.length),
      P.terms P.value (swList i s Y).M (crEquiv i s Y Y[i]) =
        P.z * (((P.a ^ s.sw : Rˣ) : R) * P.δ ^ (s.ncomp - 2)) *
          term P ((Y.take i).map fun x => (s.sign x : ℤ)).sum (s.sign Y[i]) := by
  intro Y i hi
  have hsg : (swList i s Y).sign (crEquiv i s Y Y[i]) = s.sign Y[i] :=
    sign_swList i s Y (revList_nodup _ _ _) hi
  have hT : ((Y.take (i + 1)).map fun x => (s.sign x : ℤ)).sum =
      ((Y.take i).map fun x => (s.sign x : ℤ)).sum + (s.sign Y[i] : ℤ) := by
    simp only [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
      List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, add_zero]
  have ho : P.value ((swList i s Y).M.smooth (crEquiv i s Y Y[i])
      (decide ((swList i s Y).sign (crEquiv i s Y Y[i]) = -1))) = _ :=
    value_smooth_or P ih s hs hP l₁ d e l₂ hb hd hC i hi
  have hr := value_smooth_rev P ih s hs hP l₁ d e l₂ hb hd hC i hi
  rw [hT] at ho hr
  rw [hsg] at ho hr
  unfold terms term gsign
  generalize ((P.a ^ s.sw : Rˣ) : R) * P.δ ^ (s.ncomp - 2) = A at ho hr ⊢
  generalize ((Y.take i).map fun x => (s.sign x : ℤ)).sum = S at ho hr ⊢
  rcases Int.units_eq_one_or (s.sign Y[i]) with h | h
  · rw [h] at ho hr ⊢
    simp only [show decide ((1 : ℤˣ) = -1) = false from rfl, Bool.not_false] at ho hr
    rw [ho, hr, if_pos rfl]
    ring
  · rw [h] at ho hr ⊢
    simp only [decide_true, Bool.not_true] at ho hr
    rw [ho, hr, if_neg (by decide)]
    linear_combination (-A * P.z * ((P.a ^ (S + (S + ((-1 : ℤˣ) : ℤ))) : Rˣ) : R)) * P.κκ

/-- The simple case: the second swapped component has no self-crossing. -/
theorem kSum_simple {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card = n)
    (hP : s.M.Planar) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
    (hb : s.Valid (l₁ ++ d :: e :: l₂)) (hd : s.Desc (l₁ ++ d :: e :: l₂))
    (hC : ∀ x, ¬ (s.next.SameCycle e (s.underIn x) ∧ s.next.SameCycle e (s.overIn x))) :
    let Y := revList s (l₁ ++ d :: e :: l₂) (l₁ ++ e :: d :: l₂)
    kSum P Y.length s Y = 0 := by
  intro Y
  have hS : ∀ j, (((Y.map s.sign).take j).map fun e : ℤˣ => (e : ℤ)).sum =
      ((Y.take j).map fun x => (s.sign x : ℤ)).sum := by
    intro j
    rw [← List.map_take, List.map_map]
    rfl
  rw [kSum_eq_telK P (((P.a ^ s.sw : Rˣ) : R) * P.δ ^ (s.ncomp - 2)) Y.length s Y
    (Y.map s.sign) 0 le_rfl (List.length_map _) ?_, telK_zero, mul_zero]
  · rw [List.map_map]
    exact sum_revList s hP l₁ d e l₂ hb hd
  intro i hi hε
  rw [terms_simple P ih s hs hP l₁ d e l₂ hb hd hC i hi, zero_add, hS, List.getElem_map]

/-- The descending case of the swap. -/
theorem swap_desc {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hmv : ∀ t : OCode, t.card = n → P.MoveAt t) (s : OCode) (hs : s.card = n)
    (hP : s.M.Planar) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
    (hb : s.Valid (l₁ ++ d :: e :: l₂)) (hd : s.Desc (l₁ ++ d :: e :: l₂)) :
    P.valueAt s (l₁ ++ e :: d :: l₂) = P.stacked s := by
  by_cases hC : ∃ x, s.next.SameCycle e (s.underIn x) ∧ s.next.SameCycle e (s.overIn x)
  swap
  · exact swap_desc_of P hsw s hs hP l₁ d e l₂ hb hd _ (revList_nodup _ _ _)
      (mem_revList _ _ _) (pow_revList P hP hb hd)
      (kSum_simple P ih s hs hP l₁ d e l₂ hb hd fun x hx => hC ⟨x, hx⟩)
  rcases l₁ with _ | ⟨u, l₁⟩
  · rcases List.eq_nil_or_concat' l₂ with rfl | ⟨l₂, v, rfl⟩
    · obtain ⟨w, hwu, hwo, hdw⟩ := Params.U2.desc_move s d e hb hd hC
      obtain ⟨k, -, hk⟩ := Params.U2.exists_lt_period s e (s.overIn w) hwo
      have hmove := valueAt_move_pow P hmv s hs hP 0 k [e, d] (valid_swap s hb) (by simp)
      simp only [List.getElem_cons_zero, List.set_cons_zero] at hmove
      rw [hk] at hmove
      show P.valueAt s [e, d] = _
      rw [hmove]
      exact swap_two P ih hsw s hs hP d w (hwo.symm.trans hwu)
        (Params.U2.valid_pair s d e _ hb hwo) hdw
    · exact swap_desc_of P hsw s hs hP [] d e _ hb hd _ (revList_nodup _ _ _)
        (mem_revList _ _ _) (pow_revList P hP hb hd) (kSum_last P ih s hs hP d e l₂ v hb hd)
  · exact swap_desc_of P hsw s hs hP _ d e l₂ hb hd _ (revList_nodup _ _ _)
      (mem_revList _ _ _) (pow_revList P hP hb hd) (kSum_first P ih s hs hP u l₁ d e l₂ hb hd)

end CompSwap

/-- Swapping adjacent components does not change the value. -/
theorem swap_step {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hmv : ∀ t : OCode, t.card = n → P.MoveAt t) (hfl : ∀ M : LinkCode, M.card = n → P.FlipAt M)
    (s : OCode) (hs : s.card = n) : P.SwapAt s :=
  CompSwap.swap_of_desc P hsw (fun t ht hP l₁ d e l₂ hb hd =>
    CompSwap.swap_desc P ih hsw hmv t ht hP l₁ d e l₂ hb hd) s hs

end KParams

end Khovanov.Code
