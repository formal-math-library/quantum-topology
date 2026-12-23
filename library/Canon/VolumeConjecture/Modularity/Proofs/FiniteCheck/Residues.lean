/-
Residues modulo a prime of the sequences in the sums of small knots.
-/
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.TableArith
import Canon.VolumeConjecture.Modularity.Proofs.ScaledSum
import Mathlib.Algebra.Field.ZMod

/-!
# The ingredients of a check modulo a prime

For a prime `p` and a residue `w` of order `N` a table of `N` places carries a sequence in `ℤ/p`.
The symbols `(v)_i` and the chirps `u ^ i q ^ (i (i - 1) / 2)` are made by one loop each, and
tables are multiplied, convolved and summed as whole numbers.  A sum that is not zero in `ℤ/p` is
not zero at any primitive root in `ℂ`.

## Main definitions

* `VolumeConjecture.ModularityAux.IsTable`: a number carrying a sequence in `ℤ/p`.
* `VolumeConjecture.ModularityAux.symbolUp`, `symbolDown`, `chirp`: the tables of the ingredients.
* `VolumeConjecture.ModularityAux.lowPlaces`, `highPlaces`, `dotTables`: the operations.
* `VolumeConjecture.ModularityAux.IsValidRoot`: the conditions on `(N, p, w)`, decidable.

## Main results

* `VolumeConjecture.ModularityAux.sumAt_ne_zero_of_residue`: the criterion in natural numbers.
-/

open Finset VolumeConjecture.Expansion

open Canon (qPochhammer)

namespace VolumeConjecture.ModularityAux

open TwistCheck

theorem natMod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

/-- The residue of `w ^ e / w ^ d`, for `w` of order `N`. -/
def powRes (N p w e d : ℕ) : ℕ :=
  Nat.mod (Nat.pow w (Nat.mod (Nat.add e (Nat.mul (Nat.sub N 1) d)) N)) p

/-- The table of `(v)_i`, `i < N`, in increasing order. -/
noncomputable def symbolUp (N p v : ℕ) : ℕ :=
  withLit (Nat.add p 1) fun L => upTable p (fun x => Nat.sub L x) v v N

/-- The table of `(v)_(N - 1 - i)`, `i < N`. -/
noncomputable def symbolDown (N p v : ℕ) : ℕ :=
  withLit (Nat.add p 1) fun L => prefixTable p (fun x => Nat.sub L x) v v N

/-- The table of `u ^ i q ^ (i (i - 1) / 2)`, `i < N`. -/
noncomputable def chirp (N p u q : ℕ) : ℕ :=
  upTable p (fun x => x) u q N

/-- The table of `chirp` in decreasing order. -/
noncomputable def chirpDown (N p u q : ℕ) : ℕ :=
  prefixTable p (fun x => x) u q N

/-- The low `N` places of a product of tables, modulo `p`. -/
noncomputable def lowPlaces (N p X : ℕ) : ℕ :=
  modTable p N (Nat.land X (Nat.sub (Nat.pow 2 (Nat.mul 92 N)) 1))

/-- The high `N` places of a product of tables, modulo `p`. -/
noncomputable def highPlaces (N p X : ℕ) : ℕ :=
  modTable p N (Nat.shiftRight X (Nat.mul 92 (Nat.sub N 1)))

/-- The residue of the sum of the products of the places of two tables. -/
noncomputable def dotTables (N p U X : ℕ) : ℕ :=
  Nat.mod (place (Nat.sub N 1) (Nat.mul (ones N) (mulTable p N U X))) p

/-- The product of the primes below `182`. -/
def primorial182 : ℕ :=
  5397346292805549782720214077673687806275517530364350655459511599582614290

/-- The conjunction of `f i`, `i < n`. -/
def allUpTo (f : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec true (fun i r => f i && r) n

/-- `w` has no order properly dividing `N ≤ 640` modulo `p` as far as `i` shows: a proper divisor
of `N` is at most `25` or has a cofactor at most `25`. -/
def orderCheck (N p w i : ℕ) : Bool :=
  Nat.beq i 0 || !Nat.beq (Nat.mod N i) 0 ||
    (Nat.ble N i || !Nat.beq (Nat.mod (Nat.pow w i) p) 1) &&
      (Nat.ble i 1 || !Nat.beq (Nat.mod (Nat.pow w (Nat.div N i)) p) 1)

/-- `p` is a prime below `2 ^ 15` and `w` has order `N ≤ 640` modulo `p`. -/
def IsValidRoot (N p w : ℕ) : Prop :=
  0 < N ∧ N ≤ 640 ∧ 2 ≤ p ∧ p ≤ 2 ^ 15 ∧ (Nat.gcd p primorial182 = 1 ∨ p < 182 ∧ p.minFac = p) ∧
    w < p ∧ w ^ N % p = 1 ∧ allUpTo (orderCheck N p w) 26 = true

instance (N p w : ℕ) : Decidable (IsValidRoot N p w) := by
  unfold IsValidRoot
  infer_instance

theorem of_allUpTo {f : ℕ → Bool} : ∀ {n : ℕ}, allUpTo f n = true → ∀ i < n, f i = true
  | 0, _, i, hi => absurd hi i.not_lt_zero
  | n + 1, h, i, hi => by
    rw [show allUpTo f (n + 1) = (f n && allUpTo f n) from rfl, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact of_allUpTo h.2 i hi
    · exact h.1

theorem IsValidRoot.prime {N p w : ℕ} (h : IsValidRoot N p w) : p.Prime := by
  obtain ⟨-, -, hp, hp', hd, -⟩ := h
  rcases hd with hd | ⟨-, hd⟩
  · by_contra hnp
    have h1 := Nat.minFac_prime (show p ≠ 1 by omega)
    have h2 := Nat.minFac_sq_le_self (by omega) hnp
    have h3 : p.minFac < 182 := by nlinarith
    have h4 : p.minFac ∣ primorial182 :=
      (show ∀ r < 182, r.Prime → r ∣ primorial182 by decide +kernel) _ h3 h1
    have h5 := Nat.dvd_gcd (Nat.minFac_dvd p) h4
    rw [hd, Nat.dvd_one] at h5
    exact h1.ne_one h5
  · exact hd ▸ Nat.minFac_prime (by omega)

variable {N p w : ℕ} [Fact p.Prime]

theorem IsValidRoot.isPrimitiveRoot (h : IsValidRoot N p w) :
    IsPrimitiveRoot (w : ZMod p) N := by
  obtain ⟨hN, hN', hp, -, -, -, hw, hall⟩ := h
  have hne : ∀ i < 26, 1 ≤ i → N % i = 0 →
      (i < N → w ^ i % p ≠ 1) ∧ (2 ≤ i → w ^ (N / i) % p ≠ 1) := fun i hi h1 h2 => by
    have h3 := of_allUpTo hall i hi
    have hb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by
      simp [e] at h
    simp only [orderCheck, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at h3
    replace h3 : (i = 0 ∨ N % i ≠ 0) ∨
        (N ≤ i ∨ w ^ i % p ≠ 1) ∧ (i ≤ 1 ∨ w ^ (N / i) % p ≠ 1) :=
      h3.imp (Or.imp Nat.eq_of_beq_eq_true hb) (And.imp (Or.imp_right hb) (Or.imp_right hb))
    obtain h3 | ⟨h3, h4⟩ := h3
    · omega
    · exact ⟨fun h => h3.resolve_left (by omega), fun h => h4.resolve_left (by omega)⟩
  have hpow : ∀ l, (w : ZMod p) ^ l = 1 ↔ w ^ l % p = 1 := fun l => by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (show 1 < p by omega)]
  have hfin : (w : ZMod p) ^ N = 1 := (hpow N).2 hw
  refine IsPrimitiveRoot.iff_orderOf.2 ?_
  obtain ⟨e, he⟩ := orderOf_dvd_of_pow_eq_one hfin
  have hd := pow_orderOf_eq_one (w : ZMod p)
  generalize orderOf (w : ZMod p) = d at he hd
  by_contra hdN
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at he; omega
  have he2 : 2 ≤ e := by
    rcases e with _ | _ | e
    · simp at he; omega
    · exact absurd (by simpa using he.symm) hdN
    · omega
  rcases Nat.lt_or_ge d 26 with hd' | hd'
  · exact (hne d hd' hd0 (Nat.mod_eq_zero_of_dvd ⟨e, he⟩)).1 (by nlinarith) ((hpow d).1 hd)
  · refine (hne e (by nlinarith) (by omega) (Nat.mod_eq_zero_of_dvd ⟨d, by rw [he, mul_comm]⟩)).2
      he2 ?_
    rw [he, Nat.mul_div_cancel _ (by omega)]
    exact (hpow d).1 hd

/-- The residue of a power. -/
theorem cast_powRes (h : IsValidRoot N p w) (e d : ℕ) :
    (powRes N p w e d : ZMod p) = (w : ZMod p) ^ ((e : ℤ) - d) := by
  have : NeZero N := ⟨h.1.ne'⟩
  show ((w ^ ((e + (N - 1) * d) % N) % p : ℕ) : ZMod p) = _
  rw [ZMod.natCast_mod, Nat.cast_pow, ← zpow_natCast]
  refine Canon.Kashaev.zpow_eq_zpow h.isPrimitiveRoot
    ⟨(d : ℤ) - ((e + (N - 1) * d) / N : ℕ), ?_⟩
  have h1 := congrArg (fun t : ℕ => (t : ℤ)) (Nat.mod_add_div (e + (N - 1) * d) N)
  have hN : 1 ≤ N := h.1
  push_cast [Nat.cast_sub hN] at h1 ⊢
  linarith

/-- The residue of the inverse root. -/
theorem cast_powRes_inv (h : IsValidRoot N p w) :
    (powRes N p w 0 1 : ZMod p) = (w : ZMod p)⁻¹ := by
  rw [cast_powRes h]
  simp

/-- The residue of minus one. -/
theorem cast_pred : ((Nat.sub p 1 : ℕ) : ZMod p) = -1 := by
  show ((p - 1 : ℕ) : ZMod p) = -1
  rw [Nat.cast_sub (Fact.out : p.Prime).one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]

/-- The table `T` carries the residues `f i`, `i < N`. -/
def IsTable (N T : ℕ) (f : ℕ → ZMod p) : Prop :=
  T = digits (fun i => (f i).val) N

omit [Fact p.Prime] in
theorem IsTable.congr {T : ℕ} {f g : ℕ → ZMod p} (hT : IsTable N T f) (h : ∀ i < N, f i = g i) :
    IsTable N T g :=
  hT.trans (digits_congr fun i hi => by rw [h i hi])

/-- A table of numbers below `p`. -/
theorem isTable_digits {c : ℕ → ℕ} {f : ℕ → ZMod p} (hc : ∀ i < N, c i < p)
    (hf : ∀ i < N, (c i : ZMod p) = f i) : IsTable N (digits c N) f :=
  digits_congr fun i hi => by rw [← hf i hi, ZMod.val_cast_of_lt (hc i hi)]

/-- The residue of a product of the arguments `1 - v q ^ t`. -/
theorem cast_prefixRes_sub (v q i : ℕ) :
    (prefixRes p (fun x => Nat.sub (Nat.add p 1) x) v q i : ZMod p) =
      ∏ t ∈ range i, (1 - (v : ZMod p) * (q : ZMod p) ^ t) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [cast_prefixRes (ZMod.natCast_self p)]
  refine prod_congr rfl fun t _ => ?_
  show ((p + 1 - stepRes p v q t : ℕ) : ZMod p) = _
  rw [Nat.cast_sub (by have := stepRes_lt hp v q t; omega), cast_stepRes (ZMod.natCast_self p)]
  simp

theorem isTable_symbolUp (v : ℕ) :
    IsTable N (symbolUp N p v) fun i => qPochhammer (v : ZMod p) i := by
  rw [symbolUp, withLit_eq, upTable_eq]
  refine isTable_digits (fun i _ => prefixRes_lt (Fact.out : p.Prime).pos _ _ _ _) fun i _ => ?_
  rw [cast_prefixRes_sub, qPochhammer]
  exact prod_congr rfl fun t _ => by rw [pow_succ']

theorem isTable_symbolDown (v : ℕ) :
    IsTable N (symbolDown N p v) fun i => qPochhammer (v : ZMod p) (N - 1 - i) := by
  rw [symbolDown, withLit_eq, prefixTable_eq_digits]
  refine isTable_digits (fun i _ => prefixRes_lt (Fact.out : p.Prime).pos _ _ _ _) fun i _ => ?_
  rw [cast_prefixRes_sub, qPochhammer]
  exact prod_congr rfl fun t _ => by rw [pow_succ']

/-- The number `m (m - 1) / 2`. -/
def tri (m : ℕ) : ℕ :=
  Nat.div (Nat.mul m (Nat.sub m 1)) 2

theorem two_mul_tri (m : ℕ) : 2 * (tri m : ℤ) = m * ((m : ℤ) - 1) := by
  rcases m with _ | m
  · simp [tri]
  have h : 2 * ((m + 1) * m / 2) = (m + 1) * m :=
    Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd)
  show 2 * (((m + 1) * m / 2 : ℕ) : ℤ) = _
  rw [← Nat.cast_ofNat (R := ℤ), ← Nat.cast_mul, h]
  push_cast
  ring

theorem cast_tri (m : ℕ) : ((tri m : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  have h := congrArg (fun t : ℤ => (t : ℚ)) (two_mul_tri m)
  push_cast at h
  linarith

theorem tri_succ (m : ℕ) : tri (m + 1) = tri m + m := by
  have h1 := two_mul_tri (m + 1)
  have h2 := two_mul_tri m
  push_cast at h1
  linarith

theorem cast_prefixRes_id (u q i : ℕ) :
    (prefixRes p (fun x => x) u q i : ZMod p) = (u : ZMod p) ^ i * (q : ZMod p) ^ tri i := by
  rw [cast_prefixRes (ZMod.natCast_self p)]
  simp only [cast_stepRes (ZMod.natCast_self p)]
  induction i with
  | zero => rw [show tri 0 = 0 from rfl]; simp
  | succ i ih =>
    rw [prod_range_succ, ih, tri_succ, pow_succ, pow_add]
    ring

theorem isTable_chirp (u q : ℕ) :
    IsTable N (chirp N p u q) fun i => (u : ZMod p) ^ i * (q : ZMod p) ^ tri i := by
  rw [chirp, upTable_eq]
  exact isTable_digits (fun i _ => prefixRes_lt (Fact.out : p.Prime).pos _ _ _ _) fun i _ =>
    cast_prefixRes_id u q i

theorem isTable_chirpDown (u q : ℕ) :
    IsTable N (chirpDown N p u q) fun i =>
      (u : ZMod p) ^ (N - 1 - i) * (q : ZMod p) ^ tri (N - 1 - i) := by
  rw [chirpDown, prefixTable_eq_digits]
  exact isTable_digits (fun i _ => prefixRes_lt (Fact.out : p.Prime).pos _ _ _ _) fun i _ =>
    cast_prefixRes_id u q _

theorem IsTable.mul (h : IsValidRoot N p w) {T U : ℕ} {f g : ℕ → ZMod p} (hT : IsTable N T f)
    (hU : IsTable N U g) : IsTable N (mulTable p N T U) fun i => f i * g i := by
  subst hT hU
  rw [mulTable_digits (Fact.out : p.Prime).pos h.2.2.2.1 (fun i _ => ZMod.val_lt _)
    fun i _ => ZMod.val_lt _]
  exact digits_congr fun i _ => (ZMod.val_mul _ _).symm

omit [Fact p.Prime] in
/-- The coefficient of index `t` of a product of two tables. -/
theorem digits_mul_val (f g : ℕ → ZMod p) :
    digits (fun i => (f i).val) N * digits (fun i => (g i).val) N = digits (fun t =>
      ∑ i ∈ range N, if i ≤ t ∧ t - i < N then (f i).val * (g (t - i)).val else 0) (N + N) :=
  digits_mul_digits _ _ _ _

/-- A coefficient of a product of two tables is small. -/
theorem coeff_le (h : IsValidRoot N p w) (f g : ℕ → ZMod p) (t : ℕ) :
    (∑ i ∈ range N, if i ≤ t ∧ t - i < N then (f i).val * (g (t - i)).val else 0) ≤
      640 * (p * p) := by
  refine (sum_le_card_nsmul _ _ (p * p) fun i _ => ?_).trans ?_
  · split_ifs
    · exact Nat.mul_le_mul (ZMod.val_lt _).le (ZMod.val_lt _).le
    · exact Nat.zero_le _
  · rw [card_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ h.2.1

/-- The coefficients fit in the places. -/
theorem coeff_lt (h : IsValidRoot N p w) (f g : ℕ → ZMod p) (t : ℕ) :
    (∑ i ∈ range N, if i ≤ t ∧ t - i < N then (f i).val * (g (t - i)).val else 0) <
      2 ^ tableWidth :=
  ((coeff_le h f g t).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul h.2.2.2.1 h.2.2.2.1))).trans_lt
    (by norm_num [tableWidth])

/-- **The sums of the products whose indices add up to `t < N`.** -/
theorem IsTable.convolve (h : IsValidRoot N p w) {T U : ℕ} {f g : ℕ → ZMod p}
    (hT : IsTable N T f) (hU : IsTable N U g) :
    IsTable N (lowPlaces N p (Nat.mul T U)) fun t => ∑ i ∈ range (t + 1), f i * g (t - i) := by
  subst hT hU
  rw [lowPlaces, Nat.mul_eq, digits_mul_val]
  show IsTable N (modTable p N (_ &&& 2 ^ (92 * N) - 1)) _
  rw [digits_land_low fun i _ => coeff_lt h f g i, modTable_digits (Fact.out : p.Prime).pos
    h.2.2.2.1 fun i _ => coeff_le h f g i]
  refine isTable_digits (fun i _ => Nat.mod_lt _ (Fact.out : p.Prime).pos) fun t ht => ?_
  rw [ZMod.natCast_mod, ← sum_filter, Nat.cast_sum]
  refine sum_congr ?_ fun i _ => by simp
  ext i
  simp only [mem_filter, mem_range]
  omega

/-- **The sums of the products whose indices differ by `t < N`**, from the first sequence
reversed. -/
theorem IsTable.correlate (h : IsValidRoot N p w) {T U : ℕ} {f g : ℕ → ZMod p}
    (hT : IsTable N T fun i => f (N - 1 - i)) (hU : IsTable N U g) :
    IsTable N (highPlaces N p (Nat.mul T U)) fun t => ∑ i ∈ range (N - t), f i * g (i + t) := by
  subst hT hU
  have hN := h.1
  rw [highPlaces, Nat.mul_eq, digits_mul_val]
  show IsTable N (modTable p N (_ >>> (92 * (N - 1)))) _
  rw [show N + N = (N - 1) + (N + 1) by omega, digits_shiftRight fun i _ => coeff_lt h _ g i,
    digits, sum_range_succ,
    show (∑ i ∈ range N, if i ≤ N - 1 + N ∧ N - 1 + N - i < N then
        (f (N - 1 - i)).val * (g (N - 1 + N - i)).val else 0) = 0 from
      sum_eq_zero fun i hi => if_neg (by rw [mem_range] at hi; omega), zero_mul, add_zero,
    ← digits, modTable_digits (Fact.out : p.Prime).pos h.2.2.2.1 fun i _ => coeff_le h _ g _]
  refine isTable_digits (fun i _ => Nat.mod_lt _ (Fact.out : p.Prime).pos) fun t ht => ?_
  rw [ZMod.natCast_mod, ← sum_filter, Nat.cast_sum]
  refine sum_nbij' (fun i => N - 1 - i) (fun i => N - 1 - i) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mem_filter, mem_range] <;> intro i hi
  · omega
  · omega
  · omega
  · omega
  · rw [show N - 1 + t - i = N - 1 - i + t by omega]
    simp

/-- **The sum of the products.** -/
theorem IsTable.cast_dot (h : IsValidRoot N p w) {T U : ℕ} {f g : ℕ → ZMod p}
    (hT : IsTable N T f) (hU : IsTable N U g) :
    (dotTables N p T U : ZMod p) = ∑ i ∈ range N, f i * g i := by
  have hN := h.1
  have hTU := hT.mul h hU
  rw [IsTable] at hTU
  rw [dotTables, hTU, ones_eq]
  show ((place (N - 1) (digits (fun _ => 1) N * digits _ N) % p : ℕ) : ZMod p) = _
  rw [ZMod.natCast_mod, place_digits_mul (fun i _ => (Fact.out : p.Prime).one_lt)
    (fun i _ => ZMod.val_lt _) ((Nat.mul_le_mul h.2.1 (Nat.mul_le_mul h.2.2.2.1 h.2.2.2.1)).trans
      (by norm_num [tableWidth])), Nat.cast_sum, ← sum_range_reflect (fun i => f i * g i)]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [if_pos (by omega)]
  simp

/-- The inverse of a root of order `N`. -/
theorem pow_pred_eq_inv {F : Type*} [Field F] {q : F} (hq : IsPrimitiveRoot q N) (hN : 0 < N) :
    q ^ (N - 1) = q⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← pow_succ, Nat.sub_add_cancel (by omega), hq.pow_eq_one]

/-- The scaled sum with integral exponents. -/
theorem scaledSum_eq_sum_zpow {n : ℕ} (D : DilogData n) {F : Type*} [Field F] {q : F}
    (hq : IsPrimitiveRoot q N) (hN : 0 < N) :
    scaledSum D N q = ∑ k ∈ D.indices N,
      (∏ j, scaledSymbol N q (D.term j).sign ((D.term j).index N k).toNat) *
        ((-1) ^ signExponent D k * q ^ powerExponent D k) := by
  have : NeZero N := ⟨hN.ne'⟩
  refine sum_congr rfl fun k _ => ?_
  congr 2
  · rcases Int.natAbs_eq (signExponent D k) with h | h <;> conv_rhs => rw [h]
    · rw [zpow_natCast]
    · rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  · rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact Canon.Kashaev.zpow_eq_zpow hq ⟨-(powerExponent D k / N), by rw [Int.emod_def]; ring⟩

/-- **The criterion in natural numbers.** -/
theorem sumAt_ne_zero_of_residue {n : ℕ} {D : DilogData n} (h : IsValidRoot N p w) {value : ℕ}
    (hv : value % p ≠ 0) (he : (value : ZMod p) = scaledSum D N (w : ZMod p)) {z : ℂ}
    (hz : IsPrimitiveRoot z N) : sumAt D N z ≠ 0 := by
  refine sumAt_ne_zero_of_scaledSum h.1 hz (h.isPrimitiveRoot.isRoot_cyclotomic h.1) ?_
  rw [← he, Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd => hv (Nat.mod_eq_zero_of_dvd hd)

/-- A check of a list by a check of its first `k` members and one of the others; each then has a
kernel evaluation, and a cache, of its own. -/
theorem forall_mem_of_take_drop {α : Type*} {l : List α} {P : α → Prop} (k : ℕ)
    (h₁ : ∀ c ∈ l.take k, P c) (h₂ : ∀ c ∈ l.drop k, P c) : ∀ c ∈ l, P c := fun c hc => by
  rw [← List.take_append_drop k l, List.mem_append] at hc
  exact hc.elim (h₁ c) (h₂ c)

/-- A list of certificates `(N, p, w)` for `a ≤ N < a + m` shows that the sums do not vanish. -/
theorem sumAt_ne_zero_of_certificates {n : ℕ} (D : DilogData n) (value : ℕ → ℕ → ℕ → ℕ)
    (hvalue : ∀ {N p w : ℕ} [Fact p.Prime], IsValidRoot N p w →
      (value N p w : ZMod p) = scaledSum D N (w : ZMod p))
    {l : List (ℕ × ℕ × ℕ)} {a m : ℕ} (hl : l.map Prod.fst = List.range' a m)
    (hc : ∀ c ∈ l, IsValidRoot c.1 c.2.1 c.2.2 ∧ value c.1 c.2.1 c.2.2 % c.2.1 ≠ 0)
    {N : ℕ} (ha : a ≤ N) (hm : N < a + m) {z : ℂ} (hz : IsPrimitiveRoot z N) :
    sumAt D N z ≠ 0 := by
  have hN : N ∈ l.map Prod.fst := hl ▸ List.mem_range'_1.2 ⟨ha, hm⟩
  obtain ⟨⟨N', p, w⟩, hmem, rfl⟩ := List.mem_map.1 hN
  obtain ⟨hv, hne⟩ := hc _ hmem
  have : Fact p.Prime := ⟨hv.prime⟩
  exact sumAt_ne_zero_of_residue hv hne (hvalue hv) hz

end VolumeConjecture.ModularityAux
