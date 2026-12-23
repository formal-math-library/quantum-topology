/-
The residues of the sums of the knot 6₃ of bounded level.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Data
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.Residues

/-!
# The sum of `6₃` modulo a prime

The three indices of this sum are coupled in a cycle.  With `T m = m (m - 1) / 2` the exponent
splits as `b j - a b = T (b + j) + T a - T (j) - T (a + b)`, so that the sum is
`∑ G j ∑ U b R (b + j) C (b, j)`, where `C (b, j) = ∑ F a S (a + b)`, `a ≤ j`, grows with `j` by a
multiple of a shift of one sequence.  The index `b` runs over the places of tables: the inner
sum is one place of a product and the factor `U b` is applied by masks of its bits, made once, so
the kernel does `O(N log p)` operations.

## Main results

* `VolumeConjecture.ModularityAux.SixThree.cast_value`: the residue is that of the scaled sum.
* `VolumeConjecture.ModularityAux.SixThree.sumAt_ne_zero`: the sums of bounded level do not vanish.
-/

open Finset VolumeConjecture.Expansion

open Canon (qPochhammer)

namespace VolumeConjecture.ModularityAux.SixThree

open TwistCheck

open Expansion.SixThree (sumData mem_indices)

/-- The value of `cont` at the function taking a table `X` to `acc X` times `2 ^ K` plus its
placewise products with the low `K` bits of `U`; the masks of the bits are bound once. -/
noncomputable def withFactor (E U K : ℕ) (cont : (ℕ → ℕ) → ℕ) : (ℕ → ℕ) → ℕ :=
  Nat.rec (motive := fun _ => (ℕ → ℕ) → ℕ) cont
    (fun k ih acc => withLit
        (Nat.mul (Nat.land (Nat.shiftRight U k) E) 4951760157141521099596496895)
      fun M => ih (fun X => Nat.add (Nat.shiftLeft (acc X) 1) (Nat.land X M))) K

/-- The sum `s` plus the terms of index `j ≤ i < j + n`, from the table `C` at `j`. -/
noncomputable def scanFrom (p N₁ F G S R L : ℕ) (m : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ s => s)
    (fun _ ih j C s => ih (Nat.succ j)
      (Nat.add C (Nat.mul (place j F) (Nat.land L (Nat.shiftLeft S (Nat.mul 92 j)))))
      (Nat.add s (Nat.mul (place j G) (Nat.mod (place N₁
        (Nat.mul (m (Nat.shiftRight R (Nat.mul 92 j)))
          (Nat.add C (Nat.mul (place j F) (Nat.land L (Nat.shiftLeft S (Nat.mul 92 j))))))) p)))) n

/-- The residue of the scaled sum. -/
noncomputable def value (N p w : ℕ) : ℕ :=
  withLit N fun N => withLit p fun p => withLit w fun w => withLit (powRes N p w 0 1) fun v =>
  withLit (Nat.sub N 1) fun N₁ => withLit (symbolDown N p w) fun P =>
  withLit (symbolUp N p v) fun R => withLit (chirp N p 1 w) fun T =>
  withLit (mulTable p N (mulTable p N P (symbolDown N p v)) T) fun F =>
  withLit (mulTable p N R (chirp N p (Nat.mul (Nat.sub p 1) w) 1)) fun G =>
  withLit (chirpDown N p 1 v) fun S => withLit (mulTable p N R T) fun R' =>
  withFactor (ones N) (mulTable p N P P) (Nat.succ (Nat.log2 p)) (fun m =>
    Nat.mod (Nat.mul (Nat.mul (powRes N p w (tri N) 0) (Nat.pow (Nat.sub p 1) N₁))
      (scanFrom p N₁ F G S R' (Nat.sub (Nat.pow 2 (Nat.mul 92 N)) 1)
        (fun X => withLit X m) N 0 0 0)) p) fun _ => 0

/-- The places up to the `t`-th of a product see a factor only up to there. -/
theorem place_mul_congr {t X C C' : ℕ} (h : C % 2 ^ (92 * (t + 1)) = C' % 2 ^ (92 * (t + 1))) :
    place t (X * C) = place t (X * C') := by
  have e : ∀ Y, place t Y = Y % 2 ^ (92 * (t + 1)) / 2 ^ (92 * t) := fun Y => by
    rw [place_eq, Nat.mul_succ, pow_add, Nat.mod_mul_right_div_self]
    rfl
  rw [e, e (X * C'), Nat.mul_mod, h, ← Nat.mul_mod]

theorem withFactor_eq (E U : ℕ) (cont : (ℕ → ℕ) → ℕ) (K : ℕ) : ∀ acc,
    withFactor E U K cont acc = cont fun X => bitLoop E U X K (acc X) := by
  induction K with
  | zero => exact fun acc => rfl
  | succ K ih =>
    intro acc
    simp only [withFactor, bitLoop] at ih ⊢
    rw [withLit_eq]
    exact ih _

/-- The place `N - 1` of a product of three tables. -/
theorem lane_mul {N m M : ℕ} {x f g : ℕ → ℕ} (hN : 0 < N) (hm : m ≤ N)
    (hM : N * N * M < 2 ^ tableWidth) (h : ∀ b < N, ∀ a < m, ∀ i < N, x b * f a * g i ≤ M) :
    place (N - 1) (digits x N * (digits f m * digits g N)) =
      ∑ b ∈ range N, ∑ a ∈ range m, if a + b < N then x b * f a * g (N - 1 - (a + b)) else 0 := by
  set s := range N ×ˢ range m ×ˢ range N
  set c : ℕ → ℕ := fun t => ∑ q ∈ s with q.2.1 + q.1 + q.2.2 = t, x q.1 * f q.2.1 * g q.2.2
  have hc : ∀ t, c t < 2 ^ tableWidth := fun t => by
    refine lt_of_le_of_lt ((sum_le_card_nsmul _ _ M ?_).trans (Nat.mul_le_mul_right M ?_)) hM
    · intro q hq
      simp only [mem_filter, s, mem_product, mem_range] at hq
      exact h _ hq.1.1 _ hq.1.2.1 _ hq.1.2.2
    · refine (card_le_card_of_injOn (fun q => (q.1, q.2.1))
        (t := range N ×ˢ range N) ?_ ?_).trans (by simp)
      · intro q hq
        simp [s] at hq ⊢
        omega
      · intro q hq r hr he
        simp [s] at hq hr
        simp at he
        exact Prod.ext he.1 (Prod.ext he.2 (by omega))
  have e : digits x N * (digits f m * digits g N) = digits c (N + N + N) := by
    simp only [digits, c, sum_mul]
    rw [sum_congr rfl fun t _ => sum_congr rfl fun q hq => show
      x q.1 * f q.2.1 * g q.2.2 * (2 ^ tableWidth) ^ t = x q.1 * f q.2.1 * g q.2.2 *
        (2 ^ tableWidth) ^ (q.2.1 + q.1 + q.2.2) by rw [(mem_filter.1 hq).2],
      sum_fiberwise_of_maps_to (fun q hq => by simp [s] at hq ⊢; omega)]
    simp only [s, sum_product, mul_sum]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => sum_congr rfl fun i _ => by
      rw [pow_add, pow_add]; ring
  rw [e, place_digits (fun t _ => hc t), if_pos (by omega)]
  simp only [c, s, sum_filter, sum_product]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  split_ifs with hab
  · rw [sum_eq_single (N - 1 - (a + b)) (fun i _ hi => if_neg (by omega))
      (fun hi => absurd (mem_range.2 (by omega)) hi), if_pos (by omega)]
  · exact sum_eq_zero fun i _ => if_neg (by omega)

theorem scanFrom_eq (p N₁ F G S R : ℕ) (m : ℕ → ℕ) :
    ∀ n j C s, C % 2 ^ (92 * (N₁ + 1)) = digits (fun a => place a F) j * S % 2 ^ (92 * (N₁ + 1)) →
      scanFrom p N₁ F G S R (2 ^ (92 * (N₁ + 1)) - 1) m n j C s =
      s + ∑ i ∈ range n, place (j + i) G * (place N₁
        (m (R >>> (92 * (j + i))) * (digits (fun a => place a F) (j + i + 1) * S)) % p)
  | 0, _, _, _, _ => by simp [scanFrom]
  | n + 1, j, C, s, hC => by
    show scanFrom p N₁ F G S R _ m n (j + 1)
      (C + place j F * ((2 ^ (92 * (N₁ + 1)) - 1) &&& S <<< (92 * j)))
      (s + place j G * (place N₁ (m (R >>> (92 * j)) *
        (C + place j F * ((2 ^ (92 * (N₁ + 1)) - 1) &&& S <<< (92 * j)))) % p)) = _
    have e : (C + place j F * ((2 ^ (92 * (N₁ + 1)) - 1) &&& S <<< (92 * j))) %
          2 ^ (92 * (N₁ + 1)) =
        digits (fun a => place a F) (j + 1) * S % 2 ^ (92 * (N₁ + 1)) := by
      rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mod, hC, Nat.mul_mod_mod,
        ← Nat.add_mod, digits, digits, sum_range_succ, Nat.shiftLeft_eq, pow_mul,
        show tableWidth = 92 from rfl]
      congr 1
      ring
    rw [scanFrom_eq p N₁ F G S R m n (j + 1) _ _ e, sum_range_succ', add_zero, add_assoc,
      place_mul_congr e]
    congr 1
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun i _ => by rw [show j + 1 + i = j + (i + 1) by omega]

/-- The exponents of a term. -/
theorem exponents (a b c : ℕ) :
    powerExponent sumData ![(a : ℤ), b, c] = tri (c + 1) - a * b - b * c - b ∧
      signExponent sumData ![(a : ℤ), b, c] = 2 * (b : ℤ) - c := by
  constructor
  · rw [powerExponent]
    have h : ∑ i, ∑ j, sumData.quad i j * ![(a : ℤ), b, c] i * ![(a : ℤ), b, c] j +
        ∑ i, sumData.lin i * ![(a : ℤ), b, c] i =
          ((tri (c + 1) - a * b - b * c - b : ℤ) : ℚ) := by
      simp [sumData, Fin.sum_univ_three, cast_tri]
      ring
    rw [h, Int.floor_intCast]
  · rw [signExponent]
    have h : 2 * ∑ i, sumData.linN i * ![(a : ℤ), b, c] i = ((2 * (b : ℤ) - c : ℤ) : ℚ) := by
      simp [sumData, Fin.sum_univ_three]
      ring
    rw [h, Int.floor_intCast]

/-- The sum over the range is an iterated sum. -/
theorem sum_indices {M : Type*} [AddCommMonoid M] (N : ℕ) (f : (Fin 3 → ℤ) → M) :
    ∑ k ∈ sumData.indices N, f k =
      ∑ b ∈ range N, ∑ j ∈ range (N - b), ∑ a ∈ range (j + 1),
        f ![(a : ℤ), b, (N - 1 - j : ℕ)] := by
  simp only [sum_sigma']
  symm
  refine sum_nbij' (fun i => ![(i.2.2 : ℤ), i.1, (N - 1 - i.2.1 : ℕ)])
    (fun k => ⟨(k 1).toNat, N - 1 - (k 2).toNat, (k 0).toNat⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨b, j, a⟩ h
    simp [mem_indices] at h ⊢
    omega
  · intro k h
    simp [mem_indices] at h ⊢
    omega
  · rintro ⟨b, j, a⟩ h
    simp at h ⊢
    omega
  · intro k h
    simp [mem_indices] at h
    funext i
    fin_cases i <;> simp <;> omega
  · intros
    rfl

/-- **The residue of the scaled sum.** -/
theorem cast_value {N p w : ℕ} [Fact p.Prime] (h : IsValidRoot N p w) :
    (value N p w : ZMod p) = scaledSum sumData N (w : ZMod p) := by
  have hq := h.isPrimitiveRoot
  have hq0 : (w : ZMod p) ≠ 0 := hq.ne_zero h.1.ne'
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hp15 : p ≤ 2 ^ 15 := h.2.2.2.1
  have hW : ∀ {x}, x < p → x < 2 ^ tableWidth := fun hx =>
    hx.trans_le (hp15.trans (by norm_num [tableWidth]))
  have hlog : Nat.succ (Nat.log2 p) ≤ tableWidth :=
    (Nat.log2_lt hp.ne').2 (hp15.trans_lt (by norm_num [tableWidth]))
  rw [scaledSum_eq_sum_zpow sumData hq h.1, sum_indices, value]
  simp only [withLit_eq, withFactor_eq, ones_eq]
  have hP := isTable_symbolDown (N := N) (p := p) w
  have hR := isTable_symbolUp (N := N) (p := p) (powRes N p w 0 1)
  have hT := isTable_chirp (N := N) (p := p) 1 w
  have hF := (hP.mul h (isTable_symbolDown (powRes N p w 0 1))).mul h hT
  have hG := hR.mul h (isTable_chirp (Nat.mul (Nat.sub p 1) w) 1)
  rw [IsTable] at hF hG
  have hS := isTable_chirpDown (N := N) (p := p) 1 (powRes N p w 0 1)
  have hR' := hR.mul h hT
  have hU := hP.mul h hP
  rw [IsTable] at hS hR' hU
  rw [hF, hG, hS, hR', hU]
  set f : ℕ → ZMod p := fun a => qPochhammer (w : ZMod p) (N - 1 - a) *
    qPochhammer ((powRes N p w 0 1 : ℕ) : ZMod p) (N - 1 - a) *
      (((1 : ℕ) : ZMod p) ^ a * (w : ZMod p) ^ tri a) with hf
  set g : ℕ → ZMod p := fun j => qPochhammer ((powRes N p w 0 1 : ℕ) : ZMod p) j *
    (((Nat.mul (Nat.sub p 1) w : ℕ) : ZMod p) ^ j * ((1 : ℕ) : ZMod p) ^ tri j) with hg
  set s : ℕ → ZMod p := fun i => ((1 : ℕ) : ZMod p) ^ (N - 1 - i) *
    ((powRes N p w 0 1 : ℕ) : ZMod p) ^ tri (N - 1 - i) with hsdef
  set r : ℕ → ZMod p := fun i => qPochhammer ((powRes N p w 0 1 : ℕ) : ZMod p) i *
    (((1 : ℕ) : ZMod p) ^ i * (w : ZMod p) ^ tri i) with hr
  set u : ℕ → ZMod p := fun b => qPochhammer (w : ZMod p) (N - 1 - b) *
    qPochhammer (w : ZMod p) (N - 1 - b) with hu
  conv_lhs => enter [1, 1, 2]; rw [show Nat.sub (Nat.pow 2 (Nat.mul 92 N)) 1 =
    2 ^ (92 * (Nat.sub N 1 + 1)) - 1 from by
      rw [show Nat.sub N 1 + 1 = N from Nat.sub_add_cancel h.1]; rfl,
    scanFrom_eq _ _ _ _ _ _ _ _ _ _ _ (by simp [digits])]
  have hr' : ∀ j < N, digits (fun i => (r i).val) N >>> (92 * j) =
      digits (fun b => if b + j < N then (r (b + j)).val else 0) N := fun j hj => by
    conv_lhs => rw [show N = j + (N - j) by omega]
    rw [digits_shiftRight fun i _ => hW (ZMod.val_lt _)]
    conv_rhs => rw [show N = N - j + j by omega, digits_split]
    rw [digits_congr (c := fun i => (r (j + i)).val)
      (c' := fun b => if b + j < N - j + j then (r (b + j)).val else 0) fun i hi => by
        rw [if_pos (by omega), add_comm]]
    rw [show digits (fun i => if N - j + i + j < N - j + j then (r (N - j + i + j)).val else 0) j
      = 0 from sum_eq_zero fun i _ => by simp only; rw [if_neg (by omega), zero_mul], mul_zero,
      add_zero]
  have hcomm : ∀ φ : ℕ → ℕ → ZMod p, ∑ b ∈ range N, ∑ j ∈ range (N - b), φ b j =
      ∑ j ∈ range N, ∑ b ∈ range N, if b + j < N then φ b j else 0 := fun φ => by
    rw [sum_comm (s := range N) (t := range N)]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_filter]
    exact sum_congr (by ext; simp; omega) fun _ _ => rfl
  simp only [natMod_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, zero_add]
  rw [ZMod.natCast_mod, hcomm, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have hx : ∀ b, (if b + j < N then (r (b + j)).val else 0) < p := fun b => by
    split_ifs; exacts [ZMod.val_lt _, hp]
  rw [hr' j hj, bitLoop_eq (fun b _ => hW (hx b)) (fun b _ => hW (ZMod.val_lt _)) _ hlog,
    zero_mul, zero_add,
    lane_mul (M := 2 ^ 60) h.1 (show j + 1 ≤ N by omega)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul h.2.1 h.2.1)).trans_lt (by norm_num [tableWidth]))
      fun b _ a ha i _ => ?_,
    Nat.cast_mul, ZMod.natCast_mod, Nat.cast_sum, mul_sum, mul_sum,
    place_digits (fun i _ => hW (ZMod.val_lt _)), if_pos hj, ZMod.natCast_zmod_val]
  swap
  · have ha' : place a (digits (fun i => (f i).val) N) ≤ 2 ^ 15 := by
      rw [place_digits (fun i _ => hW (ZMod.val_lt _)), if_pos (by omega)]
      exact (ZMod.val_lt _).le.trans hp15
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((hx b).le.trans hp15)
      ((Nat.mod_le _ _).trans ((ZMod.val_lt _).le.trans hp15))) ha')
      ((ZMod.val_lt _).le.trans hp15)).trans (by norm_num)
  refine sum_congr rfl fun b hb => ?_
  rw [Nat.cast_sum, mul_sum, mul_sum]
  split_ifs with hbj
  swap
  · simp
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha hb
  obtain ⟨hpow, hsign⟩ := exponents a b (N - 1 - j)
  rw [if_pos (by omega), hpow, hsign, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.mod_eq_of_lt ((ZMod.val_lt (u b)).trans (Nat.lt_log2_self)),
    place_digits (fun i _ => hW (ZMod.val_lt _)), if_pos (show a < N by omega)]
  simp only [ZMod.natCast_zmod_val, hr, hu, cast_powRes_inv h, cast_powRes h,
    Nat.cast_one, one_pow, one_mul, mul_one, Nat.cast_mul, mul_pow]
  rw [show N - 1 - (N - 1 - (a + b)) = a + b by omega, ← Nat.sub_eq, cast_pred]
  have he : (tri (N - 1 - j + 1) : ℤ) - a * b - b * (N - 1 - j : ℕ) - b =
      ((tri N : ℕ) : ℤ) + ((j + tri (b + j) + tri a : ℕ) : ℤ) + -(tri (a + b) : ℕ) +
        N * (-(b : ℤ) - j) := by
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    rw [show N - 1 - j + 1 = N - j by omega]
    simp only [mul_add, mul_sub, mul_neg, two_mul_tri, Nat.cast_add]
    push_cast [Nat.cast_sub (show j ≤ N - 1 by omega), Nat.cast_sub (show j ≤ N by omega),
      Nat.cast_sub (show 1 ≤ N by omega)]
    ring
  have hs : (-1 : ZMod p) ^ (2 * (b : ℤ) - (N - 1 - j : ℕ)) = (-1) ^ (N - 1) * (-1) ^ j := by
    rw [sub_eq_add_neg, zpow_add₀ (by simp), zpow_mul, zpow_neg, zpow_natCast, zpow_natCast,
      ← inv_pow, inv_neg, inv_one]
    conv_rhs => rw [show N - 1 = N - 1 - j + j by omega, pow_add, mul_assoc, ← mul_pow]
    simp
  rw [hs, he, zpow_add₀ hq0, zpow_add₀ hq0, zpow_add₀ hq0, zpow_mul,
    zpow_natCast (w : ZMod p) N, hq.pow_eq_one, one_zpow, mul_one]
  simp only [Nat.cast_zero, sub_zero, zpow_neg, zpow_natCast, inv_pow, pow_add]
  show _ = (∏ i : Fin 6, _) * _
  simp [Fin.prod_univ_six, sumData, DilogTerm.index, Fin.sum_univ_three, scaledSymbol,
    pow_pred_eq_inv hq h.1]
  rw [show (-(a : ℤ) + N + -1).toNat = N - 1 - a by omega,
    show (-(b : ℤ) + N + -1).toNat = N - 1 - b by omega,
    show (-(b : ℤ) + (N - 1 - j : ℕ)).toNat = N - 1 - j - b by omega,
    show N - 1 - (N - 1 - j) = j by omega, show N - 1 - (N - 1 - j - b) = b + j by omega]
  ring

/-- Primes `p` and roots of order `N` modulo `p` at which the sum is not zero, `N ≤ 160`. -/
def lowCertificates : List (ℕ × ℕ × ℕ) :=
  [
    (1, 2, 1), (2, 3, 2), (3, 7, 4), (4, 5, 2), (5, 11, 4), (6, 7, 3), (7, 29, 16), (8, 17, 9),
    (9, 19, 4), (10, 11, 2), (11, 23, 4), (12, 13, 2), (13, 53, 16), (14, 29, 4), (15, 31, 9),
    (16, 17, 3), (17, 103, 64), (18, 19, 2), (19, 191, 69), (20, 41, 36), (21, 43, 9),
    (22, 23, 5), (23, 47, 4), (24, 73, 52), (25, 101, 16), (26, 53, 4), (27, 109, 81),
    (28, 29, 2), (29, 59, 4), (30, 31, 3), (31, 311, 91), (32, 97, 28), (33, 67, 4),
    (34, 103, 27), (35, 71, 4), (36, 37, 2), (37, 149, 16), (38, 191, 38), (39, 79, 4),
    (40, 41, 6), (41, 83, 4), (42, 43, 3), (43, 173, 16), (44, 89, 9), (45, 181, 16),
    (46, 47, 5), (47, 283, 64), (48, 97, 25), (49, 197, 16), (50, 101, 4), (51, 103, 4),
    (52, 53, 2), (53, 107, 4), (54, 109, 36), (55, 331, 67), (56, 113, 9), (57, 229, 81),
    (58, 59, 2), (59, 709, 551), (60, 61, 2), (61, 367, 64), (62, 311, 264), (63, 127, 9),
    (64, 193, 125), (65, 131, 4), (66, 67, 2), (67, 269, 16), (68, 137, 9), (69, 139, 4),
    (70, 71, 7), (71, 569, 256), (72, 73, 5), (73, 293, 16), (74, 149, 4), (75, 151, 25),
    (76, 229, 8), (77, 463, 64), (78, 79, 3), (79, 317, 16), (80, 241, 102), (81, 163, 4),
    (82, 83, 2), (83, 167, 4), (84, 337, 227), (85, 1021, 12), (86, 173, 4), (87, 349, 16),
    (88, 89, 3), (89, 179, 4), (90, 181, 4), (91, 547, 64), (92, 277, 8), (93, 373, 16),
    (94, 283, 8), (95, 191, 4), (96, 97, 5), (97, 389, 16), (98, 197, 4), (99, 199, 4),
    (100, 101, 2), (101, 607, 64), (102, 103, 5), (103, 619, 64), (104, 313, 30), (105, 211, 4),
    (106, 107, 2), (107, 643, 64), (108, 109, 6), (109, 1091, 1024), (110, 331, 27),
    (111, 223, 9), (112, 113, 3), (113, 227, 4), (114, 229, 36), (115, 461, 16), (116, 233, 9),
    (117, 937, 256), (118, 709, 64), (119, 239, 4), (120, 241, 49), (121, 727, 64),
    (122, 367, 27), (123, 739, 729), (124, 373, 8), (125, 751, 64), (126, 127, 3),
    (127, 509, 16), (128, 257, 9), (129, 1033, 256), (130, 131, 2), (131, 263, 4),
    (132, 397, 125), (133, 1597, 902), (134, 269, 4), (135, 271, 4), (136, 137, 3),
    (137, 823, 64), (138, 139, 2), (139, 557, 16), (140, 281, 9), (141, 283, 9), (142, 569, 81),
    (143, 859, 64), (144, 433, 125), (145, 1451, 1024), (146, 293, 4), (147, 883, 64),
    (148, 149, 2), (149, 1193, 256), (150, 151, 6), (151, 907, 64), (152, 457, 125),
    (153, 307, 25), (154, 463, 27), (155, 311, 4), (156, 157, 5), (157, 1571, 1024),
    (158, 317, 4), (159, 3181, 2025), (160, 641, 81)]

/-- Primes `p` and roots of order `N` modulo `p` at which the sum is not zero, `160 < N ≤ 256`. -/
def highCertificates : List (ℕ × ℕ × ℕ) :=
  [
    (161, 967, 64), (162, 163, 2), (163, 653, 16), (164, 821, 32), (165, 331, 9), (166, 167, 5),
    (167, 2339, 11), (168, 337, 100), (169, 677, 16), (170, 1021, 64), (171, 2053, 2043),
    (172, 173, 2), (173, 347, 4), (174, 349, 4), (175, 701, 16), (176, 353, 9), (177, 709, 16),
    (178, 179, 2), (179, 359, 4), (180, 181, 2), (181, 1087, 64), (182, 547, 8), (183, 367, 4),
    (184, 1289, 898), (185, 1481, 256), (186, 373, 4), (187, 1123, 64), (188, 941, 32),
    (189, 379, 4), (190, 191, 19), (191, 383, 4), (192, 193, 5), (193, 773, 16), (194, 389, 4),
    (195, 1171, 64), (196, 197, 2), (197, 3547, 3213), (198, 199, 3), (199, 2389, 1707),
    (200, 401, 9), (201, 1609, 256), (202, 607, 27), (203, 2437, 1659), (204, 409, 32),
    (205, 821, 16), (206, 619, 8), (207, 829, 16), (208, 1249, 243), (209, 419, 4),
    (210, 211, 2), (211, 2111, 1024), (212, 1061, 32), (213, 853, 16), (214, 643, 8),
    (215, 431, 25), (216, 433, 25), (217, 1303, 64), (218, 1091, 32), (219, 439, 25),
    (220, 661, 8), (221, 443, 4), (222, 223, 3), (223, 2677, 1419), (224, 449, 9),
    (225, 1801, 1158), (226, 227, 2), (227, 5449, 5194), (228, 229, 6), (229, 2749, 1347),
    (230, 461, 4), (231, 463, 4), (232, 233, 3), (233, 467, 4), (234, 937, 625), (235, 941, 16),
    (236, 709, 8), (237, 1423, 729), (238, 239, 7), (239, 479, 4), (240, 241, 7),
    (241, 1447, 64), (242, 727, 27), (243, 487, 4), (244, 733, 8), (245, 491, 4), (246, 739, 27),
    (247, 1483, 64), (248, 1489, 18), (249, 499, 25), (250, 251, 6), (251, 503, 4),
    (252, 757, 8), (253, 1013, 81), (254, 509, 4), (255, 1021, 625), (256, 257, 3)]

/-- Primes `p` and roots of order `N` modulo `p` at which the sum is not zero, `256 < N ≤ 400`. -/
def topCertificates : List (ℕ × ℕ × ℕ) :=
  [
    (257, 1543, 195), (258, 1033, 625), (259, 2591, 1838), (260, 521, 9), (261, 523, 4),
    (262, 263, 5), (263, 1579, 729), (264, 1321, 92), (265, 1061, 16), (266, 1597, 488),
    (267, 1069, 227), (268, 269, 2), (269, 2153, 102), (270, 271, 6), (271, 1627, 729),
    (272, 1361, 243), (273, 547, 4), (274, 823, 27), (275, 3301, 605), (276, 277, 5),
    (277, 1109, 16), (278, 557, 4), (279, 1117, 16), (280, 281, 3), (281, 563, 4), (282, 283, 3),
    (283, 1699, 729), (284, 569, 9), (285, 571, 9), (286, 859, 8), (287, 1723, 729),
    (288, 577, 25), (289, 3469, 627), (290, 1451, 32), (291, 1747, 64), (292, 293, 2),
    (293, 587, 4), (294, 883, 8), (295, 1181, 39), (296, 593, 9), (297, 1783, 1520),
    (298, 1193, 81), (299, 599, 49), (300, 601, 49), (301, 3011, 1024), (302, 907, 8),
    (303, 607, 9), (304, 1217, 81), (305, 1831, 729), (306, 307, 5), (307, 1229, 16),
    (308, 617, 9), (309, 619, 4), (310, 311, 17), (311, 1867, 64), (312, 313, 10),
    (313, 1879, 1560), (314, 1571, 32), (315, 631, 9), (316, 317, 2), (317, 8243, 2601),
    (318, 3181, 2449), (319, 1277, 16), (320, 641, 9), (321, 643, 121), (322, 967, 125),
    (323, 647, 25), (324, 1297, 921), (325, 1301, 16), (326, 653, 4), (327, 2617, 692),
    (328, 2297, 27), (329, 659, 4), (330, 331, 3), (331, 1987, 64), (332, 997, 343),
    (333, 1999, 729), (334, 2339, 128), (335, 2011, 729), (336, 337, 10),
    (337, 3371, 1024), (338, 677, 4), (339, 2713, 256), (340, 1021, 8), (341, 683, 25),
    (342, 2053, 64), (343, 1373, 16), (344, 1033, 125), (345, 691, 9), (346, 347, 2),
    (347, 2083, 64), (348, 349, 2), (349, 3491, 1024), (350, 701, 4), (351, 3511, 1024),
    (352, 353, 3), (353, 4943, 1555), (354, 709, 4), (355, 2131, 64), (356, 1069, 8),
    (357, 1429, 81), (358, 359, 7), (359, 719, 4), (360, 1801, 762), (361, 10831, 10639),
    (362, 1087, 27), (363, 727, 25), (364, 1093, 8), (365, 6571, 900), (366, 367, 6),
    (367, 2203, 64), (368, 3313, 1768), (369, 739, 9), (370, 1481, 81), (371, 743, 4),
    (372, 373, 2), (373, 1493, 16), (374, 1123, 8), (375, 751, 4), (376, 1129, 202),
    (377, 5279, 547), (378, 379, 2), (379, 4549, 4096), (380, 761, 36), (381, 2287, 1012),
    (382, 383, 5), (383, 4597, 4096), (384, 769, 121), (385, 2311, 64), (386, 773, 4),
    (387, 1549, 16), (388, 389, 2), (389, 9337, 7964), (390, 1171, 8), (391, 2347, 64),
    (392, 3137, 287), (393, 787, 4), (394, 3547, 512), (395, 2371, 64), (396, 397, 5),
    (397, 2383, 64), (398, 797, 4), (399, 1597, 804), (400, 401, 3)]

-- the evaluations in the kernel are counted in heartbeats
set_option maxHeartbeats 800000 in
theorem lowCertificates_check : ∀ c ∈ lowCertificates,
    IsValidRoot c.1 c.2.1 c.2.2 ∧ value c.1 c.2.1 c.2.2 % c.2.1 ≠ 0 := by
  iterate 7 (refine forall_mem_of_take_drop 20 ?_ ?_; swap)
  all_goals
    iterate 3 refine forall_mem_of_take_drop 5 (by decide +kernel) ?_
    decide +kernel

-- the evaluations in the kernel are counted in heartbeats
set_option maxHeartbeats 800000 in
theorem highCertificates_check : ∀ c ∈ highCertificates,
    IsValidRoot c.1 c.2.1 c.2.2 ∧ value c.1 c.2.1 c.2.2 % c.2.1 ≠ 0 := by
  iterate 5 (refine forall_mem_of_take_drop 16 ?_ ?_; swap)
  all_goals
    iterate 7 refine forall_mem_of_take_drop 2 (by decide +kernel) ?_
    decide +kernel

-- the evaluations in the kernel are counted in heartbeats
set_option maxHeartbeats 800000 in
theorem topCertificates_check : ∀ c ∈ topCertificates,
    IsValidRoot c.1 c.2.1 c.2.2 ∧ value c.1 c.2.1 c.2.2 % c.2.1 ≠ 0 := by
  iterate 8 (refine forall_mem_of_take_drop 16 ?_ ?_; swap)
  all_goals
    iterate 15 refine forall_mem_of_take_drop 1 (by decide +kernel) ?_
    decide +kernel

theorem topCertificates_fst : topCertificates.map Prod.fst = List.range' 257 144 := by
  decide +kernel

theorem lowCertificates_fst : lowCertificates.map Prod.fst = List.range' 1 160 := by
  decide +kernel

theorem highCertificates_fst : highCertificates.map Prod.fst = List.range' 161 96 := by
  decide +kernel

/-- **The sums of `6₃` of level at most `400` do not vanish.** -/
theorem sumAt_ne_zero {N : ℕ} (hN : 0 < N) (hN' : N ≤ 400) {z : ℂ} (hz : IsPrimitiveRoot z N) :
    sumAt sumData N z ≠ 0 := by
  rcases Nat.lt_or_ge N 161 with h | h
  · exact sumAt_ne_zero_of_certificates sumData value cast_value lowCertificates_fst
      lowCertificates_check hN (by omega) hz
  · rcases Nat.lt_or_ge N 257 with h' | h'
    · exact sumAt_ne_zero_of_certificates sumData value cast_value highCertificates_fst
        highCertificates_check h (by omega) hz
    · exact sumAt_ne_zero_of_certificates sumData value cast_value topCertificates_fst
        topCertificates_check h' (by omega) hz

end VolumeConjecture.ModularityAux.SixThree
