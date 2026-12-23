import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySmallDiagrams
import Canon.Other.Proofs.QuantumInvariant.HabiroRing.Evaluation

/-!
# The element of the Habiro ring of a diagram with a cyclotomic expansion

Let `v ↦ -v` be applied to a cyclotomic expansion whose values at the colours `n` have the parity
of `∑ n_i`. Then the coefficient `c_p` has the parity of `∑ p_i(p_i+3)/2`, so that with the
coefficients of the twist elements it is a Laurent polynomial in `q = v²`; it is a multiple of
`(q; q)_k` for each `k = p_i`. So the twisted sum converges in the Habiro ring, and it takes the
value `τ_ζ` at every root of unity.
-/

noncomputable section

open Finset LaurentPolynomial

namespace Canon

/-- The powers of the unit `T m` are powers of `T`. -/
theorem T_unit_zpow (m n : ℤ) :
    (((isUnit_T (R := ℤ) m).unit ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (n * m) := by
  induction n with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]; ring_nf
  | pred n ih =>
    refine mul_right_cancel₀ (isUnit_T (R := ℤ) m).ne_zero ?_
    conv_lhs => arg 2; rw [← IsUnit.unit_spec (isUnit_T (R := ℤ) m)]
    rw [← Units.val_mul, ← zpow_add_one, sub_add_cancel, ih, ← T_add]
    ring_nf

/-- The substitution `v ↦ -v`. -/
def negateVariable : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
    LaurentPolynomial.eval₂ C (-(isUnit_T (R := ℤ) 1).unit)

theorem map_negateVariable : Units.map (negateVariable : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹])
      (isUnit_T (R := ℤ) 1).unit = -(isUnit_T (R := ℤ) 1).unit := by
  ext1
  simp [negateVariable]

theorem negateVariable_T (n : ℤ) : negateVariable (T n) = C (n.negOnePow : ℤ) * T n := by
  rw [negateVariable, eval₂_T]
  rcases Int.even_or_odd n with h | h
  · rw [h.neg_zpow, Int.negOnePow_even n h]
    simp [T_unit_zpow]
  · rw [Odd.neg_zpow h, Int.negOnePow_odd n h]
    simp [T_unit_zpow]

/-- `[n, k]` at `-v` is `(-1) ^ (k (n + k))` times `[n, k]`. -/
theorem qBinom_neg {R : Type*} [CommRing R] (v : Rˣ) :
    ∀ n k : ℕ, qBinom (-v) n k = (-1) ^ (k * (n + k)) * qBinom v n k
  | _, 0 => by simp
  | 0, k + 1 => by simp [qBinom]
  | n + 1, k + 1 => by
    have hpow : ∀ (e : ℤ) (m : ℕ), (e.natAbs + m) % 2 = 0 →
        (((-v) ^ e : Rˣ) : R) = (-1) ^ m * ((v ^ e : Rˣ) : R) := fun e m h => by
      rcases Int.even_or_odd e with he | he
      · rw [he.neg_zpow, Even.neg_one_pow (Nat.even_iff.2 (by
          have := Nat.even_iff.1 (Int.natAbs_even.2 he); omega)), one_mul]
      · rw [Odd.neg_zpow he, Units.val_neg, Odd.neg_one_pow (Nat.odd_iff.2 (by
          have := Nat.odd_iff.1 (Int.natAbs_odd.2 he); omega)), neg_one_mul]
    rw [qBinom_succ_succ, qBinom_succ_succ, qBinom_neg v n (k + 1), qBinom_neg v n k,
      hpow ((k : ℤ) + 1) (k + 1) (by omega), hpow ((k : ℤ) - n) (k + n) (by omega)]
    have e1 : ((-1 : R) ^ ((k + 1) * (n + 1 + (k + 1)))) =
        (-1) ^ (k + 1) * (-1) ^ ((k + 1) * (n + (k + 1))) := by
      rw [← pow_add]
      congr 1
      ring
    have e2 : ((-1 : R) ^ ((k + 1) * (n + 1 + (k + 1)))) =
        (-1) ^ (k + n) * (-1) ^ (k * (n + k)) := by
      rw [← pow_add, show (k + 1) * (n + 1 + (k + 1)) = k + n + k * (n + k) + 2 * (k + 1) by ring,
        pow_add, pow_mul]
      simp
    linear_combination (-((v ^ ((k : ℤ) + 1) : Rˣ) : R) * qBinom v n (k + 1)) * e1 -
      (((v ^ ((k : ℤ) - n) : Rˣ) : R) * qBinom v n k) * e2

/-- `{a}_n` at `-v` for `a = n` is `(-1) ^ (n(n+1)/2)` times it. -/
theorem qBraceProd_self_neg {R : Type*} [CommRing R] (v : Rˣ) (n : ℕ) :
    qBraceProd (-v) n n = (-1) ^ (∑ i ∈ range (n + 1), i) * qBraceProd v n n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qBraceProd_succ', qBraceProd_succ', Nat.cast_succ, add_sub_cancel_right, ih,
      sum_range_succ _ (n + 1), pow_add]
    have : qBrace (-v) ((n + 1 : ℕ) : ℤ) = (-1) ^ (n + 1) * qBrace v ((n + 1 : ℕ) : ℤ) := by
      simp only [qBrace, zpow_neg, zpow_natCast, ← inv_pow, inv_neg, Units.val_pow_eq_pow_val,
        Units.val_neg, neg_pow (v : R), neg_pow ((v⁻¹ : Rˣ) : R)]
      ring
    push_cast at this
    rw [this]
    ring

/-- `s_p(n)` has the parity of `n + p(p+3)/2`. -/
theorem cyclotomicBasis_neg {R : Type*} [CommRing R] (v : Rˣ) (p n : ℕ) :
    cyclotomicBasis (-v) p n = (-1) ^ (n + twistExponent p) * cyclotomicBasis v p n := by
  have h : ∑ i ∈ range (p + 1), i + p = twistExponent p := by
    have := Finset.sum_range_id_mul_two (p + 1)
    simp only [twistExponent, Nat.add_sub_cancel] at *
    rw [show p * (p + 3) = (p + 1) * p + 2 * p by ring, ← this]
    omega
  rw [cyclotomicBasis, cyclotomicBasis, qBinom_neg, qBraceProd_self_neg, ← h]
  have e : ((-1 : R) ^ ((2 * p + 1) * (n + p + 1 + (2 * p + 1)))) = (-1) ^ (n + p) := by
    rw [show (2 * p + 1) * (n + p + 1 + (2 * p + 1)) =
      n + p + 2 * (p * (n + 3 * p + 2) + p + 1) by ring, pow_add, pow_mul]
    simp
  rw [e, ← add_assoc, pow_add (-1 : R) (n + ∑ i ∈ range (p + 1), i), pow_add, pow_add]
  ring

theorem negateVariable_cyclotomicBasis (p n : ℕ) :
    negateVariable (cyclotomicBasis (isUnit_T (R := ℤ) 1).unit p n) =
      (-1) ^ (n + twistExponent p) * cyclotomicBasis (isUnit_T (R := ℤ) 1).unit p n := by
  rw [map_cyclotomicBasis, map_negateVariable, cyclotomicBasis_neg]

theorem cyclotomicBasis_self_ne_zero (p : ℕ) : cyclotomicBasis (isUnit_T (R := ℤ) 1).unit
      p p ≠ 0 := by
  rw [cyclotomicBasis_self]
  refine prod_ne_zero_iff.2 fun j hj => ?_
  have := mem_range.1 hj
  rw [qBrace, T_unit_zpow, T_unit_zpow, sub_ne_zero]
  intro h
  have := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff ((p : ℤ) - j)) h
  simp [LaurentPolynomial.T_apply] at this
  omega

/-- If the values of an expansion have the parity of the sum of the colours, the coefficient at
`p` has that of `∑ p_i(p_i+3)/2`. -/
theorem negateVariable_coefficient {X : Type*} [Fintype X] [DecidableEq X]
    (c : (X → ℕ) → ℤ[T;T⁻¹])
    (hpar : ∀ (N : ℕ) (n : X → ℕ), (∀ i, n i < N) →
      negateVariable (∑ p ∈ Fintype.piFinset fun _ => range N,
          c p * ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i) (n i)) =
        (-1) ^ (∑ i, n i) * ∑ p ∈ Fintype.piFinset fun _ => range N,
          c p * ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i) (n i)) :
    ∀ p, negateVariable (c p) = (-1) ^ (∑ i, twistExponent (p i)) * c p := by
  suffices ∀ m p, ∑ i, p i = m →
      negateVariable (c p) = (-1) ^ (∑ i, twistExponent (p i)) * c p from fun p => this _ p rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro p hp
    set N := m + 1
    have hN : ∀ i, p i < N := fun i => by
      have := single_le_sum (f := p) (fun j _ => Nat.zero_le _) (mem_univ i)
      omega
    have hmem : p ∈ Fintype.piFinset fun _ => range N :=
      Fintype.mem_piFinset.2 fun i => mem_range.2 (hN i)
    have hneg : ∀ q : X → ℕ, negateVariable (∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit
          (q i) (p i)) =
        (-1) ^ (∑ i, (p i + twistExponent (q i))) *
              ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (q i) (p i) :=
      fun q => by
      rw [map_prod, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => negateVariable_cyclotomicBasis _ _
    have h := hpar N p hN
    rw [map_sum, mul_sum, ← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem] at h
    have hrest : ∀ q ∈ (Fintype.piFinset fun _ : X => range N).erase p,
        negateVariable (c q * ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (q i) (p i)) =
          (-1) ^ (∑ i, p i) * (c q *
                ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (q i) (p i)) := by
      intro q hq
      by_cases hle : ∀ i, q i ≤ p i
      · have hlt : ∑ i, q i < m := by
          rw [← hp]
          obtain ⟨i, hi⟩ := Function.ne_iff.1 (mem_erase.1 hq).1
          exact sum_lt_sum (fun j _ => hle j) ⟨i, mem_univ i, lt_of_le_of_ne (hle i) hi⟩
        rw [map_mul, hneg, ih _ hlt q rfl, sum_add_distrib, pow_add]
        have : ((-1 : ℤ[T;T⁻¹]) ^ (∑ i, twistExponent (q i))) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]
          simp
        linear_combination ((-1 : ℤ[T;T⁻¹]) ^ (∑ i, p i) * c q *
          ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (q i) (p i)) * this
      · push Not at hle
        obtain ⟨i, hi⟩ := hle
        rw [prod_eq_zero (mem_univ i) (cyclotomicBasis_eq_zero_of_lt (isUnit_T (R := ℤ) 1).unit hi)]
        simp
    rw [sum_congr rfl hrest, add_left_inj, map_mul, hneg, sum_add_distrib, pow_add] at h
    have hne : ((-1 : ℤ[T;T⁻¹]) ^ (∑ i, p i)) *
        ((-1 : ℤ[T;T⁻¹]) ^ (∑ i, twistExponent (p i))) *
        ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i) (p i) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ (by simp)))
        (prod_ne_zero_iff.2 fun i _ => cyclotomicBasis_self_ne_zero _)
    refine mul_right_cancel₀ hne ?_
    have : ((-1 : ℤ[T;T⁻¹]) ^ (∑ i, twistExponent (p i))) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      simp
    linear_combination h - ((-1 : ℤ[T;T⁻¹]) ^ (∑ i, p i) * c p *
      ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i) (p i)) * this

theorem negateVariable_twistCoefficient (w : ℤˣ) (k : ℕ) :
    negateVariable (twistCoefficient w k) = (-1) ^ twistExponent k * twistCoefficient w k := by
  rw [twistCoefficient, map_mul, negateVariable_T,
    show negateVariable (C ((-(w : ℤ)) ^ k)) = C ((-(w : ℤ)) ^ k) by simp [negateVariable]]
  have : (-((w : ℤ) * twistExponent k)).negOnePow = (-1) ^ twistExponent k := by
    rcases Int.units_eq_one_or w with rfl | rfl <;>
      simp [Int.negOnePow_def, zpow_natCast]
  rw [this]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, map_pow, map_neg, map_one]
  ring

/-- A polynomial in `v` unchanged by `v ↦ -v` is one in `v²`. -/
theorem exists_quantumSquare_of_negateVariable (f : ℤ[T;T⁻¹]) (hf : negateVariable f = f) :
    ∃ g, quantumSquare g = f := by
  have h : ∀ f, ∃ g, f + negateVariable f = 2 * quantumSquare g := by
    intro f
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨a, ha⟩ := hf
      obtain ⟨b, hb⟩ := hg
      exact ⟨a + b, by rw [map_add, map_add, mul_add, ← ha, ← hb]; ring⟩
    | C_mul_T n a =>
      rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
      · refine ⟨C a * T m, ?_⟩
        rw [map_mul, negateVariable_T, Int.negOnePow_two_mul]
        simp [negateVariable, quantumSquare, T_unit_zpow, two_mul, mul_two]
      · refine ⟨0, ?_⟩
        rw [map_mul, negateVariable_T, Int.negOnePow_two_mul_add_one]
        simp [negateVariable]
  obtain ⟨g, hg⟩ := h f
  rw [hf, ← two_mul] at hg
  refine ⟨g, (mul_left_cancel₀ ?_ hg).symm⟩
  rw [← map_ofNat (C (R := ℤ)) 2]
  intro h
  simpa using congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 0) h

/-- `(q; q)_k` for `q = v²` divides `{2k+1}_k [k+1]`. -/
theorem qPochhammer_dvd_brace (k : ℕ) :
    qPochhammer (T 2 : ℤ[T;T⁻¹]) k ∣
          qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * k + 1 : ℕ) k *
          qNat (isUnit_T (R := ℤ) 1).unit (k + 1) := by
  rw [qBraceProd_eq_qBinom_mul]
  refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
  induction k with
  | zero => simp [qPochhammer]
  | succ k ih =>
    rw [qPochhammer, prod_range_succ, ← qPochhammer, qBraceProd_succ', Nat.cast_succ,
      add_sub_cancel_right, mul_comm (qBrace _ _)]
    refine mul_dvd_mul ih ⟨-T (-((k : ℤ) + 1)), ?_⟩
    rw [T_pow, qBrace, T_unit_zpow, T_unit_zpow, sub_mul, one_mul, mul_neg, ← T_add]
    push_cast
    ring_nf

namespace HabiroRing

/-- `q` has an inverse in the Habiro ring, the series `∑ qⁱ (q; q)ᵢ`. -/
theorem exists_q_mul_eq_one {R : Type*} [CommRing R] : ∃ x, q R * x = 1 := by
  refine ⟨series fun i => q R ^ i, ext fun n => ?_⟩
  have key : ∀ m, (Polynomial.X : Polynomial R) *
      ∑ i ∈ range m, Polynomial.X ^ i * qPochhammer Polynomial.X i =
        1 - qPochhammer Polynomial.X m := by
    intro m
    induction m with
    | zero => simp [qPochhammer]
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih, qPochhammer, qPochhammer, prod_range_succ]
      ring
  have h := congrArg (Ideal.Quotient.mk (qPochhammerIdeal R n)) (key n)
  rw [map_mul, map_sum, map_sub, map_one,
    (Ideal.Quotient.eq_zero_iff_dvd _ _).2 dvd_rfl, sub_zero] at h
  rw [map_mul, proj_series, map_one, ← h]
  simp [q]

/-- Laurent polynomials in `q` in the Habiro ring. -/
def mapLaurent : ℤ[T;T⁻¹] →+* HabiroRing ℤ :=
  LaurentPolynomial.eval₂ (Int.castRingHom _)
    (IsUnit.of_mul_eq_one _ (exists_q_mul_eq_one (R := ℤ)).choose_spec).unit

theorem eval_mapLaurent {x : ℂˣ} (hx : IsOfFinOrder (x : ℂ)) (g : ℤ[T;T⁻¹]) :
    eval (x : ℂ) hx (mapLaurent g) = LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x g := by
  have hu : Units.map ((eval (R := ℤ) (x : ℂ) hx).toMonoidHom)
      (IsUnit.of_mul_eq_one _ (exists_q_mul_eq_one (R := ℤ)).choose_spec).unit = x := by
    ext
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, IsUnit.unit_spec, q]
    rw [eval_eq_aeval hx _ le_rfl (p := Polynomial.X) rfl, Polynomial.aeval_X]
  induction g using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | C_mul_T n a =>
    rw [map_mul, map_mul, map_mul, mapLaurent, eval₂_C, eval₂_C, eval₂_T, eval₂_T, eq_intCast,
      map_intCast, eq_intCast]
    conv_rhs => rw [← hu, ← map_zpow]
    rfl

theorem eval_series_eq_sum_eval {x : ℂ} (hx : IsOfFinOrder x) (a : ℕ → HabiroRing ℤ) :
    eval x hx (series a) = ∑ i ∈ range (orderOf x), eval x hx (a i) * qPochhammer x i := by
  simp only [eval, RingHom.comp_apply, proj_series, map_sum, map_mul]
  refine sum_congr rfl fun i _ => congrArg _ ?_
  rw [Ideal.Quotient.lift_mk]
  exact (map_qPochhammer (Polynomial.aeval (R := ℤ) x) _ i).trans (by rw [Polynomial.aeval_X])

end HabiroRing

namespace LinkDiagram

theorem framedColoredJones_one (D : LinkDiagram) : D.framedColoredJones (fun _ => 1) = 1 := by
  simp [framedColoredJones, coloredBracket_zero, kauffmanBracket_cable_zero]

/-- A diagram with diagonal linking matrix of entries `±1` and a cyclotomic expansion with
divisible coefficients and values of the parity of the colours has a series in the Habiro ring
with coefficients read off from the expansion whose value at every root of unity is `τ_ζ`. -/
theorem exists_habiroRing_series {D : LinkDiagram} {w : D.Component → ℤˣ}
    (hw : D.doubledLinkingMatrix = Matrix.diagonal fun i => 2 * (w i : ℤ))
    {c : (D.Component → ℕ) → ℤ[T;T⁻¹]} (hc : ∀ N, D.HasCyclotomicExpansion w N c)
    (hdiv : ∀ p i,
          qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * p i + 1 : ℕ) (p i) *
          qNat (isUnit_T (R := ℤ) 1).unit (p i + 1) ∣ c p)
    (hpar : ∀ (N : ℕ) (n : D.Component → ℕ), (∀ i, n i < N) →
      negateVariable (∑ p ∈ Fintype.piFinset fun _ => range N,
          c p * ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i) (n i)) =
        (-1) ^ (∑ i, n i) * ∑ p ∈ Fintype.piFinset fun _ => range N,
          c p * ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i) (n i)) :
    ∃ g : (D.Component → ℕ) → ℤ[T;T⁻¹],
      (∀ p, quantumSquare (g p * qPochhammer (T 1) (univ.sup p)) =
        c p * ∏ i, twistCoefficient (w i) (p i)) ∧
      ∀ (r : ℕ) (z : ℂˣ), 1 ≤ r → IsPrimitiveRoot (z : ℂ) (4 * r) →
        ∀ h : IsOfFinOrder ((z : ℂ) ^ 4), D.wrtValue r z = HabiroRing.eval ((z : ℂ) ^ 4) h
          (HabiroRing.series fun m => ∑ p ∈ (Fintype.piFinset fun _ : D.Component =>
            range (m + 1)).filter (fun p => univ.sup p = m), HabiroRing.mapLaurent (g p)) := by
  classical
  set b : (D.Component → ℕ) → ℤ[T;T⁻¹] := fun p => c p * ∏ i, twistCoefficient (w i) (p i)
  have hsq : ∀ k, quantumSquare (qPochhammer (T 1) k) = qPochhammer (T 2 : ℤ[T;T⁻¹]) k :=
    fun k => by
    rw [map_qPochhammer]
    simp [quantumSquare]
  have hpoch : ∀ k, qPochhammer (T 2 : ℤ[T;T⁻¹]) k ≠ 0 := fun k => by
    refine prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 fun h => ?_
    have := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 0) h
    simp [T_pow, LaurentPolynomial.T_apply, show ((i : ℤ) + 1) * 2 ≠ 0 by omega] at this
  have hg : ∀ p, ∃ g, quantumSquare (g * qPochhammer (T 1) (univ.sup p)) = b p := by
    intro p
    have hdvd : qPochhammer (T 2 : ℤ[T;T⁻¹]) (univ.sup p) ∣ b p := by
      rcases (univ : Finset D.Component).eq_empty_or_nonempty with he | hne
      · simp [he, qPochhammer]
      · obtain ⟨i, -, hi⟩ := exists_mem_eq_sup _ hne p
        rw [hi]
        exact ((qPochhammer_dvd_brace _).trans (hdiv p i)).mul_right _
    obtain ⟨d, hd⟩ := hdvd
    have hb : negateVariable (b p) = b p := by
      simp only [b, map_mul, map_prod, negateVariable_coefficient c hpar,
        negateVariable_twistCoefficient, prod_mul_distrib, prod_pow_eq_pow_sum]
      have : ((-1 : ℤ[T;T⁻¹]) ^ (∑ i, twistExponent (p i))) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        simp
      linear_combination (c p * ∏ i, twistCoefficient (w i) (p i)) * this
    have hfix : negateVariable (qPochhammer (T 2 : ℤ[T;T⁻¹]) (univ.sup p)) =
        qPochhammer (T 2) (univ.sup p) := by
      rw [map_qPochhammer, negateVariable_T, Int.negOnePow_even 2 even_two]
      simp
    have hdfix : negateVariable d = d := by
      refine mul_left_cancel₀ (hpoch (univ.sup p)) ?_
      rw [← hd]
      conv_rhs => rw [← hb, hd, map_mul, hfix]
    obtain ⟨g, rfl⟩ := exists_quantumSquare_of_negateVariable d hdfix
    exact ⟨g, by rw [map_mul, hsq, hd, mul_comm]⟩
  choose g hg using hg
  refine ⟨g, hg, fun r z hr hz h => ?_⟩
  set x : ℂˣ := z ^ 4 with hx
  have hxval : ((x : ℂˣ) : ℂ) = (z : ℂ) ^ 4 := by rw [hx, Units.val_pow_eq_pow_val]
  have hord : orderOf ((z : ℂ) ^ 4) = r :=
    (hz.pow (by omega) (rfl : 4 * r = 4 * r)).eq_orderOf.symm
  have hsquare : ∀ f, bracketEval (z ^ 2) (quantumSquare f) =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x f := fun f => by
    rw [bracketEval_quantumSquare, hx, ← pow_mul]
    rfl
  have hval : D.wrtValue r z =
      bracketEval (z ^ 2) (∑ p ∈ Fintype.piFinset fun _ => range r, b p) := by
    rcases hr.eq_or_lt with rfl | hr
    · have h0 := congrArg (bracketEval z) (hc 1 (fun _ => 0) fun _ => one_pos)
      simp only [framedColoredJones_one, range_one, Fintype.piFinset_singleton, sum_singleton,
        map_one, cyclotomicBasis, qBinom_self, qBraceProd_zero, mul_one, prod_const_one,
        Nat.cast_zero, zero_mul, mul_zero, sum_const_zero, T_zero, one_mul, zero_add,
        bracketEval_quantumSquare] at h0
      simp only [wrtValue, if_pos, range_one, Fintype.piFinset_singleton, sum_singleton, b,
        twistCoefficient, pow_zero, twistExponent, map_one, Nat.cast_zero, mul_zero, neg_zero,
        T_zero, mul_one, prod_const_one, zero_mul, Nat.zero_div]
      exact h0
    · exact wrtValue_eq_sum_twistCoefficient hz hr hw (by omega) (hc r) hdiv
  rw [hval, HabiroRing.eval_series_eq_sum_eval, hord, map_sum,
    ← sum_fiberwise_of_maps_to (g := fun p => univ.sup p) (t := range r) (fun p hp => mem_range.2
      ((Finset.sup_lt_iff (show (⊥ : ℕ) < r from Nat.lt_of_lt_of_le Nat.zero_lt_one hr)).2
        fun i _ =>
        mem_range.1 (Fintype.mem_piFinset.1 hp i)))]
  refine sum_congr rfl fun m hm => ?_
  have hset : (Fintype.piFinset fun _ : D.Component => range r).filter
      (fun p => univ.sup p = m) =
      (Fintype.piFinset fun _ : D.Component => range (m + 1)).filter (fun p => univ.sup p = m) := by
    ext p
    simp only [mem_filter, Fintype.mem_piFinset, mem_range]
    refine and_congr_left fun hp => ⟨fun _ i => ?_, fun _ i => ?_⟩ <;>
      · have := Finset.le_sup (f := p) (mem_univ i)
        have := mem_range.1 hm
        omega
  rw [hset, map_sum, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  have heval : HabiroRing.eval ((z : ℂ) ^ 4) h (HabiroRing.mapLaurent (g p)) =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x (g p) := by
    simp only [← hxval]
    exact HabiroRing.eval_mapLaurent _ _
  rw [heval, ← hg p, (mem_filter.1 hp).2, hsquare, map_mul, map_qPochhammer, eval₂_T, zpow_one,
    hxval]

/-- A diagram with diagonal linking matrix of entries `±1` and a cyclotomic expansion with
divisible coefficients and values of the parity of the colours has an element of the Habiro ring
whose value at every root of unity is `τ_ζ`. -/
theorem exists_habiroRing_wrtValue {D : LinkDiagram} {w : D.Component → ℤˣ}
    (hw : D.doubledLinkingMatrix = Matrix.diagonal fun i => 2 * (w i : ℤ))
    {c : (D.Component → ℕ) → ℤ[T;T⁻¹]} (hc : ∀ N, D.HasCyclotomicExpansion w N c)
    (hdiv : ∀ p i,
          qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * p i + 1 : ℕ) (p i) *
          qNat (isUnit_T (R := ℤ) 1).unit (p i + 1) ∣ c p)
    (hpar : ∀ (N : ℕ) (n : D.Component → ℕ), (∀ i, n i < N) →
      negateVariable (∑ p ∈ Fintype.piFinset fun _ => range N,
          c p * ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i) (n i)) =
        (-1) ^ (∑ i, n i) * ∑ p ∈ Fintype.piFinset fun _ => range N,
          c p * ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i) (n i)) :
    ∃ J : HabiroRing ℤ, ∀ (r : ℕ) (z : ℂˣ), 1 ≤ r → IsPrimitiveRoot (z : ℂ) (4 * r) →
      ∀ h : IsOfFinOrder ((z : ℂ) ^ 4),
        D.wrtValue r z = HabiroRing.eval ((z : ℂ) ^ 4) h J :=
  let ⟨_, _, h⟩ := exists_habiroRing_series hw hc hdiv hpar
  ⟨_, h⟩

end LinkDiagram

end Canon
