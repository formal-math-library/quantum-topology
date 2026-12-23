import Canon.Published.CubicCode.SyndromeIdeal
import Canon.Lemmas.CubicCode.LatticeExcitation
import Canon.Quantum.CubicCode.TorusRing
import Mathlib.Algebra.DualNumber

/-!
# Tests for the syndrome ideal of Haah's cubic code

* The ideal consists of the sets of generators that products of operators `σˣ` on sites with
  nonnegative coordinates excite, for the generators of the cubic code on the infinite lattice.
* On a torus it becomes the ideal of the cubic code on the torus.
* Four generators at arbitrarily large distances can be excited together; a single generator and two
  generators at neighbouring sites cannot.
-/

namespace Published.CubicCode

namespace SyndromeIdealSanity

open MvPolynomial Quantum.CubicCode

/-- The coefficients of a polynomial as a function on the sites of the cubic lattice. -/
noncomputable def bits (p : MvPolynomial (Fin 3) (ZMod 2)) (v : Fin 3 → ℤ) : ZMod 2 :=
  if ∀ i, 0 ≤ v i then coeff (Finsupp.equivFunOnFinite.symm fun i => (v i).toNat) p else 0

/-- The coefficients of a sum. -/
theorem bits_add (p q : MvPolynomial (Fin 3) (ZMod 2)) (v : Fin 3 → ℤ) :
    bits (p + q) v = bits p v + bits q v := by
  simp only [bits]
  split_ifs <;> simp

/-- Multiplication by a variable moves the coefficients by a unit vector. -/
theorem bits_mul_X (p : MvPolynomial (Fin 3) (ZMod 2)) (i : Fin 3) (v : Fin 3 → ℤ) :
    bits (p * X i) v = bits p (v - Pi.single i 1) := by
  by_cases h : ∀ j, 0 ≤ v j
  · rw [bits, if_pos h, coeff_mul_X']
    by_cases hi : 0 < v i
    · rw [if_pos (by simpa using hi), bits, if_pos]
      · congr 1
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      · intro j
        by_cases hj : j = i
        · subst hj; simp; omega
        · simpa [hj] using h j
    · rw [if_neg (by simpa using hi), bits, if_neg]
      intro h2
      have := h2 i
      simp at this
      omega
  · rw [bits, if_neg h, bits, if_neg]
    intro h2
    refine h fun j => ?_
    have := h2 j
    by_cases hj : j = i
    · subst hj; simp at this; omega
    · simpa [hj] using this

/-- The generators excited by the operator `σˣ` applied to the qubits `1` in the pattern `f` and to
the qubits `2` in the pattern `g` are those in the pattern of the combination of the two syndrome
polynomials with coefficients `f` and `g`. -/
theorem pauliForm_eq_bits (f g : MvPolynomial (Fin 3) (ZMod 2)) (P : Qubit ℤ →₀ ZMod 2 × ZMod 2)
    (h0 : ∀ v, (P (v, 0)).1 = bits f v) (h1 : ∀ v, (P (v, 1)).1 = bits g v) (v : Fin 3 → ℤ) :
    Quantum.pauliForm P (generator (Sum.inr v)) =
      bits (f * syndromePolynomial 0 + g * syndromePolynomial 1) v := by
  have e : f * syndromePolynomial 0 + g * syndromePolynomial 1 =
      f + f * X 0 + f * X 1 + f * X 2 + (g + g * X 1 * X 0 + g * X 2 * X 1 + g * X 0 * X 2) := by
    simp only [syndromePolynomial, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [pauliForm_generator_inr, e]
  simp only [bits_add, bits_mul_X, h0, h1, CubicCode.syndrome, sub_sub]

/-- The sites where the coefficient of a polynomial is `1` are its exponents. -/
theorem bits_eq_one_iff (p : MvPolynomial (Fin 3) (ZMod 2)) (v : Fin 3 → ℤ) :
    bits p v = 1 ↔ ∃ m ∈ p.support, ∀ i, v i = (m i : ℤ) := by
  have h2 : ∀ a : ZMod 2, a = 1 ↔ a ≠ 0 := by decide
  constructor
  · intro h
    have hv : ∀ i, 0 ≤ v i := by
      by_contra hv
      rw [bits, if_neg hv] at h
      exact zero_ne_one h
    rw [bits, if_pos hv, h2] at h
    exact ⟨_, mem_support_iff.2 h, fun i => (Int.toNat_of_nonneg (hv i)).symm⟩
  · rintro ⟨m, hm, hv⟩
    rw [bits, if_pos fun i => by rw [hv]; positivity, h2]
    convert mem_support_iff.1 hm
    ext i
    simp [hv]

/-- The coefficients of the polynomial `1`. -/
theorem bits_one (v : Fin 3 → ℤ) : bits 1 v = if v = 0 then 1 else 0 := by
  have e : (Finsupp.equivFunOnFinite.symm fun i => (v i).toNat : Fin 3 →₀ ℕ) = 0 ↔ v ≤ 0 := by
    simp [Finsupp.ext_iff, Pi.le_def]
  by_cases hv : ∀ i, 0 ≤ v i
  · rw [bits, if_pos hv, coeff_one]
    refine if_congr ?_ rfl rfl
    rw [eq_comm, e]
    exact ⟨fun h => le_antisymm h hv, fun h => h.le⟩
  · rw [bits, if_neg hv, if_neg]
    rintro rfl
    exact hv fun _ => le_rfl

/-- The operator `σˣ` on a qubit of the site `0` excites the generators of `Z`-type based at the
exponents of the syndrome polynomial of this qubit, and no others. -/
theorem excitation_single (j : Fin 2) :
    excitation (Finsupp.single ((0, j) : Qubit ℤ) (1, 0)) =
      Sum.inr '' {v | ∃ m ∈ (syndromePolynomial j).support, ∀ i, v i = (m i : ℤ)} := by
  have h (k : Fin 2) (v : Fin 3 → ℤ) : (Finsupp.single ((0, j) : Qubit ℤ)
      ((1, 0) : ZMod 2 × ZMod 2) (v, k)).1 = bits (if k = j then 1 else 0) v := by
    by_cases hk : k = j
    · subst hk
      rw [if_pos rfl, bits_one, Finsupp.single_apply]
      simp only [Prod.mk.injEq, and_true, eq_comm (a := (0 : Fin 3 → ℤ))]
      split_ifs <;> rfl
    · rw [if_neg hk, Finsupp.single_eq_of_ne fun h => hk (congrArg Prod.snd h)]
      simp [bits]
  ext (v | v)
  · simp [excitation, pauliForm_generator_inl, CubicCode.syndrome, Finsupp.single_apply, apply_ite]
  · simp only [excitation, Set.mem_ofPred_eq, Set.mem_image, Sum.inr.injEq, exists_eq_right]
    rw [pauliForm_eq_bits _ _ _ (h 0) (h 1), ← bits_eq_one_iff]
    fin_cases j <;> simp

/-- A pattern on finitely many sites with nonnegative coordinates is that of a polynomial. -/
theorem exists_bits_eq (a : (Fin 3 → ℤ) → ZMod 2) (ha : a.support.Finite)
    (ha0 : ∀ v, a v ≠ 0 → ∀ i, 0 ≤ v i) : ∃ f, ∀ v, bits f v = a v := by
  have hinj : Function.Injective fun (m : Fin 3 →₀ ℕ) (i : Fin 3) => (m i : ℤ) := fun m m' h =>
    Finsupp.ext fun i => Int.ofNat_inj.1 (congrFun h i)
  have hfin := ha.preimage hinj.injOn
  refine ⟨∑ m ∈ hfin.toFinset, monomial m (a fun i => (m i : ℤ)), fun v => ?_⟩
  by_cases hv : ∀ i, 0 ≤ v i
  · have e : (fun i => (((Finsupp.equivFunOnFinite.symm fun i => (v i).toNat) : Fin 3 →₀ ℕ) i : ℤ)) =
        v := funext fun i => Int.toNat_of_nonneg (hv i)
    rw [bits, if_pos hv, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq', Set.Finite.mem_toFinset, Set.mem_preimage, e,
      Function.mem_support]
    split_ifs with h
    · rfl
    · exact (not_not.1 h).symm
  · rw [bits, if_neg hv]
    exact (not_not.1 fun h => hv (ha0 v h)).symm

/-- A polynomial is determined by its coefficients on the lattice. -/
theorem eq_of_bits_eq {p q : MvPolynomial (Fin 3) (ZMod 2)} (h : ∀ v, bits p v = bits q v) :
    p = q := by
  ext m
  have := h fun i => (m i : ℤ)
  have e : (Finsupp.equivFunOnFinite.symm fun i => ((m i : ℤ)).toNat : Fin 3 →₀ ℕ) = m := by
    ext i
    simp
  rwa [bits, bits, if_pos fun i => by positivity, if_pos fun i => by positivity, e] at this

/-- **The ideal of creatable syndromes.** A polynomial lies in the ideal exactly when some product of
finitely many operators `σˣ`, on qubits of sites with nonnegative coordinates, anticommutes with
the generators of `Z`-type that are based at the exponents of the polynomial and with no other
generator. -/
theorem mem_syndromeIdeal_iff (p : MvPolynomial (Fin 3) (ZMod 2)) :
    p ∈ syndromeIdeal ↔ ∃ P : Qubit ℤ →₀ ZMod 2 × ZMod 2,
      (∀ q, P q ≠ 0 → (∀ i, 0 ≤ q.1 i) ∧ P q = (1, 0)) ∧
        excitation P = Sum.inr '' {v | ∃ m ∈ p.support, ∀ i, v i = (m i : ℤ)} := by
  have h2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  rw [syndromeIdeal, Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    rw [Fin.sum_univ_two]
    have hc (q : Qubit ℤ) (hq : ((bits (c q.2) q.1, 0) : ZMod 2 × ZMod 2) ≠ 0) :
        bits (c q.2) q.1 = 1 := h2 _ fun h => hq (by rw [h]; rfl)
    have hfin : (fun q : Qubit ℤ => ((bits (c q.2) q.1, 0) : ZMod 2 × ZMod 2)).support.Finite := by
      refine (Set.finite_iUnion fun j : Fin 2 => ((c j).support.finite_toSet.image
        fun m => ((fun i => (m i : ℤ), j) : Qubit ℤ))).subset fun q hq => ?_
      obtain ⟨m, hm, hv⟩ := (bits_eq_one_iff _ _).1 (hc q hq)
      exact Set.mem_iUnion.2 ⟨q.2, m, hm, Prod.ext (funext fun i => (hv i).symm) rfl⟩
    refine ⟨Finsupp.ofSupportFinite _ hfin, fun q hq => ⟨fun i => ?_, ?_⟩, ?_⟩
    · obtain ⟨m, -, hv⟩ := (bits_eq_one_iff _ _).1 (hc q hq)
      rw [hv]
      positivity
    · exact Prod.ext (hc q hq) rfl
    · ext (v | v)
      · simp [excitation, pauliForm_generator_inl, Finsupp.ofSupportFinite_coe, CubicCode.syndrome]
      · simp only [excitation, Set.mem_ofPred_eq, Set.mem_image, Sum.inr.injEq, exists_eq_right]
        rw [pauliForm_eq_bits (c 0) (c 1) _ (fun _ => rfl) (fun _ => rfl), bits_eq_one_iff]
  · rintro ⟨P, hP, hE⟩
    have ha (j : Fin 2) : ∃ f, ∀ v, bits f v = (P (v, j)).1 := by
      have hinj : Function.Injective fun v : Fin 3 → ℤ => ((v, j) : Qubit ℤ) :=
        fun u v h => congrArg Prod.fst h
      have hne (v : Fin 3 → ℤ) (hv : (P (v, j)).1 ≠ 0) : P (v, j) ≠ 0 := fun h => hv (by rw [h]; rfl)
      exact exists_bits_eq _ ((P.support.finite_toSet.preimage hinj.injOn).subset fun v hv =>
        Finsupp.mem_support_iff.2 (hne v hv)) fun v hv => (hP _ (hne v hv)).1
    obtain ⟨f, hf⟩ := ha 0
    obtain ⟨g, hg⟩ := ha 1
    refine ⟨![f, g], ?_⟩
    rw [Fin.sum_univ_two]
    refine eq_of_bits_eq fun v => ?_
    have h3 := Set.ext_iff.1 hE (Sum.inr v)
    simp only [excitation, Set.mem_ofPred_eq, Set.mem_image, Sum.inr.injEq, exists_eq_right] at h3
    rw [← bits_eq_one_iff, pauliForm_eq_bits f g _ (fun _ => (hf _).symm) fun _ => (hg _).symm] at h3
    have h4 : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b := by decide
    exact h4 _ _ h3

/-- On the torus of side `L` the ideal becomes the ideal `I_L` of the cubic code. -/
theorem map_syndromeIdeal (L : ℕ) : syndromeIdeal.map (Ideal.Quotient.mk _) = cubicIdeal L := by
  rw [syndromeIdeal, Ideal.map_span, syndromePolynomial, Matrix.range_cons, Matrix.range_cons,
    Matrix.range_empty, Set.union_empty, Set.singleton_union, Set.image_pair, cubicIdeal]

/-- The syndrome with a single excited generator cannot be created: every operator excites an even
number of generators. -/
theorem one_notMem : (1 : MvPolynomial (Fin 3) (ZMod 2)) ∉ syndromeIdeal := by
  intro h
  have h1 : syndromeIdeal ≤ RingHom.ker (aeval fun _ => (1 : ZMod 2)) := by
    rw [syndromeIdeal, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j <;> simp [syndromePolynomial, RingHom.mem_ker] <;> decide
  simpa [RingHom.mem_ker] using h1 h

/-- Two excited generators at neighbouring sites cannot be created: the two polynomials vanish at the
point `x = y = 1 + ε`, `z = 1` over the dual numbers, and `1 + x` does not. -/
theorem one_add_X_notMem : (1 + X 0 : MvPolynomial (Fin 3) (ZMod 2)) ∉ syndromeIdeal := by
  intro h
  have h2 : ((1 : ZMod 2) + 1) = 0 := by decide
  have h1 : syndromeIdeal ≤ RingHom.ker (aeval (![1 + DualNumber.eps, 1 + DualNumber.eps, 1] :
      Fin 3 → DualNumber (ZMod 2))) := by
    rw [syndromeIdeal, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j <;> simp [syndromePolynomial, RingHom.mem_ker] <;> ext <;> simp [h2]
  have h3 := congrArg TrivSqZeroExt.snd (RingHom.mem_ker.1 (h1 h))
  simp at h3

/-- Four excited generators at arbitrarily large distances can be created: those at the sites
`0, 2 ^ k e₁, 2 ^ k e₂, 2 ^ k e₃`. -/
theorem one_add_pow_mem (k : ℕ) :
    (1 + X 0 ^ 2 ^ k + X 1 ^ 2 ^ k + X 2 ^ 2 ^ k : MvPolynomial (Fin 3) (ZMod 2)) ∈
      syndromeIdeal := by
  have h : syndromePolynomial 0 ^ 2 ^ k ∈ syndromeIdeal :=
    Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self 0)) _ (by positivity)
  rwa [syndromePolynomial, Matrix.cons_val_zero, add_pow_char_pow, add_pow_char_pow,
    add_pow_char_pow, one_pow] at h

end SyndromeIdealSanity

end Published.CubicCode
