import Canon.Published3.QHolonomic.WeylFiltration
import Canon.Lemmas.Links3.QHolonomic.WeylFiltration
import Canon.QHolonomic.Holonomic.Sanity

/-!
# Tests for the filtration of the `q`-Weyl algebra

* Monomials: values in one and in two variables; they form a basis; the product of two monomials;
  their action on discrete functions; `E * Q` is not a monomial.
* Operators `p(Q) * E ^ b`: additivity, products, the operators with `p` a monomial, the action on
  discrete functions with a computed value.
* The action of the polynomials in the `Q i`: it is the only algebra map with the given values at
  the variables, and it agrees with the action of the `q`-Weyl algebra.
* The filtration: its steps are spanned by monomials, it is exhaustive and multiplicative, and in
  one variable the step `F_m` has rank `(m + 1) (m + 2) / 2`.
* The dimensions of `F_m / (F_m ∩ I_f)`: `0` for the zero function, `m + 1` for a constant, `1` for
  the function supported at `0`, and `(m + 1) (m + 2) / 2` for the indicator function of the powers
  of two, which satisfies no recursion relation. A function is `q`-holonomic exactly when they are
  bounded by `C (m + 1) ^ r`.
-/

namespace Published3.QWeyl.Test

open QHolonomic QHolonomic.QWeylAlgebra

section Monomial

variable {R : Type*} [CommRing R] (q : R) {ι : Type*} [Fintype ι]

/-- In one variable the monomial with the exponents `a`, `b` is `Q ^ a * E ^ b`. -/
theorem monomial_unit (a b : Unit → ℕ) :
    monomial q a b = Q q () ^ a () * E q () ^ b () := by
  have ha : a = Pi.single () (a ()) := funext fun _ => by simp
  have hb : b = Pi.single () (b ()) := funext fun _ => by simp
  rw [monomial, ha, hb, powQ_single, powE_single]
  simp

/-- In two variables the monomial with the exponents `(3, 1)` and `(0, 2)` is
`Q₀ ^ 3 * Q₁ * E₁ ^ 2`. -/
theorem monomial_fin_two :
    monomial q ![3, 1] ![0, 2] = Q q 0 ^ 3 * Q q 1 * E q (1 : Fin 2) ^ 2 := by
  have ha : (![3, 1] : Fin 2 → ℕ) = Pi.single 0 3 + Pi.single 1 1 := by
    funext i
    fin_cases i <;> simp
  have hb : (![0, 2] : Fin 2 → ℕ) = Pi.single 1 2 := by
    funext i
    fin_cases i <;> simp
  rw [monomial, ha, hb, powQ_add, powQ_single, powQ_single, powE_single, pow_one]

/-- The monomials form a basis of the `q`-Weyl algebra. -/
theorem monomial_basis :
    LinearIndependent R (fun p : (ι → ℕ) × (ι → ℕ) => monomial q p.1 p.2) ∧
      Submodule.span R (Set.range fun p : (ι → ℕ) × (ι → ℕ) => monomial q p.1 p.2) = ⊤ :=
  ⟨linearIndependent_monomial q, span_range_monomial q⟩

/-- The monomial `Q ^ a * E ^ b` sends a discrete function `f` to
`n ↦ q ^ (a ⬝ n) • f (n + b)`. -/
theorem toEnd_monomial [DecidableEq ι] {M : Type*} [AddCommMonoid M] [Module R M] (a b : ι → ℕ)
    (f : (ι → ℕ) → M) :
    toEnd M q (monomial q a b) f = fun n => q ^ (∑ i, a i * n i) • f (n + b) :=
  funext (toEnd_monomial_apply q a b f)

/-- The product `E * Q` is `q` times the monomial with the exponents `1`, `1`. -/
theorem E_mul_Q_eq_smul_monomial :
    E q () * Q q () = q • monomial q (fun _ => 1) (fun _ => 1) := by
  rw [monomial_unit, pow_one, pow_one, E_mul_Q]

/-- The product `E * Q` is not the monomial with the exponents `1`, `1` for `q = 2`: on the
constant function `1` it takes the value `2` at `0`, and the monomial takes the value `1`. -/
theorem E_mul_Q_ne_monomial :
    E (2 : ℤ) () * Q (2 : ℤ) () ≠ monomial (2 : ℤ) (fun _ => 1) (fun _ => 1) := by
  intro h
  have h1 := congrArg (fun P => toEnd ℤ (2 : ℤ) P (fun _ => 1) 0) h
  simp only [map_mul, Module.End.mul_apply, toEnd_E_apply, toEnd_Q_apply,
    toEnd_monomial_apply] at h1
  norm_num at h1

end Monomial

section Term

variable {R : Type*} [CommRing R] (q : R) {ι : Type*} [Fintype ι]

/-- The operator `p(Q) * E ^ b` for a monomial `p = c Q ^ a` is `c Q ^ a * E ^ b`. -/
theorem term_monomial (a : ι →₀ ℕ) (c : R) (b : ι → ℕ) :
    term q (MvPolynomial.monomial a c) b = c • monomial q a b := by
  classical
  rw [term, MvPolynomial.support_monomial]
  split_ifs with h
  · simp [h]
  · simp

/-- The operators `p(Q) * E ^ b` are additive in `p`. -/
theorem term_add (p p' : MvPolynomial ι R) (b : ι → ℕ) :
    term q (p + p') b = term q p b + term q p' b := by
  classical
  have h : ∀ (r : MvPolynomial ι R) (s : Finset (ι →₀ ℕ)), r.support ⊆ s →
      term q r b = ∑ a ∈ s, r.coeff a • monomial q a b := fun r s hs =>
    Finset.sum_subset hs fun a _ ha => by rw [MvPolynomial.notMem_support_iff.1 ha, zero_smul]
  rw [h (p + p') (p.support ∪ p'.support) MvPolynomial.support_add,
    h p _ Finset.subset_union_left, h p' _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  simp only [MvPolynomial.coeff_add, add_smul]

/-- The operator `p(Q) * E ^ b` acts on a discrete function `f` by
`n ↦ p(q ^ n₁, …, q ^ n_r) • f (n + b)`. -/
theorem toEnd_term [DecidableEq ι] {M : Type*} [AddCommMonoid M] [Module R M]
    (p : MvPolynomial ι R) (b : ι → ℕ) (f : (ι → ℕ) → M) (n : ι → ℕ) :
    toEnd M q (term q p b) f n = MvPolynomial.eval (fun i => q ^ n i) p • f (n + b) :=
  toEnd_term_apply q p b f n

/-- A value: for `q = 2` the operator `(Q ^ 2 + 1) * E` sends the function `n ↦ n` to a function
with the value `(8 ^ 2 + 1) * 4 = 260` at `3`. -/
theorem toEnd_term_value :
    toEnd ℤ (2 : ℤ) (term 2 (MvPolynomial.X () ^ 2 + 1) fun _ => 1)
      (fun n : Unit → ℕ => (n () : ℤ)) (fun _ => 3) = 260 := by
  rw [toEnd_term_apply]
  norm_num

/-- A value: the constant polynomial `3` gives the scalar `3` of the `q`-Weyl algebra. -/
theorem term_C_three :
    term (2 : ℤ) (MvPolynomial.C 3 : MvPolynomial Unit ℤ) 0 = algebraMap ℤ _ 3 := by
  rw [MvPolynomial.C_apply, term_monomial, Finsupp.coe_zero, monomial, powQ_zero, powE_zero,
    mul_one, Algebra.algebraMap_eq_smul_one]

end Term

section MulOperator

variable {R : Type*} [CommRing R] (q : R) {ι : Type*} (M : Type*) [AddCommMonoid M] [Module R M]

/-- A variable acts as the generator `Q i`, which multiplies the value at `n` by `q ^ n i`. -/
theorem mulOperator_X [DecidableEq ι] (i : ι) :
    mulOperator q M (MvPolynomial.X i) = toEnd M q (Q q i) := by
  refine LinearMap.ext fun f => funext fun n => ?_
  rw [toEnd_Q_apply]
  simp [mulOperator]

/-- The action of the polynomials is the only algebra map under which the variables act as the
generators `Q i`. -/
theorem mulOperator_unique [DecidableEq ι]
    (φ : MvPolynomial ι R →ₐ[R] Module.End R ((ι → ℕ) → M))
    (h : ∀ i, φ (MvPolynomial.X i) = toEnd M q (Q q i)) : φ = mulOperator q M :=
  MvPolynomial.algHom_ext fun i => (h i).trans (mulOperator_X q M i).symm

/-- The polynomial `p` acts as the element `p(Q)` of the `q`-Weyl algebra. -/
theorem mulOperator_eq_toEnd_term [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι R) :
    mulOperator q M p = toEnd M q (term q p 0) := by
  refine LinearMap.ext fun f => funext fun n => ?_
  rw [toEnd_term_apply, add_zero]
  rfl

/-- A value: for `q = 2` the polynomial `Q₀ Q₁ + 5` multiplies the value at `(1, 3)` by
`2 * 8 + 5 = 21`. -/
theorem mulOperator_value (f : (Fin 2 → ℕ) → ℤ) :
    mulOperator (2 : ℤ) ℤ (MvPolynomial.X 0 * MvPolynomial.X 1 + 5) f ![1, 3] =
      21 * f ![1, 3] := by
  have h : (5 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C 5 := rfl
  rw [h]
  simp [mulOperator]

end MulOperator

section Filtration

variable {R : Type*} [CommRing R] (q : R) {ι : Type*}

/-- The step `F_m` is spanned by the monomials `Q ^ a * E ^ b` of total degree at most `m`. -/
theorem filtration_eq_span [Fintype ι] (m : ℕ) : filtration q ι m =
    Submodule.span R {x | ∃ a b : ι → ℕ, ∑ i, a i + ∑ i, b i ≤ m ∧ x = monomial q a b} :=
  filtration_eq_span_monomial q m

/-- The step `F_0` consists of the scalars. -/
theorem filtration_zero :
    filtration q ι 0 = Submodule.span R {(1 : QHolonomic.QWeylAlgebra R q ι)} :=
  HolonomicTest.degreeLE_zero q

/-- The product `Q * E` has total degree two: it does not lie in the step `F_1` for `q = 2`. -/
theorem Q_mul_E_notMem_filtration_one :
    Q (2 : ℤ) () * E (2 : ℤ) () ∉ filtration (2 : ℤ) Unit 1 :=
  HolonomicTest.Q_mul_E_not_mem_degreeLE_one

/-- The filtration is compatible with products. -/
theorem mul_mem_filtration {m n : ℕ} {x y : QHolonomic.QWeylAlgebra R q ι}
    (hx : x ∈ filtration q ι m) (hy : y ∈ filtration q ι n) : x * y ∈ filtration q ι (m + n) :=
  mul_mem_degreeLE hx hy

/-- Every element of the `q`-Weyl algebra lies in some step of the filtration. -/
theorem exists_mem_filtration [Fintype ι] (x : QHolonomic.QWeylAlgebra R q ι) :
    ∃ m, x ∈ filtration q ι m := by
  have hx : x ∈ Submodule.span R (Set.range fun p : (ι → ℕ) × (ι → ℕ) => monomial q p.1 p.2) :=
    span_range_monomial (ι := ι) q ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    refine ⟨∑ i, p.1 i + ∑ i, p.2 i, ?_⟩
    rw [filtration_eq_span_monomial]
    exact Submodule.subset_span ⟨p.1, p.2, le_rfl, rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨max m n, Submodule.add_mem _ ((filtration q ι).monotone (le_max_left m n) hm)
      ((filtration q ι).monotone (le_max_right m n) hn)⟩
  | smul r x _ hx =>
    obtain ⟨m, hm⟩ := hx
    exact ⟨m, Submodule.smul_mem _ r hm⟩

/-- The number of the pairs `(k, j)` with `j ≤ k ≤ m`. -/
theorem card_sigma_fin (m : ℕ) :
    Fintype.card (Σ k : Fin (m + 1), Fin (k + 1)) = (m + 1) * (m + 2) / 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => k + 1)]
  have h := Finset.sum_range_succ' (fun k => k) (m + 1)
  rw [add_zero] at h
  rw [← h, Finset.sum_range_id]
  simp [mul_comm]

/-- In one variable the step `F_m` is free of rank `(m + 1) (m + 2) / 2`, the number of the
monomials of total degree at most `m`. -/
theorem finrank_filtration_unit [Nontrivial R] (m : ℕ) :
    Module.finrank R (filtration q Unit m) = (m + 1) * (m + 2) / 2 := by
  have hinj : Function.Injective fun x : Σ k : Fin (m + 1), Fin (k + 1) =>
      ((fun _ => (x.2 : ℕ), fun _ => (x.1 : ℕ) - x.2) : (Unit → ℕ) × (Unit → ℕ)) := by
    rintro ⟨⟨k, hk⟩, ⟨j, hj⟩⟩ ⟨⟨k', hk'⟩, ⟨j', hj'⟩⟩ h
    have h1 : j = j' := congrFun (congrArg Prod.fst h) ()
    have h2 : k - j = k' - j' := congrFun (congrArg Prod.snd h) ()
    subst h1
    have h3 : k = k' := by
      simp only at hj hj'
      omega
    subst h3
    rfl
  have hli := (linearIndependent_monomial (ι := Unit) q).comp _ hinj
  have hspan : filtration q Unit m = Submodule.span R (Set.range
      ((fun p : (Unit → ℕ) × (Unit → ℕ) => monomial q p.1 p.2) ∘
        fun x : Σ k : Fin (m + 1), Fin (k + 1) =>
          (fun _ => (x.2 : ℕ), fun _ => (x.1 : ℕ) - x.2))) := by
    rw [filtration_eq_span_monomial]
    congr 1
    ext x
    constructor
    · rintro ⟨a, c, hac, rfl⟩
      have h : a () + c () ≤ m := by simpa using hac
      refine ⟨⟨⟨a () + c (), by omega⟩, ⟨a (), by simp⟩⟩, ?_⟩
      simp only [Function.comp_apply, add_tsub_cancel_left]
    · rintro ⟨⟨⟨k, hk⟩, ⟨j, hj⟩⟩, rfl⟩
      simp only at hj
      refine ⟨_, _, ?_, rfl⟩
      simp only [Finset.univ_unique, Finset.sum_singleton]
      omega
  rw [hspan, finrank_span_eq_card hli, card_sigma_fin]

/-- In finitely many variables the step `F_m` is a finitely generated module. -/
theorem finite_filtration [Finite ι] (m : ℕ) : Module.Finite R (filtration q ι m) := by
  refine Module.Finite.iff_fg.2 (Submodule.fg_span ?_)
  refine ((List.finite_length_le (ι ⊕ ι) m).image
    fun l => (l.map (Sum.elim (Q q) (E q))).prod).subset ?_
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨l, hl, rfl⟩

end Filtration

section Dimension

variable {R : Type*} [CommRing R] [IsDomain R] (q : R) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [AddCommMonoid M] [Module R M]

/-- The dimension is the rank of the image of `F_m` in the quotient by the recursion ideal. -/
theorem hilbertFunction_eq_rank (f : (ι → ℕ) → M) (m : ℕ) :
    (hilbertFunction q f m : Cardinal) = Module.rank R
      ↥(Submodule.map ((recursionIdeal q f).restrictScalars R).mkQ (degreeLE q ι m)) := by
  have := finite_filtration q (ι := ι) m
  exact Module.finrank_eq_rank R
    ↥((filtration q ι m).map ((recursionIdeal q f).restrictScalars R).mkQ)

/-- For a generic `q` a function of `r` variables is `q`-holonomic exactly when the dimensions
are at most `C * (m + 1) ^ r` for some constant `C`. -/
theorem isQHolonomic_iff (hq : Function.Injective fun k : ℕ => q ^ k) (f : (ι → ℕ) → M) :
    IsQHolonomic q f ↔ ∃ C : ℕ, ∀ m : ℕ,
      hilbertFunction q f m ≤ C * (m + 1) ^ Fintype.card ι := by
  rw [IsQHolonomic, and_iff_right (inferInstance : IsDomain R), and_iff_right hq]
  refine exists_congr fun C => forall_congr' fun m => ?_
  rw [← hilbertFunction_eq_rank, Nat.cast_le]

/-- The dimension is that of `F_m / (F_m ∩ I_f)` over the fraction field. -/
theorem hilbertFunction_eq_finrank_fractionRing (f : (ι → ℕ) → M) (m : ℕ) :
    hilbertFunction q f m = Module.finrank (FractionRing R) (LocalizedModule (nonZeroDivisors R)
      (↥(filtration q ι m) ⧸ Submodule.comap (filtration q ι m).subtype
        ((recursionIdeal q f).restrictScalars R))) := by
  obtain ⟨e⟩ := HolonomicTest.nonempty_linearEquiv_quotient_inf q f m
  have h := IsLocalizedModule.rank_eq (nonZeroDivisors R) le_rfl
    (LocalizedModule.mkLinearMap (nonZeroDivisors R) (↥(filtration q ι m) ⧸
      Submodule.comap (filtration q ι m).subtype ((recursionIdeal q f).restrictScalars R)))
  rw [Module.finrank, IsFractionRing.rank_right_eq R (LocalizedModule _ _), h, hilbertFunction,
    Module.finrank]
  exact congrArg Cardinal.toNat e.rank_eq.symm

/-- The dimensions for the zero function are zero. -/
theorem hilbertFunction_zero (m : ℕ) : hilbertFunction q (0 : (ι → ℕ) → M) m = 0 := by
  have h : (recursionIdeal q (0 : (ι → ℕ) → M)).restrictScalars R = ⊤ :=
    eq_top_iff.2 fun P _ => map_zero (toEnd M q P)
  rw [hilbertFunction, h]
  exact Module.finrank_zero_of_subsingleton

/-- A value: over `ℚ` with `q = 2` the dimension for the zero function and `m = 0` is `0`. -/
theorem hilbertFunction_zero_rat :
    hilbertFunction (2 : ℚ) (0 : (Unit → ℕ) → ℚ) 0 = 0 :=
  hilbertFunction_zero 2 0

/-- The dimensions for the constant function `1` of one variable are `m + 1`. -/
theorem hilbertFunction_const_one (hq : Function.Injective fun k : ℕ => q ^ k) (m : ℕ) :
    hilbertFunction q (fun _ : Unit → ℕ => (1 : R)) m = m + 1 := by
  have h := (HolonomicTest.isQHolonomic_const_one_and_rank_eq q hq).2 m
  rw [← hilbertFunction_eq_rank] at h
  exact_mod_cast h

/-- The dimensions for the function of one variable supported at `0` are `1`. -/
theorem hilbertFunction_delta (hq : Function.Injective fun k : ℕ => q ^ k) (m : ℕ) :
    hilbertFunction q (fun n : Unit → ℕ => if n () = 0 then (1 : R) else 0) m = 1 := by
  have h := (HolonomicTest.isQHolonomic_delta_zero_and_rank_eq hq).2 m
  rw [← hilbertFunction_eq_rank] at h
  exact_mod_cast h

/-- The indicator function of the powers of two satisfies no recursion relation, and its
dimensions are those of the steps `F_m` themselves, which grow faster than linearly. -/
theorem hilbertFunction_indicator_pow_two (hq : Function.Injective fun k : ℕ => q ^ k) (m : ℕ) :
    hilbertFunction q
      (Set.indicator {n : Unit → ℕ | ∃ k : ℕ, n () = 2 ^ k} fun _ => (1 : R)) m =
        (m + 1) * (m + 2) / 2 := by
  have h : (recursionIdeal q (Set.indicator {n : Unit → ℕ | ∃ k : ℕ, n () = 2 ^ k}
      fun _ => (1 : R))).restrictScalars R = ⊥ := by
    have h0 := recursionIdeal_indicator_pow_two (ι := Unit) hq
    exact congrArg (Submodule.restrictScalars R) h0
  rw [hilbertFunction, h, ← finrank_filtration_unit q m]
  exact (Submodule.equivMapOfInjective _ (LinearMap.ker_eq_bot.1 (Submodule.ker_mkQ ⊥))
    (filtration q Unit m)).finrank_eq.symm

end Dimension

end Published3.QWeyl.Test
