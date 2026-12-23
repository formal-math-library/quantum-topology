/-
Tests for PBW bases, leading terms and the degree of De Concini and Kac.
-/
import Canon.Lemmas.Skein.QuantumTorus
import Canon.Published3.Algebra.PBWBasis
import Canon.QuantumGroup.PBW
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Tactic

/-!
# Tests for PBW bases

* The monomials in the root vectors of a quantized enveloping algebra are ordered monomials.
* Polynomial algebras and truncated polynomial algebras, the Nichols algebras of a line, have PBW
  bases.
* Polynomials of the degrees `0, 1, 2, …` and the generators of a quantum torus are bases with leading
  terms.
* The degree of De Concini and Kac well-orders the monomials, compatibly with their products.
-/

namespace Published3.PBWBasisSanity

open Polynomial

section Monomial

variable {A : Type*} [Monoid A]

/-- Over the positions `0, …, n - 1` the ordered monomial is the product of the list of powers. -/
theorem orderedMonomial_fin {n : ℕ} (x : Fin n → A) (a : Fin n → ℕ) :
    orderedMonomial x a = (List.ofFn fun i => x i ^ a i).prod := by
  have h : (Finset.univ : Finset (Fin n)).sort = List.finRange n :=
    List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) (List.pairwise_le_finRange n)
      (Multiset.coe_eq_coe.1 (Finset.sort_eq _ _))
  rw [orderedMonomial, h, List.ofFn_eq_map]

/-- The order matters: `x₀ x₁`, not `x₁ x₀`. -/
theorem orderedMonomial_two (x y : A) (a b : ℕ) :
    orderedMonomial ![x, y] ![a, b] = x ^ a * y ^ b := by
  rw [orderedMonomial_fin]
  simp

end Monomial

/-- For matrix units the ordered monomial is `E₀₁ E₁₀ = E₀₀`, not `E₁₀ E₀₁ = E₁₁`. -/
theorem orderedMonomial_matrix :
    orderedMonomial ![!![0, 1; 0, 0], !![0, 0; 1, (0 : ℤ)]] ![1, 1] = !![1, 0; 0, 0] := by
  rw [orderedMonomial_two]
  decide

/-- The monomials in the root vectors of a quantized enveloping algebra are ordered monomials. -/
theorem posPBWMonomial_eq {k I : Type*} [Field k] [DecidableEq I] (q : kˣ)
    (C : QuantumGroup.CartanDatum I) (w : List I) (m : Fin w.length → ℕ) :
    QuantumGroup.Uq.posPBWMonomial k q C w m =
      orderedMonomial (QuantumGroup.Uq.posRootVector k q C w) m :=
  (orderedMonomial_fin _ _).symm

/-- In a commutative algebra the order does not matter. -/
theorem orderedMonomial_comm {ι A : Type*} [Fintype ι] [LinearOrder ι] [CommMonoid A] (x : ι → A)
    (a : ι → ℕ) : orderedMonomial x a = ∏ i, x i ^ a i := by
  rw [orderedMonomial, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]
  rfl

/-- The variables give a PBW basis of a polynomial algebra, with all powers. -/
theorem isPBWBasis_mvPolynomial (ι k : Type*) [Fintype ι] [LinearOrder ι] [CommRing k] :
    IsPBWBasis k (MvPolynomial.X : ι → MvPolynomial ι k) ⊤ := by
  let e : (ι →₀ ℕ) ≃ {a : ι → ℕ // ∀ i, (a i : ℕ∞) < (⊤ : ι → ℕ∞) i} :=
    Finsupp.equivFunOnFinite.trans (Equiv.subtypeUnivEquiv fun a i => ENat.natCast_lt_top _).symm
  refine ⟨(MvPolynomial.basisMonomials ι k).reindex e, fun a => ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective a
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, MvPolynomial.coe_basisMonomials,
    orderedMonomial_comm]
  dsimp only
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _]
  rfl

/-- A generator with `x ^ n = 0`: the truncated polynomial algebra, the Nichols algebra of a line,
has a PBW basis with height `n`. -/
theorem isPBWBasis_truncated (k : Type*) [Field k] (n : ℕ) :
    IsPBWBasis k (fun _ : Fin 1 => AdjoinRoot.root (X ^ n : k[X])) fun _ => n := by
  have hn : (AdjoinRoot.powerBasis' (monic_X_pow (R := k) n)).dim = n := natDegree_X_pow n
  let e : Fin (AdjoinRoot.powerBasis' (monic_X_pow (R := k) n)).dim ≃
      {a : Fin 1 → ℕ // ∀ i, (a i : ℕ∞) < n} :=
    { toFun i := ⟨fun _ => i, fun _ => by exact_mod_cast i.2.trans_eq hn⟩
      invFun a := ⟨a.1 0, (by exact_mod_cast a.2 0 : a.1 0 < n).trans_eq hn.symm⟩
      left_inv _ := rfl
      right_inv a := Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0]) }
  refine ⟨(AdjoinRoot.powerBasis' (monic_X_pow (R := k) n)).basis.reindex e, fun a => ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective a
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, PowerBasis.basis_eq_pow,
    orderedMonomial_comm, Fin.prod_univ_one]
  rfl

/-- `1, x` is not a basis of the polynomials in `x`: the height `2` is too small. -/
theorem not_isPBWBasis_two : ¬IsPBWBasis ℚ (fun _ : Fin 1 => (X : ℚ[X])) fun _ => 2 := by
  rintro ⟨b, -⟩
  have : Finite {a : Fin 1 → ℕ // ∀ i, (a i : ℕ∞) < 2} := by
    refine Finite.of_injective (β := Fin 2) (fun a => ⟨a.1 0, by exact_mod_cast a.2 0⟩) fun a a' h =>
      Subtype.ext (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact congrArg Fin.val h
  exact Polynomial.not_finite (Module.Finite.of_basis b)

/-- Polynomials of the degrees `0, 1, 2, …` are a basis with leading terms. -/
theorem hasLeadingTerms_sequence {k : Type*} [Field k] (S : Sequence k)
    (h : ∀ i, IsUnit (S i).leadingCoeff) : HasLeadingTerms id (S.basis h) := by
  intro m n
  have hb : ⇑(S.basis h) = S := funext (S.basis_eq_self h)
  obtain ⟨c, hc⟩ := ((h m).mul (h n)).mul (h (m + n)).inv
  have hl : (S m * S n).leadingCoeff = (c • S (m + n)).leadingCoeff := by
    rw [leadingCoeff_mul, Units.smul_def, smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C, hc,
      inv_mul_cancel_right₀ (h (m + n)).ne_zero]
  have hd : (S m * S n).degree = (c • S (m + n)).degree := by
    rw [degree_mul, S.degree_eq, S.degree_eq, Units.smul_def, smul_eq_C_mul, degree_C_mul c.ne_zero,
      S.degree_eq, Nat.cast_add]
  refine ⟨c, ?_⟩
  rw [hb]
  change _ ∈ Submodule.span k (S '' Set.Iio (m + n))
  rw [S.span_degreeLT fun i _ => h i, mem_degreeLT]
  refine (degree_sub_lt_left hd (mul_ne_zero (S.ne_zero m) (S.ne_zero n)) hl).trans_eq ?_
  rw [degree_mul, S.degree_eq, S.degree_eq, Nat.cast_add]

/-- The generators of a quantum torus are a basis with leading terms, in which the units are powers of
`q`. -/
theorem hasLeadingTerms_quantumTorus {R Λ : Type*} [CommRing R] [AddCommGroup Λ] (q : Rˣ)
    (ω : Λ →+ Λ →+ ℤ) (d : Λ → ℕ) : HasLeadingTerms d (Skein.QuantumTorus.basis q ω) := by
  intro a b
  refine ⟨q ^ ω a b, ?_⟩
  rw [Skein.QuantumTorus.basis_apply, Skein.QuantumTorus.basis_apply, Skein.QuantumTorus.basis_apply,
    Skein.QuantumTorus.e_mul_e, Units.smul_def, sub_self]
  exact zero_mem _

/-- The degree counts: `X · X = X (X - 1) + X` has no leading term in the basis of the falling
factorials when all exponents have the same degree. -/
theorem not_hasLeadingTerms (S : Sequence ℚ) (h : ∀ i, IsUnit (S i).leadingCoeff) (h₁ : S 1 = X)
    (h₂ : S 2 = X * (X - 1)) : ¬HasLeadingTerms (fun _ => 0 : ℕ → ℕ) (S.basis h) := by
  intro H
  obtain ⟨c, hc⟩ := H 1 1
  simp only [lt_self_iff_false, Set.ofPred_false, Set.image_empty, Submodule.span_empty,
    Submodule.mem_bot, S.basis_eq_self, h₁, h₂] at hc
  have := congrArg (eval 1) hc
  simp [Units.smul_def] at this

section Degree

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (h a b : ι → ℕ)

/-- Degrees are compared by the total height and then by the last exponent that differs. -/
theorem deConciniKacDegree_lt_iff :
    deConciniKacDegree h a < deConciniKacDegree h b ↔
      ∑ i, a i * h i < ∑ i, b i * h i ∨
        ∑ i, a i * h i = ∑ i, b i * h i ∧ ∃ i, (∀ j, i < j → a j = b j) ∧ a i < b i :=
  Prod.Lex.toLex_lt_toLex

/-- The order of the monomials is compatible with the addition of exponents. -/
theorem deConciniKacDegree_add_lt {a b : ι → ℕ} (c : ι → ℕ)
    (hab : deConciniKacDegree h a < deConciniKacDegree h b) :
    deConciniKacDegree h (a + c) < deConciniKacDegree h (b + c) := by
  rw [deConciniKacDegree_lt_iff] at hab ⊢
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, add_lt_add_iff_right,
    add_left_inj]
  exact hab

/-- The monomials are well-ordered by their degree. -/
theorem wellFounded_deConciniKacDegree :
    WellFounded fun a b : ι → ℕ => deConciniKacDegree h a < deConciniKacDegree h b :=
  InvImage.wf _ wellFounded_lt

omit [LinearOrder ι] in
/-- Different monomials have different degrees. -/
theorem deConciniKacDegree_injective : Function.Injective (deConciniKacDegree h) := fun _ _ hab =>
  toColex.injective (congrArg Prod.snd (toLex.injective hab))

/-- For `sl₃`, with roots `α₁, α₁ + α₂, α₂`: the root vector of `α₁ + α₂` is smaller than the product
of those of `α₁` and `α₂`, and greater than the square of that of `α₁`. -/
theorem deConciniKacDegree_sl3 :
    deConciniKacDegree ![1, 2, 1] ![0, 1, 0] < deConciniKacDegree ![1, 2, 1] ![1, 0, 1] ∧
      deConciniKacDegree ![1, 2, 1] ![2, 0, 0] < deConciniKacDegree ![1, 2, 1] ![0, 1, 0] := by
  simp only [deConciniKacDegree_lt_iff]
  decide

end Degree

end Published3.PBWBasisSanity
