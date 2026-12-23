import Canon.Other.Proofs.Lemmas.RepresentationTheory.UnitaryGroup.AlternantPolynomial
import Canon.Other.Proofs.Lemmas.RepresentationTheory.UnitaryGroup.HighestWeight

/-!
# Weyl's character formula for the unitary group

Let `P` project a tensor power onto the orbit of the highest vector. The Casimir element is a
scalar on the range, so the character `χ` of the torus satisfies a second order equation: the
product of `χ` with the Vandermonde polynomial only contains monomials of one length. Dominance
then leaves the alternant of the shifted highest weight.

## Main results

* `Canon.UnitaryGroup.exists_smul_of_commute`
* `Canon.UnitaryGroup.vandermonde_mul_weightPolynomial`
-/

noncomputable section

namespace Canon.UnitaryGroup

open Matrix Function
open MvPolynomial (monomial coeff X rename)

variable {a M : ℕ} {len : Fin M → ℕ}

/-- The matrices acting on a tensor power. -/
abbrev TupleMatrix (len : Fin M → ℕ) (a : ℕ) (R : Type) : Type :=
  Matrix (Cell len → Fin a) (Cell len → Fin a) R

/-- The diagonal matrix of the monomials of the weights. -/
def weightDiagonal (len : Fin M → ℕ) (a : ℕ) : TupleMatrix len a (MvPolynomial (Fin a) ℂ) :=
  diagonal fun φ => monomial (tupleWeight φ) 1

/-- The action of a matrix unit over the polynomial ring. -/
def unitAction (len : Fin M → ℕ) (i j : Fin a) : TupleMatrix len a (MvPolynomial (Fin a) ℂ) :=
  infinitesimal (single i j 1)

/-- The shifted highest weight of a diagram. -/
def shiftedWeight (h : ∀ j, len j ≤ a) (i : Fin a) : ℕ :=
  tupleWeight (highestTuple h) i + staircaseExponent i

/-- A complex matrix as a matrix over the polynomial ring. -/
abbrev polyMatrix (A : TupleMatrix len a ℂ) : TupleMatrix len a (MvPolynomial (Fin a) ℂ) :=
  A.map MvPolynomial.C

/-- The weight polynomial of a matrix: its diagonal entries at the monomials of their weights. -/
def weightPolynomial (P : TupleMatrix len a ℂ) : MvPolynomial (Fin a) ℂ :=
  ∑ φ, monomial (tupleWeight φ) (P φ φ)

theorem monomial_tupleWeight (φ : Cell len → Fin a) :
    monomial (tupleWeight φ) (1 : ℂ) = ∏ c, (X (φ c) : MvPolynomial (Fin a) ℂ) :=
  MvPolynomial.monomial_sum_one _ _

theorem eval_weightPolynomial (P : TupleMatrix len a ℂ) (x : Fin a → ℂ) :
    MvPolynomial.eval x (weightPolynomial P) =
      Matrix.trace (P * slotMatrix fun _ : Cell len => diagonal x) := by
  rw [slotMatrix_diagonal, Matrix.trace, weightPolynomial, map_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Matrix.diag_apply, mul_diagonal, ← mul_one (P φ φ), ← smul_eq_mul (P φ φ) 1,
    ← MvPolynomial.smul_monomial, monomial_tupleWeight, MvPolynomial.smul_eval, smul_eq_mul]
  simp [map_prod]

theorem infinitesimal_diagonal_single (r : Fin a) :
    (infinitesimal (single r r (1 : ℂ)) : TupleMatrix len a ℂ) =
      diagonal fun φ => (tupleWeight φ r : ℂ) := by
  rw [← diagonal_single, infinitesimal_diagonal]
  congr 1
  funext φ
  simp [tupleWeight_apply, Pi.single_apply]

/-- A matrix that commutes with the unitary tensor powers preserves the weights. -/
theorem tupleWeight_eq_of_apply_ne_zero {A : TupleMatrix len a ℂ}
    (hA : ∀ g ∈ unitaryGroup (Fin a) ℂ, Commute A (slotMatrix fun _ : Cell len => g))
    {φ ψ : Cell len → Fin a} (hne : A φ ψ ≠ 0) : tupleWeight φ = tupleWeight ψ := by
  ext r
  have h := congrFun (congrFun
    (commute_infinitesimal_of_commute_unitary hA (single r r (1 : ℂ))).eq φ) ψ
  rw [infinitesimal_diagonal_single, mul_diagonal, diagonal_mul, mul_comm] at h
  exact_mod_cast (mul_right_cancel₀ hne h).symm

theorem casimir_mulVec_isColumnAlternating {f : (Cell len → Fin a) → ℂ}
    (hf : IsColumnAlternating f) : IsColumnAlternating ((casimir : TupleMatrix len a ℂ) *ᵥ f) := by
  intro j s t hst φ
  simp only [casimir, sum_mulVec, ← mulVec_mulVec, Finset.sum_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    (hf.mulVec (infinitesimal_comp_perm _)).mulVec (infinitesimal_comp_perm _) j s t hst φ

/-- A matrix that commutes with the unitary tensor powers is scalar on the orbit of the highest
vector, when its value at that vector is alternating. -/
theorem exists_smul_of_commute (h : ∀ j, len j ≤ a) {A : TupleMatrix len a ℂ}
    (hA : ∀ g ∈ unitaryGroup (Fin a) ℂ, Commute A (slotMatrix fun _ : Cell len => g))
    (halt : IsColumnAlternating (A *ᵥ highestVector h)) :
    ∃ c : ℂ, ∀ g ∈ unitaryGroup (Fin a) ℂ,
      A *ᵥ (slotMatrix (fun _ : Cell len => g) *ᵥ highestVector h) =
        c • (slotMatrix (fun _ : Cell len => g) *ᵥ highestVector h) := by
  refine ⟨(A *ᵥ highestVector h) (highestTuple h), fun g hg => ?_⟩
  rw [mulVec_mulVec, (hA g hg).eq, ← mulVec_mulVec, ← mulVec_smul]
  congr 1
  refine eq_smul_highestVector h halt fun φ hφ => ?_
  obtain ⟨ψ, -, hψ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hφ
  rw [tupleWeight_eq_of_apply_ne_zero hA (left_ne_zero_of_mul hψ),
    tupleWeight_eq_of_highestVector_ne_zero h (right_ne_zero_of_mul hψ)]

section

variable (h : ∀ j, len j ≤ a) {P : TupleMatrix len a ℂ}
  (hP : ∀ g ∈ unitaryGroup (Fin a) ℂ, Commute P (slotMatrix fun _ : Cell len => g))
  (halt : ∀ φ, IsColumnAlternating fun ψ => P ψ φ)
  (hv : P *ᵥ highestVector h = highestVector h)
  (hscalar : ∀ (A : TupleMatrix len a ℂ) (c : ℂ), (∀ g ∈ unitaryGroup (Fin a) ℂ,
    A *ᵥ (slotMatrix (fun _ : Cell len => g) *ᵥ highestVector h) =
      c • (slotMatrix (fun _ : Cell len => g) *ᵥ highestVector h)) → A * P = c • P)

theorem map_infinitesimal_single (i j : Fin a) :
    polyMatrix (infinitesimal (single i j (1 : ℂ)) : TupleMatrix len a ℂ) = unitAction len i j := by
  refine Matrix.ext fun φ ψ => ?_
  simp only [unitAction, Matrix.map_apply, infinitesimal_apply, Matrix.sum_apply,
    slotMatrix_apply, map_sum, map_prod]
  refine Finset.sum_congr rfl fun c _ => Finset.prod_congr rfl fun d _ => ?_
  rcases eq_or_ne d c with rfl | hd
  · simp only [update_self, single_apply]; split_ifs <;> simp
  · simp only [update_of_ne hd, Pi.one_apply, one_apply]; split_ifs <;> simp

theorem diagonal_monomial_eq_slotMatrix :
    (weightDiagonal len a : TupleMatrix len a (MvPolynomial (Fin a) ℂ)) =
      slotMatrix fun _ : Cell len => diagonal fun r : Fin a => X r := by
  rw [weightDiagonal, slotMatrix_diagonal]
  simp only [monomial_tupleWeight]

theorem trace_mul_diagonal_eq (A : TupleMatrix len a ℂ) :
    Matrix.trace (polyMatrix A * weightDiagonal len a) = weightPolynomial A := by
  simp only [weightDiagonal, Matrix.trace, Matrix.diag_apply, mul_diagonal, Matrix.map_apply,
    weightPolynomial,
    MvPolynomial.C_mul_monomial, mul_one]

theorem eulerDerivation_weightPolynomial (A : TupleMatrix len a ℂ) (i : Fin a) :
    eulerDerivation i (weightPolynomial A) =
      Matrix.trace (polyMatrix A * (unitAction len i i * weightDiagonal len a)) := by
  simp only [← map_infinitesimal_single, infinitesimal_diagonal_single, ← mul_assoc,
    ← Matrix.map_mul,
    trace_mul_diagonal_eq, weightPolynomial, map_sum, eulerDerivation_monomial, mul_diagonal,
    MvPolynomial.smul_monomial, smul_eq_mul]
  exact Finset.sum_congr rfl fun φ _ => by rw [mul_comm]

include h hP halt hscalar

omit halt in
theorem exists_casimir_eq :
    ∃ K : ℂ, Matrix.trace (polyMatrix P *
      ((∑ i, ∑ j, unitAction len i j * unitAction len j i) * weightDiagonal len a)) =
      K • weightPolynomial P := by
  have hΩ (g : Matrix (Fin a) (Fin a) ℂ) (hg : g ∈ unitaryGroup (Fin a) ℂ) :
      Commute (casimir : TupleMatrix len a ℂ) (slotMatrix fun _ : Cell len => g) :=
    (slotMatrix_conj_casimir (Unitary.mul_star_self_of_mem hg)
      (Unitary.star_mul_self_of_mem hg)).symm
  obtain ⟨K, hK⟩ := exists_smul_of_commute h hΩ
    (casimir_mulVec_isColumnAlternating (highestVector_isColumnAlternating h))
  have hcomm : Commute P (casimir : TupleMatrix len a ℂ) := Commute.sum_right _ _ _ fun i _ =>
    Commute.sum_right _ _ _ fun j _ => (commute_infinitesimal_of_commute_unitary hP _).mul_right
      (commute_infinitesimal_of_commute_unitary hP _)
  refine ⟨K, ?_⟩
  have hmap : polyMatrix (casimir : TupleMatrix len a ℂ) =
      ∑ i, ∑ j, unitAction len i j * unitAction len j i := by
    simp only [← map_infinitesimal_single, ← RingHom.mapMatrix_apply, ← map_mul, ← map_sum, casimir]
  rw [← hmap, ← mul_assoc, ← Matrix.map_mul, hcomm.eq, hscalar _ K hK, trace_mul_diagonal_eq,
    weightPolynomial, weightPolynomial, Finset.smul_sum]
  exact Finset.sum_congr rfl fun φ _ => by rw [MvPolynomial.smul_monomial]; rfl

omit h halt hscalar in
theorem root_trace_sum (i j : Fin a) :
    (X i - X j) *
      (Matrix.trace
          (polyMatrix P * (unitAction len i j * unitAction len j i * weightDiagonal len a)) +
        Matrix.trace
          (polyMatrix P * (unitAction len j i * unitAction len i j * weightDiagonal len a))) =
    (X i + X j) * (eulerDerivation i (weightPolynomial P) -
      eulerDerivation j (weightPolynomial P)) := by
  set S : TupleMatrix len a (MvPolynomial (Fin a) ℂ) := polyMatrix P
  have hdiff : Matrix.trace (S * (unitAction len i j * unitAction len j i * weightDiagonal len a)) -
      Matrix.trace (S * (unitAction len j i * unitAction len i j * weightDiagonal len a)) =
      eulerDerivation i (weightPolynomial P) - eulerDerivation j (weightPolynomial P) := by
    rw [eulerDerivation_weightPolynomial, eulerDerivation_weightPolynomial, ← trace_sub,
      ← trace_sub, ← mul_sub, ← mul_sub, ← sub_mul, ← sub_mul]
    simp only [unitAction]
    rw [infinitesimal_commutator,
      single_mul_single_same, single_mul_single_same, one_mul, map_sub]
  have hPπ : Commute S (unitAction len j i) := by
    have := commute_infinitesimal_of_commute_unitary hP (single j i (1 : ℂ))
    rw [← map_infinitesimal_single]
    show _ = _
    rw [← Matrix.map_mul (f := (MvPolynomial.C : ℂ →+* MvPolynomial (Fin a) ℂ)),
      ← Matrix.map_mul (f := (MvPolynomial.C : ℂ →+* MvPolynomial (Fin a) ℂ)), this.eq]
  have hcyc :
      X j * Matrix.trace (S * (unitAction len i j * unitAction len j i * weightDiagonal len a)) =
      X i * Matrix.trace (S * (unitAction len j i * unitAction len i j * weightDiagonal len a)) :=
    by
    have h1 : (X i : MvPolynomial (Fin a) ℂ) • (weightDiagonal len a * unitAction len j i) =
        (X j : MvPolynomial (Fin a) ℂ) • (unitAction len j i * weightDiagonal len a) := by
      rw [diagonal_monomial_eq_slotMatrix, unitAction]
      exact single_smul_comm _ j i
    calc X j * Matrix.trace (S * (unitAction len i j * unitAction len j i * weightDiagonal len a))
        = Matrix.trace (S * unitAction len i j *
            ((X j : MvPolynomial (Fin a) ℂ) • (unitAction len j i * weightDiagonal len a))) := by
          simp only [mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul]
      _ = X i *
          Matrix.trace (S * unitAction len i j * weightDiagonal len a * unitAction len j i) := by
          rw [← h1]; simp only [mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul]
      _ = X i *
          Matrix.trace (unitAction len j i * (S * unitAction len i j * weightDiagonal len a)) := by
          rw [trace_mul_comm]
      _ = _ := by rw [← mul_assoc, ← mul_assoc, ← hPπ.eq]; simp [mul_assoc]
  linear_combination (X i + X j) * hdiff - 2 * hcyc

omit halt in
/-- The product of the weight polynomial with the Vandermonde polynomial is an eigenvector of the
sum of the squares of the Euler derivations. -/
theorem exists_coeff_eq_zero_of_length_ne :
    ∃ K : ℂ, ∀ s, (∑ i, (s i : ℂ) ^ 2) ≠ K →
      coeff s ((∏ p ∈ pairs a, (X p.1 - X p.2)) * weightPolynomial P) = 0 := by
  obtain ⟨K, hK⟩ := exists_casimir_eq h hP hscalar
  set χ := weightPolynomial P with hχ
  set L := fun f : MvPolynomial (Fin a) ℂ => ∑ i, eulerDerivation i (eulerDerivation i f) with hL
  set Δ : MvPolynomial (Fin a) ℂ := ∏ p ∈ pairs a, (X p.1 - X p.2)
  set c₀ : ℂ := ∑ i : Fin a, (staircaseExponent i : ℂ) ^ 2
  set N : ℕ := Fintype.card (Cell len)
  set A := fun i j : Fin a =>
    Matrix.trace (polyMatrix P * (unitAction len i j * unitAction len j i * weightDiagonal len a))
  have hLΔ : L Δ = c₀ • Δ := by
    simp only [L, Δ]
    rw [prod_pairs_sub_eq_det, det_X_pow]
    simp only [map_sum, eulerDerivation_monomial, Derivation.map_smul, smul_smul]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [permExponent_apply, ← sq]
    exact Equiv.sum_comp σ.symm fun i => (staircaseExponent i : ℂ) ^ 2
  have hEuler : ∑ i, eulerDerivation i χ = (N : ℂ) • χ := by
    simp only [χ, weightPolynomial, map_sum, eulerDerivation_monomial, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [← Finset.sum_smul, ← Nat.cast_sum, sum_tupleWeight]
    simp [N, Fintype.card_sigma]
  have hdiag (i : Fin a) :
      Matrix.trace
          (polyMatrix P * (unitAction len i i * unitAction len i i * weightDiagonal len a)) =
      eulerDerivation i (eulerDerivation i χ) := by
    simp only [← map_infinitesimal_single, infinitesimal_diagonal_single, ← Matrix.map_mul,
      ← mul_assoc, trace_mul_diagonal_eq, χ, weightPolynomial, map_sum, eulerDerivation_monomial,
      MvPolynomial.smul_monomial, mul_diagonal, smul_eq_mul]
    exact Finset.sum_congr rfl fun φ _ => by congr 1; ring
  have hsum : K • χ = L χ + ∑ p ∈ pairs a, (A p.1 p.2 + A p.2 p.1) := by
    rw [← hK]
    simp only [Finset.sum_mul, Finset.mul_sum, trace_sum]
    rw [sum_sum_eq_diag_add_pairs, Finset.sum_congr rfl fun i _ => hdiag i]
  have hθu (k i j : Fin a) : eulerDerivation k (X i - X j : MvPolynomial (Fin a) ℂ) =
      (if k = i then X i else 0) - if k = j then X j else 0 := by
    rw [map_sub, eulerDerivation_X, eulerDerivation_X]
  have hrow : ∑ p ∈ pairs a, (eulerDerivation p.1 χ + eulerDerivation p.2 χ) =
      ((a : ℂ) - 1) • ∑ i, eulerDerivation i χ := by
    rw [sub_smul, one_smul, eq_sub_iff_add_eq, add_comm,
      ← sum_sum_eq_diag_add_pairs fun i _ : Fin a => eulerDerivation i χ]
    simp [← Nat.cast_smul_eq_nsmul ℂ, Finset.smul_sum]
  have hcross : 2 * ∑ k, eulerDerivation k Δ * eulerDerivation k χ =
      Δ * ∑ p ∈ pairs a, ((A p.1 p.2 + A p.2 p.1) +
        (eulerDerivation p.1 χ + eulerDerivation p.2 χ)) := by
    simp only [Δ, derivation_prod, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.mul_prod_erase _ _ hp]
    simp only [hθu, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_zero,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linear_combination -(∏ q ∈ (pairs a).erase p, (X q.1 - X q.2)) *
      root_trace_sum hP p.1 p.2
  refine ⟨c₀ + K + ((a : ℂ) - 1) * N, fun s hs => ?_⟩
  have hLF : L (Δ * χ) = (c₀ + K + ((a : ℂ) - 1) * N) • (Δ * χ) := by
    simp only [L] at hLΔ hsum ⊢
    rw [sum_eulerDerivation_sq_mul, hLΔ, hcross, Finset.sum_add_distrib, hrow, hEuler]
    simp only [MvPolynomial.smul_eq_C_mul, map_add, map_mul] at hsum ⊢
    linear_combination Δ * hsum.symm
  have := congrArg (coeff s) hLF
  rw [coeff_sum_eulerDerivation_sq, MvPolynomial.coeff_smul, smul_eq_mul] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left hs

omit h halt hscalar in
theorem rename_weightPolynomial (σ : Equiv.Perm (Fin a)) :
    rename σ (weightPolynomial P) = weightPolynomial P := by
  simp only [weightPolynomial, map_sum, MvPolynomial.rename_monomial]
  refine Fintype.sum_equiv ((Equiv.refl _).arrowCongr σ) _ _ fun φ => ?_
  have hw : tupleWeight (σ ∘ φ) = (tupleWeight φ).mapDomain σ := by
    simp [tupleWeight, Finsupp.mapDomain_finsetSum]
  set g : Matrix (Fin a) (Fin a) ℂ := of fun i j => if σ.symm i = j then 1 else 0
  have hg : g ∈ unitaryGroup (Fin a) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext i j
    simp [g, mul_apply, one_apply, star_apply, σ.symm.injective.eq_iff]
  have h1 := congrFun (congrFun (hP _ hg).eq (σ ∘ φ)) φ
  have hK (ψ χ' : Cell len → Fin a) : slotMatrix (fun _ : Cell len => g) ψ χ' =
      if χ' = σ.symm ∘ ψ then 1 else 0 := by
    rw [slotMatrix_apply]
    simp only [g, of_apply]
    rw [Fintype.prod_boole]
    simp [funext_iff, eq_comm]
  simp only [mul_apply, hK, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul] at h1
  rw [Finset.sum_eq_single (σ ∘ φ), Finset.sum_eq_single φ] at h1
  · simp [comp_def] at h1
    rw [show (Equiv.refl _).arrowCongr σ φ = σ ∘ φ from rfl, hw]
    exact congrArg _ h1.symm
  all_goals first
    | (intro b _ hb; rw [if_neg]; intro e; apply hb; funext c; simp [e])
    | simp

include hv

omit hscalar in
theorem sum_highest_eq_one :
    ∑ φ ∈ Finset.univ.filter (fun φ => tupleWeight φ = tupleWeight (highestTuple h)), P φ φ = 1 :=
    by
  have hcol (φ : Cell len → Fin a) (hφ : tupleWeight φ = tupleWeight (highestTuple h)) :
      P φ φ = P (highestTuple h) φ * highestVector h φ := by
    refine congrFun (eq_smul_highestVector h (halt φ) fun ψ hψ => ?_) φ
    rw [tupleWeight_eq_of_apply_ne_zero hP hψ, hφ]
  rw [Finset.sum_congr rfl fun φ hφ => hcol φ (Finset.mem_filter.1 hφ).2,
    ← highestVector_highestTuple h]
  conv_rhs => rw [← hv]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun φ _ hφ => mul_eq_zero_of_right _ ?_
  by_contra hne
  exact hφ (Finset.mem_filter.2 ⟨Finset.mem_univ _, tupleWeight_eq_of_highestVector_ne_zero h hne⟩)

/-- Weyl's character formula. -/
theorem vandermonde_mul_weightPolynomial :
    (∏ p ∈ pairs a, (X p.1 - X p.2)) * weightPolynomial P =
      (Matrix.of fun i j => (X i : MvPolynomial (Fin a) ℂ) ^ shiftedWeight h j).det := by
  set γ := shiftedWeight h with hγdef
  set F := (∏ p ∈ pairs a, (X p.1 - X p.2)) * weightPolynomial P with hF
  have hcoeff (s : Fin a →₀ ℕ) : coeff s F = ∑ σ : Equiv.Perm (Fin a), ∑ φ,
      if permExponent staircaseExponent σ + tupleWeight φ = s then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * P φ φ else 0 := by
    simp only [F, prod_pairs_sub_eq_det, det_X_pow, weightPolynomial, Finset.sum_mul,
      Finset.mul_sum, MvPolynomial.monomial_mul, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    exact Finset.sum_comm
  have hmem (s : Fin a →₀ ℕ) (hs : coeff s F ≠ 0) :
      ∃ σ φ, permExponent staircaseExponent σ + tupleWeight φ = s ∧ P φ φ ≠ 0 := by
    rw [hcoeff] at hs
    obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    obtain ⟨φ, -, hφ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ
    exact ⟨σ, φ, (ite_ne_right_iff.1 hφ).1, right_ne_zero_of_mul (ite_ne_right_iff.1 hφ).2⟩
  have hst (σ : Equiv.Perm (Fin a)) (T : Finset (Fin a)) :
      ∑ r ∈ T, permExponent staircaseExponent σ r ≤
        ∑ r ∈ Finset.univ.filter (fun r : Fin a => (r : ℕ) < T.card), staircaseExponent r := by
    have := sum_le_sum_prefix (staircaseExponent_strictAnti (a := a)).antitone
      (T.map σ.symm.toEmbedding)
    simpa [Finset.sum_map, permExponent_apply] using this
  have hwt {φ : Cell len → Fin a} (hφ : P φ φ ≠ 0) (T : Finset (Fin a)) (hT : T.card ≤ a) :
      ∑ r ∈ T, tupleWeight φ r ≤
        ∑ r ∈ Finset.univ.filter (fun r : Fin a => (r : ℕ) < T.card),
          tupleWeight (highestTuple h) r :=
    ((halt φ).sum_tupleWeight_le hφ T).trans_eq (sum_tupleWeight_highestTuple h _).symm
  have hanti : StrictAnti γ := fun i j hij => by
    have h1 := staircaseExponent_strictAnti hij
    have h2 : tupleWeight (highestTuple h) j ≤ tupleWeight (highestTuple h) i := by
      simp only [tupleWeight_apply, Fintype.sum_sigma]
      refine Finset.sum_le_sum fun k _ => ?_
      simp only [Finset.sum_boole, Nat.cast_id]
      rcases lt_or_ge (j : ℕ) (len k) with hk | hk
      · refine (Finset.card_le_one.2 fun x hx y hy => ?_).trans (Finset.card_pos.2
          ⟨⟨i, (Fin.lt_def.1 hij).trans hk⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.ext rfl⟩⟩)
        exact Fin.castLE_injective _ ((Finset.mem_filter.1 hx).2.trans
          (Finset.mem_filter.1 hy).2.symm)
      · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ e => ?_)]
        · exact Nat.zero_le _
        · have := congrArg Fin.val e
          simp [highestTuple] at this
          omega
    simp only [γ, shiftedWeight]
    omega
  have hren (τ : Equiv.Perm (Fin a)) : rename τ F = ((Equiv.Perm.sign τ : ℤ) : _) * F := by
    simp only [F, map_mul, rename_weightPolynomial hP, prod_pairs_sub_eq_det,
      rename_det_X_pow, mul_assoc]
  have hsign (τ : Equiv.Perm (Fin a)) (s : Fin a →₀ ℕ) :
      coeff (s.mapDomain τ) F = ((Equiv.Perm.sign τ : ℤ) : ℂ) * coeff s F := by
    have := MvPolynomial.coeff_rename_mapDomain τ τ.injective F s
    rw [hren, ← map_intCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin a) ℂ),
      MvPolynomial.coeff_C_mul] at this
    have hu : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    rw [← this, ← mul_assoc, hu, one_mul]
  have hfirst : coeff (permExponent γ 1) F = 1 := by
    rw [hcoeff, Finset.sum_eq_single 1]
    · rw [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, ← Finset.sum_filter]
      simp only [one_mul]
      refine Eq.trans (Finset.sum_congr ?_ fun _ _ => rfl) (sum_highest_eq_one h hP halt hv)
      ext φ
      simp [Finsupp.ext_iff, permExponent_apply, γ, shiftedWeight, add_comm,
        show (1 : Equiv.Perm (Fin a)).symm = 1 from rfl]
    · intro σ _ hσ
      refine Finset.sum_eq_zero fun φ _ => ite_eq_right_iff.2 fun e => ?_
      by_contra hne
      have hφ : P φ φ ≠ 0 := right_ne_zero_of_mul hne
      have heq : (fun i => staircaseExponent (σ.symm i)) = staircaseExponent :=
          eq_of_sum_prefix_eq fun k hk => by
        set T := Finset.univ.filter fun r : Fin a => (r : ℕ) < k with hT
        have hc : T.card = k := by simp [T, Fin.card_filter_val_lt, hk]
        have h1 := hst σ T
        have h2 := hwt hφ T (hc.le.trans hk)
        have h3 : ∑ r ∈ T, (permExponent staircaseExponent σ r + tupleWeight φ r) =
            ∑ r ∈ T, γ r := Finset.sum_congr rfl fun r _ => by
          simpa [permExponent_apply, show (1 : Equiv.Perm (Fin a)).symm = 1 from rfl]
            using DFunLike.congr_fun e r
        simp only [hc, ← hT, Finset.sum_add_distrib, γ, shiftedWeight,
          permExponent_apply] at h1 h2 h3
        omega
      refine hσ (Equiv.ext fun i => ?_)
      simpa using (staircaseExponent_strictAnti.injective (congrFun heq (σ i))).symm
    · simp
  obtain ⟨K, hK⟩ := exists_coeff_eq_zero_of_length_ne h hP hscalar
  have hlen {s} (hs : coeff s F ≠ 0) : ∑ i, (s i : ℂ) ^ 2 = K :=
    not_imp_comm.1 (hK s) hs
  have hγK : ∑ i, (γ i : ℂ) ^ 2 = K :=
    hlen (s := permExponent γ 1) (by rw [hfirst]; exact one_ne_zero)
  have hperm (τ : Equiv.Perm (Fin a)) : permExponent γ τ = (permExponent γ 1).mapDomain τ := by
    ext i
    obtain ⟨i, rfl⟩ := τ.surjective i
    rw [Finsupp.mapDomain_apply τ.injective]
    simp [permExponent_apply, show (1 : Equiv.Perm (Fin a)).symm = 1 from rfl]
  have hclass {s : Fin a →₀ ℕ} (hs : coeff s F ≠ 0) : ∃ τ, s = permExponent γ τ := by
    have hinj : Injective s := fun i j e => by
      by_contra hne
      refine hs ?_
      have h1 := hsign (Equiv.swap i j) s
      rw [show s.mapDomain (Equiv.swap i j) = s by
        ext r
        obtain ⟨r, rfl⟩ := (Equiv.swap i j).surjective r
        rw [Finsupp.mapDomain_apply (Equiv.injective _), Equiv.swap_apply_def]
        split_ifs with h₁ h₂
        · subst h₁; exact e
        · subst h₂; exact e.symm
        · rfl, Equiv.Perm.sign_swap hne] at h1
      push_cast at h1
      linear_combination h1 / 2
    obtain ⟨σ, φ, hs', hφ⟩ := hmem s hs
    set τ : Equiv.Perm (Fin a) := Fin.revPerm.trans (Tuple.sort s)
    have hy : Antitone fun i => (s (τ i) : ℤ) := fun i j hij =>
      Int.ofNat_le.2 (Tuple.monotone_sort s (Fin.rev_le_rev.2 hij))
    have hdom (T : Finset (Fin a)) : ∑ r ∈ T, s r ≤
        ∑ r ∈ Finset.univ.filter (fun r : Fin a => (r : ℕ) < T.card), γ r := by
      simp only [← hs', Finsupp.add_apply, Finset.sum_add_distrib, γ, shiftedWeight]
      have := hst σ T
      have := hwt hφ T ((Finset.card_le_univ T).trans_eq (Fintype.card_fin a))
      omega
    have htot : ∑ r, s r = ∑ r, γ r := by
      simp only [← hs', Finsupp.add_apply, Finset.sum_add_distrib, γ, shiftedWeight,
        sum_tupleWeight, permExponent_apply]
      rw [Equiv.sum_comp σ.symm staircaseExponent, add_comm]
      simp
    have heq : (fun i => (s (τ i) : ℤ)) = fun i => (γ i : ℤ) := by
      refine eq_of_dominated (fun i j hij => Int.ofNat_lt.2 (hanti hij)) hy (fun k hk => ?_) ?_ ?_
      · have := hdom ((Finset.univ.filter fun i : Fin a => (i : ℕ) < k).map τ.toEmbedding)
        rw [Finset.card_map, Fin.card_filter_val_lt, min_eq_right hk, Finset.sum_map] at this
        exact_mod_cast this
      · exact_mod_cast (Equiv.sum_comp τ fun r => s r).trans htot
      · have := (hlen hs).trans hγK.symm
        rw [← Equiv.sum_comp τ] at this
        exact_mod_cast this
    refine ⟨τ, Finsupp.ext fun i => ?_⟩
    obtain ⟨i, rfl⟩ := τ.surjective i
    simpa [permExponent_apply] using congrFun heq i
  rw [det_X_pow]
  ext s
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hτ : ∃ τ, s = permExponent γ τ
  · obtain ⟨τ, rfl⟩ := hτ
    rw [Finset.sum_eq_single τ, if_pos rfl, hperm, hsign, hfirst, mul_one]
    · intro ρ _ hne
      refine if_neg fun e => hne (Equiv.symm_bijective.injective (Equiv.ext fun i => ?_))
      exact hanti.injective (DFunLike.congr_fun e i)
    · simp
  · rw [not_imp_comm.1 hclass hτ, Finset.sum_eq_zero]
    exact fun ρ _ => if_neg fun e => hτ ⟨ρ, e.symm⟩

end

end Canon.UnitaryGroup
