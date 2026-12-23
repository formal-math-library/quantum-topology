import Canon.Cluster.GVector.Sanity
import Canon.Published3.Cluster.PrincipalWeight
import Mathlib.Tactic

/-!
# Tests for the weights of Laurent monomials with principal coefficients

The weight is `m - p*(n)`, and a Laurent monomial is homogeneous of this weight. The two monomials
of an exchange relation with principal coefficients have the same weight, and the monomials of
weight zero are those with the exponents `(p*(n), n)`, which come from the cluster Poisson variety.
-/

namespace Published3.Cluster.PrincipalWeight.Sanity

open _root_.Cluster Matrix MvPolynomial

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (ε : Matrix κ κ ℤ)

/-- Property. The weight map is `(m, n) ↦ m - p*(n)`, where `p*(n)` is the combination of the rows
of `ε` with the coefficients `n`. -/
theorem weight_elim (m n : κ → ℤ) :
    principalMonomialWeight ε (Sum.elim m n) = m - n ᵥ* ε := by
  ext i
  simp [principalMonomialWeight, Fintype.linearCombination_apply, principalWeight, vecMul,
    dotProduct, Finset.sum_apply, Pi.single_apply, sub_eq_add_neg]

/-- Property. A Laurent monomial in the cluster variables and the coefficients is homogeneous, and
its degree is its weight. -/
theorem isGVector_monomial {k : Type*} [CommRing k] [IsDomain k] (p : κ ⊕ κ → ℤ) :
    IsGVector ε (∏ s, GVectorSanity.frac (X s : MvPolynomial (κ ⊕ κ) k) ^ p s)
      (principalMonomialWeight ε p) := by
  have hvar (s : κ ⊕ κ) : IsGVector ε (GVectorSanity.frac (X s : MvPolynomial (κ ⊕ κ) k))
      (principalWeight ε s) :=
    GVectorSanity.isGVector_frac (X_ne_zero s) (isWeightedHomogeneous_X k _ s)
  have hone : IsGVector ε (1 : FractionRing (MvPolynomial (κ ⊕ κ) k)) 0 :=
    ⟨one_ne_zero, 1, 1, 0, 0, one_ne_zero, isWeightedHomogeneous_one k _,
      isWeightedHomogeneous_one k _, by simp, by simp⟩
  have hpow (s : κ ⊕ κ) (n : ℕ) :
      IsGVector ε (GVectorSanity.frac (X s : MvPolynomial (κ ⊕ κ) k) ^ n)
        (n • principalWeight ε s) := by
    induction n with
    | zero => simpa using hone
    | succ n ih => rw [pow_succ, succ_nsmul]; exact GVectorSanity.isGVector_mul ih (hvar s)
  have hzpow (s : κ ⊕ κ) (n : ℤ) :
      IsGVector ε (GVectorSanity.frac (X s : MvPolynomial (κ ⊕ κ) k) ^ n)
        (n • principalWeight ε s) := by
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · simpa using hpow s n
    · simpa using GVectorSanity.isGVector_inv (hpow s n)
  rw [principalMonomialWeight, Fintype.linearCombination_apply]
  refine Finset.induction_on Finset.univ (by simpa using hone) fun s t hs ih => ?_
  rw [Finset.prod_insert hs, Finset.sum_insert hs]
  exact GVectorSanity.isGVector_mul (hzpow s _) ih

/-- Property. In the exchange relation of the initial seed at `k`, the monomials
`t k * ∏ x i ^ [ε k i]₊` and `∏ x i ^ [-ε k i]₊` have the same weight. -/
theorem exchange_weight (k : κ) :
    principalMonomialWeight ε (Sum.elim (fun i => max (ε k i) 0) (Pi.single k 1)) =
      principalMonomialWeight ε (Sum.elim (fun i => max (-ε k i) 0) 0) := by
  rw [weight_elim, weight_elim, single_one_vecMul, zero_vecMul, sub_zero]
  ext i
  rcases le_total 0 (ε k i) with h | h <;> simp [h]

/-- Property. The weight is zero exactly at the exponents `(p*(n), n)`, those of the monomials that
come from the cluster Poisson variety. -/
theorem weight_eq_zero_iff (p : κ ⊕ κ → ℤ) :
    principalMonomialWeight ε p = 0 ↔ ∃ n : κ → ℤ, p = Sum.elim (n ᵥ* ε) n := by
  constructor
  · intro h
    rw [← Sum.elim_comp_inl_inr p, weight_elim, sub_eq_zero] at h
    exact ⟨p ∘ Sum.inr, by rw [← h, Sum.elim_comp_inl_inr]⟩
  · rintro ⟨n, rfl⟩
    rw [weight_elim, sub_self]

/-- Value. For type `A₂` with `ε = (0, 1; -1, 0)` the monomial `x₂ t₁ / x₁` has the weight
`(-1, 0)`, and `t₂ / x₂` has the weight `(1, -1)`. -/
theorem a2_weight :
    principalMonomialWeight !![0, 1; -1, 0] (Sum.elim ![-1, 1] ![1, 0]) = ![-1, 0] ∧
      principalMonomialWeight !![0, 1; -1, 0] (Sum.elim ![0, -1] ![0, 1]) = ![1, -1] := by
  decide

end Published3.Cluster.PrincipalWeight.Sanity
