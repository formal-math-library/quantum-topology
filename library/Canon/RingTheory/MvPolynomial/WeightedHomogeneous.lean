import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

namespace MvPolynomial

/-- Renaming variables preserves weighted homogeneity for a constant weight.
See more: library support (standard); used in Khovanov–Rozansky I, §11, p. 104.
Catalogue: qt-lem-weighted-homogeneity-under-renaming. -/
theorem isWeightedHomogeneous_rename {k : Type*} [CommSemiring k] {σ τ M : Type*}
    [AddCommMonoid M] {f : σ → τ} {c : M} {φ : MvPolynomial σ k} {m : M}
    (h : IsWeightedHomogeneous (fun _ => c) φ m) :
    IsWeightedHomogeneous (fun _ => c) (rename f φ) m := by
  rw [← φ.support_sum_monomial_coeff, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [rename_monomial]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← h (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun _ => zero_smul ℕ c) (fun _ _ _ => add_smul _ _ _)]

/-- `eᵢ` is homogeneous of degree `i • c` when every variable is given weight `c`.
See more: pp. 103-104.
Catalogue: qt-lem-elementary-symmetric-polynomial-weighted-homogeneous. -/
theorem isWeightedHomogeneous_esymm (k : Type*) [CommSemiring k] (σ : Type*) [Fintype σ]
    {M : Type*} [AddCommMonoid M] (c : M) (i : ℕ) :
    IsWeightedHomogeneous (fun _ : σ => c) (esymm σ k i) (i • c) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun t ht => ?_
  have := IsWeightedHomogeneous.prod t (fun j => (X j : MvPolynomial σ k)) (fun _ => c)
    fun j _ => isWeightedHomogeneous_X k _ j
  rwa [Finset.sum_const, (Finset.mem_powersetCard.1 ht).2] at this

end MvPolynomial
