import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralDual.DualForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.Even

/-!
# Products of the scaled monomials in the two halves

The product of two monomials `(q, q)_n E^(n)` of a longest word over `ℚ(q)` is a combination with
coefficients in `ℤ[q, q⁻¹]` of those of the sum of their degrees, and the same holds for the
monomials `(q, q)_n F^(n)`. Passing `K γ` over a monomial gives a power of `q`.

## Main statements

* `Canon.QuantumGroup.exists_pbwScaledE_mul`, `exists_pbwScaledF_mul`: the products.
* `Canon.QuantumGroup.K_mul_pbwDividedF`: the commutation with `K γ`.
-/

noncomputable section

open Finsupp (single)
open scoped LaurentPolynomial

namespace Canon

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {w : List I}

namespace NegativeHalf

open QuantumGroup

/-- The monomials are homogeneous. -/
lemma barPos_pbwHalf_mem_degreePart (hD : D.IsFiniteType) (hw : D.IsReducedWord w)
    (n : Fin w.length → ℕ) :
    barPos D (pbwHalf D w n) ∈ Pos.degreePart D qVar (∑ r, n r • D.wordRoot w r) := by
  obtain ⟨B⟩ := nonempty_wordBasis qVar_pow_ne_one hD hw
  obtain ⟨c, -, hc⟩ :=
    exists_pbwDividedE_eq_smul (R := D.rootLattice) qVar_pow_ne_one B n
  rw [show barPos D (pbwHalf D w n) = c • decreasingMonomial B.vec n from
    posHom_injective (q := qVar) (by
      rw [← barEmbedding_eq_posHom, barEmbedding_pbwHalf hD hw, hc, map_smul]
      exact congrArg _ (AlgHom.congr_fun (φ₁ := posImage D.rootLattice qVar)
        (φ₂ := posHom D qVar) (Pos.hom_ext fun i => by simp) _))]
  exact Submodule.smul_mem _ _ (decreasingMonomial_mem_degreePart B.mem_degree n)

/-- The scaled monomials multiply with coefficients in `ℤ[q, q⁻¹]`, degree by degree. -/
lemma exists_scaled_pbwHalf_mul (hD : D.IsFiniteType) (hw : D.IsLongestWord w)
    (a b : Fin w.length → ℕ) : ∃ c : (Fin w.length → ℕ) →₀ ℤ[T;T⁻¹],
      (∀ l ∈ c.support, ∑ r, l r • D.wordRoot w r = ∑ r, (a r + b r) • D.wordRoot w r) ∧
      (halfScale D a • pbwHalf D w a) * (halfScale D b • pbwHalf D w b) =
        c.sum fun l p => p • (halfScale D l • pbwHalf D w l) := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ((mem_dualForm_iff hD hw).1
    (mul_mem (halfScale_smul_pbwHalf_mem_dualForm hD hw a)
      (halfScale_smul_pbwHalf_mem_dualForm hD hw b)))
  refine ⟨c.filter fun l => ∑ r, l r • D.wordRoot w r = ∑ r, (a r + b r) • D.wordRoot w r,
    fun l hl => (Finsupp.mem_support_iff.1 hl |> fun h => by
      by_contra h'
      exact h (Finsupp.filter_apply_neg _ _ h')), barPos_injective ?_⟩
  set β := ∑ r, (a r + b r) • D.wordRoot w r
  have hdeg : barPos D ((halfScale D a • pbwHalf D w a) * (halfScale D b • pbwHalf D w b)) ∈
      Pos.degreePart D qVar β := by
    rw [map_mul, laurent_smul_def, laurent_smul_def, barPos_smul, barPos_smul, smul_mul_smul_comm,
      show β = (∑ r, a r • D.wordRoot w r) + ∑ r, b r • D.wordRoot w r by
        simp [β, add_smul, Finset.sum_add_distrib]]
    exact Submodule.smul_mem _ _ (Pos.mul_mem_degreePart
      (barPos_pbwHalf_mem_degreePart hD hw.1 a) (barPos_pbwHalf_mem_degreePart hD hw.1 b))
  rw [← Pos.degreeProj_of_mem hdeg, ← hc, Finsupp.sum, Finsupp.sum, map_sum, map_sum, map_sum,
    Finsupp.support_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [laurent_smul_def, laurent_smul_def, barPos_smul, barPos_smul, map_smul, map_smul]
  split_ifs with h
  · rw [Finsupp.filter_apply, if_pos h, Pos.degreeProj_of_mem
      (h ▸ barPos_pbwHalf_mem_degreePart hD hw.1 l), laurent_smul_def, barPos_smul, barPos_smul]
  · rw [Pos.degreeProj_of_mem_ne (barPos_pbwHalf_mem_degreePart hD hw.1 l) h, smul_zero, smul_zero]

/-- Bar multiplies the factor of an exponent by a unit of `ℤ[q, q⁻¹]`. -/
lemma exists_barQ_halfScale (n : Fin w.length → ℕ) : ∃ u ∈ laurentUnits,
    barQ (integralLaurentHom (halfScale D n)) =
      (u : RatFunc ℚ) * integralLaurentHom (halfScale D n) := by
  refine ⟨∏ r, ∏ s ∈ Finset.range (n r),
    -((qVar ^ (2 * D.d (w.get r) : ℤ)) ^ (s + 1))⁻¹, Subgroup.prod_mem _ fun r _ =>
      Subgroup.prod_mem _ fun s _ => neg_mem_laurentUnits (inv_mem (Subgroup.pow_mem _
        (qVar_zpow_mem_laurentUnits _) _)), ?_⟩
  simp only [halfScale, map_prod, qPochhammer, Units.coe_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun s _ => ?_
  rw [map_sub, map_one, map_pow, integralLaurentHom_T, map_sub, map_one, map_pow, barQ_qVar_zpow,
    Units.val_neg, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, zpow_neg,
    Units.val_inv_eq_inv_val, inv_pow]
  have := Units.ne_zero (qVar ^ (2 * (D.d (w.get r) : ℤ)))
  field_simp
  ring

end NegativeHalf

namespace QuantumGroup

open NegativeHalf (pbwHalf halfScale)

variable (D) in
/-- The monomial `(q, q)_n E^(n)` over `ℚ(q)`. -/
def pbwScaledE (n : Fin w.length → ℕ) : QuantumGroup D.rootLattice qVar :=
  integralLaurentHom (halfScale D n) • pbwDividedE D.rootLattice qVar w n

variable (D) in
/-- The monomial `(q, q)_n F^(n)` over `ℚ(q)`. -/
def pbwScaledF (n : Fin w.length → ℕ) : QuantumGroup D.rootLattice qVar :=
  integralLaurentHom (halfScale D n) • pbwDividedF D.rootLattice qVar w n

/-- Products of the scaled monomials in the `E i`. -/
theorem exists_pbwScaledE_mul (hD : D.IsFiniteType) (hw : D.IsLongestWord w)
    (a b : Fin w.length → ℕ) : ∃ c : (Fin w.length → ℕ) →₀ RatFunc ℚ,
      (∀ l, c l ∈ integralLaurent) ∧
      (∀ l ∈ c.support, ∑ r, l r • D.wordRoot w r = ∑ r, (a r + b r) • D.wordRoot w r) ∧
      pbwScaledE D a * pbwScaledE D b = c.sum fun l p => p • pbwScaledE D l := by
  classical
  choose u hu hub using NegativeHalf.exists_barQ_halfScale (D := D) (w := w)
  obtain ⟨c, hdeg, hc⟩ := NegativeHalf.exists_scaled_pbwHalf_mul hD hw a b
  refine ⟨Finsupp.onFinset c.support (fun l =>
      ((u a * u b)⁻¹ : (RatFunc ℚ)ˣ) * u l * barQ (integralLaurentHom (c l)))
      fun l hl => Finsupp.mem_support_iff.2 fun h => hl (by simp [h]),
    fun l => mul_mem (mul_mem (coe_mem_integralLaurent (inv_mem (mul_mem (hu a) (hu b))))
      (coe_mem_integralLaurent (hu l))) (NegativeHalf.barQ_mem_integralLaurent ⟨_, rfl⟩),
    fun l hl => hdeg l (Finsupp.support_onFinset_subset hl), ?_⟩
  have hbar : ∀ n, NegativeHalf.barEmbedding D (halfScale D n • pbwHalf D w n) =
      (u n : RatFunc ℚ) • pbwScaledE D n := fun n => by
    rw [NegativeHalf.laurent_smul_def, NegativeHalf.barEmbedding_smul,
      NegativeHalf.barEmbedding_pbwHalf hD hw.1, hub, mul_smul, pbwScaledE]
  have e := congrArg (NegativeHalf.barEmbedding D) hc
  rw [map_mul, hbar, hbar, smul_mul_smul_comm, Finsupp.sum, map_sum, ← Units.val_mul] at e
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (by simp),
    ← inv_smul_smul (u a * u b) (pbwScaledE D a * pbwScaledE D b), Units.smul_def (u a * u b), e,
    Units.smul_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [NegativeHalf.laurent_smul_def (c l), NegativeHalf.barEmbedding_smul, hbar, smul_smul,
    smul_smul, Finsupp.onFinset_apply]
  congr 1
  ring

/-- A monomial in the divided powers of the root vectors in the `F i` is a unit of `ℤ[q, q⁻¹]`
times the exchange of that in the `E i`. -/
lemma exists_pbwDividedF_eq_flipHom (hD : D.IsFiniteType) (hw : D.IsReducedWord w)
    (n : Fin w.length → ℕ) : ∃ u ∈ laurentUnits, pbwDividedF D.rootLattice qVar w n =
      (u : RatFunc ℚ) • flipHom D.rootLattice qVar (pbwDividedE D.rootLattice qVar w n) := by
  choose f hf hfE using fun r => (exists_laurentUnits_rootVector hD hw r).1
  refine ⟨∏ r, f r ^ n r, Subgroup.prod_mem _ fun r _ => Subgroup.pow_mem _ (hf r) _, ?_⟩
  rw [pbwDividedF, pbwDividedE, prod_reverse_ofFn_smul, prod_reverse_ofFn_smul, map_smul,
    map_list_prod, List.map_reverse, List.map_ofFn, smul_comm, Units.coe_prod]
  simp only [hfE, smul_pow, prod_reverse_ofFn_smul, Function.comp_def, map_pow,
    Units.val_pow_eq_pow_val]

/-- Products of the scaled monomials in the `F i`. -/
theorem exists_pbwScaledF_mul (hD : D.IsFiniteType) (hw : D.IsLongestWord w)
    (a b : Fin w.length → ℕ) : ∃ c : (Fin w.length → ℕ) →₀ RatFunc ℚ,
      (∀ l, c l ∈ integralLaurent) ∧
      (∀ l ∈ c.support, ∑ r, l r • D.wordRoot w r = ∑ r, (a r + b r) • D.wordRoot w r) ∧
      pbwScaledF D a * pbwScaledF D b = c.sum fun l p => p • pbwScaledF D l := by
  classical
  obtain ⟨c, hc, hdeg, he⟩ := exists_pbwScaledE_mul hD hw a b
  choose u hu hue using exists_pbwDividedF_eq_flipHom hD hw.1
  have hF : ∀ n, pbwScaledF D n = (u n : RatFunc ℚ) •
      flipHom D.rootLattice qVar (pbwScaledE D n) := fun n => by
    rw [pbwScaledF, hue, pbwScaledE, map_smul, smul_comm]
  refine ⟨Finsupp.onFinset c.support
      (fun l => ((u a * u b * (u l)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) * c l)
      fun l hl => Finsupp.mem_support_iff.2 fun h => hl (by simp [h]),
    fun l => mul_mem (coe_mem_integralLaurent (mul_mem (mul_mem (hu a) (hu b)) (inv_mem (hu l))))
      (hc l),
    fun l hl => hdeg l (Finsupp.support_onFinset_subset hl), ?_⟩
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (by simp), hF, hF,
    smul_mul_smul_comm, ← map_mul, he, Finsupp.sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hF, map_smul, smul_smul, smul_smul, Finsupp.onFinset_apply]
  congr 1
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  have := Units.ne_zero (u l)
  field_simp

/-- Passing `K γ` over a monomial in the `F i` gives a power of `q`. -/
theorem K_mul_pbwDividedF (hD : D.IsFiniteType) (hw : D.IsReducedWord w) (γ : I →₀ ℤ)
    (n : Fin w.length → ℕ) :
    (K γ : QuantumGroup D.rootLattice qVar) * pbwDividedF D.rootLattice qVar w n =
      ((qVar ^ (-D.form γ (∑ r, n r • D.wordRoot w r)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (pbwDividedF D.rootLattice qVar w n * K γ) := by
  obtain ⟨u, -, hu⟩ := exists_pbwDividedF_eq_flipHom hD hw n
  have e : pbwDividedF D.rootLattice qVar w n =
      negHom D qVar ((u : RatFunc ℚ) • NegativeHalf.barPos D (pbwHalf D w n)) := by
    rw [hu, map_smul, ← NegativeHalf.barEmbedding_pbwHalf hD hw,
      NegativeHalf.barEmbedding_eq_posHom, flipHom_posHom]
  rw [e, K_mul_negHom, map_smul (Pos.twist D qVar (-γ)), Pos.twist_of_mem
    (NegativeHalf.barPos_pbwHalf_mem_degreePart hD hw n), map_neg, LinearMap.neg_apply, smul_comm,
    map_smul, smul_mul_assoc]

end QuantumGroup

end Canon

end
