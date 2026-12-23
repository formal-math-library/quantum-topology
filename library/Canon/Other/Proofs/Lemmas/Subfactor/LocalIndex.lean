import Canon.Other.Proofs.Lemmas.Subfactor.CommutantShift

/-!
# The index at a projection of the relative commutant

For a family `b i` expanding every element of `M` as `∑ b i E_N ((b i)⋆ x)` the weight
`∑ tr (b i x (b i)⋆)` is an unnormalised trace of the commutant of `N`. For a non-zero projection
`q` of `N′ ∩ M` the product of `tr q` and the weight of `q` is at least one: it is the index of
`q N ⊂ q M q`.

## Main results

* `Canon.Subfactor.sum_conj_eq_weight_smul`
* `Canon.Subfactor.one_le_trace_mul_weight`
-/

noncomputable section

open scoped ComplexOrder

universe u v

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} {κ : Type v} [Fintype κ] {b : κ → M} {q : M}

/-- The weight `∑ tr (b i x (b i)⋆)` of a finite family, an unnormalised trace of the commutant. -/
def weight (b : κ → M) : M →ₗ[ℂ] ℂ :=
  ∑ i, tr.comp ((LinearMap.mulRight ℂ (star (b i))).comp (LinearMap.mulLeft ℂ (b i)))

omit [IIOneFactor M] in
theorem weight_apply (b : κ → M) (x : M) : weight b x = ∑ i, tr (b i * x * star (b i)) := by
  simp [weight]

omit [IIOneFactor M] in
/-- The trace of a projection is real and non-negative. -/
theorem tr_projection_nonneg (hq : IsStarProjection q) : 0 ≤ tr q := by
  simpa [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq] using tr_star_mul_self_nonneg q

omit [IIOneFactor M] in
/-- The weight of a projection is real and non-negative. -/
theorem weight_projection_nonneg (b : κ → M) (hq : IsStarProjection q) : 0 ≤ weight b q := by
  rw [weight_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  have h := tr_star_mul_self_nonneg (q * star (b i))
  rwa [star_mul, star_star, hq.isSelfAdjoint.star_eq,
    show b i * q * (q * star (b i)) = b i * (q * q) * star (b i) by noncomm_ring,
    hq.isIdempotentElem.eq] at h

/-- The expectation onto `N` is tracial against elements commuting with `N`. -/
theorem condExp_mul_comm (hc : ∀ a : N, (a : M) * q = q * (a : M)) (x : M) :
    N.condExp (x * q) = N.condExp (q * x) :=
  N.condExp_eq_of_trace_mul fun y => by
    rw [N.trace_mul_condExp, ← mul_assoc, hc, mul_assoc, tr_mul_comm q, mul_assoc]

/-- Over an expanding family the average of an element commuting with `N` is the scalar given by
its weight. -/
theorem sum_conj_eq_weight_smul (hb : ∀ x, ∑ i, b i * (N.condExp (star (b i) * x) : M) = x)
    (hc : ∀ a : N, (a : M) * q = q * (a : M)) :
    ∑ i, b i * q * star (b i) = weight b q • (1 : M) := by
  have hcen : ∑ i, b i * q * star (b i) ∈ Set.center M :=
    Semigroup.mem_center_iff.2 (commute_average_family hb (StarAlgHom.id ℂ M) hc)
  rw [IIOneFactor.center_eq] at hcen
  obtain ⟨d, hd⟩ := hcen
  rw [Algebra.algebraMap_eq_smul_one] at hd
  have h1 := congrArg tr hd
  rw [map_smul, tr_one, smul_eq_mul, mul_one, map_sum, ← weight_apply] at h1
  rw [← hd, h1]

/-- The index at a non-zero projection of the relative commutant is at least one. -/
theorem one_le_trace_mul_weight (hb : ∀ x, ∑ i, b i * (N.condExp (star (b i) * x) : M) = x)
    (hq : IsStarProjection q) (h0 : q ≠ 0) (hc : ∀ a : N, (a : M) * q = q * (a : M)) :
    1 ≤ (tr q).re * (weight b q).re := by
  have hqq := hq.isIdempotentElem.eq
  have hqs := hq.isSelfAdjoint.star_eq
  obtain ⟨ht, hti⟩ := Complex.pos_iff.1 (by simpa [hqs, hqq] using tr_star_mul_self_pos q h0)
  obtain ⟨hw, hwi⟩ := Complex.nonneg_iff.1 (weight_projection_nonneg b hq)
  set t := (tr q).re with ht'
  have htr : tr q = (t : ℂ) := Complex.ext rfl (by simp [← hti])
  have htrw : weight b q = ((weight b q).re : ℂ) := Complex.ext rfl (by simp [← hwi])
  -- the compressed basis
  obtain ⟨β, hβ⟩ : ∃ β : κ → M, β = fun i => q * b i * q := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : M → M, E = fun x => (N.condExp x : M) := ⟨_, rfl⟩
  have hEq : ∀ x, q * E x = E x * q := fun x => by rw [hE]; exact (hc (N.condExp x)).symm
  have hβq : ∀ i, β i * q = β i ∧ q * β i = β i := fun i => by
    simp only [hβ, ← mul_assoc, hqq]
    simp only [mul_assoc, hqq, and_self]
  have hEβ : ∀ i, E (star (β i)) = E (star (b i) * q) := fun i => by
    simp only [hE, hβ, star_mul, hqs]
    rw [← mul_assoc, condExp_mul_comm hc, ← mul_assoc, hqq, condExp_mul_comm hc]
  have hrec : ∑ i, β i * E (star (β i)) = q := by
    have h1 := congrArg (fun z => q * z * q) (hb q)
    simp only [Finset.mul_sum, Finset.sum_mul, hqq] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hEβ, hβ]
    simp only [hE, mul_assoc]
    rw [← hc (N.condExp (star (b i) * q))]
  have hstarE : ∀ i, star (E (β i)) = E (star (β i)) := fun i => by
    simp only [hE, N.condExp_star, StarMemClass.coe_star]
  have hrec' : ∑ i, E (β i) * star (β i) = q := by
    have h1 := congrArg star hrec
    rw [star_sum, hqs] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by rw [star_mul, ← hstarE, star_star]
  have hsumE : ∑ i, E (β i) * E (star (β i)) = tr q • (1 : M) := by
    rw [← condExp_eq_trace_of_commute hc]
    conv_rhs => rw [← hrec']
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hE, N.condExp_mul_left, MulMemClass.coe_mul]
  set c : ℂ := ((t⁻¹ : ℝ) : ℂ) with hcdef
  have hcs : star c = c := Complex.conj_ofReal _
  have hct : c * tr q = 1 := by
    rw [htr, hcdef, ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne', Complex.ofReal_one]
  have hexp : ∀ i, (β i - c • (E (β i) * q)) * star (β i - c • (E (β i) * q)) =
      β i * star (β i) - c • (β i * E (star (β i))) - c • (E (β i) * star (β i)) +
        (c * c) • (E (β i) * E (star (β i)) * q) := fun i => by
    have h1 : β i * (q * E (star (β i))) = β i * E (star (β i)) := by
      rw [← mul_assoc, (hβq i).1]
    have h2 : E (β i) * q * star (β i) = E (β i) * star (β i) := by
      rw [mul_assoc]
      congr 1
      conv_lhs => rw [← hqs, ← star_mul, (hβq i).1]
    have h3 : E (β i) * q * (q * E (star (β i))) = E (β i) * E (star (β i)) * q := by
      rw [mul_assoc, ← mul_assoc q q, hqq, hEq, mul_assoc]
    rw [star_sub, star_smul, hcs, star_mul, hqs, hstarE]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h1, h2, h3, smul_smul, smul_sub]
    abel
  have htotal : ∑ i, (β i - c • (E (β i) * q)) * star (β i - c • (E (β i) * q)) =
      (∑ i, β i * star (β i)) - c • q := by
    rw [Finset.sum_congr rfl fun i _ => hexp i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum,
      ← Finset.sum_mul, hrec, hrec', hsumE, smul_mul_assoc, one_mul, smul_smul, mul_assoc, hct,
      mul_one]
    abel
  have hscal := sum_conj_eq_weight_smul hb hc
  have hββ : tr (∑ i, β i * star (β i)) = weight b q * tr q := by
    have h1 : ∀ i, β i * star (β i) = q * (b i * q * star (b i)) * q := fun i => by
      simp only [hβ, star_mul, hqs]
      rw [show q * b i * q * (q * (star (b i) * q)) = q * (b i * (q * q) * star (b i)) * q by
          noncomm_ring,
        hqq]
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_mul, ← Finset.mul_sum, hscal,
      mul_smul_comm, mul_one, smul_mul_assoc, hqq, map_smul, smul_eq_mul]
  have hpos : 0 ≤ tr (∑ i, (β i - c • (E (β i) * q)) * star (β i - c • (E (β i) * q))) := by
    rw [map_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    simpa using tr_star_mul_self_nonneg (star (β i - c • (E (β i) * q)))
  rw [htotal, map_sub, map_smul, smul_eq_mul, hββ, hct, htrw, htr, ← Complex.ofReal_mul,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.zero_le_real] at hpos
  nlinarith

end Canon.Subfactor

end
