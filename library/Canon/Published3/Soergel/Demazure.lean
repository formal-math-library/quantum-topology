import Canon.Soergel.CartanRouquier

/-!
# The Demazure operator of a simple reflection

For a realization of a Coxeter system on `kⁿ`, with `2` invertible in the field `k`, a simple
reflection `s` acts on the ring `R` of polynomial functions, and `p - s p` is a multiple of the
root `α_s`. The quotient by `2 α_s` is fixed by `s`, and it is the coefficient of `α_s` in the
decomposition `R = Rˢ ⊕ α_s Rˢ`: this is `Published3.Soergel.demazure`.
-/

open MvPolynomial Soergel

noncomputable section

namespace Published3

namespace Soergel

variable (k : Type) [Field k] {n : ℕ} {B : Type*} {W : CoxeterMatrix B}
  (P : W.Realization k (Fin n → k)) (s : B)

/-- A simple reflection acts on the polynomials by an involution. -/
theorem rootReflection_rootReflection (p : MvPolynomial (Fin n) k) :
    rootReflection k P s (rootReflection k P s p) = p := by
  have h : (rootReflection k P s).comp (rootReflection k P s) =
      AlgHom.id k (MvPolynomial (Fin n) k) := by
    refine algHom_ext fun j => ?_
    have hj : rootReflection k P s (X j) = X j - P.coroot s j • rootPoly k P s :=
      aeval_X _ j
    rw [AlgHom.comp_apply, hj, map_sub, map_smul, rootReflection_rootPoly, hj, smul_neg,
      sub_neg_eq_add, sub_add_cancel, AlgHom.id_apply]
  exact DFunLike.congr_fun h p

/-- A polynomial and its image under a simple reflection differ by a multiple of the root. -/
theorem rootPoly_dvd_sub_rootReflection (p : MvPolynomial (Fin n) k) :
    rootPoly k P s ∣ p - rootReflection k P s p := by
  let q := Ideal.Quotient.mkₐ k (Ideal.span {rootPoly k P s})
  have h : q.comp (rootReflection k P s) = q := by
    refine algHom_ext fun j => ?_
    have hj : rootReflection k P s (X j) = X j - P.coroot s j • rootPoly k P s :=
      aeval_X _ j
    have h0 : q (rootPoly k P s) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [AlgHom.comp_apply, hj, map_sub, map_smul, h0, smul_zero, sub_zero]
  refine Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)
  exact (DFunLike.congr_fun h p).symm

variable [NeZero (2 : k)]

/-- If `2` is invertible, the root of a simple reflection is not zero. -/
theorem rootPoly_ne_zero : rootPoly k P s ≠ 0 := by
  intro h
  have hr : P.root s = 0 := by
    refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
    have hj := congrArg (coeff (Finsupp.single j 1)) h
    simpa [rootPoly, coeff_sum, coeff_smul, coeff_X, Finsupp.single_left_inj] using hj
  have h2 := P.root_coroot s
  rw [hr, LinearMap.zero_apply] at h2
  exact two_ne_zero h2.symm

/-- If `2` is invertible, twice the root of a simple reflection can be cancelled. -/
theorem two_mul_rootPoly_cancel {p q : MvPolynomial (Fin n) k}
    (h : 2 * rootPoly k P s * p = 2 * rootPoly k P s * q) : p = q :=
  mul_left_cancel₀ (mul_ne_zero (fun h2 => two_ne_zero (α := k)
    (C_injective (Fin n) k (by rw [map_ofNat, h2, map_zero]))) (rootPoly_ne_zero k P s)) h

/-- The difference `p - s p` is `2 α_s` times a polynomial fixed by `s`. -/
theorem exists_two_mul_rootPoly_mul (p : MvPolynomial (Fin n) k) :
    ∃ q : fixedPoly (rootReflection k P s),
      2 * rootPoly k P s * q = p - rootReflection k P s p := by
  obtain ⟨q, hq⟩ := rootPoly_dvd_sub_rootReflection k P s p
  have h2 : (2 : MvPolynomial (Fin n) k) * C 2⁻¹ = 1 := by
    rw [← map_ofNat C 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have h : 2 * rootPoly k P s * (C 2⁻¹ * q) = p - rootReflection k P s p := by
    rw [hq, mul_mul_mul_comm, h2, one_mul]
  refine ⟨⟨C 2⁻¹ * q, mem_fixedPoly.mpr (two_mul_rootPoly_cancel k P s ?_)⟩, h⟩
  have h' := congrArg (rootReflection k P s) h
  rw [map_mul, map_mul, map_ofNat, rootReflection_rootPoly, map_sub,
    rootReflection_rootReflection, mul_neg, neg_mul, neg_eq_iff_eq_neg, neg_sub] at h'
  rw [h', h]

/-- The Demazure operator `∂_s` of a simple reflection `s`, with `∂_s(p) = (p - s p) / (2 α_s)`:
the map, linear over the ring `Rˢ` of the polynomials fixed by `s`, that sends a polynomial `p`
to the fixed polynomial `q` with `2 α_s q = p - s p`. It is the coefficient of `α_s` in the
decomposition `R = Rˢ ⊕ α_s Rˢ`.

See more: libedinsky-gentle-intro-soergel p.22
See more: elias-williamson-soergel-calculus p.23
Convention: the factor `1 / 2` is that of the first source; the second has `∂_s(p) = (p - s p) / α_s`, twice the operator here. Any realization on `kⁿ` over a field in which `2` is invertible is allowed. -/
def demazure : MvPolynomial (Fin n) k →ₗ[fixedPoly (rootReflection k P s)]
    fixedPoly (rootReflection k P s) :=
  have spec p := Classical.epsilon_spec (exists_two_mul_rootPoly_mul k P s p)
  { toFun := fun p => Classical.epsilon fun q : fixedPoly (rootReflection k P s) =>
      2 * rootPoly k P s * q = p - rootReflection k P s p
    map_add' := fun p q => Subtype.ext <| two_mul_rootPoly_cancel k P s <| by
      rw [spec, AddMemClass.coe_add, mul_add, spec, spec, map_add, add_sub_add_comm]
    map_smul' := fun r p => Subtype.ext <| two_mul_rootPoly_cancel k P s <| by
      have hr : rootReflection k P s r = r := mem_fixedPoly.mp r.2
      rw [spec, RingHom.id_apply, smul_eq_mul, MulMemClass.coe_mul, mul_left_comm, spec,
        Subalgebra.smul_def, smul_eq_mul, map_mul, hr, mul_sub] }

/-- The defining equation of the Demazure operator: `2 α_s ∂_s(p) = p - s p`. -/
theorem two_mul_rootPoly_mul_demazure (p : MvPolynomial (Fin n) k) :
    2 * rootPoly k P s * demazure k P s p = p - rootReflection k P s p :=
  Classical.epsilon_spec (exists_two_mul_rootPoly_mul k P s p)

end Soergel

end Published3
