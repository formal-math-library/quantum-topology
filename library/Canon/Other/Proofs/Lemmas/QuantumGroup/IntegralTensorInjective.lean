import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralCoproduct
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Flat.Domain

/-!
# Tensor powers of a free integral form

If `_A f` is free, then a basis of it is a linearly independent family in `f`, and the tensor square
and cube of `_A f` embed in those of `f`.

## Main statements

* `Canon.NegativeHalf.integralTensorInclusion_injective`
* `Canon.NegativeHalf.integralTripleInclusion_injective`
-/

noncomputable section

open scoped TensorProduct

namespace Canon.NegativeHalf

variable {I : Type*} {D : CartanDatum I}

/-- Every element of `ℚ(q)` is a quotient of integral Laurent polynomials. -/
lemma exists_integralLaurentHom_mul (r : RatFunc ℚ) :
    ∃ c d : LaurentPolynomial ℤ, c ≠ 0 ∧ integralLaurentHom c * r = integralLaurentHom d := by
  have hp : ∀ p : Polynomial ℚ, ∃ c d : LaurentPolynomial ℤ, c ≠ 0 ∧
      integralLaurentHom c * algebraMap (Polynomial ℚ) (RatFunc ℚ) p = integralLaurentHom d := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p p' hp hp' =>
      obtain ⟨c, d, hc, h⟩ := hp
      obtain ⟨c', d', hc', h'⟩ := hp'
      refine ⟨c * c', c' * d + c * d', mul_ne_zero hc hc', ?_⟩
      simp only [map_mul, map_add, ← h, ← h']
      ring
    | monomial n a =>
      refine ⟨(a.den : LaurentPolynomial ℤ), (a.num : LaurentPolynomial ℤ) *
        LaurentPolynomial.T n, fun h0 => a.den_nz ?_, ?_⟩
      · have h := congrArg integralLaurentHom h0
        rw [map_natCast, map_zero, ← map_natCast (RatFunc.C (K := ℚ)), map_eq_zero,
          Nat.cast_eq_zero] at h
        exact h
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, ← mul_assoc, map_natCast, map_mul, map_intCast,
        integralLaurentHom_T, zpow_natCast, Units.val_pow_eq_pow_val,
        ← map_natCast RatFunc.C, ← map_mul, Rat.den_mul_eq_num, map_intCast]
      rfl
  obtain ⟨c, d, hc, h⟩ := hp r.num
  obtain ⟨c', d', hc', h'⟩ := hp r.denom
  have hd : algebraMap (Polynomial ℚ) (RatFunc ℚ) r.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero r.denom_ne_zero
  refine ⟨c * d', c' * d, mul_ne_zero hc fun h0 => ?_, ?_⟩
  · rw [h0, map_zero, mul_eq_zero] at h'
    exact h'.elim (fun h'' => hc' (integralLaurentHom_injective (by rw [h'', map_zero]))) hd
  · conv_lhs => rw [← r.num_div_denom]
    rw [map_mul, map_mul, ← h, ← h']
    field_simp

section semilinear

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] {ι : Type*}

/-- A family that is independent over `ℤ[q, q⁻¹]` is independent over `ℚ(q)`. -/
lemma linearIndependent_of_integral {v : ι → V}
    (h : ∀ (s : Finset ι) (d : ι → LaurentPolynomial ℤ),
      ∑ a ∈ s, integralLaurentHom (d a) • v a = 0 → ∀ a ∈ s, d a = 0) :
    LinearIndependent (RatFunc ℚ) v := by
  classical
  rw [linearIndependent_iff']
  intro s g hg a ha
  choose c d hc hcd using fun b => exists_integralLaurentHom_mul (g b)
  have h0 := h s (fun b => (∏ b' ∈ s.erase b, c b') * d b) (by
    rw [← smul_zero (integralLaurentHom (∏ b' ∈ s, c b')), ← hg, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [smul_smul, map_mul, ← hcd b, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ hb]) a ha
  have hd : d a = 0 :=
    (mul_eq_zero.1 h0).resolve_left (Finset.prod_ne_zero_iff.2 fun b _ => hc b)
  have := hcd a
  rw [hd, map_zero, mul_eq_zero] at this
  exact this.resolve_left fun h' => hc a (integralLaurentHom_injective (by rw [h', map_zero]))

/-- An additive map that is semilinear along `ℤ[q, q⁻¹] → ℚ(q)` and sends a basis to an
independent family is injective. -/
lemma injective_of_basis {M : Type*} [AddCommMonoid M] [Module (LaurentPolynomial ℤ) M]
    (B : Module.Basis ι (LaurentPolynomial ℤ) M) (φ : M →+ V)
    (hφ : ∀ (c : LaurentPolynomial ℤ) (m : M), φ (c • m) = integralLaurentHom c • φ m)
    (hind : LinearIndependent (RatFunc ℚ) fun a => φ (B a)) : Function.Injective φ := by
  have h : ∀ m, φ m = Finsupp.linearCombination (RatFunc ℚ) (fun a => φ (B a))
      ((B.repr m).mapRange integralLaurentHom (map_zero _)) := fun m => by
    conv_lhs => rw [← B.linearCombination_repr m, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum]
    refine ((Finset.sum_congr rfl fun a _ => hφ _ _).trans ?_)
    rw [Finsupp.linearCombination_apply]
    exact (Finsupp.sum_mapRange_index (h := fun a c => c • φ (B a))
      fun a => zero_smul (RatFunc ℚ) (φ (B a))).symm
  intro m m' e
  rw [h, h] at e
  exact B.repr.injective (Finsupp.mapRange_injective _ (map_zero _)
    integralLaurentHom_injective (hind e))

/-- Tensors of two independent families are independent. -/
lemma linearIndependent_tmul {W κ : Type*} [AddCommGroup W] [Module (RatFunc ℚ) W] {v : ι → V}
    {w : κ → W} (hv : LinearIndependent (RatFunc ℚ) v) (hw : LinearIndependent (RatFunc ℚ) w) :
    LinearIndependent (RatFunc ℚ) fun p : ι × κ => v p.1 ⊗ₜ[RatFunc ℚ] w p.2 :=
  hv.tmul_of_isDomain hw

/-- Triple tensors of an independent family are independent. -/
lemma linearIndependent_tmul_tmul {v : ι → V} (hv : LinearIndependent (RatFunc ℚ) v) :
    LinearIndependent (RatFunc ℚ) fun p : ι × ι × ι =>
      v p.1 ⊗ₜ[RatFunc ℚ] (v p.2.1 ⊗ₜ[RatFunc ℚ] v p.2.2) :=
  hv.tmul_of_isDomain (w := fun p : ι × ι => v p.1 ⊗ₜ[RatFunc ℚ] v p.2)
    (linearIndependent_tmul hv hv)

end semilinear

variable [Module.Free (LaurentPolynomial ℤ) (integralForm D)]

variable (D) in
/-- A basis of `_A f`. -/
abbrev integralBasis := Module.Free.chooseBasis (LaurentPolynomial ℤ) (integralForm D)

lemma linearIndependent_integralBasis :
    LinearIndependent (RatFunc ℚ) fun a => (integralBasis D a : NegativeHalf D) := by
  refine linearIndependent_of_integral fun s d h => ?_
  refine linearIndependent_iff'.1 (integralBasis D).linearIndependent s d (Subtype.ext ?_)
  simpa [laurent_smul_def] using h

/-- If `_A f` is free, then `_A f ⊗ _A f → f ⊗ f` is injective. -/
lemma integralTensorInclusion_injective : Function.Injective (integralTensorInclusion D) := by
  let b := integralBasis D
  refine injective_of_basis (b.tensorProduct b) _ integralTensorInclusion_smul ?_
  have e : (fun p => integralTensorInclusion D (b.tensorProduct b p)) =
      fun p => (b p.1 : NegativeHalf D) ⊗ₜ[RatFunc ℚ] (b p.2 : NegativeHalf D) := funext fun p => by
    rw [Module.Basis.tensorProduct_apply']
    rfl
  rw [e]
  exact linearIndependent_tmul (v := fun a => (b a : NegativeHalf D))
    (w := fun a => (b a : NegativeHalf D)) linearIndependent_integralBasis
    linearIndependent_integralBasis

omit [Module.Free (LaurentPolynomial ℤ) (integralForm D)] in
variable (D) in
/-- The map `_A f ⊗ (_A f ⊗ _A f) → f ⊗ (f ⊗ f)` given by the inclusion. -/
def integralTripleInclusion :
    integralForm D ⊗[LaurentPolynomial ℤ]
        (integralForm D ⊗[LaurentPolynomial ℤ] integralForm D) →+
      NegativeHalf D ⊗[RatFunc ℚ] (NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D) :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a : integralForm D =>
      AddMonoidHom.mk' (fun u => ((a : integralForm D) : NegativeHalf D) ⊗ₜ[RatFunc ℚ]
        integralTensorInclusion D u)
        fun u u' => by simp [TensorProduct.tmul_add])
      fun a a' => by ext u; simp [TensorProduct.add_tmul])
    fun c a u => by
      simp [laurent_smul_def, TensorProduct.smul_tmul, integralTensorInclusion_smul]

omit [Module.Free (LaurentPolynomial ℤ) (integralForm D)] in
@[simp] lemma integralTripleInclusion_tmul (a : integralForm D)
    (u : integralForm D ⊗[LaurentPolynomial ℤ] integralForm D) :
    integralTripleInclusion D (a ⊗ₜ u) =
      (a : NegativeHalf D) ⊗ₜ integralTensorInclusion D u := rfl

/-- If `_A f` is free, then `_A f ⊗ (_A f ⊗ _A f) → f ⊗ (f ⊗ f)` is injective. -/
lemma integralTripleInclusion_injective : Function.Injective (integralTripleInclusion D) := by
  let b := integralBasis D
  refine injective_of_basis (b.tensorProduct (b.tensorProduct b)) _ (fun c u => ?_) ?_
  · induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => simp [TensorProduct.smul_tmul', laurent_smul_def]
    | add u v hu hv => simp only [smul_add, map_add, hu, hv]
  · have e : (fun p => integralTripleInclusion D (b.tensorProduct (b.tensorProduct b) p)) =
        fun p => (b p.1 : NegativeHalf D) ⊗ₜ[RatFunc ℚ]
          ((b p.2.1 : NegativeHalf D) ⊗ₜ[RatFunc ℚ] (b p.2.2 : NegativeHalf D)) :=
      funext fun p => by
        rw [Module.Basis.tensorProduct_apply', Module.Basis.tensorProduct_apply']
        rfl
    rw [e]
    exact linearIndependent_tmul_tmul (v := fun a => (b a : NegativeHalf D))
      linearIndependent_integralBasis


end Canon.NegativeHalf

end
