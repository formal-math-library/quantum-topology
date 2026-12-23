import Canon.Published3.Hopf.InvariantIntegral
import Canon.Lemmas.Hopf.AdjointCoinvariants
import Canon.Lemmas.Hopf.Integral
import Canon.Lemmas.Hopf.NicholsTwo
import Canon.Lemmas.Hopf.SweedlerIntegral

/-!
# Tests for invariant integrals

* The invariant integrals are the left integrals that are invariant under the adjoint action.
* On a group algebra the coefficient of the unit element is an invariant integral, and it is
  normalised for the trivial R-matrix.
* On Sweedler's algebra zero is the only invariant integral over the rational numbers; in
  characteristic two there are others, and they are left and not right integrals.
* On Nichols' algebra `E(2)` the invariant integrals are the multiples of the coordinate along
  `x y`, and the multiple by `t` is normalised for the R-matrix `R_s` exactly when `(s t)² = -1`. So
  there is a normalised integral over the complex numbers, and none over the rationals.
-/

namespace Published3.InvariantIntegralSanity

/-- The invariant integrals are the left integrals that are invariant under the adjoint action. -/
theorem iff_isAdInvariant {k A : Type*} [CommSemiring k] [Semiring A] [HopfAlgebra k A]
    (σ : A →ₗ[k] k) :
    IsInvariantIntegral k σ ↔ Hopf.IsLeftIntegralOn k σ ∧ Hopf.IsAdInvariant k σ :=
  ⟨fun h => ⟨h.1, (Hopf.map_adjoint_eq_counit_smul_iff σ).2 h.2⟩,
    fun h => ⟨h.1, (Hopf.map_adjoint_eq_counit_smul_iff σ).1 h.2⟩⟩

/-- On a group algebra the coefficient of the unit element is an invariant integral, normalised for
the trivial R-matrix `1 ⊗ 1`. -/
theorem groupAlgebra (k G : Type*) [CommSemiring k] [Group G] :
    IsNormalisedInvariantIntegral k 1 (Hopf.coeffOne k G) := by
  classical
  refine ⟨(iff_isAdInvariant _).2 ⟨Hopf.isLeftIntegralOn_coeffOne,
    (Hopf.isAdInvariant_monoidAlgebra_iff _).2 fun g h => ?_⟩, ?_⟩
  · simp only [MonoidAlgebra.of_apply, Hopf.coeffOne_single, conj_eq_one_iff]
  · simp [Algebra.TensorProduct.one_def, Hopf.coeffOne_apply, MonoidAlgebra.one_def]

section Sweedler

open Hopf.Sweedler

/-- On Sweedler's algebra over a commutative ring the invariant integrals are the multiples of the
coordinate along `x` by an element `t` with `2 * t = 0`. So zero is the only one over the rational
numbers, while in characteristic two every left integral is one. -/
theorem sweedler {k : Type*} [CommRing k] (σ : Hopf.Sweedler k →ₗ[k] k) :
    IsInvariantIntegral k σ ↔ σ 1 = 0 ∧ σ g = 0 ∧ σ gx = 0 ∧ 2 * σ x = 0 := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := (forall_rid_lTensor_comul_iff σ).1 h.integral
    have h4 := h.apply_mul x 1
    rw [mul_one, one_mul, antipode_antipode_x, map_neg] at h4
    exact ⟨h1, h2, h3, by linear_combination h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have h5 : ∀ c : Hopf.Sweedler k, σ c = c.coeffX * σ x := fun c => by
      conv_lhs => rw [eq_sum c]
      simp [h1, h2, h3]
    refine ⟨(forall_rid_lTensor_comul_iff σ).2 ⟨h1, h2, h3⟩, fun a b => ?_⟩
    rw [h5, h5 (b * _), antipode_antipode_apply]
    simp
    linear_combination (a.coeffG * b.coeffGX + a.coeffX * b.coeffOne) * h4

end Sweedler

section Nichols

open Hopf.NicholsTwo

/-- The invariant integrals on Nichols' algebra `E(2)` are the multiples of the coordinate along
`x y`. -/
theorem nichols {k : Type*} [CommRing k] (σ : Hopf.NicholsTwo k →ₗ[k] k) :
    IsInvariantIntegral k σ ↔ ∃ t : k, σ = t • coeffXYLin := by
  constructor
  · exact fun h => ⟨_, eq_smul_coeffXYLin_of_rid_lTensor_comul h.1⟩
  · rintro ⟨t, rfl⟩
    exact ⟨Hopf.IsLeftIntegralOn.smul rid_lTensor_coeffXYLin_comul t,
      fun a b => congrArg (t * ·) (coeffXY_mul a b)⟩

/-- For the universal R-matrix `R_s` of Nichols' algebra `E(2)` the multiple by `t` of the
coordinate along `x y` is a normalised invariant integral exactly when `(s t)² = -1`. -/
theorem nichols_normalised {k : Type*} [Field k] [NeZero (2 : k)] (s t : k) :
    IsNormalisedInvariantIntegral k (rMatrix 2⁻¹ s) (t • (coeffXYLin : Hopf.NicholsTwo k →ₗ[k] k)) ↔
      (s * t) ^ 2 = -1 := by
  have h : LinearMap.mul' k k (TensorProduct.map (t • coeffXYLin) (t • coeffXYLin)
      (rMatrix 2⁻¹ s * TensorProduct.comm k _ _ (rMatrix 2⁻¹ s))) = -(s * t) ^ 2 := by
    rw [rMatrix_mul_comm (mul_inv_cancel₀ two_ne_zero)]
    simp
    ring
  exact ⟨fun h' => by rw [← h'.map_monodromy, h, neg_neg],
    fun h' => ⟨(nichols _).2 ⟨t, rfl⟩, by rw [h, h', neg_neg]⟩⟩

end Nichols

end Published3.InvariantIntegralSanity
