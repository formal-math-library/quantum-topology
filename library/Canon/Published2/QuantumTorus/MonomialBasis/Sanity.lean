/-
Tests for the basis of monomials of a quantum torus and its universal property.
-/
import Canon.Published2.QuantumTorus.MonomialBasis
import Canon.Skein.BasedQuantumTorus.Sanity
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the basis of monomials and the universal property of a quantum torus

* The vectors of the basis are the monomials; the coordinates of a product of two monomials.
* In rank two the coordinates tell `X^(1,0) X^(0,1)` from `X^(0,1) X^(1,0)` when `ω² ≠ 1`.
* The map of algebras of a family takes the prescribed values and is the only one that does.
* Trivial form or `ω = 1`: the quantum torus is the group algebra, and the universal property is
  that of `AddMonoidAlgebra.lift`.
* Two matrices that commute up to `-1` represent the rank two quantum torus at `ω² = -1`, and a
  family that forgets the sign is refused.
* For `ω² ≠ 1` the rank two quantum torus has no map of algebras to a field.
-/

namespace Published2.QuantumTorus.MonomialBasisSanity

open Skein

section General

variable {k : Type*} [CommRing k] (ω : kˣ) {E : Type*} [AddCommGroup E] (form : E →+ E →+ ℤ)

/-- Property. The vector of the basis with index `a` is the monomial `X^a`. -/
theorem monomialBasis_apply (a : E) :
    monomialBasis ω form a = BasedQuantumTorus.X ω form a :=
  Skein.QuantumTorus.basis_apply a

/-- Property. The coordinates of a product of two monomials: `ω ^ (a, b)` at `a + b`, and zero
elsewhere. -/
theorem repr_X_mul_X (a b : E) :
    (monomialBasis ω form).repr (BasedQuantumTorus.X ω form a * BasedQuantumTorus.X ω form b) =
      Finsupp.single (a + b) ((ω ^ form a b : kˣ) : k) := by
  have h : BasedQuantumTorus.X ω form a * BasedQuantumTorus.X ω form b =
      ((ω ^ form a b : kˣ) : k) • monomialBasis ω form (a + b) := by
    rw [monomialBasis_apply]
    exact Skein.QuantumTorus.e_mul_e a b
  rw [h, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Property. The coordinates of the unit: `1` at the exponent `0`. -/
theorem repr_one : (monomialBasis ω form).repr 1 = Finsupp.single 0 1 := by
  have h : (1 : BasedQuantumTorus k ω form) = monomialBasis ω form 0 := by
    rw [monomialBasis_apply]
    exact Skein.QuantumTorus.e_zero.symm
  rw [h, Module.Basis.repr_self]

variable {B : Type*} [Ring B] [Algebra k B]

/-- Property. The map of algebras of a family sends each monomial to the member of the family. -/
theorem lift_X
    (f : {f : E → B // f 0 = 1 ∧ ∀ a b, f a * f b = ((ω ^ form a b : kˣ) : k) • f (a + b)})
    (a : E) : lift ω form f (BasedQuantumTorus.X ω form a) = f.1 a :=
  Skein.QuantumTorus.lift_e f.1 f.2.2 f.2.1 a

/-- Property. It is the only map of algebras with these values. -/
theorem eq_lift
    (f : {f : E → B // f 0 = 1 ∧ ∀ a b, f a * f b = ((ω ^ form a b : kˣ) : k) • f (a + b)})
    (φ : BasedQuantumTorus k ω form →ₐ[k] B)
    (h : ∀ a, φ (BasedQuantumTorus.X ω form a) = f.1 a) : φ = lift ω form f :=
  Skein.QuantumTorus.algHom_ext fun a => (h a).trans (lift_X ω form f a).symm

/-- Property. The family of a map of algebras consists of its values at the monomials. -/
theorem lift_symm_apply (φ : BasedQuantumTorus k ω form →ₐ[k] B) (a : E) :
    ((lift ω form).symm φ).1 a = φ (BasedQuantumTorus.X ω form a) :=
  rfl

/-- Property. For the zero form the families are the homomorphisms from `E` to the multiplicative
monoid of `B`, and the universal property is Mathlib's for the group algebra of `E`: under the
identification of the monomials with the elements of `E`, the two maps agree. -/
theorem lift_zero_form (g : Multiplicative E →* B) (φ : BasedQuantumTorus k ω (0 : E →+ E →+ ℤ) →ₐ[k]
      AddMonoidAlgebra k E) (h : ∀ a, φ (BasedQuantumTorus.X ω 0 a) = AddMonoidAlgebra.single a 1) :
    (AddMonoidAlgebra.lift k B E g).comp φ =
      lift ω 0 ⟨fun a => g (Multiplicative.ofAdd a), map_one g, fun a b => by
        simp [← map_mul, ofAdd_add]⟩ :=
  eq_lift ω 0 _ _ fun a => by simp [h]

end General

section RankTwo

/-- Example. Over the rationals with `ω = 2` the coordinates of `X^(1,0) X^(0,1)` and of
`X^(0,1) X^(1,0)` at the exponent `(1, 1)` are `2` and `1 / 2`. -/
theorem repr_rank_two :
    (monomialBasis (Units.mk0 (2 : ℚ) two_ne_zero) detForm).repr
        (BasedQuantumTorus.X _ detForm (1, 0) * BasedQuantumTorus.X _ detForm (0, 1)) (1, 1) = 2 ∧
      (monomialBasis (Units.mk0 (2 : ℚ) two_ne_zero) detForm).repr
        (BasedQuantumTorus.X _ detForm (0, 1) * BasedQuantumTorus.X _ detForm (1, 0)) (1, 1) =
          1 / 2 := by
  constructor <;> rw [repr_X_mul_X] <;> simp [detForm]

/-- Example. The Pauli matrices `σ_x` and `σ_z` commute up to `-1 = i²`, so at `ω = i` they are the
images of `X^(1,0)` and `X^(0,1)` under a map of algebras; the member with index `(1, 1)` of the
family of this map is the third Pauli matrix `σ_y` up to sign, not the product `σ_x σ_z`. -/
theorem exists_pauli :
    ∃ φ : BasedQuantumTorus ℂ (Units.mk0 Complex.I Complex.I_ne_zero) detForm →ₐ[ℂ]
        Matrix (Fin 2) (Fin 2) ℂ,
      ((lift _ detForm).symm φ).1 (1, 0) = !![0, 1; 1, 0] ∧
        ((lift _ detForm).symm φ).1 (0, 1) = !![1, 0; 0, -1] ∧
        ((lift _ detForm).symm φ).1 (1, 1) = !![0, Complex.I; -Complex.I, 0] := by
  let X : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  let Z : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  obtain ⟨φ, ⟨hx, hz⟩, -⟩ := BasedQuantumTorusSanity.existsUnique_algHom_rank_two
    (Units.mk0 Complex.I Complex.I_ne_zero) X Z (by simp [X, Z, Complex.I_sq])
  refine ⟨φ, hx, hz, ?_⟩
  have h := ((lift _ detForm).symm φ).2.2 (1, 0) (0, 1)
  have he : detForm ((1 : ℤ), (0 : ℤ)) (0, 1) = 1 := by simp [detForm]
  rw [show ((lift _ detForm).symm φ).1 (1, 0) = !![0, 1; 1, 0] from hx,
    show ((lift _ detForm).symm φ).1 (0, 1) = !![1, 0; 0, -1] from hz, he, zpow_one] at h
  have h' := congrArg (fun M => -Complex.I • M) h
  simp only [Units.val_mk0, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h'
  refine h'.symm.trans ?_
  simp

/-- Example. For `ω² ≠ 1` no map of algebras goes from the rank two quantum torus to a field: the
images of `X^(1,0)` and `X^(0,1)` would commute. -/
theorem isEmpty_algHom_field {K : Type*} [Field K] (ω : Kˣ) (h : ω ^ 2 ≠ 1) :
    IsEmpty (BasedQuantumTorus K ω detForm →ₐ[K] K) := by
  refine ⟨fun φ => h (Units.ext ?_)⟩
  obtain ⟨f, h0, hf⟩ := (lift ω detForm).symm φ
  have h1 := hf (1, 0) (0, 1)
  have h2 := hf (0, 1) (1, 0)
  have h3 := hf (1, 1) (-1, -1)
  simp only [detForm, AddMonoidHom.mk'_apply, Prod.mk_add_mk, smul_eq_mul] at h1 h2 h3
  norm_num at h1 h2 h3
  have hne : f (1, 1) ≠ 0 := fun h => by
    rw [h, zero_mul] at h3
    exact zero_ne_one (h3.trans h0)
  have h4 : (ω : K) * f (1, 1) = (ω : K)⁻¹ * f (1, 1) := by
    rw [← h1, mul_comm, h2]
  have h5 := mul_right_cancel₀ hne h4
  rw [Units.val_pow_eq_pow_val, pow_two, Units.val_one]
  nth_rewrite 2 [h5]
  exact mul_inv_cancel₀ ω.ne_zero

end RankTwo

end Published2.QuantumTorus.MonomialBasisSanity
