/-
Tests for the quiver of the twice punctured disc and its quantum tori.
-/
import Canon.QuantumGroup.ClusterRealisation.HalfTwist
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tests: the quiver `Z_2` of the figure and its quantum tori

The vertices are numbered as in the figure of `Z_2`, counted from `0`; in the coordinates of this
numbering the coproducts of `K₁` and `E₁` are those printed on p.24.
-/

namespace QuantumGroup.ClusterRealisation.HalfTwist.Sanity

open Cluster Skein
open scoped TensorProduct OreLocalization

/-- Off the frozen vertices the exchange matrix of `Z_3` is integral. -/
theorem twiceExchange_integral (a b : TwiceVertex 3) (h : ¬ IsFrozen b) :
    Even (twiceMatrix 3 a b) := by
  revert a b
  simp only [IsFrozen, IsBoundary, Int.even_iff]
  decide +kernel

/-- The form of a quantum torus, read off the type of its elements. -/
def torusForm {Λ : Type} [AddCommGroup Λ] {q : ℚˣ} {ω : Λ →+ Λ →+ ℤ}
    (_ : Option (QuantumTorus ℚ q ω)) : Λ →+ Λ →+ ℤ := ω

/-- The form of a skew field of fractions, read off the type of its elements. -/
def fieldForm {Λ : Type} [AddCommGroup Λ] [UniqueSums Λ] {q : ℚˣ} {ω : Λ →+ Λ →+ ℤ}
    (_ : Option (QuantumTorus.FractionField ℚ q ω)) : Λ →+ Λ →+ ℤ := ω

section Torus

variable {k : Type*} [Field k] (v : kˣ)

/-- The field embedding is injective. -/
theorem toField_injective (n : ℕ) : Function.Injective (TwiceTorus.toField v n) :=
  QuantumTorus.toFractionField_injective

/-- An element of the torus goes to the fraction with it as numerator and denominator `1`. -/
theorem toField_eq_fraction (n : ℕ) (x : TwiceTorus k v n) :
    TwiceTorus.toField v n x = OreLocalization.numeratorHom x :=
  rfl

/-- Every element of the field is a fraction of two images of the torus, with non-zero
denominator. -/
theorem exists_fraction (n : ℕ) (z : TwiceField k v n) :
    ∃ a b : TwiceTorus k v n, b ≠ 0 ∧ TwiceTorus.toField v n b ≠ 0 ∧
      z = (TwiceTorus.toField v n b)⁻¹ * TwiceTorus.toField v n a := by
  induction z using OreLocalization.ind with
  | _ a s =>
    have hb : (s : TwiceTorus k v n) ≠ 0 := nonZeroDivisors.ne_zero s.2
    have hb' : TwiceTorus.toField v n s ≠ 0 :=
      (map_ne_zero_iff _ QuantumTorus.toFractionField_injective).2 hb
    refine ⟨a, s, hb, hb', (mul_left_cancel₀ hb' ?_)⟩
    rw [mul_inv_cancel_left₀ hb']
    simp [toField_eq_fraction, OreLocalization.numeratorHom_apply, OreLocalization.mul_cancel]

/-- A product of Weyl ordered monomials of `Z_n`. -/
theorem monomial_mul {n : ℕ} (a b : TwiceVertex n → ℤ) :
    TwiceTorus.monomial v a * TwiceTorus.monomial v b =
      ((v ^ quiverForm (twiceMatrix n) a b : kˣ) : k) • TwiceTorus.monomial v (a + b) :=
  QuantumTorus.e_mul_e a b

/-- Monomials of different exponents are different. -/
theorem monomial_injective {n : ℕ} :
    Function.Injective (TwiceTorus.monomial v : (TwiceVertex n → ℤ) → TwiceTorus k v n) :=
  (QuantumTorus.linearIndependent_e (q := v) (ω := quiverForm (twiceMatrix n))).injective

/-- A coordinate is not zero. -/
theorem twiceCoordinate_ne_zero {n : ℕ} (a : TwiceVertex n) : twiceCoordinate v a ≠ 0 :=
  (map_ne_zero_iff _ QuantumTorus.toFractionField_injective).2 (QuantumTorus.e_ne_zero _)

/-- The product of two coordinates is the monomial with the sum of their exponents. -/
theorem twiceCoordinate_mul_monomial {n : ℕ} (a b : TwiceVertex n) :
    twiceCoordinate v a * twiceCoordinate v b =
      ((v ^ quiverForm (twiceMatrix n) (Pi.single a 1) (Pi.single b 1) : kˣ) : k) •
        TwiceTorus.toField v n (TwiceTorus.monomial v (Pi.single a 1 + Pi.single b 1)) := by
  simp only [twiceCoordinate, ← map_mul, TwiceTorus.monomial, QuantumTorus.e_mul_e, map_smul]

/-- The relation of the source for the coordinates of every `Z_n`: with `ε` the exchange matrix
and `q = v ^ 2`, `X a X b = q ^ (2 ε b a) X b X a`, the exponent being an integer. -/
theorem twiceCoordinate_exchange {n : ℕ} (a b : TwiceVertex n) :
    ∃ m : ℤ, (m : ℚ) = 2 * twiceExchange n b a ∧
      twiceCoordinate v a * twiceCoordinate v b =
        (((v ^ 2) ^ m : kˣ) : k) • (twiceCoordinate v b * twiceCoordinate v a) := by
  refine ⟨twiceMatrix n a b, by simp [twiceExchange]; ring, ?_⟩
  have e : ∀ x y, quiverForm (twiceMatrix n) (Pi.single x 1) (Pi.single y 1) = twiceMatrix n x y :=
    fun x y => TorusModel.form_single _ x y
  have hd : ∀ x y, discMatrix n y x = -discMatrix n x y := fun x y => by
    simp only [discMatrix, amalgamate, Matrix.of_apply, Matrix.blockDiagonal_apply,
      ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    simp only [triangleMatrix_apply]
    by_cases h : p.2 = r.2 <;> simp [h, eq_comm]
  have hD : ∀ x y, doubleMatrix n y x = -doubleMatrix n x y := by
    rintro (x | x) (y | y) <;> simp [doubleMatrix, hd x y]
  have skew : twiceMatrix n b a = -twiceMatrix n a b := by
    simp only [twiceMatrix, amalgamate, Matrix.of_apply, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => hD r p
  rw [twiceCoordinate_mul_monomial, twiceCoordinate_mul_monomial, e, e, skew, smul_smul,
    ← Units.val_mul, add_comm (Pi.single (M := fun _ => ℤ) b 1)]
  have h : (v ^ twiceMatrix n a b : kˣ) =
      (v ^ 2) ^ twiceMatrix n a b * v ^ (-twiceMatrix n a b) := by
    rw [← zpow_natCast v 2, ← zpow_mul, ← zpow_add]
    ring_nf
  rw [← h]

/-- The form of a disjoint union adds those of its two parts. -/
theorem quiverForm_double {n : ℕ} (a b : DiscVertex n ⊕ DiscVertex n → ℤ) :
    quiverForm (doubleMatrix n) a b =
      quiverForm (discMatrix n) (a ∘ Sum.inl) (b ∘ Sum.inl) +
        quiverForm (discMatrix n) (a ∘ Sum.inr) (b ∘ Sum.inr) := by
  rw [show doubleMatrix n = Matrix.fromBlocks (discMatrix n) 0 0 (discMatrix n) from rfl]
  simp [quiverForm, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]

/-- `D_n ⊗ D_n` is the tensor product of two copies of the quantum torus of the punctured disc,
the tensor product of two monomials having the two exponents side by side. -/
theorem exists_tensor_equiv (n : ℕ) :
    ∃ f : DiscTorus k v n ⊗[k] DiscTorus k v n ≃ₐ[k] DoubleTorus k v n,
      ∀ a b, f (DiscTorus.monomial v a ⊗ₜ[k] DiscTorus.monomial v b) =
        QuantumTorus.e v _ (Sum.elim a b) := by
  let l : (DiscVertex n → ℤ) →+ (DiscVertex n ⊕ DiscVertex n → ℤ) :=
    AddMonoidHom.mk' (fun a => Sum.elim a 0) fun a b => by ext (i | i) <;> simp
  let r : (DiscVertex n → ℤ) →+ (DiscVertex n ⊕ DiscVertex n → ℤ) :=
    AddMonoidHom.mk' (fun b => Sum.elim 0 b) fun a b => by ext (i | i) <;> simp
  let f₁ : DiscTorus k v n →ₐ[k] DoubleTorus k v n :=
    QuantumTorus.map l fun a b => by simp [l, quiverForm_double]
  let f₂ : DiscTorus k v n →ₐ[k] DoubleTorus k v n :=
    QuantumTorus.map r fun a b => by simp [r, quiverForm_double]
  have hadd : ∀ a b, l a + r b = Sum.elim a b := fun a b => by ext (i | i) <;> simp [l, r]
  have hval : ∀ a b, f₁ (DiscTorus.monomial v a) * f₂ (DiscTorus.monomial v b) =
      QuantumTorus.e v _ (Sum.elim a b) := fun a b => by
    simp [f₁, f₂, DiscTorus.monomial, QuantumTorus.map_e, QuantumTorus.e_mul_e, hadd]
    simp [l, r, quiverForm_double]
  have hcomm : ∀ x y, Commute (f₁ x) (f₂ y) := by
    have he : ∀ a b, Commute (f₁ (DiscTorus.monomial v a)) (f₂ (DiscTorus.monomial v b)) :=
      fun a b => by
        rw [Commute, SemiconjBy, hval]
        simp [f₁, f₂, DiscTorus.monomial, QuantumTorus.map_e, QuantumTorus.e_mul_e, add_comm (r b),
          hadd]
        simp [l, r, quiverForm_double]
    intro x y
    induction (QuantumTorus.span_e (q := v) (ω := quiverForm (discMatrix n))).ge
      (Submodule.mem_top (x := x)) using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      induction (QuantumTorus.span_e (q := v) (ω := quiverForm (discMatrix n))).ge
        (Submodule.mem_top (x := y)) using Submodule.span_induction with
      | mem y hy => obtain ⟨b, rfl⟩ := hy; exact he a b
      | zero => simp
      | add y z _ _ hy hz => simpa using hy.add_right hz
      | smul c y _ hy => simpa using hy.smul_right c
    | zero => simp
    | add x z _ _ hx hz => simpa using hx.add_left hz
    | smul c x _ hx => simpa using hx.smul_left c
  let f := Algebra.TensorProduct.lift f₁ f₂ hcomm
  let e' := ((QuantumTorus.basis v (quiverForm (discMatrix n))).tensorProduct
    (QuantumTorus.basis v (quiverForm (discMatrix n)))).equiv
      (QuantumTorus.basis v (quiverForm (doubleMatrix n))) (Equiv.sumArrowEquivProdArrow _ _ _).symm
  have hf : f.toLinearMap = e'.toLinearMap := by
    refine ((QuantumTorus.basis v _).tensorProduct (QuantumTorus.basis v _)).ext fun p => ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Module.Basis.tensorProduct_apply',
      QuantumTorus.basis_apply, QuantumTorus.basis_apply, QuantumTorus.basis_apply]
    exact (Algebra.TensorProduct.lift_tmul f₁ f₂ hcomm _ _).trans (hval p.1 p.2)
  refine ⟨AlgEquiv.ofBijective f ?_, fun a b => ?_⟩
  · rw [show (f : _ → _) = e' from funext fun x => LinearMap.congr_fun hf x]
    exact e'.bijective
  · exact (Algebra.TensorProduct.lift_tmul f₁ f₂ hcomm _ _).trans (hval a b)

end Torus

end QuantumGroup.ClusterRealisation.HalfTwist.Sanity
