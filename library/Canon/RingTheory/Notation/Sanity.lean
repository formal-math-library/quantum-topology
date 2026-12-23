import Canon.RingTheory.Notation
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

open CategoryTheory MvPowerSeries TensorProduct Coalgebra

universe u

namespace ModuleCat.exteriorPower

variable (B : Type u) [CommRing B] (L : SimplicialObject (ModuleCat.{u} B))

/-- The zeroth exterior power of a simplicial `B`-module is the constant simplicial module `B`:
`Λ⁰_B L ≅ const B`.
Catalogue: ht-not-exterior-power-of-a-module. -/
theorem simplicialFunctor_zero :
    Nonempty ((simplicialFunctor B 0).obj L ≅ (Functor.const _).obj (ModuleCat.of B B)) :=
  ⟨NatIso.ofComponents (fun k ↦ (natIso₀ B).app (L.obj k)) fun f ↦
    (natIso₀ B).hom.naturality (L.map f)⟩

/-- The first exterior power of a simplicial `B`-module is the module itself: `Λ¹_B L ≅ L`.
Catalogue: ht-not-exterior-power-of-a-module. -/
theorem simplicialFunctor_one : Nonempty ((simplicialFunctor B 1).obj L ≅ L) :=
  ⟨Functor.isoWhiskerLeft L (natIso₁ B) ≪≫ L.rightUnitor⟩

end ModuleCat.exteriorPower

namespace Bialgebra

section Counit

variable (R : Type u) [CommRing R] {H H' : Type u} [CommRing H] [Bialgebra R H] [CommRing H']
  [Bialgebra R H']

/-- `1 ⊠ y = ε(y)` in `H ⊠ H'`.
Catalogue: ht-not-box-product-notation-for-elements-of-a-bialgebra-tensor-prod. -/
theorem one_boxTmul (y : H') :
    boxTmul R (1 : H) y = algebraMap R (BoxProduct R H H') (counit y) := by
  show Ideal.Quotient.mk _ (SymmetricAlgebra.ι R _ ((1 : H) ⊗ₜ[R] y)) =
    Ideal.Quotient.mk _ (algebraMap R _ (counit y))
  exact Ideal.Quotient.eq.2 (Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨y, rfl⟩))))

/-- `x ⊠ 1 = ε(x)` in `H ⊠ H'`.
Catalogue: ht-not-box-product-notation-for-elements-of-a-bialgebra-tensor-prod. -/
theorem boxTmul_one (x : H) :
    boxTmul R x (1 : H') = algebraMap R (BoxProduct R H H') (counit x) := by
  show Ideal.Quotient.mk _ (SymmetricAlgebra.ι R _ (x ⊗ₜ[R] (1 : H'))) =
    Ideal.Quotient.mk _ (algebraMap R _ (counit x))
  exact Ideal.Quotient.eq.2 (Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨x, rfl⟩))))

end Counit

section Nondegenerate

open MonoidAlgebra

variable (R : Type u) [CommRing R]

/-- The sign `(-1)^(ab)` attached to `tᵃ ⊗ tᵇ`. -/
def boxSign (a b : Multiplicative ℕ) : R := (-1) ^ (a.toAdd * b.toAdd)

/-- The bilinear pairing `tᵃ ⊗ tᵇ ↦ (-1)^(ab)` on `R[t] = R[ℕ]`. -/
noncomputable def boxPairing :
    MonoidAlgebra R (Multiplicative ℕ) →ₗ[R] MonoidAlgebra R (Multiplicative ℕ) →ₗ[R] R :=
  (Finsupp.lsum R fun a ↦ LinearMap.toSpanSingleton R _
      ((Finsupp.lsum R fun b ↦ boxSign R a b • LinearMap.id) ∘ₗ
        (coeffLinearEquiv R).toLinearMap)) ∘ₗ (coeffLinearEquiv R).toLinearMap

variable {R}

@[simp] lemma boxPairing_single (a b : Multiplicative ℕ) (c d : R) :
    boxPairing R (single a c) (single b d) = c * d * boxSign R a b := by
  simp only [boxPairing, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    coeffLinearEquiv_apply, coeff_single, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  ring

variable (R) in
/-- The algebra map `Sym*(R[t] ⊗ R[t]) → R`, `[tᵃ ⊗ tᵇ] ↦ (-1)^(ab)`. -/
noncomputable def boxEval :
    SymmetricAlgebra R (MonoidAlgebra R (Multiplicative ℕ) ⊗[R] MonoidAlgebra R (Multiplicative ℕ))
      →ₐ[R] R :=
  SymmetricAlgebra.lift (TensorProduct.lift (boxPairing R))

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma boxEval_ι (x y : MonoidAlgebra R (Multiplicative ℕ)) :
    boxEval R (SymmetricAlgebra.ι R _ (x ⊗ₜ y)) = boxPairing R x y :=
  (SymmetricAlgebra.lift_ι_apply _ _).trans (TensorProduct.lift.tmul _ _)

lemma boxSign_mul_left (a a' b : Multiplicative ℕ) :
    boxSign R (a * a') b = boxSign R a b * boxSign R a' b := by
  simp [boxSign, add_mul, pow_add]

lemma boxSign_mul_right (a b b' : Multiplicative ℕ) :
    boxSign R a (b * b') = boxSign R a b * boxSign R a b' := by
  simp [boxSign, mul_add, pow_add]

/-- `boxEval` vanishes on the box relations. -/
lemma boxEval_eq_zero_of_mem (r : SymmetricAlgebra R
      (MonoidAlgebra R (Multiplicative ℕ) ⊗[R] MonoidAlgebra R (Multiplicative ℕ)))
    (hr : r ∈ boxRelations R (MonoidAlgebra R (Multiplicative ℕ))
      (MonoidAlgebra R (Multiplicative ℕ))) : boxEval R r = 0 := by
  simp only [boxRelations, Set.mem_union, Set.mem_range] at hr
  rcases hr with ((⟨y, rfl⟩ | ⟨x, rfl⟩) | ⟨⟨x, x', y⟩, rfl⟩) | ⟨⟨x, y, y'⟩, rfl⟩
  · induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ =>
      simp only [tmul_add, map_add, map_sub] at h₁ h₂ ⊢
      rw [add_sub_add_comm, h₁, h₂, add_zero]
    | single b d =>
      rw [one_def]
      simp [boxSign, CommSemiring.counit_apply]
  · induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ =>
      simp only [add_tmul, map_add, map_sub] at h₁ h₂ ⊢
      rw [add_sub_add_comm, h₁, h₂, add_zero]
    | single a c =>
      rw [one_def]
      simp [boxSign, CommSemiring.counit_apply]
  · induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ =>
      simp only [add_mul, add_tmul, map_add, map_sub] at h₁ h₂ ⊢
      rw [add_sub_add_comm, h₁, h₂, add_zero]
    | single a c =>
      induction x' using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x₁ x₂ h₁ h₂ =>
        simp only [mul_add, add_tmul, tmul_add, map_add, map_sub] at h₁ h₂ ⊢
        rw [add_sub_add_comm, h₁, h₂, add_zero]
      | single a' c' =>
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add y₁ y₂ h₁ h₂ =>
          simp only [tmul_add, map_add, map_sub] at h₁ h₂ ⊢
          rw [add_sub_add_comm, h₁, h₂, add_zero]
        | single b d =>
          simp [single_mul_single, CommSemiring.comul_apply, lsingle_apply, boxSign_mul_left (R := R)]
          ring
  · induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ =>
      simp only [add_tmul, map_add, map_sub] at h₁ h₂ ⊢
      rw [add_sub_add_comm, h₁, h₂, add_zero]
    | single a c =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y₁ y₂ h₁ h₂ =>
        simp only [add_mul, add_tmul, tmul_add, map_add, map_sub] at h₁ h₂ ⊢
        rw [add_sub_add_comm, h₁, h₂, add_zero]
      | single b d =>
        induction y' using MonoidAlgebra.induction_linear with
        | zero => simp
        | add y₁ y₂ h₁ h₂ =>
          simp only [mul_add, tmul_add, map_add, map_sub] at h₁ h₂ ⊢
          rw [add_sub_add_comm, h₁, h₂, add_zero]
        | single b' d' =>
          simp [single_mul_single, CommSemiring.comul_apply, lsingle_apply, boxSign_mul_right (R := R)]
          ring

/-- `ν` does not factor through the counits: over any commutative ring `R` with `-1 ≠ 1` (e.g.
`ℤ`, `ℚ`), in `R[t] ⊠ R[t]` (`R[t] = R[ℕ]`, `t` grouplike, so `ε(t) = 1`) `t ⊠ t ≠ ε(t)ε(t)`; the
algebra map `tᵃ ⊠ tᵇ ↦ (-1)^(ab)` sends the left side to `-1` and the right side to `1`.
Catalogue: ht-not-box-product-notation-for-elements-of-a-bialgebra-tensor-prod. -/
theorem boxTmul_single_one_ne (h : (-1 : R) ≠ 1) :
    boxTmul R (single (Multiplicative.ofAdd 1) 1 : MonoidAlgebra R (Multiplicative ℕ))
        (single (Multiplicative.ofAdd 1) 1 : MonoidAlgebra R (Multiplicative ℕ)) ≠
      algebraMap R _ (counit (R := R) (single (Multiplicative.ofAdd 1) 1 :
          MonoidAlgebra R (Multiplicative ℕ)) *
        counit (R := R) (single (Multiplicative.ofAdd 1) 1 : MonoidAlgebra R (Multiplicative ℕ))) := by
  intro e
  have key : ∀ r ∈ Ideal.span (boxRelations R (MonoidAlgebra R (Multiplicative ℕ))
      (MonoidAlgebra R (Multiplicative ℕ))), boxEval R r = 0 := fun r hr ↦ by
    refine Submodule.span_induction (fun r hr ↦ boxEval_eq_zero_of_mem r hr) (map_zero _)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun a x _ hx ↦ by change boxEval R (a * x) = 0; rw [map_mul, hx, mul_zero]) hr
  change Ideal.Quotient.mk _ (SymmetricAlgebra.ι R _
      ((single (Multiplicative.ofAdd 1) 1 : MonoidAlgebra R (Multiplicative ℕ)) ⊗ₜ[R]
        (single (Multiplicative.ofAdd 1) 1 : MonoidAlgebra R (Multiplicative ℕ)))) =
    Ideal.Quotient.mk _ (algebraMap R _ (counit (R := R) (single (Multiplicative.ofAdd 1) 1 :
          MonoidAlgebra R (Multiplicative ℕ)) *
        counit (R := R) (single (Multiplicative.ofAdd 1) 1 :
          MonoidAlgebra R (Multiplicative ℕ)))) at e
  have := key _ (Ideal.Quotient.eq.1 e)
  apply h
  rw [← sub_eq_zero]
  simpa [boxSign, CommSemiring.counit_apply] using this

end Nondegenerate

end Bialgebra

namespace MvFormalGroup

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The barred multiplication fixes the first set of variables: `m̄(Xᵢ) = Xᵢ`.
Catalogue: ht-not-barred-vs-unbarred-notation-for-contravariant-and-covariant. -/
theorem contraMul_X_zero (i : Fin n) :
    contraMul (X (0, i) : MvPowerSeries (Fin 2 × Fin n) A) = X i := by
  rw [contraMul, substAlgHom_X]

/-- The barred multiplication sends the second set of variables to the first: `m̄(Yᵢ) = Xᵢ`.
Catalogue: ht-not-barred-vs-unbarred-notation-for-contravariant-and-covariant. -/
theorem contraMul_X_one (i : Fin n) :
    contraMul (X (1, i) : MvPowerSeries (Fin 2 × Fin n) A) = X i := by
  rw [contraMul, substAlgHom_X]

/-- For the additive formal group law, `m̄ ∘ μ̄` is the doubling map: `m̄(μ̄(Xᵢ)) = 2 Xᵢ`.
Catalogue: ht-not-barred-vs-unbarred-notation-for-contravariant-and-covariant. -/
theorem contraMul_contraComul_additive (i : Fin n) :
    contraMul (contraComul (additive A n) (X i)) = 2 * X i := by
  rw [contraComul, substAlgHom_X]
  change contraMul (X (0, i) + X (1, i)) = 2 * X i
  rw [map_add, contraMul_X_zero, contraMul_X_one, two_mul]

end MvFormalGroup
