import Canon.QuantumGroup.IteratedComul
import Canon.Lemmas.QuantumGroup.IteratedComul
import Canon.Lemmas.QuantumGroup.IteratedComulAction
import Canon.Lemmas.QuantumGroup.IteratedComulHom
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# Tests for the iterated coproducts of the generators of a quantum group

Tests for `QuantumGroup.Uq.iteratedComulE` and `QuantumGroup.Uq.iteratedComulF`.

* Values: no factor, where both elements are zero, the counits of `E_i` and `F_i`; one factor;
  two factors, where the elements are `E_i ⊗ 1 + K_i ⊗ E_i` and `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`; three
  factors.
* The recursion in the number of factors, `Δ^(ℓ+1)(E_i) = Δ^(ℓ)(E_i) ⊗ 1 + Δ^(ℓ)(K_i) ⊗ E_i` and
  `Δ^(ℓ+1)(F_i) = Δ^(ℓ)(F_i) ⊗ K_i⁻¹ + Δ^(ℓ)(1) ⊗ F_i`, which with the case of no factor
  determines the elements.
* The link with the Hopf algebra `QuantumGroup.Uq`, whose coproduct is the opposite one: for two
  factors the elements are the coproducts of `E_i` and `F_i` with the two factors exchanged.
* The elements are the values of a coproduct: for every number of factors exactly one
  homomorphism of algebras from `U_q(𝔤)` to its tensor power, with the multiplication factor by
  factor, takes the values `Δ^(ℓ)(E_i)`, `Δ^(ℓ)(F_i)` and `K_μ ⊗ ⋯ ⊗ K_μ` on the generators; in
  particular the elements satisfy the commutation relations of `E_i` and `F_j`.
* The action on a tensor product of two integrable highest weight modules over `ℚ(q)`, each
  tensor factor on its module: the values on `v ⊗ v'` and on `v ⊗ F_i v'`, in which the side and
  the exponent of `K_i` are seen; for type `B₂` and its long simple root, where `q_i = q²`, the
  value `Δ(E) (v ⊗ F v) = q² • v ⊗ v`.
* The elements of the opposite coproduct are other elements.
-/

namespace QuantumGroup.IteratedComulTest

open scoped TensorProduct

open QuantumGroup.IntegrableModule.RootForm

section Elements

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- Value. Without factors the tensor power is the ground field and both elements are zero. -/
theorem iteratedComulE_zero_and_iteratedComulF_zero (i : I) :
    Uq.iteratedComulE k q R 0 i = 0 ∧ Uq.iteratedComulF k q R 0 i = 0 :=
  ⟨Uq.iteratedComulE_zero k q R i, Uq.iteratedComulF_zero k q R i⟩

/-- Value. Without factors the tensor power is identified with the ground field, and the
elements are the counits of `E_i` and `F_i` in the Hopf algebra `QuantumGroup.Uq`: the iterated
coproduct with no factor is the counit. -/
theorem isEmptyEquiv_iteratedComul_zero_eq_counit (i : I) :
    PiTensorProduct.isEmptyEquiv (Fin 0) (Uq.iteratedComulE k q R 0 i) =
        Coalgebra.counit (R := k) (Uq.E k q R i) ∧
      PiTensorProduct.isEmptyEquiv (Fin 0) (Uq.iteratedComulF k q R 0 i) =
        Coalgebra.counit (R := k) (Uq.F k q R i) := by
  rw [Uq.iteratedComulE_zero, Uq.iteratedComulF_zero, map_zero]
  exact ⟨(Uq.counit_E (k := k) (q := q) (R := R) i).symm,
    (Uq.counit_F (k := k) (q := q) (R := R) i).symm⟩

/-- Value. For one factor the elements are `E_i` and `F_i`. -/
theorem iteratedComulE_one_and_iteratedComulF_one (i : I) :
    Uq.iteratedComulE k q R 1 i = PiTensorProduct.tprod k (fun _ => Uq.E k q R i) ∧
      Uq.iteratedComulF k q R 1 i = PiTensorProduct.tprod k (fun _ => Uq.F k q R i) :=
  ⟨Uq.iteratedComulE_one k q R i, Uq.iteratedComulF_one k q R i⟩

/-- Value. For two factors the elements are the coproducts `E_i ⊗ 1 + K_i ⊗ E_i` and
`F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` of the generators. -/
theorem iteratedComulE_two_and_iteratedComulF_two (i : I) :
    Uq.iteratedComulE k q R 2 i =
        PiTensorProduct.tprod k ![Uq.E k q R i, 1] +
          PiTensorProduct.tprod k ![Uq.K k q R (R.root i), Uq.E k q R i] ∧
      Uq.iteratedComulF k q R 2 i =
        PiTensorProduct.tprod k ![Uq.F k q R i, Uq.K k q R (-R.root i)] +
          PiTensorProduct.tprod k ![1, Uq.F k q R i] :=
  ⟨Uq.iteratedComulE_two k q R i, Uq.iteratedComulF_two k q R i⟩

/-- Value. For three factors the elements are `E_i ⊗ 1 ⊗ 1 + K_i ⊗ E_i ⊗ 1 + K_i ⊗ K_i ⊗ E_i` and
`F_i ⊗ K_i⁻¹ ⊗ K_i⁻¹ + 1 ⊗ F_i ⊗ K_i⁻¹ + 1 ⊗ 1 ⊗ F_i`. -/
theorem iteratedComulE_three_and_iteratedComulF_three (i : I) :
    Uq.iteratedComulE k q R 3 i =
        PiTensorProduct.tprod k ![Uq.E k q R i, 1, 1] +
          PiTensorProduct.tprod k ![Uq.K k q R (R.root i), Uq.E k q R i, 1] +
            PiTensorProduct.tprod k
              ![Uq.K k q R (R.root i), Uq.K k q R (R.root i), Uq.E k q R i] ∧
      Uq.iteratedComulF k q R 3 i =
        PiTensorProduct.tprod k
            ![Uq.F k q R i, Uq.K k q R (-R.root i), Uq.K k q R (-R.root i)] +
          PiTensorProduct.tprod k ![1, Uq.F k q R i, Uq.K k q R (-R.root i)] +
            PiTensorProduct.tprod k ![1, 1, Uq.F k q R i] :=
  ⟨Uq.iteratedComulE_three k q R i, Uq.iteratedComulF_three k q R i⟩

/-- Property. The recursion of the coproduct of `E_i` in the number of factors: with the tensor
power on `ℓ + 1` factors written as the tensor power on `ℓ` factors times the last factor,
`Δ^(ℓ+1)(E_i) = Δ^(ℓ)(E_i) ⊗ 1 + (K_i ⊗ ⋯ ⊗ K_i) ⊗ E_i`. -/
theorem iteratedComulE_succ (l : ℕ) (i : I) :
    Uq.iteratedComulE k q R (l + 1) i =
      PiTensorProduct.snocTensor (fun _ : Fin (l + 1) => Uq k q R)
          (Uq.iteratedComulE k q R l i) 1 +
        PiTensorProduct.snocTensor (fun _ : Fin (l + 1) => Uq k q R)
          (PiTensorProduct.tprod k fun _ => Uq.K k q R (R.root i)) (Uq.E k q R i) :=
  Uq.iteratedComulE_succ k q R l i

/-- Property. The recursion of the coproduct of `F_i` in the number of factors:
`Δ^(ℓ+1)(F_i) = Δ^(ℓ)(F_i) ⊗ K_i⁻¹ + (1 ⊗ ⋯ ⊗ 1) ⊗ F_i`. -/
theorem iteratedComulF_succ (l : ℕ) (i : I) :
    Uq.iteratedComulF k q R (l + 1) i =
      PiTensorProduct.snocTensor (fun _ : Fin (l + 1) => Uq k q R)
          (Uq.iteratedComulF k q R l i) (Uq.K k q R (-R.root i)) +
        PiTensorProduct.snocTensor (fun _ : Fin (l + 1) => Uq k q R)
          (PiTensorProduct.tprod k fun _ => 1) (Uq.F k q R i) :=
  Uq.iteratedComulF_succ k q R l i

/-- Property. The link with the Hopf algebra `QuantumGroup.Uq`, whose coproduct
`Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` is the opposite of the one of the
source: the linear map `u₀ ⊗ u₁ ↦ u₁ ⊗ u₀` that exchanges the two factors sends the elements for
two factors to the coproducts of `E_i` and `F_i`. -/
theorem exists_swap_iteratedComul_eq_comul :
    ∃ φ : (⨂[k] _ : Fin 2, Uq k q R) →ₗ[k] Uq k q R ⊗[k] Uq k q R,
      (∀ u, φ (PiTensorProduct.tprod k u) = u 1 ⊗ₜ[k] u 0) ∧
      ∀ i, φ (Uq.iteratedComulE k q R 2 i) = Coalgebra.comul (R := k) (Uq.E k q R i) ∧
        φ (Uq.iteratedComulF k q R 2 i) = Coalgebra.comul (R := k) (Uq.F k q R i) :=
  ⟨PiTensorProduct.finTwoSwap k (Uq k q R), PiTensorProduct.finTwoSwap_tprod k _,
    fun i => ⟨Uq.finTwoSwap_iteratedComulE k q R i, Uq.finTwoSwap_iteratedComulF k q R i⟩⟩

/-- Property. The elements are the values of a coproduct, a homomorphism of algebras: for every
number `ℓ` of factors there is exactly one homomorphism of algebras from `U_q(𝔤)` to its
`ℓ`-fold tensor power, with the multiplication factor by factor, that sends `E_i` and `F_i` to
the elements `Δ^(ℓ)(E_i)` and `Δ^(ℓ)(F_i)` and `K_μ` to `K_μ ⊗ ⋯ ⊗ K_μ`. -/
theorem existsUnique_algHom_iteratedComul (l : ℕ) :
    ∃! Δ : Uq k q R →ₐ[k] ⨂[k] _ : Fin l, Uq k q R,
      (∀ i, Δ (Uq.E k q R i) = Uq.iteratedComulE k q R l i) ∧
        (∀ i, Δ (Uq.F k q R i) = Uq.iteratedComulF k q R l i) ∧
          ∀ μ, Δ (Uq.K k q R μ) = PiTensorProduct.tprod k fun _ => Uq.K k q R μ :=
  Uq.existsUnique_algHom_iteratedComul k q R l

/-- Property. The relations of `E_i` and `F_j` hold for the elements in the tensor power, with
the multiplication factor by factor: `Δ^(ℓ)(E_i) Δ^(ℓ)(F_i) - Δ^(ℓ)(F_i) Δ^(ℓ)(E_i)` is
`(K_i ⊗ ⋯ ⊗ K_i - K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹) / (q_i - q_i⁻¹)` with `q_i = q ^ d_i`, and `Δ^(ℓ)(E_i)`
commutes with `Δ^(ℓ)(F_j)` for `j ≠ i`. -/
theorem iteratedComulE_mul_iteratedComulF_sub_and_comm (l : ℕ) (i : I) :
    Uq.iteratedComulE k q R l i * Uq.iteratedComulF k q R l i -
          Uq.iteratedComulF k q R l i * Uq.iteratedComulE k q R l i =
        (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ •
          ((PiTensorProduct.tprod k fun _ : Fin l => Uq.K k q R (R.root i)) -
            PiTensorProduct.tprod k fun _ : Fin l => Uq.K k q R (-R.root i)) ∧
      ∀ j, i ≠ j →
        Uq.iteratedComulE k q R l i * Uq.iteratedComulF k q R l j =
          Uq.iteratedComulF k q R l j * Uq.iteratedComulE k q R l i :=
  ⟨Uq.iteratedComulE_mul_iteratedComulF_sub k q R l i,
    fun _ hij => Uq.iteratedComulE_mul_iteratedComulF_comm k q R l hij⟩

end Elements

section Modules

variable {I : Type*} (C : CartanDatum I)

/-- Value. The quantum group over `ℚ(q)` on `V(λ₁) ⊗ V(λ₂)`, each tensor factor acting on its
module: `Δ(F_i) (v ⊗ v') = q_i ^ (-⟨h_i, λ₂⟩) • F_i v ⊗ v' + v ⊗ F_i v'` for the highest weight
vectors `v`, `v'`, with `q_i = q ^ d_i`. -/
theorem iteratedComulF_highest_two (lam : Fin 2 → I → ℕ) (i : I) :
    PiTensorProduct.piTensorHomMap₂
        (PiTensorProduct.tprod (RatFunc ℚ) fun m =>
          (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))).toLinearMap)
        (Uq.iteratedComulF (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) 2 i)
        (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i))⁻¹ •
          PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) i • vector C (lam 0))) +
        PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 1
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) i • vector C (lam 1))) :=
  iteratedComulF_tprod_vector_two C lam i

/-- Value. The quantum group over `ℚ(q)` on `V(λ₁) ⊗ V(λ₂)`, each tensor factor acting on its
module: `Δ(E_i) (v ⊗ F_i v') = q_i ^ ⟨h_i, λ₁⟩ [⟨h_i, λ₂⟩] • v ⊗ v'` for the highest weight
vectors `v`, `v'`, with `q_i = q ^ d_i` and the quantum integer
`[n] = (q_i ^ n - q_i ^ (-n)) / (q_i - q_i⁻¹)`: the element `K_i` acts on the first factor. -/
theorem iteratedComulE_lowered_right (lam : Fin 2 → I → ℕ) (i : I) :
    PiTensorProduct.piTensorHomMap₂
        (PiTensorProduct.tprod (RatFunc ℚ) fun m =>
          (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))).toLinearMap)
        (Uq.iteratedComulE (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) 2 i)
        (PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 1
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) i • vector C (lam 1)))) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 0 i) *
        (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
          ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i) -
            ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i))⁻¹))) •
        PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m) :=
  iteratedComulE_tprod_update_one C lam i

/-- Example. The quantum group of type `B₂` over `ℚ(q)`, with symmetrizers `d = (1, 2)`, on
`V(λ) ⊗ V(λ)` for the weight `λ` with `⟨h₁, λ⟩ = ⟨h₂, λ⟩ = 1`: for the long simple root, where
`q_i = q²`, `Δ(E) (v ⊗ F v) = q² • v ⊗ v`; the factor `q²` is the action of `K` on the first
factor. -/
theorem typeB2_iteratedComulE_lowered_right :
    PiTensorProduct.piTensorHomMap₂
        (PiTensorProduct.tprod (RatFunc ℚ) fun _ : Fin 2 =>
          (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ)
            (IntegrableModule.RootForm CartanDatum.typeB2 fun _ => 1)).toLinearMap)
        (Uq.iteratedComulE (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice CartanDatum.typeB2) 2 1)
        (PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update (fun _ : Fin 2 => vector CartanDatum.typeB2 fun _ => 1) 1
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice CartanDatum.typeB2) 1 •
                vector CartanDatum.typeB2 fun _ => 1))) =
      (RatFunc.X : RatFunc ℚ) ^ 2 •
        PiTensorProduct.tprod (RatFunc ℚ)
          fun _ : Fin 2 => vector CartanDatum.typeB2 fun _ => 1 := by
  have h := iteratedComulE_tprod_update_one CartanDatum.typeB2 (fun _ : Fin 2 => fun _ => 1) 1
  have hd : CartanDatum.typeB2.d 1 = 2 := rfl
  rw [hd, mul_one] at h
  rw [h]
  congr 1
  have h2 : (RatFunc.X : RatFunc ℚ) ^ 2 - ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ ≠ 0 :=
    X_pow_sub_inv_ne_zero (k := 2) two_ne_zero
  rw [inv_mul_cancel₀ h2, mul_one]

/-- Non-example. Over `ℚ(q)` the elements `E_i ⊗ K_i + 1 ⊗ E_i` and `F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` of
the opposite coproduct are not the elements for two factors. -/
theorem iteratedComulE_two_ne_and_iteratedComulF_two_ne (i : I) :
    Uq.iteratedComulE (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) 2 i ≠
        PiTensorProduct.tprod (RatFunc ℚ)
            ![Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                (RootDatum.rootLattice C) i,
              Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)] +
          PiTensorProduct.tprod (RatFunc ℚ)
            ![1, Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                (RootDatum.rootLattice C) i] ∧
      Uq.iteratedComulF (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) 2 i ≠
        PiTensorProduct.tprod (RatFunc ℚ)
            ![Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                (RootDatum.rootLattice C) i, 1] +
          PiTensorProduct.tprod (RatFunc ℚ)
            ![Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i),
              Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                (RootDatum.rootLattice C) i] :=
  ⟨iteratedComulE_two_ne_opposite C i, iteratedComulF_two_ne_opposite C i⟩

end Modules

end QuantumGroup.IteratedComulTest
