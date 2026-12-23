import Canon.QuantumGroup.IntegrableTensor
import Canon.Lemmas.QuantumGroup.IntegrableTensor
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.TensorCoproduct
import Canon.Lemmas.QuantumGroup.TensorLowerFormula
import Canon.Lemmas.QuantumGroup.TensorPowerAction
import Canon.Lemmas.QuantumGroup.TorusTensor
import Canon.Lemmas.Crystal.WeightLatticeSl2

/-!
# Tests for the generators on tensor products of integrable highest weight modules

The operators `QuantumGroup.IntegrableModule.piTensorE W lam hlam i`, `piTensorF W lam hlam i`
and the integral form `piTensorIntegralForm W lam hlam` of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` are the operators
`QuantumGroup.IntegrableModule.Carrier.piTensorE C n i`, `Carrier.piTensorF C n i` and the
lattice `Carrier.piTensorIntegralForm C n` of the spaces of the modules, for `n m i = ⟨h_i, λ_m⟩`
(`lattice_piTensorE_eq_and_piTensorF_eq_and_piTensorIntegralForm_eq`).  The tests of the first
sections are stated for every family `lam` of exponents, with the quantum group of the root
lattice acting on the spaces; the last section states the main ones for a weight lattice `W`
and dominant weights `λ_m = lam m`, with the quantum group with torus `P*`.

* The operators: written out, they are the sums over the places `m` of the tensor products of
  the actions of `K_i`, `E_i`, `1` (of `1`, `F_i`, `K_i⁻¹`) on the factors; no factors and one
  factor, where they are the actions of the generators of `QuantumGroup.Uq` on the module
  `V(λ)`, the operators `opE` and `opF`; the coproduct formulas
  `E_i (x ⊗ y) = E_i x ⊗ y + K_i x ⊗ E_i y` and `F_i (x ⊗ y) = F_i x ⊗ K_i⁻¹ y + x ⊗ F_i y`
  for `x` in the tensor product of the first factors and `y` in the last factor, which with
  the cases of no factor and of one factor determine the operators; the values on
  `v ⊗ v'`, `F_i v ⊗ v'`, `v ⊗ F_i v'` for two factors, for the quantum group of `sl₂` on
  `V(1) ⊗ V(1)`, and for type `B₂` and its long simple root, where `q_i = q²` shows in the
  values; the relation between `E_i` and `F_j`, in which `K_i⁻¹` is the inverse of
  `K_i`, the relations with `K_i` and the quantum Serre relations of the `F_i`; the vector
  `v ⊗ ⋯ ⊗ v` is a highest weight vector of weight `λ₁ + ⋯ + λ_ℓ`; the operator of the
  opposite coproduct is another one; on two factors the operators are those of the coproducts
  of the generators of the Hopf algebra `QuantumGroup.Uq`, for its opposite coproduct; the
  tensor product is a module over `U_q(𝔤)` on which `E_i` and `F_i` act by these operators:
  exactly one homomorphism of algebras from `U_q(𝔤)` to the endomorphisms of the tensor product
  takes the values `E_i`, `F_i` and `K_μ ⊗ ⋯ ⊗ K_μ` on the generators.
* The integral form: it contains the pure tensors of integral vectors, it is the image of the
  tensor product over `ℤ[q, q⁻¹]` of the integral forms, it spans the tensor product over
  `ℚ(q)`, for no factor it is `ℤ[q, q⁻¹]` and for one factor Lusztig's integral form, it is
  stable under `E_i`, `F_i`, `K_i` and the divided powers `F_i^(n)`, and a multiple
  `a • (v ⊗ ⋯ ⊗ v)` lies in it only for `a` in `ℤ[q, q⁻¹]`; so `(1/2) • (v ⊗ ⋯ ⊗ v)` does not.
* For a weight lattice `W` and dominant weights `λ_m`: the operators written out as sums over
  the places, with `K_i = q ^ (d_i h_i)` in the torus `P*`; no factor and one factor; the
  coproduct formulas for one more factor; the values on `v ⊗ v'` and `v ⊗ F_i v'`; `E_i` kills
  `v ⊗ ⋯ ⊗ v`; the relation between `E_i` and `F_j`; the integral form contains the pure tensors
  of integral vectors, spans the tensor product over `ℚ(q)`, is `ℤ[q, q⁻¹]` for no factor and
  Lusztig's integral form for one factor, is stable under `E_i`, `F_i` and the divided powers
  `F_i^(n)`, and contains `a • (v ⊗ ⋯ ⊗ v)` only for `a` in `ℤ[q, q⁻¹]`; and `F (v ⊗ v)` for
  `𝔰𝔩₂` with the weight lattice `ℤ`.
-/

namespace QuantumGroup.IntegrableTensorTest

open scoped TensorProduct

open QuantumGroup.IntegrableModule.RootForm
open QuantumGroup.IntegrableModule (opE opF opK opKInv)

variable {I : Type*} (C : CartanDatum I)

/-! ### The operators `E_i` and `F_i` -/

/-- Value. Written out, `E_i` is the sum over the places `m` of the tensor products of the
actions on the factors of `K_i` in the places before `m`, of `E_i` in the place `m` and of `1`
in the places after `m`, and `F_i` is the sum of the tensor products of the actions of `1`
before `m`, of `F_i` in the place `m` and of `K_i⁻¹` after `m`; here `K_i` and `K_i⁻¹` are the
generators `K_μ` of `QuantumGroup.Uq` at the simple root `μ = α_i` and at `μ = -α_i`. -/
theorem piTensorE_eq_sum_and_piTensorF_eq_sum {l : ℕ} (lam : Fin l → I → ℕ) (i : I) :
    IntegrableModule.Carrier.piTensorE C lam i = (∑ m : Fin l, PiTensorProduct.map fun m' =>
        Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C (lam m'))
          (if m' < m then
            Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)
          else if m' = m then
            Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) i
          else 1)) ∧
      IntegrableModule.Carrier.piTensorF C lam i = ∑ m : Fin l, PiTensorProduct.map fun m' =>
        Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C (lam m'))
          (if m' < m then 1
          else if m' = m then
            Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) i
          else
            Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) :=
  ⟨piTensorE_eq_sum_lsmul C lam i, piTensorF_eq_sum_lsmul C lam i⟩

/-- Value. Without factors the tensor product is the trivial module `ℚ(q)`, on which `E_i` and
`F_i` act by zero. -/
theorem piTensorE_eq_zero_and_piTensorF_eq_zero (lam : Fin 0 → I → ℕ) (i : I) :
    IntegrableModule.Carrier.piTensorE C lam i = 0 ∧ IntegrableModule.Carrier.piTensorF C lam i = 0
        :=
  ⟨piTensorE_zero C lam i, piTensorF_zero C lam i⟩

/-- Value. For one factor, `E_i` is the operator `E_i` of `V(λ)`. -/
theorem piTensorE_one (lam : Fin 1 → I → ℕ) (i : I)
    (t : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)) :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1) (IntegrableModule.Carrier.piTensorE C lam i t) =
      opE C (lam 0) i (PiTensorProduct.subsingletonEquiv (0 : Fin 1) t) :=
  subsingletonEquiv_piTensorE C lam i t

/-- Value. For one factor, `F_i` is the operator `F_i` of `V(λ)`. -/
theorem piTensorF_one (lam : Fin 1 → I → ℕ) (i : I)
    (t : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)) :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1) (IntegrableModule.Carrier.piTensorF C lam i t) =
      opF C (lam 0) i (PiTensorProduct.subsingletonEquiv (0 : Fin 1) t) :=
  subsingletonEquiv_piTensorF C lam i t

/-- Value. For one factor, `E_i` and `F_i` are the actions of the generators `E_i` and `F_i` of
the quantum group `QuantumGroup.Uq` on the module `V(λ)`. -/
theorem piTensorE_one_eq_smul_and_piTensorF_one_eq_smul (lam : Fin 1 → I → ℕ) (i : I)
    (t : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)) :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1) (IntegrableModule.Carrier.piTensorE C lam i t) =
        Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) i • PiTensorProduct.subsingletonEquiv (0 : Fin 1) t ∧
      PiTensorProduct.subsingletonEquiv (0 : Fin 1) (IntegrableModule.Carrier.piTensorF C lam i t) =
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) i • PiTensorProduct.subsingletonEquiv (0 : Fin 1) t :=
  ⟨(subsingletonEquiv_piTensorE C lam i t).trans
      (LinearMap.congr_fun (lsmul_E C (lam 0) i) _).symm,
    (subsingletonEquiv_piTensorF C lam i t).trans
      (LinearMap.congr_fun (lsmul_F C (lam 0) i) _).symm⟩

/-- Property. The coproduct of the source: on the tensor product of the first `l` factors with
the last one, `E_i (x ⊗ y) = E_i x ⊗ y + K_i x ⊗ E_i y`, where `K_i` acts on the first factors
as `K_i ⊗ ⋯ ⊗ K_i`. -/
theorem piTensorE_snoc {l : ℕ} (lam : Fin (l + 1) → I → ℕ) (i : I)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc))
    (y : IntegrableModule.RootForm C (lam (Fin.last l))) :
    IntegrableModule.Carrier.piTensorE C lam i (PiTensorProduct.snocTensor (fun m =>
        IntegrableModule.RootForm C (lam m)) x y) =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
          (IntegrableModule.Carrier.piTensorE C (fun m => lam m.castSucc) i x) y +
        PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
          (PiTensorProduct.map (fun m : Fin l => opK C (lam m.castSucc) i) x)
          (opE C (lam (Fin.last l)) i y) :=
  piTensorE_snocTensor C lam i x y

/-- Property. The coproduct of the source: on the tensor product of the first `l` factors with
the last one, `F_i (x ⊗ y) = F_i x ⊗ K_i⁻¹ y + x ⊗ F_i y`. -/
theorem piTensorF_snoc {l : ℕ} (lam : Fin (l + 1) → I → ℕ) (i : I)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc))
    (y : IntegrableModule.RootForm C (lam (Fin.last l))) :
    IntegrableModule.Carrier.piTensorF C lam i (PiTensorProduct.snocTensor (fun m =>
        IntegrableModule.RootForm C (lam m)) x y) =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
          (IntegrableModule.Carrier.piTensorF C (fun m => lam m.castSucc) i x) (opKInv C (lam
              (Fin.last l)) i y) +
        PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x
          (opF C (lam (Fin.last l)) i y) :=
  piTensorF_snocTensor C lam i x y

/-- Value. On two factors, `F_i (v ⊗ v') = q_i ^ (-⟨h_i, λ₂⟩) • F_i v ⊗ v' + v ⊗ F_i v'` for
the highest weight vectors `v`, `v'`. -/
theorem piTensorF_highest_two (lam : Fin 2 → I → ℕ) (i : I) :
    IntegrableModule.Carrier.piTensorF C lam i (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C
        (lam m)) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i))⁻¹ •
          PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
            (opF C (lam 0) i (vector C (lam 0)))) +
        PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 1
          (opF C (lam 1) i (vector C (lam 1)))) :=
  piTensorF_tprod_vector_two C lam i

/-- Non-example. The opposite coproduct `F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` gives another operator: when
`⟨h_i, λ₁⟩ ≥ 1` and `⟨h_i, λ₂⟩ ≥ 1`, the vector `F_i (v ⊗ v')` is not
`F_i v ⊗ v' + q_i ^ (-⟨h_i, λ₁⟩) • v ⊗ F_i v'`. -/
theorem piTensorF_highest_two_ne_opposite (lam : Fin 2 → I → ℕ) (i : I) (h0 : 1 ≤ lam 0 i)
    (h1 : 1 ≤ lam 1 i) :
    IntegrableModule.Carrier.piTensorF C lam i (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C
        (lam m)) ≠
      PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
          (opF C (lam 0) i (vector C (lam 0)))) +
        ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 0 i))⁻¹ •
          PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 1
            (opF C (lam 1) i (vector C (lam 1)))) :=
  piTensorF_tprod_vector_two_ne C lam i h0 h1

/-- Value. On two factors, `E_i (F_i v ⊗ v') = [⟨h_i, λ₁⟩] • v ⊗ v'`, with the quantum integer
`[n] = (q_i ^ n - q_i ^ (-n)) / (q_i - q_i⁻¹)`. -/
theorem piTensorE_lowered_left (lam : Fin 2 → I → ℕ) (i : I) :
    IntegrableModule.Carrier.piTensorE C lam i (PiTensorProduct.tprod (RatFunc ℚ)
        (Function.update (fun m => vector C (lam m)) 0 (opF C (lam 0) i (vector C (lam 0))))) =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
        ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 0 i) -
          ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 0 i))⁻¹)) •
        PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m) :=
  piTensorE_tprod_update_zero C lam i

/-- Value. On two factors, `E_i (v ⊗ F_i v') = q_i ^ ⟨h_i, λ₁⟩ [⟨h_i, λ₂⟩] • v ⊗ v'`: the
operator `K_i` acts on the first factor. -/
theorem piTensorE_lowered_right (lam : Fin 2 → I → ℕ) (i : I) :
    IntegrableModule.Carrier.piTensorE C lam i (PiTensorProduct.tprod (RatFunc ℚ)
        (Function.update (fun m => vector C (lam m)) 1 (opF C (lam 1) i (vector C (lam 1))))) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 0 i) *
        (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
          ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i) -
            ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i))⁻¹))) •
        PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m) :=
  piTensorE_tprod_update_one C lam i

/-- Property. `E_i` kills the tensor product of the highest weight vectors. -/
theorem piTensorE_highest {l : ℕ} (lam : Fin l → I → ℕ) (i : I) :
    IntegrableModule.Carrier.piTensorE C lam i (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C
        (lam m)) = 0 :=
  piTensorE_tprod_vector C lam i

/-- Property. On the tensor product of the highest weight vectors `E_i F_i` acts by the quantum
integer `[⟨h_i, λ₁ + ⋯ + λ_ℓ⟩]`: it is a highest weight vector of weight `λ₁ + ⋯ + λ_ℓ`. -/
theorem piTensorE_piTensorF_highest {l : ℕ} (lam : Fin l → I → ℕ) (i : I) :
    IntegrableModule.Carrier.piTensorE C lam i
        (IntegrableModule.Carrier.piTensorF C lam i (PiTensorProduct.tprod (RatFunc ℚ) fun m =>
            vector C (lam m))) =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
        ((RatFunc.X : RatFunc ℚ) ^ (C.d i * ∑ m, lam m i) -
          ((RatFunc.X : RatFunc ℚ) ^ (C.d i * ∑ m, lam m i))⁻¹)) •
        PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m) :=
  piTensorE_piTensorF_tprod_vector C lam i

/-- Property. On the tensor product, `E_i` and `F_j` commute for `j ≠ i`. -/
theorem piTensorE_piTensorF_comm {l : ℕ} (lam : Fin l → I → ℕ) {i j : I} (h : j ≠ i) :
    IntegrableModule.Carrier.piTensorE C lam i * IntegrableModule.Carrier.piTensorF C lam j =
        IntegrableModule.Carrier.piTensorF C lam j * IntegrableModule.Carrier.piTensorE C lam i :=
  piTensorE_mul_piTensorF_of_ne C lam h

/-- Property. The relation of the quantum group: on the tensor product the commutator of `E_i`
and `F_i` is `(K_i ⊗ ⋯ ⊗ K_i - K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹) / (q_i - q_i⁻¹)`, and the operators
`K_i ⊗ ⋯ ⊗ K_i` and `K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹` in it are inverse to each other. -/
theorem piTensorE_piTensorF_commutator {l : ℕ} (lam : Fin l → I → ℕ) (i : I) :
    IntegrableModule.Carrier.piTensorE C lam i * IntegrableModule.Carrier.piTensorF C lam i -
        IntegrableModule.Carrier.piTensorF C lam i * IntegrableModule.Carrier.piTensorE C lam i =
        ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
          (PiTensorProduct.map (fun k => opK C (lam k) i) -
            PiTensorProduct.map (fun k => opKInv C (lam k) i)) ∧
      PiTensorProduct.map (fun k => opK C (lam k) i) *
          PiTensorProduct.map (fun k => opKInv C (lam k) i) = 1 ∧
      PiTensorProduct.map (fun k => opKInv C (lam k) i) *
          PiTensorProduct.map (fun k => opK C (lam k) i) = 1 :=
  ⟨piTensorE_mul_piTensorF_sub C lam i, map_opK_mul_map_opKInv C lam i⟩

/-- Value. On two factors, `F_j (v ⊗ F_i v') = q ^ (-(α_j | λ₂ - α_i)) • F_j v ⊗ F_i v' +
v ⊗ F_j F_i v'`: the operator `K_j⁻¹` acts on the vector `F_i v'` of weight `λ₂ - α_i`, where
`(α_j | λ₂) = d_j ⟨h_j, λ₂⟩` and `(α_j | α_i)` is the symmetrized pairing. -/
theorem piTensorF_lowered_right (lam : Fin 2 → I → ℕ) (i j : I) :
    IntegrableModule.Carrier.piTensorF C lam j (PiTensorProduct.tprod (RatFunc ℚ)
        (Function.update (fun m => vector C (lam m)) 1 (opF C (lam 1) i (vector C (lam 1))))) =
      ((RatFunc.X : RatFunc ℚ) ^ ((C.d j : ℤ) * lam 1 j - C.pairing j i))⁻¹ •
          PiTensorProduct.tprod (RatFunc ℚ)
            (Function.update (Function.update (fun m => vector C (lam m)) 0
              (opF C (lam 0) j (vector C (lam 0)))) 1 (opF C (lam 1) i (vector C (lam 1)))) +
        PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 1
          (opF C (lam 1) j (opF C (lam 1) i (vector C (lam 1))))) :=
  piTensorF_tprod_update_one C lam i j

/-- Property. The relations of the quantum group with the torus: on the tensor product, with
`K_i` acting on all factors, `K_i E_j = q ^ (α_i | α_j) E_j K_i` and
`K_i F_j = q ^ (-(α_i | α_j)) F_j K_i`. -/
theorem map_opK_mul_piTensorE_and_mul_piTensorF {l : ℕ} (lam : Fin l → I → ℕ) (i j : I) :
    PiTensorProduct.map (fun k => opK C (lam k) i) * IntegrableModule.Carrier.piTensorE C lam j =
        (RatFunc.X : RatFunc ℚ) ^ C.pairing i j •
          (IntegrableModule.Carrier.piTensorE C lam j * PiTensorProduct.map (fun k => opK C (lam k)
              i)) ∧
      PiTensorProduct.map (fun k => opK C (lam k) i) * IntegrableModule.Carrier.piTensorF C lam j =
        (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j) •
          (IntegrableModule.Carrier.piTensorF C lam j * PiTensorProduct.map (fun k => opK C (lam k)
              i)) :=
  ⟨map_opK_mul_piTensorE C lam i j, map_opK_mul_piTensorF C lam i j⟩

/-- Property. The quantum Serre relations: for `i ≠ j` the operators `F_i`, `F_j` of the tensor
product satisfy `∑ₖ (-1)ᵏ [1 - a_ij choose k]_(q_i) F_i^(1 - a_ij - k) F_j F_i^k = 0`. -/
theorem qSerre_piTensorF_eq_zero {l : ℕ} (lam : Fin l → I → ℕ) {i j : I} (hij : i ≠ j) :
    qSerre (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (C.serreExp i j) (IntegrableModule.Carrier.piTensorF C lam i)
          (IntegrableModule.Carrier.piTensorF C lam j) = 0 :=
  qSerre_piTensorF C lam hij

/-- Property. The tensor product is a module over the quantum group through these operators:
there is exactly one homomorphism of algebras `ρ` from `U_q(𝔤)` to the endomorphisms of the
tensor product such that `ρ(E_i)` and `ρ(F_i)` are the operators `E_i` and `F_i` of the tensor
product and `ρ(K_μ)` is `K_μ ⊗ ⋯ ⊗ K_μ`, each factor `K_μ` acting on its module. -/
theorem existsUnique_algHom_piTensorE_piTensorF {l : ℕ} (lam : Fin l → I → ℕ) :
    ∃! ρ : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) →ₐ[RatFunc ℚ]
        Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)),
      (∀ i, ρ (Uq.E (RatFunc ℚ) _ _ i) = IntegrableModule.Carrier.piTensorE C lam i) ∧
        (∀ i, ρ (Uq.F (RatFunc ℚ) _ _ i) = IntegrableModule.Carrier.piTensorF C lam i) ∧
          ∀ μ, ρ (Uq.K (RatFunc ℚ) _ _ μ) =
            PiTensorProduct.map fun m =>
              Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))
                (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                  (RootDatum.rootLattice C) μ) :=
  IntegrableModule.RootForm.existsUnique_algHom_piTensorE_piTensorF C lam

/-- Property. The link with the Hopf algebra `U_q(𝔤)`: let `U_q(𝔤) ⊗ U_q(𝔤)` act on
`V(λ₁) ⊗ V(λ₂)`, the second tensor factor on the module `V(λ₁)` and the first on the module
`V(λ₂)`. Then the coproducts `E_i ⊗ K_i + 1 ⊗ E_i` and `F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` of the generators
in the Hopf algebra `QuantumGroup.Uq` act as `E_i` and `F_i` of the tensor product: these are
the operators of the opposite coproduct `E_i ⊗ 1 + K_i ⊗ E_i`, `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, which is
the coproduct of the source. -/
theorem exists_comul_eq_piTensorE_and_piTensorF (lam : Fin 2 → I → ℕ) :
    ∃ A : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) ⊗[RatFunc ℚ]
          Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) →ₗ[RatFunc ℚ]
        Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin 2, IntegrableModule.RootForm C (lam m)),
      (∀ u u', A (u ⊗ₜ[RatFunc ℚ] u') =
        PiTensorProduct.map fun m : Fin 2 =>
          Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))
            (if m = 0 then u' else u)) ∧
      ∀ i, A (Coalgebra.comul (R := RatFunc ℚ) (Uq.E (RatFunc ℚ) _ _ i)) =
          IntegrableModule.Carrier.piTensorE C lam i ∧
        A (Coalgebra.comul (R := RatFunc ℚ) (Uq.F (RatFunc ℚ) _ _ i)) =
            IntegrableModule.Carrier.piTensorF C lam i :=
  ⟨oppositeTensorRep C (RootDatum.rootLattice C) lam (fun m => rootWeight C (lam m))
      (fun m => rootWeight_root C (lam m)),
    oppositeTensorRep_tmul_rootLattice C lam,
    fun i => ⟨oppositeTensorRep_comul_E C _ lam _ _ i, oppositeTensorRep_comul_F C _ lam _ _ i⟩⟩

/-- Example. The quantum group of `sl₂` on `V(1) ⊗ V(1)`: with `v` the highest weight vector of
`V(1)`, `F (v ⊗ v) = q⁻¹ • F v ⊗ v + v ⊗ F v`. -/
theorem sl2_piTensorF_highest :
    IntegrableModule.Carrier.piTensorF (CartanDatum.typeA 1) (fun _ : Fin 2 => fun _ => 1) 0
        (PiTensorProduct.tprod (RatFunc ℚ)
          fun _ : Fin 2 => vector (CartanDatum.typeA 1) fun _ => 1) =
      (RatFunc.X : RatFunc ℚ)⁻¹ •
          PiTensorProduct.tprod (RatFunc ℚ)
            (Function.update (fun _ : Fin 2 => vector (CartanDatum.typeA 1) fun _ => 1) 0
              (opF (CartanDatum.typeA 1) (fun _ => 1) 0
                (vector (CartanDatum.typeA 1) fun _ => 1))) +
        PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update (fun _ : Fin 2 => vector (CartanDatum.typeA 1) fun _ => 1) 1
            (opF (CartanDatum.typeA 1) (fun _ => 1) 0
              (vector (CartanDatum.typeA 1) fun _ => 1))) := by
  have h := piTensorF_tprod_vector_two (CartanDatum.typeA 1) (fun _ : Fin 2 => fun _ => 1) 0
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [hd, one_mul, pow_one] at h
  exact h

/-- Example. The quantum group of `sl₂` on `V(1) ⊗ V(1)`: `E F (v ⊗ v) = (q + q⁻¹) • v ⊗ v`, as
for the highest weight vector of `V(2)`. -/
theorem sl2_piTensorE_piTensorF_highest :
    IntegrableModule.Carrier.piTensorE (CartanDatum.typeA 1) (fun _ : Fin 2 => fun _ => 1) 0
        (IntegrableModule.Carrier.piTensorF (CartanDatum.typeA 1) (fun _ : Fin 2 => fun _ => 1) 0
          (PiTensorProduct.tprod (RatFunc ℚ)
            fun _ : Fin 2 => vector (CartanDatum.typeA 1) fun _ => 1)) =
      ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) •
        PiTensorProduct.tprod (RatFunc ℚ)
          fun _ : Fin 2 => vector (CartanDatum.typeA 1) fun _ => 1 := by
  have h := piTensorE_piTensorF_tprod_vector (CartanDatum.typeA 1)
    (fun _ : Fin 2 => fun _ => 1) 0
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [hd, one_mul, pow_one] at h
  rw [h]
  congr 1
  have h2 : (RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹ ≠ 0 := by
    have := X_pow_sub_inv_ne_zero (k := 1) one_ne_zero
    rwa [pow_one] at this
  have h3 : (RatFunc.X : RatFunc ℚ) ^ 2 - ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ =
      ((RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹) *
        ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) := by
    rw [← inv_pow]
    ring
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [h3, inv_mul_cancel_left₀ h2]

/-- Example. The quantum group of type `B₂`, with symmetrizers `d = (1, 2)`, on `V(λ) ⊗ V(λ)`
for the weight `λ` with `⟨h₁, λ⟩ = ⟨h₂, λ⟩ = 1`: for the long simple root, where `q_i = q²`,
`F (v ⊗ v) = q⁻² • F v ⊗ v + v ⊗ F v`. -/
theorem typeB2_piTensorF_highest :
    IntegrableModule.Carrier.piTensorF CartanDatum.typeB2 (fun _ : Fin 2 => fun _ => 1) 1
        (PiTensorProduct.tprod (RatFunc ℚ)
          fun _ : Fin 2 => vector CartanDatum.typeB2 fun _ => 1) =
      ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ •
          PiTensorProduct.tprod (RatFunc ℚ)
            (Function.update (fun _ : Fin 2 => vector CartanDatum.typeB2 fun _ => 1) 0
              (opF CartanDatum.typeB2 (fun _ => 1) 1 (vector CartanDatum.typeB2 fun _ => 1))) +
        PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update (fun _ : Fin 2 => vector CartanDatum.typeB2 fun _ => 1) 1
            (opF CartanDatum.typeB2 (fun _ => 1) 1 (vector CartanDatum.typeB2 fun _ => 1))) := by
  have h := piTensorF_tprod_vector_two CartanDatum.typeB2 (fun _ : Fin 2 => fun _ => 1) 1
  have hd : CartanDatum.typeB2.d 1 = 2 := rfl
  rw [hd, mul_one] at h
  exact h

/-- Example. The quantum group of type `B₂` on `V(λ) ⊗ V(λ)` for the weight `λ` with
`⟨h₁, λ⟩ = ⟨h₂, λ⟩ = 1`: for the long simple root, `E F (v ⊗ v) = (q² + q⁻²) • v ⊗ v`, the
quantum integer `[2]` at `q_i = q²`. -/
theorem typeB2_piTensorE_piTensorF_highest :
    IntegrableModule.Carrier.piTensorE CartanDatum.typeB2 (fun _ : Fin 2 => fun _ => 1) 1
        (IntegrableModule.Carrier.piTensorF CartanDatum.typeB2 (fun _ : Fin 2 => fun _ => 1) 1
          (PiTensorProduct.tprod (RatFunc ℚ)
            fun _ : Fin 2 => vector CartanDatum.typeB2 fun _ => 1)) =
      ((RatFunc.X : RatFunc ℚ) ^ 2 + ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) •
        PiTensorProduct.tprod (RatFunc ℚ)
          fun _ : Fin 2 => vector CartanDatum.typeB2 fun _ => 1 := by
  have h := piTensorE_piTensorF_tprod_vector CartanDatum.typeB2
    (fun _ : Fin 2 => fun _ => 1) 1
  have hd : CartanDatum.typeB2.d 1 = 2 := rfl
  rw [hd] at h
  rw [h]
  congr 1
  have h2 : (RatFunc.X : RatFunc ℚ) ^ 2 - ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ ≠ 0 :=
    X_pow_sub_inv_ne_zero (k := 2) two_ne_zero
  have h3 : (RatFunc.X : RatFunc ℚ) ^ 4 - ((RatFunc.X : RatFunc ℚ) ^ 4)⁻¹ =
      ((RatFunc.X : RatFunc ℚ) ^ 2 - ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) *
        ((RatFunc.X : RatFunc ℚ) ^ 2 + ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) := by
    rw [← inv_pow, ← inv_pow]
    ring
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [h3, inv_mul_cancel_left₀ h2]

/-! ### The integral form -/

/-- Example. A pure tensor of vectors of the integral forms of the factors lies in the integral
form of the tensor product; so does the tensor product of the highest weight vectors. -/
theorem tprod_mem_piTensorIntegralForm_and_highest_mem {l : ℕ} (lam : Fin l → I → ℕ) :
    (∀ y : ∀ m, IntegrableModule.RootForm C (lam m), (∀ m, y m ∈ integralForm C (lam m)) →
      PiTensorProduct.tprod (RatFunc ℚ) y ∈ IntegrableModule.Carrier.piTensorIntegralForm C lam) ∧
    (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) ∈
      IntegrableModule.Carrier.piTensorIntegralForm C lam :=
  ⟨fun _ hy => tprod_mem_piTensorIntegralForm C lam hy,
    tprod_vector_mem_piTensorIntegralForm C lam⟩

/-- Property. A multiple `a • (v ⊗ ⋯ ⊗ v)` of the tensor product of the highest weight vectors
lies in the integral form exactly when `a` is a Laurent polynomial with integer coefficients. -/
theorem smul_highest_mem_piTensorIntegralForm_iff {l : ℕ} (lam : Fin l → I → ℕ)
    (a : RatFunc ℚ) :
    a • (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) ∈
      IntegrableModule.Carrier.piTensorIntegralForm C lam ↔ a ∈ laurentSubalgebra ℤ ℚ :=
  smul_tprod_vector_mem_piTensorIntegralForm_iff C lam a

/-- Non-example. The vector `(1/2) • (v ⊗ ⋯ ⊗ v)` is not in the integral form. -/
theorem half_highest_not_mem_piTensorIntegralForm {l : ℕ} (lam : Fin l → I → ℕ) :
    (2 : RatFunc ℚ)⁻¹ • (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) ∉
      IntegrableModule.Carrier.piTensorIntegralForm C lam := fun h =>
  inv_two_notMem_laurentSubalgebra_int
    ((smul_tprod_vector_mem_piTensorIntegralForm_iff C lam _).1 h)

/-- Property. The integral form is the image of the tensor product over `ℤ[q, q⁻¹]` of Lusztig's
integral forms of the factors under the natural map to the tensor product over `ℚ(q)`. -/
theorem range_integralPiTensorMap_eq {l : ℕ} (lam : Fin l → I → ℕ) :
    LinearMap.range (integralPiTensorMap C lam) = IntegrableModule.Carrier.piTensorIntegralForm C
        lam :=
  range_integralPiTensorMap C lam

/-- Property. The integral form is a form of the tensor product: it spans the tensor product
over `ℚ(q)`. -/
theorem span_piTensorIntegralForm_eq_top {l : ℕ} (lam : Fin l → I → ℕ) :
    Submodule.span (RatFunc ℚ)
      (IntegrableModule.Carrier.piTensorIntegralForm C lam : Set (⨂[RatFunc ℚ] m,
          IntegrableModule.RootForm C (lam m))) = ⊤ :=
  span_piTensorIntegralForm C lam

/-- Value. Without factors, the integral form of the trivial module `ℚ(q)` is `ℤ[q, q⁻¹]`. -/
theorem mem_piTensorIntegralForm_zero_iff (lam : Fin 0 → I → ℕ)
    (x : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)) :
    x ∈ IntegrableModule.Carrier.piTensorIntegralForm C lam ↔
      PiTensorProduct.isEmptyEquiv (Fin 0) x ∈ laurentSubalgebra ℤ ℚ :=
  mem_piTensorIntegralForm_zero C lam x

/-- Value. For one factor, the integral form is Lusztig's integral form of `V(λ)`. -/
theorem mem_piTensorIntegralForm_one_iff (lam : Fin 1 → I → ℕ)
    (x : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)) :
    x ∈ IntegrableModule.Carrier.piTensorIntegralForm C lam ↔
      PiTensorProduct.subsingletonEquiv (0 : Fin 1) x ∈ integralForm C (lam 0) :=
  mem_piTensorIntegralForm_one C lam x

/-- Property. The integral form of the tensor product is stable under `E_i`, under `F_i` and
under `K_i ⊗ ⋯ ⊗ K_i`. -/
theorem piTensorE_mem_and_piTensorF_mem_and_map_opK_mem {l : ℕ} (lam : Fin l → I → ℕ) (i : I)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)} (hx : x ∈
        IntegrableModule.Carrier.piTensorIntegralForm C lam) :
    IntegrableModule.Carrier.piTensorE C lam i x ∈ IntegrableModule.Carrier.piTensorIntegralForm C
        lam ∧
      IntegrableModule.Carrier.piTensorF C lam i x ∈ IntegrableModule.Carrier.piTensorIntegralForm C
          lam ∧
      PiTensorProduct.map (fun m => opK C (lam m) i) x ∈
          IntegrableModule.Carrier.piTensorIntegralForm C lam :=
  ⟨piTensorE_mem_piTensorIntegralForm C lam i hx, piTensorF_mem_piTensorIntegralForm C lam i hx,
    map_opK_mem_piTensorIntegralForm C lam i hx⟩

/-- Property. The integral form of the tensor product is stable under the divided powers
`F_i^(n) = F_i^n / [n]_{q_i}!` of the operators `F_i`, as Lusztig's integral forms of the
factors are. -/
theorem dividedPower_piTensorF_mem {l : ℕ} (lam : Fin l → I → ℕ) (i : I) (n : ℕ)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)} (hx : x ∈
        IntegrableModule.Carrier.piTensorIntegralForm C lam) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (IntegrableModule.Carrier.piTensorF C lam i) n x ∈
          IntegrableModule.Carrier.piTensorIntegralForm C lam :=
  dividedPower_piTensorF_mem_piTensorIntegralForm C lam i n hx

/-! ### The operators and the integral form of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` for a weight lattice -/

section Lattice

variable {C} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)

/-- Value. Written out, `E_i` is the sum over the places `m` of the tensor products of the
actions on the factors `V(λ_{m'})` of `K_i = q ^ (d_i h_i)` in the places before `m`, of `E_i`
in the place `m` and of `1` in the places after `m`, and `F_i` is the sum of the tensor products
of the actions of `1` before `m`, of `F_i` in the place `m` and of `K_i⁻¹ = q ^ (-d_i h_i)`
after `m`, for the quantum group with torus `P*`. -/
theorem lattice_piTensorE_eq_sum_and_piTensorF_eq_sum {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (i : I) :
    IntegrableModule.piTensorE W lam hlam i = (∑ m : Fin l, PiTensorProduct.map fun m' =>
        Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m') (hlam m'))
          (if m' < m then
            Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
              (W.torusDatum.root i)
          else if m' = m then
            Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i
          else 1)) ∧
      IntegrableModule.piTensorF W lam hlam i = ∑ m : Fin l, PiTensorProduct.map fun m' =>
        Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m') (hlam m'))
          (if m' < m then 1
          else if m' = m then
            Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i
          else
            Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
              (-W.torusDatum.root i)) :=
  ⟨IntegrableModule.piTensorE_eq_sum_lsmul W lam hlam i,
    IntegrableModule.piTensorF_eq_sum_lsmul W lam hlam i⟩

/-- Value. Without factors `E_i` and `F_i` are zero. -/
theorem lattice_piTensorE_eq_zero_and_piTensorF_eq_zero (lam : Fin 0 → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (i : I) :
    IntegrableModule.piTensorE W lam hlam i = 0 ∧ IntegrableModule.piTensorF W lam hlam i = 0 := by
  rw [IntegrableModule.piTensorE_eq, IntegrableModule.piTensorF_eq]
  exact ⟨piTensorE_zero C _ i, piTensorF_zero C _ i⟩

/-- Value. For one factor, `E_i` and `F_i` are the actions of the generators `E_i` and `F_i` of
the quantum group on the module `V(λ)`. -/
theorem lattice_piTensorE_one_and_piTensorF_one (lam : Fin 1 → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (i : I)
    (t : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1) (IntegrableModule.piTensorE W lam hlam i t) =
        Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
          PiTensorProduct.subsingletonEquiv (0 : Fin 1) t ∧
      PiTensorProduct.subsingletonEquiv (0 : Fin 1) (IntegrableModule.piTensorF W lam hlam i t) =
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
          PiTensorProduct.subsingletonEquiv (0 : Fin 1) t := by
  rw [IntegrableModule.piTensorE_eq, IntegrableModule.piTensorF_eq,
    IntegrableModule.uq_E_smul_eq_opE, IntegrableModule.uq_F_smul_eq_opF]
  exact ⟨subsingletonEquiv_piTensorE C (fun m => IntegrableModule.labels W (lam m)) i t,
    subsingletonEquiv_piTensorF C (fun m => IntegrableModule.labels W (lam m)) i t⟩

/-- Property. The coproduct of the source: on the tensor product of the first `l` factors with
the last one, `E_i (x ⊗ y) = E_i x ⊗ y + K_i x ⊗ E_i y`, where `K_i = q ^ (d_i h_i)` acts on the
first factors as `K_i ⊗ ⋯ ⊗ K_i`. -/
theorem lattice_piTensorE_snoc {l : ℕ} (lam : Fin (l + 1) → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (i : I)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m.castSucc) (hlam m.castSucc))
    (y : IntegrableModule W (lam (Fin.last l)) (hlam (Fin.last l))) :
    IntegrableModule.piTensorE W lam hlam i
        (PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m)) x y) =
      PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m))
          (IntegrableModule.piTensorE W (fun m => lam m.castSucc) (fun m => hlam m.castSucc) i x)
          y +
        PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m))
          (PiTensorProduct.map (fun m : Fin l =>
            Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ)
              (IntegrableModule W (lam m.castSucc) (hlam m.castSucc))
              (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                W.torusDatum (W.torusDatum.root i))) x)
          (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
            i • y) := by
  have hK : (PiTensorProduct.map fun m : Fin l =>
      Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ)
        (IntegrableModule W (lam m.castSucc) (hlam m.castSucc))
        (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          W.torusDatum (W.torusDatum.root i))) =
      PiTensorProduct.map fun m : Fin l =>
        opK C (IntegrableModule.labels W (lam m.castSucc)) i :=
    congrArg PiTensorProduct.map (funext fun m =>
      IntegrableModule.lsmul_uq_K_root W (lam m.castSucc) (hlam m.castSucc) i)
  rw [hK, IntegrableModule.piTensorE_eq, IntegrableModule.piTensorE_eq,
    IntegrableModule.uq_E_smul_eq_opE]
  exact piTensorE_snocTensor C (fun m => IntegrableModule.labels W (lam m)) i x y

/-- Property. The coproduct of the source: on the tensor product of the first `l` factors with
the last one, `F_i (x ⊗ y) = F_i x ⊗ K_i⁻¹ y + x ⊗ F_i y`. -/
theorem lattice_piTensorF_snoc {l : ℕ} (lam : Fin (l + 1) → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (i : I)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m.castSucc) (hlam m.castSucc))
    (y : IntegrableModule W (lam (Fin.last l)) (hlam (Fin.last l))) :
    IntegrableModule.piTensorF W lam hlam i
        (PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m)) x y) =
      PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m))
          (IntegrableModule.piTensorF W (fun m => lam m.castSucc) (fun m => hlam m.castSucc) i x)
          (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
            (-W.torusDatum.root i) • y) +
        PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m)) x
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
            i • y) := by
  rw [IntegrableModule.piTensorF_eq, IntegrableModule.piTensorF_eq,
    IntegrableModule.uq_F_smul_eq_opF, IntegrableModule.uq_K_neg_root_smul_eq_opKInv]
  exact piTensorF_snocTensor C (fun m => IntegrableModule.labels W (lam m)) i x y

/-- Value. On two factors, `F_i (v ⊗ v') = q_i ^ (-⟨h_i, λ₂⟩) • F_i v ⊗ v' + v ⊗ F_i v'` for
the highest weight vectors `v` of `V(λ₁)` and `v'` of `V(λ₂)`: the element `K_i⁻¹` acts on `v'`
by `q ^ (-d_i ⟨h_i, λ₂⟩)`. -/
theorem lattice_piTensorF_highest_two (lam : Fin 2 → P) (hlam : ∀ m, W.IsDominant (lam m))
    (i : I) :
    IntegrableModule.piTensorF W lam hlam i
        (PiTensorProduct.tprod (RatFunc ℚ) fun m => IntegrableModule.vector W (lam m) (hlam m)) =
      (RatFunc.X : RatFunc ℚ) ^ (-((C.d i : ℤ) * W.coroot i (lam 1))) •
          PiTensorProduct.tprod (RatFunc ℚ)
            (Function.update (fun m => IntegrableModule.vector W (lam m) (hlam m)) 0
              (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                W.torusDatum i • IntegrableModule.vector W (lam 0) (hlam 0))) +
        PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update (fun m => IntegrableModule.vector W (lam m) (hlam m)) 1
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              W.torusDatum i • IntegrableModule.vector W (lam 1) (hlam 1))) := by
  rw [IntegrableModule.piTensorF_eq, IntegrableModule.uq_F_smul_eq_opF,
    IntegrableModule.uq_F_smul_eq_opF, zpow_neg,
    ← IntegrableModule.X_pow_labels W (lam 1) (hlam 1) i]
  exact piTensorF_tprod_vector_two C (fun m => IntegrableModule.labels W (lam m)) i

/-- Value. On two factors, `E_i (v ⊗ F_i v') = q_i ^ ⟨h_i, λ₁⟩ [⟨h_i, λ₂⟩] • v ⊗ v'`, with the
quantum integer `[n] = (q_i ^ n - q_i ^ (-n)) / (q_i - q_i⁻¹)`: the element `K_i` acts on the
highest weight vector `v` of the first factor by `q ^ (d_i ⟨h_i, λ₁⟩)`. -/
theorem lattice_piTensorE_lowered_right (lam : Fin 2 → P) (hlam : ∀ m, W.IsDominant (lam m))
    (i : I) :
    IntegrableModule.piTensorE W lam hlam i
        (PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update (fun m => IntegrableModule.vector W (lam m) (hlam m)) 1
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              W.torusDatum i • IntegrableModule.vector W (lam 1) (hlam 1)))) =
      ((RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * W.coroot i (lam 0)) *
        (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
          ((RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * W.coroot i (lam 1)) -
            ((RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * W.coroot i (lam 1)))⁻¹))) •
        PiTensorProduct.tprod (RatFunc ℚ) fun m => IntegrableModule.vector W (lam m) (hlam m) := by
  rw [IntegrableModule.piTensorE_eq, IntegrableModule.uq_F_smul_eq_opF,
    ← IntegrableModule.X_pow_labels W (lam 0) (hlam 0) i,
    ← IntegrableModule.X_pow_labels W (lam 1) (hlam 1) i]
  exact piTensorE_tprod_update_one C (fun m => IntegrableModule.labels W (lam m)) i

/-- Property. `E_i` kills the tensor product of the highest weight vectors. -/
theorem lattice_piTensorE_highest {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))
    (i : I) :
    IntegrableModule.piTensorE W lam hlam i
      (PiTensorProduct.tprod (RatFunc ℚ) fun m => IntegrableModule.vector W (lam m) (hlam m)) =
      0 := by
  rw [IntegrableModule.piTensorE_eq]
  exact piTensorE_tprod_vector C (fun m => IntegrableModule.labels W (lam m)) i

/-- Property. On the tensor product, `E_i` and `F_j` commute for `j ≠ i`. -/
theorem lattice_piTensorE_piTensorF_comm {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) {i j : I} (h : j ≠ i) :
    IntegrableModule.piTensorE W lam hlam i * IntegrableModule.piTensorF W lam hlam j =
      IntegrableModule.piTensorF W lam hlam j * IntegrableModule.piTensorE W lam hlam i := by
  rw [IntegrableModule.piTensorE_eq, IntegrableModule.piTensorF_eq]
  exact piTensorE_mul_piTensorF_of_ne C (fun m => IntegrableModule.labels W (lam m)) h

/-- Property. The relation of the quantum group: on the tensor product the commutator of `E_i`
and `F_i` is `(K_i ⊗ ⋯ ⊗ K_i - K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹) / (q_i - q_i⁻¹)`, with `K_i = q ^ (d_i h_i)`
acting on each factor. -/
theorem lattice_piTensorE_piTensorF_commutator {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (i : I) :
    IntegrableModule.piTensorE W lam hlam i * IntegrableModule.piTensorF W lam hlam i -
        IntegrableModule.piTensorF W lam hlam i * IntegrableModule.piTensorE W lam hlam i =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
        (PiTensorProduct.map (fun m =>
            Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
              (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                W.torusDatum (W.torusDatum.root i))) -
          PiTensorProduct.map (fun m =>
            Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
              (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                W.torusDatum (-W.torusDatum.root i)))) := by
  have hK : (PiTensorProduct.map fun m =>
      Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
        (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          W.torusDatum (W.torusDatum.root i))) =
      PiTensorProduct.map fun m => opK C (IntegrableModule.labels W (lam m)) i :=
    congrArg PiTensorProduct.map (funext fun m =>
      IntegrableModule.lsmul_uq_K_root W (lam m) (hlam m) i)
  have hKInv : (PiTensorProduct.map fun m =>
      Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
        (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          W.torusDatum (-W.torusDatum.root i))) =
      PiTensorProduct.map fun m => opKInv C (IntegrableModule.labels W (lam m)) i :=
    congrArg PiTensorProduct.map (funext fun m =>
      IntegrableModule.lsmul_uq_K_neg_root W (lam m) (hlam m) i)
  rw [hK, hKInv, IntegrableModule.piTensorE_eq, IntegrableModule.piTensorF_eq]
  exact piTensorE_mul_piTensorF_sub C (fun m => IntegrableModule.labels W (lam m)) i

/-- Example. A pure tensor of vectors of Lusztig's integral forms of the factors lies in the
integral form of the tensor product; so does the tensor product of the highest weight vectors. -/
theorem lattice_tprod_mem_piTensorIntegralForm_and_highest_mem {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) :
    (∀ y : ∀ m, IntegrableModule W (lam m) (hlam m),
      (∀ m, y m ∈ IntegrableModule.integralForm W (lam m) (hlam m)) →
      PiTensorProduct.tprod (RatFunc ℚ) y ∈ IntegrableModule.piTensorIntegralForm W lam hlam) ∧
    (PiTensorProduct.tprod (RatFunc ℚ) fun m => IntegrableModule.vector W (lam m) (hlam m)) ∈
      IntegrableModule.piTensorIntegralForm W lam hlam :=
  ⟨fun y hy => Submodule.subset_span ⟨y, hy, rfl⟩,
    tprod_vector_mem_piTensorIntegralForm C fun m => IntegrableModule.labels W (lam m)⟩

/-- Property. A multiple `a • (v ⊗ ⋯ ⊗ v)` of the tensor product of the highest weight vectors
lies in the integral form exactly when `a` is a Laurent polynomial with integer coefficients. -/
theorem lattice_smul_highest_mem_piTensorIntegralForm_iff {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (a : RatFunc ℚ) :
    a • (PiTensorProduct.tprod (RatFunc ℚ) fun m => IntegrableModule.vector W (lam m) (hlam m)) ∈
      IntegrableModule.piTensorIntegralForm W lam hlam ↔ a ∈ laurentSubalgebra ℤ ℚ :=
  smul_tprod_vector_mem_piTensorIntegralForm_iff C (fun m => IntegrableModule.labels W (lam m)) a

/-- Non-example. The vector `(1/2) • (v ⊗ ⋯ ⊗ v)` is not in the integral form. -/
theorem lattice_half_highest_not_mem_piTensorIntegralForm {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) :
    (2 : RatFunc ℚ)⁻¹ •
        (PiTensorProduct.tprod (RatFunc ℚ) fun m => IntegrableModule.vector W (lam m) (hlam m)) ∉
      IntegrableModule.piTensorIntegralForm W lam hlam := fun h =>
  inv_two_notMem_laurentSubalgebra_int
    ((lattice_smul_highest_mem_piTensorIntegralForm_iff W lam hlam _).1 h)

/-- Property. The integral form is a form of the tensor product: it spans the tensor product
over `ℚ(q)`. -/
theorem lattice_span_piTensorIntegralForm_eq_top {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) :
    Submodule.span (RatFunc ℚ)
      (IntegrableModule.piTensorIntegralForm W lam hlam :
        Set (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m))) = ⊤ :=
  span_piTensorIntegralForm C fun m => IntegrableModule.labels W (lam m)

/-- Value. Without factors, the integral form of the trivial module `ℚ(q)` is `ℤ[q, q⁻¹]`. -/
theorem lattice_mem_piTensorIntegralForm_zero_iff (lam : Fin 0 → P)
    (hlam : ∀ m, W.IsDominant (lam m))
    (x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :
    x ∈ IntegrableModule.piTensorIntegralForm W lam hlam ↔
      PiTensorProduct.isEmptyEquiv (Fin 0) x ∈ laurentSubalgebra ℤ ℚ :=
  mem_piTensorIntegralForm_zero C (fun m => IntegrableModule.labels W (lam m)) x

/-- Value. For one factor, the integral form is Lusztig's integral form of `V(λ)`. -/
theorem lattice_mem_piTensorIntegralForm_one_iff (lam : Fin 1 → P)
    (hlam : ∀ m, W.IsDominant (lam m))
    (x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :
    x ∈ IntegrableModule.piTensorIntegralForm W lam hlam ↔
      PiTensorProduct.subsingletonEquiv (0 : Fin 1) x ∈
        IntegrableModule.integralForm W (lam 0) (hlam 0) :=
  mem_piTensorIntegralForm_one C (fun m => IntegrableModule.labels W (lam m)) x

/-- Property. The integral form of the tensor product is stable under `E_i` and under `F_i`. -/
theorem lattice_piTensorE_mem_and_piTensorF_mem {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (i : I)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)}
    (hx : x ∈ IntegrableModule.piTensorIntegralForm W lam hlam) :
    IntegrableModule.piTensorE W lam hlam i x ∈ IntegrableModule.piTensorIntegralForm W lam hlam ∧
      IntegrableModule.piTensorF W lam hlam i x ∈
        IntegrableModule.piTensorIntegralForm W lam hlam := by
  rw [IntegrableModule.piTensorE_eq, IntegrableModule.piTensorF_eq]
  exact ⟨piTensorE_mem_piTensorIntegralForm C _ i hx, piTensorF_mem_piTensorIntegralForm C _ i hx⟩

/-- Property. The integral form of the tensor product is stable under the divided powers
`F_i^(n) = F_i^n / [n]_{q_i}!` of the operators `F_i`. -/
theorem lattice_dividedPower_piTensorF_mem {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (i : I) (n : ℕ)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)}
    (hx : x ∈ IntegrableModule.piTensorIntegralForm W lam hlam) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (IntegrableModule.piTensorF W lam hlam i) n x ∈
      IntegrableModule.piTensorIntegralForm W lam hlam := by
  rw [IntegrableModule.piTensorF_eq]
  exact dividedPower_piTensorF_mem_piTensorIntegralForm C _ i n hx

/-- The operators and the integral form depend on the weights only through the numbers
`⟨h_i, λ_m⟩`: they are the operators `IntegrableModule.Carrier.piTensorE`,
`IntegrableModule.Carrier.piTensorF`, formed with the quantum group of the root lattice datum, and
the submodule `IntegrableModule.Carrier.piTensorIntegralForm` of the tensor product of the spaces
of the factors, to which the tests of the first part of this file apply. -/
theorem lattice_piTensorE_eq_and_piTensorF_eq_and_piTensorIntegralForm_eq {l : ℕ}
    (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m)) (i : I) :
    IntegrableModule.piTensorE W lam hlam i =
        IntegrableModule.Carrier.piTensorE C (fun m i => (W.coroot i (lam m)).toNat) i ∧
      IntegrableModule.piTensorF W lam hlam i =
        IntegrableModule.Carrier.piTensorF C (fun m i => (W.coroot i (lam m)).toNat) i ∧
      IntegrableModule.piTensorIntegralForm W lam hlam =
        IntegrableModule.Carrier.piTensorIntegralForm C fun m i => (W.coroot i (lam m)).toNat :=
  ⟨IntegrableModule.piTensorE_eq W lam hlam i, IntegrableModule.piTensorF_eq W lam hlam i, rfl⟩

end Lattice

/-- Example. For `𝔰𝔩₂` with its weight lattice `ℤ` and `V(1) ⊗ V(1)`, with `v` the highest weight
vector of `V(1)`: `F (v ⊗ v) = q⁻¹ • F v ⊗ v + v ⊗ F v`. -/
theorem lattice_sl2_piTensorF_highest
    (hlam : ∀ _ : Fin 2, WeightLattice.sl2.IsDominant (1 : ℤ)) :
    IntegrableModule.piTensorF WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ)) hlam 0
        (PiTensorProduct.tprod (RatFunc ℚ)
          fun m : Fin 2 => IntegrableModule.vector WeightLattice.sl2 1 (hlam m)) =
      (RatFunc.X : RatFunc ℚ)⁻¹ •
          PiTensorProduct.tprod (RatFunc ℚ)
            (Function.update
              (fun m : Fin 2 => IntegrableModule.vector WeightLattice.sl2 1 (hlam m)) 0
              (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                WeightLattice.sl2.torusDatum 0 •
                  IntegrableModule.vector WeightLattice.sl2 1 (hlam 0))) +
        PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update
            (fun m : Fin 2 => IntegrableModule.vector WeightLattice.sl2 1 (hlam m)) 1
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              WeightLattice.sl2.torusDatum 0 •
                IntegrableModule.vector WeightLattice.sl2 1 (hlam 1))) := by
  have h := lattice_piTensorF_highest_two WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ)) hlam 0
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have hc : WeightLattice.sl2.coroot 0 (1 : ℤ) = 1 := rfl
  rw [hd, hc, Nat.cast_one, mul_one, zpow_neg, zpow_one] at h
  exact h

end QuantumGroup.IntegrableTensorTest
