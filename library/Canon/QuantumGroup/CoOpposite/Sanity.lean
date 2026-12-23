import Canon.QuantumGroup.CoOpposite
import Canon.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.Sl2WeylRep
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.GenericParameter
import Mathlib.RingTheory.MatrixAlgebra

/-!
# Tests for the comultiplication and counit of Berenstein–Zelevinsky

The structure `Uq.bialgebraCop` is tested.

* Values, for every lattice datum: the comultiplication and the counit have the values of
  Berenstein–Zelevinsky on the generators, and they are the only algebra maps that do; the
  comultiplication of `E_i²` and of `E_i K_μ` is computed; the counit is a left and a right unit
  on `E_i` and `F_i`; there is an antipode, with the values `S E_i = -K_{-α_i} E_i`,
  `S F_i = -F_i K_{α_i}`, `S K_λ = K_{-λ}` that Berenstein–Zelevinsky record.
* The relation to the instance of the library: the comultiplication is that of
  `Uq.hopfAlgebra` followed by the exchange of the two tensor factors, and the counit is the same.
* The example of quantum `𝔰𝔩₂`: in the tensor square of the two-dimensional representation,
  formed with this comultiplication, the vector `e_0 ⊗ e_1 - q e_1 ⊗ e_0` spans a copy of the
  trivial representation, whereas `e_0 ⊗ e_1 - q⁻¹ e_1 ⊗ e_0`, which does so for the
  comultiplication of `Uq.hopfAlgebra`, is not killed by `E`; the comultiplication is not
  cocommutative, so that it differs from that of `Uq.hopfAlgebra`.
* The setting of the source: the same over `ℚ(q)`, with `q` the indeterminate.
-/

namespace QuantumGroup.UqCopSanity

open scoped TensorProduct

open Uq

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- `Δ E_i = E_i ⊗ 1 + K_{α_i} ⊗ E_i`. -/
theorem comul_E (i : I) :
    (bialgebraCop k q R).comul (E k q R i) =
      E k q R i ⊗ₜ[k] 1 + K k q R (R.root i) ⊗ₜ[k] E k q R i :=
  Uq.comulOp_E i

/-- `Δ F_i = F_i ⊗ K_{-α_i} + 1 ⊗ F_i`. -/
theorem comul_F (i : I) :
    (bialgebraCop k q R).comul (F k q R i) =
      F k q R i ⊗ₜ[k] K k q R (-R.root i) + 1 ⊗ₜ[k] F k q R i :=
  Uq.comulOp_F i

/-- `Δ K_λ = K_λ ⊗ K_λ`. -/
theorem comul_K (μ : Λ) :
    (bialgebraCop k q R).comul (K k q R μ) = K k q R μ ⊗ₜ[k] K k q R μ :=
  Uq.comulOp_K μ

/-- `ε E_i = 0`. -/
theorem counit_E (i : I) : (bialgebraCop k q R).counit (E k q R i) = 0 :=
  Uq.counit_E i

/-- `ε F_i = 0`. -/
theorem counit_F (i : I) : (bialgebraCop k q R).counit (F k q R i) = 0 :=
  Uq.counit_F i

/-- `ε K_λ = 1`. -/
theorem counit_K (μ : Λ) : (bialgebraCop k q R).counit (K k q R μ) = 1 :=
  Uq.counit_K μ

/-- The comultiplication is multiplicative and unital: it is a map of unital algebras. -/
theorem comul_mul_one (x y : Uq k q R) :
    (bialgebraCop k q R).comul (x * y) =
        (bialgebraCop k q R).comul x * (bialgebraCop k q R).comul y ∧
      (bialgebraCop k q R).comul (1 : Uq k q R) = 1 :=
  ⟨map_mul (Uq.comulOp k q R) x y, map_one (Uq.comulOp k q R)⟩

/-- The counit is multiplicative and unital: it is a map of unital algebras. -/
theorem counit_mul_one (x y : Uq k q R) :
    (bialgebraCop k q R).counit (x * y) =
        (bialgebraCop k q R).counit x * (bialgebraCop k q R).counit y ∧
      (bialgebraCop k q R).counit (1 : Uq k q R) = 1 :=
  ⟨map_mul (Uq.counit k q R) x y, map_one (Uq.counit k q R)⟩

/-- Uniqueness of the comultiplication: an algebra map `U → U ⊗ U` with the values of
Berenstein–Zelevinsky on the generators is the comultiplication of `Uq.bialgebraCop`. -/
theorem comul_unique (φ : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R)
    (hE : ∀ i, φ (E k q R i) = E k q R i ⊗ₜ[k] 1 + K k q R (R.root i) ⊗ₜ[k] E k q R i)
    (hF : ∀ i, φ (F k q R i) = F k q R i ⊗ₜ[k] K k q R (-R.root i) + 1 ⊗ₜ[k] F k q R i)
    (hK : ∀ μ, φ (K k q R μ) = K k q R μ ⊗ₜ[k] K k q R μ) (x : Uq k q R) :
    φ x = (bialgebraCop k q R).comul x := by
  have h : φ = Uq.comulOp k q R :=
    hom_ext (fun i => (hE i).trans (Uq.comulOp_E i).symm)
      (fun i => (hF i).trans (Uq.comulOp_F i).symm) (fun μ => (hK μ).trans (Uq.comulOp_K μ).symm)
  rw [h]
  rfl

/-- Uniqueness of the counit: an algebra map `U → k` that kills the `E_i` and the `F_i` and
takes the value `1` on the `K_λ` is the counit of `Uq.bialgebraCop`. -/
theorem counit_unique (χ : Uq k q R →ₐ[k] k) (hE : ∀ i, χ (E k q R i) = 0)
    (hF : ∀ i, χ (F k q R i) = 0) (hK : ∀ μ, χ (K k q R μ) = 1) (x : Uq k q R) :
    χ x = (bialgebraCop k q R).counit x := by
  have h : χ = Uq.counit k q R :=
    hom_ext (fun i => (hE i).trans (Uq.counit_E i).symm)
      (fun i => (hF i).trans (Uq.counit_F i).symm) (fun μ => (hK μ).trans (Uq.counit_K μ).symm)
  rw [h]
  rfl

/-- The comultiplication of `E_i K_μ`:
`Δ (E_i K_μ) = E_i K_μ ⊗ K_μ + K_{α_i + μ} ⊗ E_i K_μ`. -/
theorem comul_E_mul_K (i : I) (μ : Λ) :
    (bialgebraCop k q R).comul (E k q R i * K k q R μ) =
      (E k q R i * K k q R μ) ⊗ₜ[k] K k q R μ +
        K k q R (R.root i + μ) ⊗ₜ[k] (E k q R i * K k q R μ) := by
  change Uq.comulOp k q R _ = _
  rw [map_mul, Uq.comulOp_E, Uq.comulOp_K, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, K_mul_K, one_mul]

/-- The comultiplication of `E_i²`:
`Δ (E_i²) = E_i² ⊗ 1 + (1 + q_i²) E_i K_{α_i} ⊗ E_i + K_{2 α_i} ⊗ E_i²`. -/
theorem comul_E_sq (i : I) :
    (bialgebraCop k q R).comul (E k q R i ^ 2) =
      (E k q R i ^ 2) ⊗ₜ[k] (1 : Uq k q R) +
        (1 + ((q ^ (2 * (C.d i : ℤ)) : kˣ) : k)) •
          ((E k q R i * K k q R (R.root i)) ⊗ₜ[k] E k q R i) +
        K k q R (R.root i + R.root i) ⊗ₜ[k] (E k q R i ^ 2) := by
  change Uq.comulOp k q R _ = _
  rw [map_pow, Uq.comulOp_E, pow_two, pow_two, add_mul, mul_add, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_K, K_mul_E,
    pairing_root_self, mul_one, mul_one, one_mul, TensorProduct.smul_tmul', add_smul, one_smul,
    TensorProduct.add_tmul]
  abel

/-- The counit is a left unit on the generators `E_i` and `F_i`:
`(ε ⊗ id) (Δ E_i) = 1 ⊗ E_i` and `(ε ⊗ id) (Δ F_i) = 1 ⊗ F_i`. -/
theorem counit_rTensor_comul_E_F (i : I) :
    ((bialgebraCop k q R).counit.rTensor (Uq k q R)) ((bialgebraCop k q R).comul (E k q R i)) =
        (1 : k) ⊗ₜ[k] E k q R i ∧
      ((bialgebraCop k q R).counit.rTensor (Uq k q R)) ((bialgebraCop k q R).comul (F k q R i)) =
        (1 : k) ⊗ₜ[k] F k q R i :=
  ⟨(bialgebraCop k q R).rTensor_counit_comul _, (bialgebraCop k q R).rTensor_counit_comul _⟩

/-- The comultiplication of `Uq.bialgebraCop` is that of the instance `Uq.hopfAlgebra` of the
library followed by the exchange of the two tensor factors. -/
theorem comul_eq_comm_comul (x : Uq k q R) :
    (bialgebraCop k q R).comul x =
      TensorProduct.comm k (Uq k q R) (Uq k q R) ((hopfAlgebra k q R).comul x) :=
  DFunLike.congr_fun (Uq.comulOp_eq (k := k) (q := q) (R := R)) x

/-- The counit of `Uq.bialgebraCop` is that of the instance `Uq.hopfAlgebra` of the library. -/
theorem counit_eq_counit : (bialgebraCop k q R).counit = (hopfAlgebra k q R).counit :=
  (rfl : (bialgebraCop k q R).counit = (Uq.counit k q R).toLinearMap).trans
    (rfl : (Uq.counit k q R).toLinearMap = (hopfAlgebra k q R).counit)

/-- The bialgebra `Uq.bialgebraCop` has an antipode: the linear map `S` that reverses products
and has the values `S E_i = -K_{-α_i} E_i`, `S F_i = -F_i K_{α_i}`, `S K_λ = K_{-λ}` satisfies
`∑ S(a₁) a₂ = ε(a) = ∑ a₁ S(a₂)`. -/
theorem exists_antipode :
    ∃ S : Uq k q R →ₗ[k] Uq k q R,
      (∀ i, S (E k q R i) = -(K k q R (-R.root i) * E k q R i)) ∧
      (∀ i, S (F k q R i) = -(F k q R i * K k q R (R.root i))) ∧
      (∀ μ, S (K k q R μ) = K k q R (-μ)) ∧
      (∀ x y, S (x * y) = S y * S x) ∧
      (∀ a, LinearMap.mul' k (Uq k q R) (S.rTensor _ ((bialgebraCop k q R).comul a)) =
        algebraMap k (Uq k q R) ((bialgebraCop k q R).counit a)) ∧
      ∀ a, LinearMap.mul' k (Uq k q R) (S.lTensor _ ((bialgebraCop k q R).comul a)) =
        algebraMap k (Uq k q R) ((bialgebraCop k q R).counit a) :=
  ⟨Hopf.antiHomLinear (Uq.antipodeOp k q R),
    fun i => congrArg MulOpposite.unop (Uq.antipodeOp_E i),
    fun i => congrArg MulOpposite.unop (Uq.antipodeOp_F i),
    fun μ => congrArg MulOpposite.unop (Uq.antipodeOp_K μ),
    fun x y => congrArg MulOpposite.unop (map_mul (Uq.antipodeOp k q R) x y),
    Uq.antipodeOp_left, Uq.antipodeOp_right⟩

end General

section RankOne

variable {I : Type*} [Unique I] {k : Type*} [Field k] (q : kˣ) {C : CartanDatum I}
variable (hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0)

/-- The action of quantum `𝔰𝔩₂` on the tensor square `V ⊗ V` of its two-dimensional
representation `V`, through the comultiplication of `Uq.bialgebraCop`: the matrix of `x` in the
basis `e_a ⊗ e_b`, where `e_0` is the highest weight vector of `V` and `e_1 = F e_0`. -/
noncomputable def tensorSquare (x : Uq k q (RootDatum.rootLattice C)) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  kroneckerLinearEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2) k
    (TensorProduct.map (Sl2Weyl.rootLatticeRep q 1 hv).toLinearMap
      (Sl2Weyl.rootLatticeRep q 1 hv).toLinearMap
      ((bialgebraCop k q (RootDatum.rootLattice C)).comul x))

/-- The vector `e_0 ⊗ e_1 - c e_1 ⊗ e_0` of `V ⊗ V`. -/
def twisted (c : k) : Fin 2 × Fin 2 → k := fun p =>
  if p = (0, 1) then 1 else if p = (1, 0) then -c else 0

/-- `E` kills the vector `e_0 ⊗ e_1 - q_i e_1 ⊗ e_0` of the tensor square. -/
theorem tensorSquare_E_mulVec_twisted :
    (tensorSquare q hv (E k q (RootDatum.rootLattice C) default)).mulVec
      (twisted ((q ^ C.d default : kˣ) : k)) = 0 := by
  unfold tensorSquare
  change Matrix.mulVec (kroneckerLinearEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2) k
    (TensorProduct.map (Sl2Weyl.rootLatticeRep q 1 hv).toLinearMap
      (Sl2Weyl.rootLatticeRep q 1 hv).toLinearMap (Uq.comulOp k q _ _))) _ = 0
  rw [Uq.comulOp_E, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, map_add,
    kroneckerLinearEquiv_tmul, kroneckerLinearEquiv_tmul]
  simp only [AlgHom.toLinearMap_apply, Sl2Weyl.rootLatticeRep_E, Sl2Weyl.rootLatticeRep_K_root,
    map_one]
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, twisted, Sl2Weyl.E_apply, Sl2Weyl.K,
      Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply]

/-- `F` kills the vector `e_0 ⊗ e_1 - q_i e_1 ⊗ e_0` of the tensor square. -/
theorem tensorSquare_F_mulVec_twisted :
    (tensorSquare q hv (F k q (RootDatum.rootLattice C) default)).mulVec
      (twisted ((q ^ C.d default : kˣ) : k)) = 0 := by
  unfold tensorSquare
  change Matrix.mulVec (kroneckerLinearEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2) k
    (TensorProduct.map (Sl2Weyl.rootLatticeRep q 1 hv).toLinearMap
      (Sl2Weyl.rootLatticeRep q 1 hv).toLinearMap (Uq.comulOp k q _ _))) _ = 0
  rw [Uq.comulOp_F, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, map_add,
    kroneckerLinearEquiv_tmul, kroneckerLinearEquiv_tmul]
  simp only [AlgHom.toLinearMap_apply, Sl2Weyl.rootLatticeRep_F,
    Sl2Weyl.rootLatticeRep_K_neg_root, map_one]
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, twisted, Sl2Weyl.F_apply,
      Sl2Weyl.Kinv, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply]

/-- `K_{α}` fixes the vector `e_0 ⊗ e_1 - q_i e_1 ⊗ e_0` of the tensor square, which therefore
spans a copy of the trivial representation in `V ⊗ V`. -/
theorem tensorSquare_K_mulVec_twisted :
    (tensorSquare q hv (K k q (RootDatum.rootLattice C)
      ((RootDatum.rootLattice C).root default))).mulVec (twisted ((q ^ C.d default : kˣ) : k)) =
      twisted ((q ^ C.d default : kˣ) : k) := by
  unfold tensorSquare
  change Matrix.mulVec (kroneckerLinearEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2) k
    (TensorProduct.map (Sl2Weyl.rootLatticeRep q 1 hv).toLinearMap
      (Sl2Weyl.rootLatticeRep q 1 hv).toLinearMap (Uq.comulOp k q _ _))) _ = _
  rw [Uq.comulOp_K, TensorProduct.map_tmul, kroneckerLinearEquiv_tmul]
  simp only [AlgHom.toLinearMap_apply, Sl2Weyl.rootLatticeRep_K_root]
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, twisted, Sl2Weyl.K,
      Matrix.diagonal_apply]

include hv in
/-- The vector `e_0 ⊗ e_1 - q_i⁻¹ e_1 ⊗ e_0`, which is invariant in the tensor square formed
with the comultiplication of `Uq.hopfAlgebra`, is not killed by `E` in the tensor square formed
with the comultiplication of `Uq.bialgebraCop`. -/
theorem tensorSquare_E_mulVec_twisted_inv_ne :
    (tensorSquare q hv (E k q (RootDatum.rootLattice C) default)).mulVec
      (twisted (((q ^ C.d default)⁻¹ : kˣ) : k)) ≠ 0 := by
  intro h
  have h1 := congrFun h (0, 0)
  unfold tensorSquare at h1
  change Matrix.mulVec (kroneckerLinearEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2) k
    (TensorProduct.map (Sl2Weyl.rootLatticeRep q 1 hv).toLinearMap
      (Sl2Weyl.rootLatticeRep q 1 hv).toLinearMap (Uq.comulOp k q _ _))) _ _ = _ at h1
  rw [Uq.comulOp_E, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, map_add,
    kroneckerLinearEquiv_tmul, kroneckerLinearEquiv_tmul] at h1
  simp only [AlgHom.toLinearMap_apply, Sl2Weyl.rootLatticeRep_E, Sl2Weyl.rootLatticeRep_K_root,
    map_one] at h1
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, twisted, Sl2Weyl.E_apply, Sl2Weyl.K,
    Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply] at h1
  apply hv
  rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  linear_combination h1

include hv in
/-- Quantum `𝔰𝔩₂` is not cocommutative: exchanging the two tensor factors changes `Δ E`, so that
the comultiplication of `Uq.bialgebraCop` differs from that of the instance `Uq.hopfAlgebra`. -/
theorem comul_E_ne_comul_E :
    (bialgebraCop k q (RootDatum.rootLattice C)).comul
        (E k q (RootDatum.rootLattice C) default) ≠
      (hopfAlgebra k q (RootDatum.rootLattice C)).comul
        (E k q (RootDatum.rootLattice C) default) := by
  intro h
  have h1 := congrArg (fun t => kroneckerLinearEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2) k
    (TensorProduct.map (Sl2Weyl.rootLatticeRep q 1 hv).toLinearMap
      (Sl2Weyl.rootLatticeRep q 1 hv).toLinearMap t) (0, 0) (1, 0)) h
  change (kroneckerLinearEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2) k
    (TensorProduct.map (Sl2Weyl.rootLatticeRep q 1 hv).toLinearMap
      (Sl2Weyl.rootLatticeRep q 1 hv).toLinearMap (Uq.comulOp k q _ _))) (0, 0) (1, 0) =
    (kroneckerLinearEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2) k
      (TensorProduct.map (Sl2Weyl.rootLatticeRep q 1 hv).toLinearMap
        (Sl2Weyl.rootLatticeRep q 1 hv).toLinearMap (Uq.comul k q _ _))) (0, 0) (1, 0) at h1
  simp only [Uq.comulOp_E, Uq.comul_E, map_add, TensorProduct.map_tmul,
    kroneckerLinearEquiv_tmul, AlgHom.toLinearMap_apply, Sl2Weyl.rootLatticeRep_E,
    Sl2Weyl.rootLatticeRep_K_root, map_one, Matrix.add_apply] at h1
  simp [Sl2Weyl.E_apply, Sl2Weyl.K] at h1
  exact hv (by simp [Units.val_pow_eq_pow_val, ← h1])

end RankOne

section Generic

/-- The indeterminate `q` of the field `ℚ(q)` of rational functions, as a unit. -/
noncomputable def qX : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- `q - q⁻¹ ≠ 0` in `ℚ(q)`, in type `A₁`. -/
theorem qX_sub_inv_ne_zero :
    ((qX ^ (CartanDatum.typeA 1).d default : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      (((qX ^ (CartanDatum.typeA 1).d default)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠ 0 := by
  have h : (CartanDatum.typeA 1).d default = 1 := rfl
  rw [h, pow_one]
  exact val_sub_val_inv_ne_zero qX fun n hn => ratFuncX_zpow_eq_one n hn

/-- The setting of the source: `U_q(𝔰𝔩₂)` over `ℚ(q)`.  The comultiplication of
Berenstein–Zelevinsky has the value `Δ E = E ⊗ 1 + K_α ⊗ E`, which differs from the value
`E ⊗ K_α + 1 ⊗ E` of the comultiplication of `Uq.hopfAlgebra`. -/
theorem comul_E_ratFunc :
    (bialgebraCop (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1))).comul
        (E (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1)) 0) =
      E (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ⊗ₜ[RatFunc ℚ] 1 +
        K (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1))
            ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0) ⊗ₜ[RatFunc ℚ]
          E (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ∧
    (bialgebraCop (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1))).comul
        (E (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1)) 0) ≠
      E (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ⊗ₜ[RatFunc ℚ]
          K (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1))
            ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0) +
        1 ⊗ₜ[RatFunc ℚ] E (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 :=
  ⟨comul_E 0, fun h =>
    comul_E_ne_comul_E qX qX_sub_inv_ne_zero (h.trans (Uq.comul_E (0 : Fin 1)).symm)⟩

end Generic

end QuantumGroup.UqCopSanity
