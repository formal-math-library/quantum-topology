import Canon.QuantumGroup.DualConvolution
import Canon.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.Sl2WeylRep
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.GenericParameter
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.MatrixAlgebra

/-!
# Tests for the convolution product on the dual of the quantum group

The product `Uq.dualConvolution` is tested.

* The formula of the source: if `Δ u = ∑ x_i ⊗ y_i` then `(f g)(u) = ∑ f(x_i) g(y_i)`; the
  values on the unit and on the generators, `(f g)(K_λ) = f(K_λ) g(K_λ)`,
  `(f g)(E_i) = f(E_i) g(1) + f(K_{α_i}) g(E_i)`, `(f g)(F_i) = f(F_i) g(K_{-α_i}) + f(1) g(F_i)`.
* It makes the dual an algebra: the product is bilinear and associative, and the counit is a
  two-sided unit.
* It is the convolution product of Mathlib on linear maps from a coalgebra to an algebra, for
  the coalgebra `Uq.bialgebraCop` and the algebra `k`; and it is the convolution product for the
  coalgebra structure of the instance `Uq.hopfAlgebra` with the two factors exchanged.
* Matrix coefficients: the product of a matrix coefficient of a representation `ρ` and one of a
  representation `σ` is the matrix coefficient of the tensor product representation, formed with
  the comultiplication.
* The example of quantum `𝔰𝔩₂`, also over `ℚ(q)`: for the matrix coefficients `a = x₀₀` and
  `b = x₀₁` of the two-dimensional representation, `(a b)(E) = q` and `(b a)(E) = 1`, so the
  product is not commutative; and `(a b)(E)` is not the product `a(E) b(E) = 0` of the values.
-/

namespace QuantumGroup.UqDualConvolutionSanity

open scoped TensorProduct

open Uq

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- The formula of the source in Sweedler form: if `Δ u = ∑ x_i ⊗ y_i` then
`(f g)(u) = ∑ f(x_i) g(y_i)`. -/
theorem dualConvolution_apply_of_comul_eq {ι : Type*} (s : Finset ι) (x y : ι → Uq k q R)
    (u : Uq k q R) (h : (bialgebraCop k q R).comul u = ∑ i ∈ s, x i ⊗ₜ[k] y i)
    (f g : Module.Dual k (Uq k q R)) :
    dualConvolution k q R f g u = ∑ i ∈ s, f (x i) * g (y i) := by
  simp [dualConvolution, h]

/-- `(f g)(K_λ) = f(K_λ) g(K_λ)`. -/
theorem dualConvolution_apply_K (f g : Module.Dual k (Uq k q R)) (μ : Λ) :
    dualConvolution k q R f g (K k q R μ) = f (K k q R μ) * g (K k q R μ) := by
  change LinearMap.mul' k k (TensorProduct.map f g (Uq.comulOp k q R (K k q R μ))) = _
  rw [Uq.comulOp_K, TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- `(f g)(E_i) = f(E_i) g(1) + f(K_{α_i}) g(E_i)`. -/
theorem dualConvolution_apply_E (f g : Module.Dual k (Uq k q R)) (i : I) :
    dualConvolution k q R f g (E k q R i) =
      f (E k q R i) * g 1 + f (K k q R (R.root i)) * g (E k q R i) := by
  change LinearMap.mul' k k (TensorProduct.map f g (Uq.comulOp k q R (E k q R i))) = _
  rw [Uq.comulOp_E, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
    LinearMap.mul'_apply, LinearMap.mul'_apply]

/-- `(f g)(F_i) = f(F_i) g(K_{-α_i}) + f(1) g(F_i)`. -/
theorem dualConvolution_apply_F (f g : Module.Dual k (Uq k q R)) (i : I) :
    dualConvolution k q R f g (F k q R i) =
      f (F k q R i) * g (K k q R (-R.root i)) + f 1 * g (F k q R i) := by
  change LinearMap.mul' k k (TensorProduct.map f g (Uq.comulOp k q R (F k q R i))) = _
  rw [Uq.comulOp_F, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
    LinearMap.mul'_apply, LinearMap.mul'_apply]

/-- `(f g)(1) = f(1) g(1)`. -/
theorem dualConvolution_apply_one (f g : Module.Dual k (Uq k q R)) :
    dualConvolution k q R f g 1 = f 1 * g 1 := by
  change LinearMap.mul' k k (TensorProduct.map f g (Uq.comulOp k q R 1)) = _
  rw [map_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- The product is the convolution product of Mathlib on linear maps from the coalgebra
`Uq.bialgebraCop` to the algebra `k`. -/
theorem dualConvolution_eq_convMul (f g : Module.Dual k (Uq k q R)) :
    letI := bialgebraCop k q R
    dualConvolution k q R f g = (WithConv.toConv f * WithConv.toConv g).ofConv :=
  rfl

/-- For the comultiplication of the instance `Uq.hopfAlgebra` of the library, the product is the
convolution product with the two factors exchanged: `(f g)(u) = (g ⊗ f)(Δ' u)`. -/
theorem dualConvolution_eq_comul_hopfAlgebra (f g : Module.Dual k (Uq k q R)) (u : Uq k q R) :
    dualConvolution k q R f g u =
      LinearMap.mul' k k (TensorProduct.map g f ((hopfAlgebra k q R).comul u)) := by
  change LinearMap.mul' k k (TensorProduct.map f g (Uq.comulOp k q R u)) =
    LinearMap.mul' k k (TensorProduct.map g f (Uq.comul k q R u))
  rw [Uq.comulOp_eq]
  change LinearMap.mul' k k (TensorProduct.map f g (TensorProduct.comm k _ _ (Uq.comul k q R u))) = _
  induction Uq.comul k q R u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The product is associative. -/
theorem dualConvolution_assoc (f g h : Module.Dual k (Uq k q R)) :
    dualConvolution k q R (dualConvolution k q R f g) h =
      dualConvolution k q R f (dualConvolution k q R g h) := by
  let := bialgebraCop k q R
  exact congrArg WithConv.ofConv
    (mul_assoc (WithConv.toConv f) (WithConv.toConv g) (WithConv.toConv h))

/-- The counit is a left unit for the product. -/
theorem counit_dualConvolution (f : Module.Dual k (Uq k q R)) :
    dualConvolution k q R (bialgebraCop k q R).counit f = f := by
  let := bialgebraCop k q R
  exact congrArg WithConv.ofConv (one_mul (WithConv.toConv f))

/-- The counit is a right unit for the product. -/
theorem dualConvolution_counit (f : Module.Dual k (Uq k q R)) :
    dualConvolution k q R f (bialgebraCop k q R).counit = f := by
  let := bialgebraCop k q R
  exact congrArg WithConv.ofConv (mul_one (WithConv.toConv f))

/-- The product is linear in the first factor. -/
theorem dualConvolution_add_smul_left (c : k) (f f' g : Module.Dual k (Uq k q R)) :
    dualConvolution k q R (c • f + f') g =
      c • dualConvolution k q R f g + dualConvolution k q R f' g := by
  simp [dualConvolution, TensorProduct.map_add_left, TensorProduct.map_smul_left,
    LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul]

/-- The product is linear in the second factor. -/
theorem dualConvolution_add_smul_right (c : k) (f g g' : Module.Dual k (Uq k q R)) :
    dualConvolution k q R f (c • g + g') =
      c • dualConvolution k q R f g + dualConvolution k q R f g' := by
  simp [dualConvolution, TensorProduct.map_add_right, TensorProduct.map_smul_right,
    LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul]

/-- The matrix coefficient `u ↦ ρ(u)_{ab}` of a matrix representation `ρ` of `U_q(𝔤)`. -/
noncomputable def coeff {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Uq k q R →ₐ[k] Matrix n n k) (a b : n) : Module.Dual k (Uq k q R) :=
  Matrix.entryLinearMap k k a b ∘ₗ ρ.toLinearMap

/-- The product of two matrix coefficients is a matrix coefficient of the tensor product of the
two representations, formed with the comultiplication:
`(ρ_{ab} σ_{cd})(u) = ((ρ ⊗ σ)(Δ u))_{(a,c),(b,d)}`. -/
theorem dualConvolution_coeff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (ρ : Uq k q R →ₐ[k] Matrix m m k) (σ : Uq k q R →ₐ[k] Matrix n n k)
    (a b : m) (c d : n) (u : Uq k q R) :
    dualConvolution k q R (coeff ρ a b) (coeff σ c d) u =
      kroneckerLinearEquiv m m n n k
        (TensorProduct.map ρ.toLinearMap σ.toLinearMap ((bialgebraCop k q R).comul u))
        (a, c) (b, d) := by
  change LinearMap.mul' k k (TensorProduct.map (coeff ρ a b) (coeff σ c d)
    ((bialgebraCop k q R).comul u)) = _
  induction (bialgebraCop k q R).comul u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [coeff, Matrix.kroneckerMap_apply]
  | add x y hx hy => simp only [map_add, hx, hy, Matrix.add_apply]

end General

section RankOne

variable {I : Type*} [Unique I] {k : Type*} [Field k] (q : kˣ) {C : CartanDatum I}
variable (hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0)

/-- In quantum `𝔰𝔩₂`, for the matrix coefficients `a = x₀₀` and `b = x₀₁` of the two-dimensional
representation: `(a b)(E) = q_i` and `(b a)(E) = 1`, whereas `a(E) b(E) = 0`. -/
theorem dualConvolution_coeff_apply_E :
    dualConvolution k q (RootDatum.rootLattice C) (coeff (Sl2Weyl.rootLatticeRep q 1 hv) 0 0)
        (coeff (Sl2Weyl.rootLatticeRep q 1 hv) 0 1) (E k q (RootDatum.rootLattice C) default) =
      ((q ^ C.d default : kˣ) : k) ∧
    dualConvolution k q (RootDatum.rootLattice C) (coeff (Sl2Weyl.rootLatticeRep q 1 hv) 0 1)
        (coeff (Sl2Weyl.rootLatticeRep q 1 hv) 0 0) (E k q (RootDatum.rootLattice C) default) =
      1 ∧
    coeff (Sl2Weyl.rootLatticeRep q 1 hv) 0 0 (E k q (RootDatum.rootLattice C) default) *
        coeff (Sl2Weyl.rootLatticeRep q 1 hv) 0 1 (E k q (RootDatum.rootLattice C) default) =
      0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dualConvolution_apply_E]
    simp [coeff, Sl2Weyl.E_apply, Sl2Weyl.K]
  · rw [dualConvolution_apply_E]
    simp [coeff, Sl2Weyl.E_apply, Sl2Weyl.K]
  · simp [coeff, Sl2Weyl.E_apply]

include hv in
/-- The convolution product on the dual of quantum `𝔰𝔩₂` is not commutative. -/
theorem dualConvolution_not_comm :
    ¬ ∀ f g : Module.Dual k (Uq k q (RootDatum.rootLattice C)),
      dualConvolution k q (RootDatum.rootLattice C) f g =
        dualConvolution k q (RootDatum.rootLattice C) g f := by
  intro h
  have h1 := DFunLike.congr_fun (h (coeff (Sl2Weyl.rootLatticeRep q 1 hv) 0 0)
    (coeff (Sl2Weyl.rootLatticeRep q 1 hv) 0 1)) (E k q (RootDatum.rootLattice C) default)
  rw [(dualConvolution_coeff_apply_E q hv).1, (dualConvolution_coeff_apply_E q hv).2.1] at h1
  apply hv
  rw [h1, Units.val_inv_eq_inv_val, h1]
  simp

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

/-- The setting of the source: on the dual of `U_q(𝔰𝔩₂)` over `ℚ(q)`, the matrix coefficients
`a = x₀₀` and `b = x₀₁` of the two-dimensional representation have `(a b)(E) = q` and
`(b a)(E) = 1`. -/
theorem dualConvolution_coeff_apply_E_ratFunc :
    dualConvolution (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1))
        (coeff (Sl2Weyl.rootLatticeRep qX 1 qX_sub_inv_ne_zero) 0 0)
        (coeff (Sl2Weyl.rootLatticeRep qX 1 qX_sub_inv_ne_zero) 0 1)
        (E (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1)) 0) = RatFunc.X ∧
    dualConvolution (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1))
        (coeff (Sl2Weyl.rootLatticeRep qX 1 qX_sub_inv_ne_zero) 0 1)
        (coeff (Sl2Weyl.rootLatticeRep qX 1 qX_sub_inv_ne_zero) 0 0)
        (E (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1)) 0) = 1 := by
  have h := dualConvolution_coeff_apply_E qX qX_sub_inv_ne_zero
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  rw [hd, pow_one] at h
  exact ⟨h.1, h.2.1⟩

/-- The setting of the source: the convolution product on the dual of `U_q(𝔰𝔩₂)` over `ℚ(q)` is
not commutative. -/
theorem dualConvolution_not_comm_ratFunc :
    ¬ ∀ f g : Module.Dual (RatFunc ℚ)
        (Uq (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1))),
      dualConvolution (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1)) f g =
        dualConvolution (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1)) g f :=
  dualConvolution_not_comm qX qX_sub_inv_ne_zero

end Generic

end QuantumGroup.UqDualConvolutionSanity
