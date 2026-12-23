/-
Tests for twisted transfer matrices.
-/
import Canon.Lemmas.SharedLemmasB.AffineTensorList
import Canon.Lemmas.Checks.QuantumAffine.Borel.Nodes
import Canon.Lemmas.Checks.QuantumAffine.Transfer.CartanSeries
import Canon.Lemmas.Checks.QuantumAffine.Transfer.YangBaxter
import Canon.Lemmas.Checks.QuantumAffine.WeightForm
import Canon.Lemmas.FurtherTheory.QuantumAffine.OppositeBorel
import Canon.Lemmas.FurtherTheory.QuantumAffine.TopFactor
import Canon.Lemmas.FurtherTheory.TransferNaturality.Naturality
import Canon.Lemmas.GarsideBaxter.Prefundamental.StableMonomials
import Canon.Lemmas.GarsideBaxter.Transfer.BaxterTop
import Canon.Lemmas.GarsideBaxter.Transfer.CartanFactor
import Canon.Lemmas.GarsideBaxter.Transfer.Evaluation
import Canon.Lemmas.GarsideBaxter.Transfer.GradingTwist
import Canon.Lemmas.GarsideBaxter.Transfer.HighestMonomial
import Canon.Lemmas.GarsideBaxter.Transfer.NodeSystemOfPair
import Canon.Lemmas.GarsideBaxter.Transfer.RMatrixFamily
import Canon.Lemmas.GarsideBaxter.Transfer.TensorSeries
import Canon.Lemmas.GarsideBaxter.Transfer.TensorTrace
import Canon.Lemmas.GarsideBaxter.Transfer.TopComponent
import Canon.Lemmas.GarsideBaxter.Transfer.Trace
import Canon.Lemmas.FurtherNotions.QuasiRMatrix.DualBases
import Canon.Lemmas.FurtherNotions.TransferMatrix.BaxterPolynomial
import Canon.Lemmas.QuantumAffine.Borel.QuasiRMatrix
import Canon.Lemmas.QuantumAffine.Borel.RMatrix
import Canon.Lemmas.QuantumAffine.Borel.RMatrixFamily
import Canon.Lemmas.QuantumAffine.RMatrixFirstComponents
import Canon.Lemmas.QuantumAffine.Transfer.Involution
import Canon.Lemmas.QuantumAffine.WeightSpaceIndep
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalTensorSimple
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExampleModules
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoopSlTwo
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.StatementNotions.QuantumAffine.TransferMatrixValues
import Canon.QuantumGroup.QuantumAffineBorelClasses.Sanity
import Canon.QuantumGroup.QuantumAffineQCharacter.Sanity
import Canon.QuantumGroup.QuantumAffineTransferMatrix
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Tests for twisted transfer matrices

* The pairing is symmetric and extends the form of the root lattice: `(α_i, α_j) = d_i C_ij`,
  `(α_i, ω_j) = d_i δ_ij`, so `(ω, ω) = 1/2` for `sl(2)`, and it is the only invariant form with
  these `(α_i, α_i)`; the quantum Cartan matrix is the Cartan matrix at `1`, has `q_i + q_i⁻¹` on
  the diagonal and is symmetrised by the `[d_i]_q`; `f = exp` of the printed series is
  multiplicative in the monomial, `A_{j,b}⁻¹` gives `(1 - z/b)^{δ_ij}`, and `f_i` is the eigenvalue
  of the `T_i` of the source on a highest vector.
* Without a highest root there is no node-zero pair.  `τ_a` multiplies `e_0` by `a` and `f_0` by
  `a⁻¹`, and Chari's involution sends `e_0` into `ℂ^* f_0`.
* The transfer matrix of a finite-dimensional module is a finite sum, that of a module with
  weights in `±Q^+` has no further coefficients, and neither depends on a choice.
* In finite type every path carries a node-zero pair of weight `∓θ`, unique up to `(c, c⁻¹)`; the
  R-matrix family exists, is the same for all pairs, is the quasi-R-matrix of the transfer matrices
  and has `-(q_o - q_o⁻¹) e_o ⊗ f_o` in the degree of every simple root of the affine diagram; `A₂`
  has such a pair.  With every pair the algebra has the Drinfeld–Jimbo presentation.
* The constant term of the trace is the dimension of the weight space times `q^{-t}`, only the
  degrees `mδ` have a trace, and a twist by `τ_a` multiplies the coefficient of `z^m` by `a^m`; a
  tensor product of simple modules has one highest weight and monomial, on a line.
* The quasi-R-matrix is unique, intertwines the coproducts of all the `e_o` and `f_o` and is the sum
  over dual bases for the pairing of the two Borel algebras.
* The universal R-matrix exists and is unique: `q^{-(λ,ν)}` in degree `0`, with the Cartan part also
  in the degree of a simple root; `Θ` alone and `0` are none; on a one-dimensional module it is
  the coefficient of the transfer matrix; it satisfies the Yang–Baxter equation.
* For `sl(2)` at `q = 2`: Beck's pair is a node-zero pair and a multiple of one factor is not; every
  R-matrix family starts with `Θ_0 = 1`, `Θ_α = -(q - q⁻¹) e ⊗ f`, and the trivial and zero ones
  are none.
* On the evaluation module the transfer matrix of a one-dimensional module is the trace of
  `Θ_{mδ} q^{-t}`, with the values `u q^{∓1/2}`, and that of the weight `α` is `v k⁻¹`; for every
  `C` that of the line `L(λ̄)` is `u^λ q^{-(λ,·)}`.
* `U_q(b⁻)` is the image of `U_q(b)` under Chari's involution, has the page's Drinfeld generators
  and acts faithfully on the type 1 modules; its completion has the `e^{hω}`, and not the `e_1` of
  `sl(2)`.
* A series over `U_q(b⁻)` may have infinitely many powers of `z`, as the inverse of `1 - X z` has,
  and of the `u_i`, as the delta function has.
* A series over `U_q(b⁻)` has one value at a point of the torus: a fraction of finite sums in `u`
  has the quotient of their values, and a pole has none.  On the modules `W_{N,q^{1-2N}}` of `sl(2)`
  the transfer matrix of `R^+_{1,1}` is `f_1` times Baxter's polynomials.
* The coefficients of the transfer matrix are elements of `U_q(b⁻)` times `q^{-(λ,·)}`; for a
  finite-dimensional module the values at the points of the torus determine it.
* Along a simple root `Θ` is the `q`-exponential of the factorisation of the universal R-matrix.
* The transfer coefficients and matrices add on extensions and multiply on tensor products, come
  from one element of `U_q(b⁻)` for all `W`, and are the trace over `V` of `(K ⊗ 1) R`, at
  `u_i = q^{2 (ω_i, ρ)}` the non-twisted one; at `v = 0` that of `L^+_{i,a}` is `f_i(za)` on a
  highest vector, and at `z = 0` that of the `L^+_a` of `sl(2)` is `∑_n v^n k^n`; for two evaluation
  modules the coefficient of `u z` is `-(a/b) (q - q⁻¹)/(q + q⁻¹)` times the constant one.
* A simple module and a product of two that is not simple are tensor products of simple ones; the
  zero module is not.  These are the products of the nonempty lists of simple modules.  The
  evaluation module at `a` has highest weight `ω` and highest monomial `Y_{a/q}`, and no other pair.
-/

namespace QuantumGroup

namespace QuantumAffineTransferMatrixSanity

open _root_.QuantumGroup.QuantumAffine QuantumAffineBorelClassesSanity RepModule
open FurtherNotions.TransferMatrix
open scoped ModuleCat TensorProduct

section general

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- Property. `(α_i, ω_j) = d_i δ_ij` when the Cartan matrix is invertible. -/
theorem weightPairing_root_fundamental (hdet : C.cartan.det ≠ 0) (i j : I) :
    weightPairing C (fun l => C.cartan l i) (Pi.single j 1) = if i = j then (C.d i : ℚ) else 0 := by
  set A := C.cartan.map (Int.castRingHom ℚ)
  have hA : IsUnit A.det := by
    rw [show A.det = (C.cartan.det : ℚ) from ((Int.castRingHom ℚ).map_det C.cartan).symm]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hdet)
  have key : A⁻¹.mulVec (fun l => (C.cartan l i : ℚ)) = Pi.single i 1 := by
    rw [show (fun l => (C.cartan l i : ℚ)) = A.mulVec (Pi.single i 1) by
      rw [Matrix.mulVec_single_one]; rfl, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA,
      Matrix.one_mulVec]
  rw [weightPairing, key, Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [h, h.symm]

/-- Property. The pairing extends the form of the root lattice: an element with root coordinates
`β` and weight `∑ β_i α_i` pairs with every weight `ν` to `∑ β_i d_i ν(α_i^∨)`. -/
theorem weightPairing_toWeight (hdet : C.cartan.det ≠ 0) (β y : I → ℤ) :
    weightPairing C (C.toWeight β) y = (C.form β y : ℚ) := by
  set A := C.cartan.map (Int.castRingHom ℚ)
  have hA : IsUnit A.det := by
    rw [show A.det = (C.cartan.det : ℚ) from ((Int.castRingHom ℚ).map_det C.cartan).symm]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hdet)
  have hw : (fun l => (C.toWeight β l : ℚ)) = A.mulVec fun l => (β l : ℚ) := funext fun l => by
    simp [A, CartanDatum.toWeight, CartanDatum.simpleRoot, Matrix.mulVec, dotProduct, mul_comm]
  rw [weightPairing, hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
  simp only [CartanDatum.form, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Value. The page's form: `(α_i, α_j) = d_i C_ij`, an integer, and `(α_i, α_i) = 2 d_i`. -/
theorem weightPairing_root_root (hdet : C.cartan.det ≠ 0) (i j : I) :
    weightPairing C (C.toWeight (Pi.single i 1)) (C.toWeight (Pi.single j 1)) =
      (((C.d i : ℤ) * C.cartan i j : ℤ) : ℚ) ∧
    weightPairing C (C.toWeight (Pi.single i 1)) (C.toWeight (Pi.single i 1)) = 2 * C.d i := by
  have key : ∀ j, weightPairing C (C.toWeight (Pi.single i 1)) (C.toWeight (Pi.single j 1)) =
      (((C.d i : ℤ) * C.cartan i j : ℤ) : ℚ) := fun j => by
    rw [weightPairing_toWeight C hdet]
    simp [CartanDatum.form, CartanDatum.toWeight, CartanDatum.simpleRoot, Pi.single_apply,
      Finset.sum_apply, apply_ite (fun f : I → ℤ => f i)]
  refine ⟨key j, ?_⟩
  rw [key i, C.cartan_diag]
  push_cast
  ring

/-- Property. The pairing is additive in both weights. -/
theorem weightPairing_add (y y' z z' : I → ℤ) :
    weightPairing C (y + y') z = weightPairing C y z + weightPairing C y' z ∧
      weightPairing C y (z + z') = weightPairing C y z + weightPairing C y z' := by
  refine ⟨?_, ?_⟩
  · simp only [weightPairing, ← Finset.sum_add_distrib, Pi.add_apply, Int.cast_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (fun j => (y j : ℚ) + (y' j : ℚ)) =
      (fun j => (y j : ℚ)) + fun j => (y' j : ℚ) from rfl, Matrix.mulVec_add, Pi.add_apply]
    ring
  · simp only [weightPairing, ← Finset.sum_add_distrib, Pi.add_apply, Int.cast_add, mul_add]

open Matrix in
/-- Property. The pairing is symmetric. -/
theorem weightPairing_comm (y z : I → ℤ) : weightPairing C y z = weightPairing C z y := by
  set A := C.cartan.map (Int.castRingHom ℚ)
  set D : Matrix I I ℚ := .diagonal fun i => (C.d i : ℚ)
  have hs : D * A = Aᵀ * D := by
    ext i j
    simpa [D, A, mul_comm] using congrArg (Int.cast (R := ℚ)) (C.symm i j)
  have hform (y z : I → ℤ) : weightPairing C y z =
      (D * A⁻¹) *ᵥ (fun j => (y j : ℚ)) ⬝ᵥ fun j => (z j : ℚ) := by
    simp [weightPairing, dotProduct, ← Matrix.mulVec_mulVec, D, Matrix.mulVec_diagonal, A]
  have hD : (D * A⁻¹)ᵀ = D * A⁻¹ := by
    by_cases hu : IsUnit A.det
    · rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.diagonal_transpose]
      have h1 : (Aᵀ)⁻¹ * (D * A) * A⁻¹ = (Aᵀ)⁻¹ * (Aᵀ * D) * A⁻¹ := by rw [hs]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hu,
        Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose]), Matrix.one_mul] at h1
      exact h1
    · rw [Matrix.nonsing_inv_apply_not_isUnit _ hu, Matrix.mul_zero, Matrix.transpose_zero]
  rw [hform, hform, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hD]

/-- Characterisation. In finite type the pairing is the only biadditive form on the weights that the
simple reflections preserve and for which `(α_i, α_i) = 2 d_i`. -/
theorem eq_weightPairing_iff (hC : C.IsFiniteType) (B : (I → ℤ) →+ (I → ℤ) →+ ℚ) :
    (∀ y z, B y z = weightPairing C y z) ↔
      (∀ i y z, B (C.simpleReflection i y) (C.simpleReflection i z) = B y z) ∧
        ∀ i, B (C.simpleRoot i) (C.simpleRoot i) = 2 * C.d i := by
  refine ⟨fun h => ⟨fun i y z => ?_, fun i => ?_⟩, fun h =>
    Checks.WeightForm.eq_weightPairing hC h.1 h.2⟩
  · rw [h, h, Checks.WeightForm.weightPairing_simpleReflection hC]
  · rw [h, Checks.WeightForm.weightPairing_simpleRoot hC, CartanDatum.simpleRoot, C.cartan_diag]
    push_cast
    ring

omit [Fintype I] in
/-- Property. At `1` the quantum Cartan matrix is the Cartan matrix. -/
theorem quantumCartanMatrix_one (i j : I) :
    quantumCartanMatrix C 1 i j = (C.cartan i j : ℂ) := by
  rw [quantumCartanMatrix]
  rcases eq_or_ne i j with rfl | h
  · rw [if_pos rfl, C.cartan_diag]
    simp [qInt_one_unit]
  · rw [if_neg h, qInt_one_unit]

omit [Fintype I] in
/-- Value. The diagonal is `q_i + q_i⁻¹`. -/
theorem quantumCartanMatrix_diag (v : ℂˣ) (i : I) :
    quantumCartanMatrix C v i i = ((v ^ C.d i : ℂˣ) : ℂ) + (((v ^ C.d i)⁻¹ : ℂˣ) : ℂ) := by
  rw [quantumCartanMatrix, if_pos rfl, qInt_two]

/-- Property. The page's `B(q)`: the quantum Cartan matrix with its rows multiplied by the `[d_i]_q`
is symmetric. -/
theorem quantumCartanMatrix_symmetrised (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hgcd : Finset.univ.gcd C.d = 1) (v : ℂˣ) (i j : I) :
    qInt v (C.d i) * quantumCartanMatrix C v i j =
      qInt v (C.d j) * quantumCartanMatrix C v j i := by
  wlog h : C.cartan i j ≤ C.cartan j i generalizing i j
  · exact (this j i (le_of_not_ge h)).symm
  obtain rfl | hij := eq_or_ne i j
  · rfl
  have hs := C.symm i j
  have hj := C.cartan_nonpos j i hij.symm
  rw [quantumCartanMatrix, quantumCartanMatrix, if_neg hij, if_neg hij.symm]
  obtain h0 | h0 := eq_or_ne (C.cartan j i) 0
  · rw [h0, C.cartan_eq_zero_symm h0]; simp
  by_cases h1 : C.cartan i j < -1
  · rw [GarsideBaxter.Transfer.d_eq_one_of_cartan_lt_neg_one hC hind hgcd h1] at hs ⊢
    by_cases h2 : C.cartan j i < -1
    · rw [GarsideBaxter.Transfer.d_eq_one_of_cartan_lt_neg_one hC hind hgcd h2] at hs ⊢
      rw [show C.cartan i j = C.cartan j i by simpa using hs]
    · have h3 : C.cartan j i = -1 := by omega
      rw [h3, show C.cartan i j = -(C.d j : ℤ) by simpa [h3] using hs, qInt_neg, qInt_neg_one]
      simp
  · have h2 : C.cartan i j = -1 ∧ C.cartan j i = -1 := by omega
    rw [h2.1, h2.2] at hs ⊢
    rw [show C.d i = C.d j by omega]

/-- Property. For coprime `d_i`, as on the page, the entries are also the `[C_ij]_{q_i}`. -/
theorem quantumCartanMatrix_eq_qInt (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hgcd : Finset.univ.gcd C.d = 1) (v : ℂˣ) (i j : I) :
    quantumCartanMatrix C v i j = qInt (v ^ C.d i) (C.cartan i j) :=
  (GarsideBaxter.Transfer.qInt_pow_d_cartan (fun _ _ =>
    GarsideBaxter.Transfer.d_eq_one_of_cartan_lt_neg_one hC hind hgcd) v i j).symm

/-- Value. The empty monomial gives `1`. -/
theorem baxterSeries_zero (i : I) : baxterSeries C q 0 i = 1 := by
  refine PowerSeries.ext fun n => ?_
  rw [baxterSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  simp only [Finsupp.sum_zero_index, mul_zero]
  rcases n with _ | n
  · simp [expCoeff_zero]
  · have h := expCoeff_succ (fun _ => (0 : ℂ)) n
    simp only [zero_mul, mul_zero, Finset.sum_const_zero] at h
    rw [if_neg n.succ_ne_zero]
    exact (mul_eq_zero.1 h).resolve_left (Nat.cast_add_one_ne_zero n)

/-- Property. The series of a product of monomials is the product. -/
theorem baxterSeries_add (top top' : I × ℂˣ →₀ ℤ) (i : I) :
    baxterSeries C q (top + top') i = baxterSeries C q top i * baxterSeries C q top' i := by
  classical
  rw [baxterSeries, baxterSeries, baxterSeries, ← mk_expCoeff_add]
  congr 2
  funext r
  rw [← mul_add]
  congr 1
  exact Finsupp.sum_add_index (fun x _ => by simp)
    (fun x _ e e' => by push_cast; ring)

/-- Value. A factor `A_{j,b}⁻¹` of the monomial multiplies the series by `1 - z/b` at the node `j`,
and by `1` elsewhere. -/
theorem baxterSeries_sub_aExponent (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hgcd : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) (top : I × ℂˣ →₀ ℤ)
    (i j : I) (b : ℂˣ) : baxterSeries C q (top - aExponent C q j b) i = baxterSeries C q top i *
      if i = j then 1 - PowerSeries.C ((b⁻¹ : ℂˣ) : ℂ) * PowerSeries.X else 1 :=
  GarsideBaxter.Transfer.baxterSeries_sub_aExponent hC hind hgcd hq top i j b

/-- Property. `f_i(z)` is the eigenvalue on a highest weight vector of the series
`T_i(z) = exp (∑_{m > 0} z ^ m h̃_{i,-m} / ([d_i]_q [m]_{q_i}))` of Cartan elements, where
`h̃_{i,-m} = ∑_j [d_j]_q C̃_{ji}(q ^ m) h_{j,-m}`. -/
theorem baxterSeries_smul_highest (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hgcd : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) {W : TypeOneModule C q}
    (hW : IsTensorOfSimples C q W) {ω : I → ℤ} {top : I × ℂˣ →₀ ℤ}
    (h : IsHighestMonomial C q W ω top) {w : W} (hw : w ∈ QuantumAffine.weightSpace C q W ω) (i : I)
    (n : ℕ) :
    expCoeff (fun m : ℕ => if hm : m = 0 then 0 else (qInt q (C.d i) * qInt (qPow C q i) m)⁻¹ •
        ∑ j, (qInt q (C.d j) * (quantumCartanMatrix C (q ^ m))⁻¹ j i) •
          QuantumAffine.h C q j ⟨-m, neg_ne_zero.2 (Nat.cast_ne_zero.2 hm)⟩) n • w =
      PowerSeries.coeff n (baxterSeries C q top i) • w := by
  rw [← Checks.QuantumAffine.cartanSeries_smul_highest hC hind hgcd hq hW h hw]
  refine congrArg (fun a => expCoeff a n • w) (funext fun m => ?_)
  unfold Checks.QuantumAffine.cartanLog StatementNotions.MeromorphicTensor.hMode
  split_ifs with hm <;> simp

/-- Value. The identity has the dimension of the weight space as its trace there. -/
theorem weightTrace_one (V : ModuleCat.{0} (borel C q))
    (hV : (⨆ ω, Borel.weightSpace C q V ω) = ⊤) (y : I → ℤ)
    [Module.Finite ℂ (Borel.weightSpace C q V (Borel.weightCharacter C q y))] :
    weightTrace C q V y 1 =
      (Module.finrank ℂ (Borel.weightSpace C q V (Borel.weightCharacter C q y)) : ℂ) := by
  show LinearMap.trace ℂ _ (componentProjection _ _ ∘ₗ Algebra.lsmul ℂ ℂ V (1 : borel C q) ∘ₗ
    (Borel.weightSpace C q V (Borel.weightCharacter C q y)).subtype) = _
  rw [show componentProjection (Borel.weightSpace C q V) (Borel.weightCharacter C q y) ∘ₗ
      Algebra.lsmul ℂ ℂ V (1 : borel C q) ∘ₗ
      (Borel.weightSpace C q V (Borel.weightCharacter C q y)).subtype = LinearMap.id from
    LinearMap.ext fun w => Subtype.ext (by
      simpa using GarsideBaxter.Transfer.componentProjection_apply_of_mem
        (GarsideBaxter.Borel.iSupIndep_weightSpace C q V) hV w.2)]
  exact LinearMap.trace_id ℂ _

/-- Value. The coefficients of the transfer matrix are traces: the identity has the dimension of
the weight space for its trace there, so a family with `Θ_0 = 1` has that dimension times the Cartan
part in the degree of `z^0`, and the transfer matrix takes the quasi-R-matrix for `Θ`. -/
theorem twistedTrace_degree_zero
    (Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q) (h0 : Θ 0 = 1) (h : ℂ)
    (V : ModuleCat.{0} (borel C q)) (hV : (⨆ ω, Borel.weightSpace C q V ω) = ⊤)
    (W : TypeOneModule C q) (y : I → ℤ)
    [Module.Finite ℂ (Borel.weightSpace C q V (Borel.weightCharacter C q y))] :
    weightTrace C q V y 1 =
        (Module.finrank ℂ (Borel.weightSpace C q V (Borel.weightCharacter C q y)) : ℂ) ∧
      twistedTrace C q Θ h V W 0 y =
        (Module.finrank ℂ (Borel.weightSpace C q V (Borel.weightCharacter C q y)) : ℂ) •
          cartanFactor C q h y W ∧
      ∀ (hh : Complex.exp h = q) (m : ℕ),
        transferCoefficient C q hh V W m y = twistedTrace C q (quasiRMatrix C q) h V W m y := by
  have hd : imaginaryDegree C 0 = 0 := funext fun o => by cases o <;> simp [imaginaryDegree]
  refine ⟨weightTrace_one C q V hV y, ?_, fun _ _ => rfl⟩
  rw [twistedTrace, hd, h0, Algebra.TensorProduct.one_def, TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply, LinearMap.lsmul_apply, AlgHom.toLinearMap_apply,
    weightTrace_one C q V hV y, map_one, smul_mul_assoc, one_mul]

/-- Property. Only `Θ_{mδ}` enters the coefficient of `z^m`. -/
theorem twistedTrace_of_eq_zero
    (Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q) (h : ℂ)
    (V : ModuleCat.{0} (borel C q)) (W : TypeOneModule C q) (m : ℕ) (y : I → ℤ)
    (hm : Θ (imaginaryDegree C m) = 0) : twistedTrace C q Θ h V W m y = 0 := by
  rw [twistedTrace, hm, map_zero, zero_mul]

omit [DecidableEq I] in
/-- Value. The sum over the torus of a family supported at one weight `y` is `u^y` times it. -/
theorem torusSum_single {M : Type*} [AddCommGroup M] [Module ℂ M] (y : I → ℤ) (T : M)
    (u : I → ℂˣ) : torusSum (Pi.single y T) u = ((∏ i, u i ^ y i : ℂˣ) : ℂ) • T := by
  rw [torusSum, finsum_eq_single _ y fun z hz => by rw [Pi.single_eq_of_ne hz, smul_zero],
    Pi.single_eq_same]

omit [DecidableEq I] in
/-- Value. The constant term of the series is the matrix of the operator of weight `0`. -/
theorem loweringSeries_constant {M : Type*} [AddCommGroup M] [Module ℂ M] {D : ℕ}
    (b : Module.Basis (Fin D) ℂ M) (T : (I → ℤ) → Module.End ℂ M) (r c : Fin D) :
    loweringSeries C b T r c 0 = b.repr (T 0 (b c)) r := by
  show b.repr (T (fun j => -∑ i, C.cartan j i * (((0 : I →₀ ℕ) i : ℕ) : ℤ)) (b c)) r = _
  rw [show (fun j => -∑ i, C.cartan j i * (((0 : I →₀ ℕ) i : ℕ) : ℤ)) = (0 : I → ℤ) from
    funext fun j => by simp]

/-- Value. The term `v_i` of the series is the operator of weight `-α_i`, `α_i` the `i`-th column
of the Cartan matrix; so the transfer matrix has its coefficient of `u^{s α_i}` there. -/
theorem loweringSeries_simpleRoot (i : I) :
    (∀ {M : Type} [AddCommGroup M] [Module ℂ M] {D : ℕ} (b : Module.Basis (Fin D) ℂ M)
      (T : (I → ℤ) → Module.End ℂ M) (r c : Fin D),
      loweringSeries C b T r c (Finsupp.single i 1) =
        b.repr (T (fun j => -C.toWeight (Pi.single i 1) j) (b c)) r) ∧
    ∀ {h : ℂ} (hh : Complex.exp h = q) (s : ℤˣ) (V : ModuleCat.{0} (borel C q)) hV
      (W : TypeOneModule C q) {D : ℕ} (b : Module.Basis (Fin D) ℂ W) (m : ℕ) (r c : Fin D),
      transferSeriesMatrix C q hh s V hV W b m r c (Finsupp.single i 1) =
        b.repr (transferCoefficient C q hh V W m
          (fun j => (s : ℤ) * C.toWeight (Pi.single i 1) j) (b c)) r := by
  have key : ∀ {M : Type} [AddCommGroup M] [Module ℂ M] {D : ℕ} (b : Module.Basis (Fin D) ℂ M)
      (T : (I → ℤ) → Module.End ℂ M) (r c : Fin D),
      loweringSeries C b T r c (Finsupp.single i 1) =
        b.repr (T (fun j => -C.toWeight (Pi.single i 1) j) (b c)) r := fun b T r c => by
    simp [loweringSeries, CartanDatum.toWeight, CartanDatum.simpleRoot, Finsupp.single_apply,
      Pi.single_apply, ite_apply]
  refine ⟨key, fun hh s V hV W D b m r c => ?_⟩
  rw [transferSeriesMatrix, key]
  simp only [neg_mul_neg]

/-- Value. The series `X z^m u^y` has the value `∏ u_i^{y_i} X` at `u`, in degree `m` alone. -/
theorem borelSeries_single (X : FurtherTheory.completedBorel C q) (m n : ℕ) (y : I → ℤ)
    (u : I → ℂˣ) :
    (⟨fun n z => if n = m ∧ z = y then X else 0⟩ : FurtherTheory.BorelSeries C q) u n =
      if n = m then ((∏ i, u i ^ y i : ℂˣ) : ℂ) • X else 0 :=
  (finsum_eq_single _ y fun z hz => by simp [hz]).trans (by split_ifs <;> simp_all)

/-- Property. The value of the sum of two series, both finite sums in `u`, is the sum of their
values. -/
theorem borelSeries_add (T T' : FurtherTheory.BorelSeries C q) {m : ℕ}
    (hT : (Function.support (T.coeff m)).Finite) (hT' : (Function.support (T'.coeff m)).Finite)
    (u : I → ℂˣ) :
    (⟨fun n y => T.coeff n y + T'.coeff n y⟩ : FurtherTheory.BorelSeries C q) u m =
      T u m + T' u m :=
  (finsum_congr fun _ => smul_add _ _ _).trans (finsum_add_distrib
    (hT.subset fun _ hy h0 => hy (by simp [h0])) (hT'.subset fun _ hy h0 => hy (by simp [h0])))

/-- Counterexample. A series with infinitely many powers of `u` has no value at a point, and `0`
stands for it. -/
theorem borelSeries_infinite (T : FurtherTheory.BorelSeries C q) {m : ℕ}
    (hT : (Function.support (T.coeff m)).Infinite) (u : I → ℂˣ) : T u m = 0 :=
  finsum_of_infinite_support (hT.mono fun _ hy => smul_ne_zero (Units.ne_zero _) hy)

/-- Example. The formal delta function `∑_λ u^λ` is a series.  All powers of the `u_i` occur in it,
and its product with a power of `u` is the series itself. -/
theorem borelSeries_delta :
    ∃ T : FurtherTheory.BorelSeries C q, T.coeff 0 0 = 1 ∧
      ∀ m y z, T.coeff m (y + z) = T.coeff m y :=
  ⟨⟨fun _ _ => 1⟩, rfl, fun _ _ _ => rfl⟩

/-- Example. The geometric series `∑_m X^m z^m` is the only series `T` with `T - X z T = 1`. -/
theorem borelSeries_geometric (X : FurtherTheory.completedBorel C q) :
    ∃! T : FurtherTheory.BorelSeries C q, (∀ y, T.coeff 0 y = if y = 0 then 1 else 0) ∧
      ∀ m y, T.coeff (m + 1) y - X * T.coeff m y = 0 := by
  refine ⟨⟨fun m y => if y = 0 then X ^ m else 0⟩, ⟨fun y => by simp, fun m y => ?_⟩,
    fun T hT => FurtherTheory.BorelSeries.ext (funext fun m => ?_)⟩
  · dsimp only
    split_ifs <;> simp [pow_succ']
  · induction m with
    | zero => exact funext fun y => by simp [hT.1 y]
    | succ m ih =>
      refine funext fun y => (sub_eq_zero.1 (hT.2 m y)).trans ?_
      rw [ih]
      dsimp only
      split_ifs <;> simp [pow_succ']

section family

variable {h : ℂ} (hh : Complex.exp h = q) (V : ModuleCat.{0} (borel C q)) (W : TypeOneModule C q)

/-- Property. Where `Θ_{mδ}` vanishes the coefficient of `z^m` does. -/
theorem transferCoefficient_of_eq_zero (m : ℕ) (y : I → ℤ)
    (hm : quasiRMatrix C q (imaginaryDegree C m) = 0) : transferCoefficient C q hh V W m y = 0 :=
  twistedTrace_of_eq_zero C q _ h V W m y hm

/-- Property. At a point `u` of the torus the transfer matrix of a finite-dimensional module acts
on `W` as the finite sum `∑_λ u^λ t_λ`. -/
theorem transferMatrix_eval [Module.Finite ℂ V] (u : I → ℂˣ) (m : ℕ) :
    (transferMatrix C q hh V u m).1 W =
      ∑ᶠ y : I → ℤ, ((∏ i, u i ^ y i : ℂˣ) : ℂ) • transferCoefficient C q hh V W m y :=
  FurtherTheory.TransferNaturality.transferMatrix_eq_torusSum hh V W u m

/-- Property. When only the weight `0` contributes, the transfer matrix is its coefficient at every
point of the torus. -/
theorem transferMatrix_weight_zero [Module.Finite ℂ V] (u : I → ℂˣ) (m : ℕ)
    (hz : ∀ z : I → ℤ, z ≠ 0 → transferCoefficient C q hh V W m z = 0) :
    (transferMatrix C q hh V u m).1 W = transferCoefficient C q hh V W m 0 := by
  rw [transferMatrix_eval, finsum_eq_single _ 0 fun z hne => by rw [hz z hne, smul_zero]]
  simp

/-- Property. The constant term of the series is then the matrix of the transfer matrix. -/
theorem transferSeriesMatrix_constant [Module.Finite ℂ V] {D : ℕ}
    (b : Module.Basis (Fin D) ℂ W) (u : I → ℂˣ) (m : ℕ) (r c : Fin D)
    (sg : ℤˣ) (hV : ∀ ω, Borel.weightSpace C q V ω ≠ ⊥ → ∃ n : I →₀ ℕ,
      ω = Borel.weightCharacter C q fun j => (sg : ℤ) * ∑ i, C.cartan j i * (n i : ℤ))
    (hz : ∀ z : I → ℤ, z ≠ 0 → transferCoefficient C q hh V W m z = 0) :
    transferSeriesMatrix C q hh sg V hV W b m r c 0 =
      b.repr ((transferMatrix C q hh V u m).1 W (b c)) r := by
  rw [transferMatrix_weight_zero C q hh V W u m hz, transferSeriesMatrix, loweringSeries_constant]
  simp only [Pi.zero_apply, mul_zero]
  rfl

/-- Property. On its domain the series loses nothing: when only finitely many weights `s ∑ n_i α_i`
of `s Q^+` contribute, its value at `v_i = u^{s α_i}` is the transfer matrix at `u`. -/
theorem transferSeriesMatrix_value [Module.Finite ℂ V] (hdet : C.cartan.det ≠ 0) {D : ℕ}
    (b : Module.Basis (Fin D) ℂ W) (u : I → ℂˣ) (m : ℕ) (S : Finset (I →₀ ℕ))
    (sg : ℤˣ) (hV : ∀ ω, Borel.weightSpace C q V ω ≠ ⊥ → ∃ n : I →₀ ℕ,
      ω = Borel.weightCharacter C q fun j => (sg : ℤ) * ∑ i, C.cartan j i * (n i : ℤ))
    (hz : ∀ z : I → ℤ, (∀ n ∈ S, z ≠ fun j => (sg : ℤ) * ∑ i, C.cartan j i * (n i : ℤ)) →
      transferCoefficient C q hh V W m z = 0) (r c : Fin D) :
    b.repr ((transferMatrix C q hh V u m).1 W (b c)) r =
      ∑ n ∈ S, ((∏ j, u j ^ ((sg : ℤ) * ∑ i, C.cartan j i * (n i : ℤ)) : ℂˣ) : ℂ) *
        MvPowerSeries.coeff n (transferSeriesMatrix C q hh sg V hV W b m r c) := by
  set φ : (I →₀ ℕ) → I → ℤ := fun n j => (sg : ℤ) * ∑ i, C.cartan j i * (n i : ℤ)
  have hφ : Function.Injective φ := fun n n' e => Finsupp.ext fun i => by
    have e' : C.cartan.mulVec (fun i => (n i : ℤ)) = C.cartan.mulVec fun i => (n' i : ℤ) :=
      funext fun j => mul_left_cancel₀ sg.ne_zero (congrFun e j)
    exact_mod_cast congrFun (Matrix.mulVec_injective_of_det_ne_zero hdet e') i
  rw [transferMatrix_eval, finsum_eq_sum_of_support_subset _ (s := S.image φ) fun z hne => ?_,
    Finset.sum_image hφ.injOn]
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [transferSeriesMatrix, show φ n = fun j => -(sg : ℤ) * -∑ i, C.cartan j i * (n i : ℤ) from
      funext fun j => (neg_mul_neg _ _).symm]
    refine congrArg₂ (· * ·) ?_ rfl
    simp only [neg_mul_neg]
  · by_contra hn
    refine hne ?_
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, not_exists, not_and] at hn
    show _ • _ = _
    rw [hz z fun n hn' e => hn n hn' e.symm, smul_zero]

omit [Fintype I] [DecidableEq I] in
/-- Weights separate when `q` is no root of unity. -/
theorem weightCharacter_inj (hq : ¬ IsOfFinOrder q) :
    Function.Injective (Borel.weightCharacter C q) := fun _ _ e => funext fun i =>
  injective_zpow_iff_not_isOfFinOrder.2 (fun h => hq ((isOfFinOrder_pow.1 h).resolve_right
    (C.d_pos i).ne')) (congrFun e i)

/-- The coefficient of a weight without vectors is zero. -/
theorem transferCoefficient_of_bot (m : ℕ) (y : I → ℤ)
    (hy : Borel.weightSpace C q V (Borel.weightCharacter C q y) = ⊥) :
    transferCoefficient C q hh V W m y = 0 := by
  have h0 : weightTrace C q V y = 0 := LinearMap.ext fun x => by
    have : Subsingleton (Borel.weightSpace C q V (Borel.weightCharacter C q y)) := by
      rw [hy]; infer_instance
    show LinearMap.trace ℂ _ _ = 0
    rw [Subsingleton.elim (_ ∘ₗ _ ∘ₗ _) 0, map_zero]
  rw [transferCoefficient, twistedTrace, h0]
  suffices h : TensorProduct.lift ((LinearMap.lsmul ℂ (Module.End ℂ W)).compl₁₂
      (0 : borel C q →ₗ[ℂ] ℂ) W.loopEnd.toLinearMap) = 0 by rw [h]; simp
  exact TensorProduct.ext' fun x z => by simp

/-- Property. On its domain the series has every coefficient: those of `λ` outside `s Q^+`
vanish. -/
theorem transferSeriesMatrix_all (hq : ¬ IsOfFinOrder q)
    (sg : ℤˣ) (hV : ∀ ω, Borel.weightSpace C q V ω ≠ ⊥ → ∃ n : I →₀ ℕ,
      ω = Borel.weightCharacter C q fun j => (sg : ℤ) * ∑ i, C.cartan j i * (n i : ℤ))
    (m : ℕ) (y : I → ℤ) (hy : ∀ n : I →₀ ℕ, y ≠ fun j => (sg : ℤ) * ∑ i, C.cartan j i * (n i : ℤ)) :
    transferCoefficient C q hh V W m y = 0 :=
  transferCoefficient_of_bot C q hh V W m y <| by_contra fun hne =>
    let ⟨n, hn⟩ := hV _ hne
    hy n (weightCharacter_inj C q hq hn)

/-- Property. A finite-dimensional module has finitely many coefficients, so the transfer matrix
is the page's finite sum. -/
theorem transferCoefficient_finite_support [Module.Finite ℂ V] (hq : ¬ IsOfFinOrder q) (m : ℕ) :
    (Function.support (transferCoefficient C q hh V W m)).Finite := by
  have hind := CategoryO.iSupIndep_weightSpace (C := C) (q := q) (V := V)
  let := hind.fintypeNeBotOfFiniteDimensional
  refine ((Set.finite_range fun ω : {ω // Borel.weightSpace C q V ω ≠ ⊥} => ω.1).preimage
    (weightCharacter_inj C q hq).injOn).subset fun y hy => ?_
  exact ⟨⟨_, fun h => hy (transferCoefficient_of_bot C q hh V W m y h)⟩, rfl⟩

end family

omit [DecidableEq I] in
/-- Value. The components of `m δ`. -/
theorem imaginaryDegree_eq (m : ℕ) :
    imaginaryDegree C m none = m ∧
      ∀ i, imaginaryDegree C m (some i) = m * (C.highestRoot i).toNat :=
  ⟨rfl, fun _ => rfl⟩

/-- Property. `m δ` has weight zero: with `α_0 ↦ -θ` its projection to the root lattice is `0`, so
its component of `Θ` keeps every weight space; and no other component enters the coefficient of
`z^m` of a transfer matrix. -/
theorem imaginaryDegree_weight_zero (m : ℕ) :
    (∀ i, (imaginaryDegree C m (some i) : ℤ) +
      (imaginaryDegree C m none : ℤ) * -C.highestRoot i = 0) ∧
    ∀ {h : ℂ} (hh : Complex.exp h = q) (V : ModuleCat.{0} (borel C q)) (W : TypeOneModule C q)
      (y : I → ℤ), quasiRMatrix C q (imaginaryDegree C m) = 0 →
        transferCoefficient C q hh V W m y = 0 := by
  refine ⟨fun i => ?_, fun hh V W y => transferCoefficient_of_eq_zero C q hh V W m y⟩
  rw [(imaginaryDegree_eq C m).1, (imaginaryDegree_eq C m).2, Nat.cast_mul,
    Int.toNat_of_nonneg (C.highestRoot_nonneg i)]
  ring

section node

open _root_.QuantumAffine

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)

/-- Property. `e_0` has the weight `-θ` and `f_0` the weight `θ`, for every node-zero pair. -/
theorem nodeZeroPair_weight {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (h : IsNodeZeroPair C q e₀ f₀) (i : I) :
    toLoop C q (QuantumAffine.k C q 1 i) * e₀ =
        ((qPow C q i ^ (-C.toWeight C.highestRoot i) : ℂˣ) : ℂ) •
          ((e₀ : QuantumLoop C q) * toLoop C q (QuantumAffine.k C q 1 i)) ∧
      toLoop C q (QuantumAffine.k C q 1 i) * f₀ =
        ((qPow C q i ^ C.toWeight C.highestRoot i : ℂˣ) : ℂ) •
          (f₀ * toLoop C q (QuantumAffine.k C q 1 i)) := by
  obtain ⟨l, j, hpath, ⟨a, ha⟩, ⟨b, hb⟩, -⟩ := h
  rw [ha, hb, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← map_mul, ← map_mul,
    ← map_mul, ← map_mul, k_mul_eZero, k_mul_fZero, map_smul, map_smul, hpath.2, smul_comm,
    smul_comm (b : ℂ)]
  exact ⟨rfl, rfl⟩

/-- Property. Where the datum has no highest root, its value `0` is the end of no path, so there
is no pair: the generators exist only in the page's setting. -/
theorem nodeZeroPair_not_of_highestRoot_eq_zero (h0 : C.highestRoot = 0) (e₀ : borel C q)
    (f₀ : QuantumLoop C q) : ¬ IsNodeZeroPair C q e₀ f₀ := by
  rintro ⟨l, j, hpath, -⟩
  have h := congrFun hpath.2 j
  simp [h0, pathSum] at h
  omega

include hC hind hq

/-- Property. Every path to the highest root carries a pair, and any two pairs differ by a scalar
and its inverse, so the choice of path does no harm. -/
theorem nodeZeroPair_path {l : List I} {j : I} (hpath : IsHighestRootPath C l j) :
    (∃ (e₀ : borel C q) (f₀ : QuantumLoop C q), IsNodeZeroPair C q e₀ f₀ ∧
      ∃ c : ℂˣ, (e₀ : QuantumLoop C q) = (c : ℂ) • toLoop C q (eZero C q l j)) ∧
    ∀ (e₀ e₀' : borel C q) (f₀ f₀' : QuantumLoop C q), IsNodeZeroPair C q e₀ f₀ →
      IsNodeZeroPair C q e₀' f₀' → ∃ c : ℂˣ,
        (e₀' : QuantumLoop C q) = (c : ℂ) • (e₀ : QuantumLoop C q) ∧
          f₀' = ((c⁻¹ : ℂˣ) : ℂ) • f₀ :=
  ⟨exists_isNodeZeroPair_of_path hC hind hq hpath,
    fun _ _ _ _ h h' => h.exists_eq_smul hC hind hq h'⟩

/-- Characterisation. With `e_0` and `f_0` the quantum loop algebra has the Drinfeld–Jimbo
presentation of the affine diagram with `∏ k_o ^ a_o = 1`, and `U_q(𝔟)` and `U_q(𝔟⁻)` are
generated by the `k_o^{±1}` with all the `e_o`, or all the `f_o`. -/
theorem nodeZeroPair_drinfeldJimbo {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (h : IsNodeZeroPair C q e₀ f₀) :
    (∃ Φ : FurtherNotions.ChevalleyLoop (C.affineExtension hC hind) (FurtherNotions.kacLabel C) q ≃ₐ[ℂ]
        QuantumLoop C q, ∀ o, (∀ s, Φ (.of _ _ _ (.k s o)) = nodeK C q s o) ∧
          Φ (.of _ _ _ (.e o)) = nodeE C q e₀ o ∧ Φ (.of _ _ _ (.f o)) = nodeF C q f₀ o) ∧
      Algebra.adjoin ℂ (Set.range (fun o => (nodeE C q e₀ o : QuantumLoop C q)) ∪
        Set.range fun p : ℤˣ × Option I => (nodeK C q p.1 p.2 : QuantumLoop C q)) = borel C q ∧
      Algebra.adjoin ℂ (Set.range (nodeF C q f₀) ∪
        Set.range fun p : ℤˣ × Option I => (nodeK C q p.1 p.2 : QuantumLoop C q)) =
          FurtherTheory.oppositeBorel C q := by
  obtain ⟨Φ, hK, hE, hF, hb, hb'⟩ :=
    Checks.QuantumAffine.Borel.exists_algEquiv_borel hC hind hq h
  have hk := congrArg Set.range (funext fun p : ℤˣ × Option I => (hK p.1 p.2).symm)
  refine ⟨⟨Φ, fun o => ⟨fun s => hK s o, hE o, hF o⟩⟩, Eq.trans ?_ hb, Eq.trans ?_ hb'⟩ <;>
    rw [AlgHom.map_adjoin, Set.image_union, ← Set.range_comp, ← Set.range_comp]
  · exact congrArg _ (congrArg₂ _ (congrArg _ (funext fun o => (hE o).symm)) hk)
  · exact congrArg _ (congrArg₂ _ (congrArg _ (funext fun o => (hF o).symm)) hk)

/-- Value. At every node of the affine diagram, the node `0` included, the component of the
simple root is `-(q_o - q_o⁻¹) e_o ⊗ f_o`, with `q_0 = q^{(θ,θ)/2}`. -/
theorem rMatrix_node {e₀ : borel C q} {f₀ : QuantumLoop C q}
    {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q} (h : IsRaisingIntertwiner C q e₀ f₀ Θ) :
    Θ (Pi.single none 1) = (-(((q ^ (C.rootNorm C.highestRoot / 2) : ℂˣ) : ℂ) -
        ((q ^ (C.rootNorm C.highestRoot / 2))⁻¹ : ℂˣ))) • (e₀ ⊗ₜ[ℂ] f₀) ∧
    ∀ i, Θ (Pi.single (some i) 1) = (-((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) •
      (Borel.e C q i ⊗ₜ[ℂ] toLoop C q (x C q (-1) i 0)) :=
  ⟨h.apply_single hC hind hq none, fun i => h.apply_single hC hind hq (some i)⟩

/-- Property. Rescaling the pair keeps the R-matrix. -/
theorem rMatrix_rescale {e₀ e₀' : borel C q} {f₀ f₀' : QuantumLoop C q}
    {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}
    (h : IsRaisingIntertwiner C q e₀ f₀ Θ) (h' : IsNodeZeroPair C q e₀' f₀') :
    IsRaisingIntertwiner C q e₀' f₀' Θ :=
  h.of_isNodeZeroPair hC hind hq h'

/-- Example and property. Every pair has an R-matrix family, and all pairs have the same one: the
universal R-matrix involves no choice. -/
theorem rMatrix_existsUnique :
    (∀ (e₀ : borel C q) (f₀ : QuantumLoop C q), IsNodeZeroPair C q e₀ f₀ →
      ∃! Θ, IsRaisingIntertwiner C q e₀ f₀ Θ) ∧
    ∀ (e₀ e₀' : borel C q) (f₀ f₀' : QuantumLoop C q)
      (Θ Θ' : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q),
      IsRaisingIntertwiner C q e₀ f₀ Θ → IsRaisingIntertwiner C q e₀' f₀' Θ' → Θ = Θ' := by
  refine ⟨fun e₀ f₀ hp => ?_, fun e₀ e₀' f₀ f₀' Θ Θ' h h' =>
    Loop.isRaisingIntertwiner_unique hC hind hq h'.1 (rMatrix_rescale C q hC hind hq h h'.1) h'⟩
  obtain ⟨Θ, hΘ⟩ := Loop.exists_isRaisingIntertwiner hC hind hq hp
  exact ⟨Θ, hΘ, fun Θ' h' => Loop.isRaisingIntertwiner_unique hC hind hq hp h' hΘ⟩

/-- Example and property. There is exactly one quasi-R-matrix, that of the transfer matrices, and
every family that intertwines the coproducts of the `e_o` is it. -/
theorem quasiRMatrix_existsUnique :
    (∃! Θ, IsQuasiRMatrix C q Θ) ∧ IsQuasiRMatrix C q (quasiRMatrix C q) ∧
      ∀ (e₀ : borel C q) (f₀ : QuantumLoop C q) Θ, IsRaisingIntertwiner C q e₀ f₀ Θ →
        Θ = quasiRMatrix C q := by
  obtain ⟨e₀, f₀, h⟩ := exists_isRaisingIntertwiner_quasiRMatrix
    (existsUnique_quasiRMatrix hC hind hq).exists
  exact ⟨existsUnique_quasiRMatrix hC hind hq, h.isQuasiRMatrix hC hind hq,
    fun e₀' f₀' Θ hΘ => (quasiRMatrix_eq hC hind hq hΘ).symm⟩

open Module FurtherNotions.QuasiRMatrix in
/-- Characterisation. The quasi-R-matrix is the page's sum over dual bases.  There is exactly one
pairing of `U_q(𝔟⁻)` and `U_q(𝔟)` with the page's rules, every basis `b` of `U^-_{-β}` has a dual
basis `b'` of `U^+_β`, and `Θ` is the quasi-R-matrix exactly when `Θ_β = ∑ i, b'_i ⊗ b_i` for all
these bases, in every degree `β`. -/
theorem isQuasiRMatrix_iff_dualBases {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (hp : IsNodeZeroPair C q e₀ f₀) : (∃! P, IsPairing hp P) ∧ ∀ P, IsPairing hp P →
      (∀ β n (b : Basis (Fin n) ℂ (lowerPart hp β)), ∃ b' : Basis (Fin n) ℂ (upperPart e₀ β),
        ∀ i j, P (b i) (b' j) = if i = j then 1 else 0) ∧
      ∀ Θ, IsQuasiRMatrix C q Θ ↔ ∀ β n (b : Basis (Fin n) ℂ (lowerPart hp β))
        (b' : Basis (Fin n) ℂ (upperPart e₀ β)), (∀ i j, P (b i) (b' j) = if i = j then 1 else 0) →
          Θ β = ∑ i, (b' i : borel C q) ⊗ₜ
            ((b i : FurtherTheory.oppositeBorel C q) : QuantumLoop C q) := by
  obtain ⟨P, hP, -⟩ := exists_isPairing hC hind hq hp
  exact ⟨⟨P, hP, fun P' h => h.eq hC hind hq hp hP⟩, fun P' h =>
    ⟨fun _ _ b => h.exists_dualBasis hC hind hq b, fun _ => h.isQuasiRMatrix_iff hC hind hq⟩⟩

/-- Value. The quasi-R-matrix of the transfer matrices is the family of every pair: it begins
with `1` and has `-(q_0 - q_0⁻¹) e_0 ⊗ f_0` and `-(q_i - q_i⁻¹) e_i ⊗ f_i` at the simple roots. -/
theorem quasiRMatrix_values {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (hp : IsNodeZeroPair C q e₀ f₀) :
    IsRaisingIntertwiner C q e₀ f₀ (quasiRMatrix C q) ∧ quasiRMatrix C q 0 = 1 ∧
      quasiRMatrix C q (Pi.single none 1) =
        (-(((q ^ (C.rootNorm C.highestRoot / 2) : ℂˣ) : ℂ) -
          ((q ^ (C.rootNorm C.highestRoot / 2))⁻¹ : ℂˣ))) • (e₀ ⊗ₜ[ℂ] f₀) ∧
      ∀ i, quasiRMatrix C q (Pi.single (some i) 1) =
        (-((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) •
          (Borel.e C q i ⊗ₜ[ℂ] toLoop C q (x C q (-1) i 0)) := by
  obtain ⟨Θ, hΘ, -⟩ := (rMatrix_existsUnique C q hC hind hq).1 e₀ f₀ hp
  rw [quasiRMatrix_eq hC hind hq hΘ]
  exact ⟨hΘ, hΘ.2.1, rMatrix_node C q hC hind hq hΘ⟩

/-- Value. Along every simple root `Θ` is the first factor of the page's factorisation of the
universal R-matrix, the `q`-exponential of `(q_i⁻¹ - q_i) e_i ⊗ f_i`:
`Θ_{k α_i} = (-1)^k q_i^{-k(k-1)/2} (q_i - q_i⁻¹)^k / [k]! e_i^k ⊗ f_i^k`. -/
theorem quasiRMatrix_string (i : I) (k : ℕ) :
    quasiRMatrix C q (Pi.single (some i) k) =
      ((-((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) ^ k /
          ((qPow C q i : ℂ) ^ k.choose 2 * ∏ r ∈ Finset.range k, qInt (qPow C q i) ((r : ℤ) + 1))) •
        ((Borel.e C q i ^ k) ⊗ₜ[ℂ] (toLoop C q (x C q (-1) i 0) ^ k)) :=
  StatementNotions.TransferMatrix.quasiRMatrix_apply_single_pow C q hC hq
    (quasiRMatrix_existsUnique C q hC hind hq).2.1 i k

/-- Property. The transfer matrix involves no choice: it is the twisted trace of any R-matrix
family of any pair. -/
theorem transferCoefficient_eq_of_family {e₀ : borel C q} {f₀ : QuantumLoop C q}
    {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) {h : ℂ}
    (hh : Complex.exp h = q) (V : ModuleCat.{0} (borel C q)) (W : TypeOneModule C q) (m : ℕ)
    (y : I → ℤ) :
    transferCoefficient C q hh V W m y = twistedTrace C q Θ h V W m y := by
  rw [transferCoefficient, quasiRMatrix_eq hC hind hq hΘ]

/-- Example and property. There is exactly one universal R-matrix at `q = exp h`, and none at an
exponent of another value. -/
theorem rMatrixFamily_existsUnique (h : ℂ) :
    (Complex.exp h = q → ∃! R, IsRMatrixFamily C q h R) ∧
      (Complex.exp h ≠ q → ∀ R, ¬ IsRMatrixFamily C q h R) :=
  ⟨fun hh => existsUnique_isRMatrixFamily hC hind hq hh, fun hne _ hR => hne hR.1⟩

omit hC hind hq in
/-- Endomorphisms of the products `V ⊗ W` of the representations considered, one in each degree. -/
abbrev EndFamily : Type 1 :=
  ∀ V : ModuleCat.{0} (borel C q),
    (⨆ y : I → ℤ, Borel.weightSpace C q V (Borel.weightCharacter C q y)) = ⊤ →
      ∀ W : TypeOneModule C q, (Option I → ℕ) → Module.End ℂ (V ⊗[ℂ] W)

/-- Value. In degree `0` the universal R-matrix is its Cartan part `q^{-(λ,ν)}`, and in the degree
of `α_i` it is `q^{-(λ,ν)}` followed by `-(q_i - q_i⁻¹) e_i ⊗ f_i`. -/
theorem rMatrixFamily_values {h : ℂ} {R : EndFamily C q}
    (hR : IsRMatrixFamily C q h R) (V : ModuleCat.{0} (borel C q))
    (hV : (⨆ y : I → ℤ, Borel.weightSpace C q V (Borel.weightCharacter C q y)) = ⊤)
    (W : TypeOneModule C q) (y z : I → ℤ) (v : V)
    (hv : v ∈ Borel.weightSpace C q V (Borel.weightCharacter C q y)) (w : W)
    (hw : w ∈ QuantumAffine.weightSpace C q W z) :
    R V hV W 0 (v ⊗ₜ w) = Complex.exp (-h * (weightPairing C y z : ℂ)) • (v ⊗ₜ w) ∧
      ∀ i, R V hV W (Pi.single (some i) 1) (v ⊗ₜ w) =
        (Complex.exp (-h * (weightPairing C y z : ℂ)) *
            -((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) •
          ((Borel.e C q i • v) ⊗ₜ[ℂ] W.loopEnd (toLoop C q (x C q (-1) i 0)) w) := by
  obtain ⟨-, Θ, hΘ, hf⟩ := hR
  obtain ⟨hu, hq', -⟩ := quasiRMatrix_existsUnique C q hC hind hq
  obtain rfl : Θ = quasiRMatrix C q := hu.unique hΘ hq'
  obtain ⟨e₀, f₀, hp, -⟩ := hΘ
  obtain ⟨-, h0, -, hs⟩ := quasiRMatrix_values C q hC hind hq hp
  refine ⟨?_, fun i => ?_⟩
  · rw [hf V hV W 0 y v hv w, GarsideBaxter.Transfer.cartanFactor_apply_of_mem hq h y W hw,
      TensorProduct.tmul_smul, map_smul, h0, map_one, Algebra.TensorProduct.one_def,
      Module.endTensorEndAlgHom_apply]
    rfl
  · rw [hf V hV W _ y v hv w, GarsideBaxter.Transfer.cartanFactor_apply_of_mem hq h y W hw,
      TensorProduct.tmul_smul, map_smul, hs i, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
      Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply]
    rfl

/-- Property. `R Δ(e_o) = Δ'(e_o) R` at every node of the affine diagram, degree by degree, on
type 1 modules, for `Δ e = e ⊗ 1 + k ⊗ e` and `R` the universal R-matrix, Cartan part included. -/
theorem rMatrixFamily_intertwines {h : ℂ} {R : EndFamily C q}
    (hR : IsRMatrixFamily C q h R) {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (hp : IsNodeZeroPair C q e₀ f₀) (V W : TypeOneModule C q)
    (hV : (⨆ y : I → ℤ, Borel.weightSpace C q (Borel.restrict C q V)
      (Borel.weightCharacter C q y)) = ⊤) (β : Option I → ℕ) (o : Option I) :
    let Φ := GarsideBaxter.Transfer.pairEnd (Borel.restrict C q V) W
    let S := R (Borel.restrict C q V) hV W
    let e := nodeE C q e₀ o
    let k := nodeK C q 1 o
    S β * Φ (k ⊗ₜ (e : QuantumLoop C q)) +
        (if β o = 0 then 0 else S (β - Pi.single o 1)) * Φ (e ⊗ₜ (1 : QuantumLoop C q)) =
      Φ ((1 : borel C q) ⊗ₜ (e : QuantumLoop C q)) * S β +
        Φ (e ⊗ₜ (k : QuantumLoop C q)) * if β o = 0 then 0 else S (β - Pi.single o 1) := by
  dsimp only
  obtain ⟨hh, Θ, hΘ, hf⟩ := hR
  obtain ⟨hu, hq', -⟩ := quasiRMatrix_existsUnique C q hC hind hq
  obtain rfl : Θ = quasiRMatrix C q := hu.unique hΘ hq'
  have hrel := GarsideBaxter.Transfer.rMatrix_exchange (quasiRMatrix_values C q hC hind hq hp).1 β o
  set Φ := GarsideBaxter.Transfer.pairEnd (Borel.restrict C q V) W
  set P := GarsideBaxter.Transfer.pairCartan V W h
  have hRP : ∀ γ, R (Borel.restrict C q V) hV W γ = Φ (quasiRMatrix C q γ) * P := fun γ =>
    GarsideBaxter.Transfer.ext_weightVectors fun y z v hv w hw => by
      rw [hf _ hV W γ y _ ((GarsideBaxter.Baxter.mem_weightSpace_restrict V _ _).2 hv) w,
        GarsideBaxter.Transfer.cartanFactor_apply_of_mem hq h y W hw, TensorProduct.tmul_smul,
        Module.End.mul_apply, GarsideBaxter.Transfer.pairCartan_tmul hq h hv hw]
      rfl
  have hγ := GarsideBaxter.Transfer.nodeE_mem_adWeight hp o
  set γ := GarsideBaxter.Loop.affineRoot C o
  have hk : ∀ s : ℤˣ, nodeK C q s o = GarsideBaxter.Transfer.torus C q ((s : ℤ) • γ) := fun s =>
    GarsideBaxter.Transfer.nodeK_eq_torus s o
  have h1 : P * Φ (nodeE C q e₀ o ⊗ₜ (1 : QuantumLoop C q)) =
      Φ (nodeE C q e₀ o ⊗ₜ (nodeK C q (-1) o : QuantumLoop C q)) * P := by
    rw [hk, Units.val_neg, Units.val_one, neg_smul, one_smul]
    exact GarsideBaxter.Transfer.pairCartan_mul_left hC hq hh hγ
  have h2 : P * Φ (nodeK C q 1 o ⊗ₜ (nodeE C q e₀ o : QuantumLoop C q)) =
      Φ ((1 : borel C q) ⊗ₜ (nodeE C q e₀ o : QuantumLoop C q)) * P := by
    have hP := GarsideBaxter.Transfer.pairCartan_mul_right (V := V) (W := W) hC hq hh hγ
    have e1 : nodeK C q 1 o ⊗ₜ[ℂ] (nodeE C q e₀ o : QuantumLoop C q) =
        (nodeK C q 1 o ⊗ₜ (1 : QuantumLoop C q)) *
          ((1 : borel C q) ⊗ₜ (nodeE C q e₀ o : QuantumLoop C q)) := by simp
    have hc : P * Φ (nodeK C q 1 o ⊗ₜ (1 : QuantumLoop C q)) =
        Φ (nodeK C q 1 o ⊗ₜ (1 : QuantumLoop C q)) * P := by
      have h0 := GarsideBaxter.Transfer.pairCartan_mul_left (V := V) (W := W) hC hq hh
        (a := nodeK C q 1 o) (γ := 0)
        (by rw [hk]; exact GarsideBaxter.Transfer.torus_mem_adWeight _)
      rwa [neg_zero, GarsideBaxter.Transfer.torus_zero] at h0
    rw [e1, map_mul, ← mul_assoc, hc, mul_assoc, hP, ← mul_assoc, ← map_mul]
    congr 2
    rw [hk, Units.val_one, one_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      GarsideBaxter.Transfer.torus_mul_torus, add_neg_cancel, GarsideBaxter.Transfer.torus_zero]
  have hif : (if β o = 0 then 0 else R (Borel.restrict C q V) hV W (β - Pi.single o 1)) =
      Φ (if β o = 0 then 0 else quasiRMatrix C q (β - Pi.single o 1)) * P := by
    split_ifs <;> simp [hRP]
  rw [hif, hRP, mul_assoc, h2, mul_assoc, h1, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    ← add_mul, ← map_add, hrel, map_add, add_mul, map_mul, map_mul, mul_assoc, mul_assoc]

omit hC hind hq in
variable {C q} in
/-- The operators `f₁₂`, `g₁₃` and `h₂₃` on `(V ⊗ M) ⊗ W`. -/
noncomputable def legs {V : ModuleCat.{0} (borel C q)} {M W : TypeOneModule C q}
    (f : Module.End ℂ (V ⊗[ℂ] M)) (g : Module.End ℂ (V ⊗[ℂ] W))
    (h : Module.End ℂ (Borel.restrict C q M ⊗[ℂ] W)) :
    Fin 3 → Module.End ℂ ((V ⊗[ℂ] M) ⊗[ℂ] W) :=
  ![f.rTensor W, (TensorProduct.rightComm ℂ V W M).conj (g.rTensor M),
    (TensorProduct.assoc ℂ V M W).symm.conj
      (((TensorProduct.congr (toRestrict M) (.refl ℂ W)).symm.conj h).lTensor V)]

/-- Property. The Yang–Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` on `(V ⊗ M) ⊗ W`, degree by
degree. -/
theorem rMatrixFamily_yangBaxter {h : ℂ} {R : EndFamily C q}
    (hR : IsRMatrixFamily C q h R) (V : ModuleCat.{0} (borel C q)) (M W : TypeOneModule C q)
    (hV : (⨆ y : I → ℤ, Borel.weightSpace C q V (Borel.weightCharacter C q y)) = ⊤)
    (hM : (⨆ y : I → ℤ, Borel.weightSpace C q (Borel.restrict C q M)
      (Borel.weightCharacter C q y)) = ⊤) (m n : Option I → ℕ) :
    let L β := legs (R V hV M (m - β)) (R V hV W β) (R (Borel.restrict C q M) hM W (n - β))
    ∑ β ∈ Finset.Iic (m ⊓ n), L β 0 * L β 1 * L β 2 =
      ∑ β ∈ Finset.Iic (m ⊓ n), L β 2 * L β 1 * L β 0 :=
  Checks.QuantumAffine.yangBaxter hC hind hq hR hV m n

/-- Value. The constant term of the trace is the dimension of the weight space times `q^{-(λ,·)}`:
the trace is the plain one, on weight spaces of any dimension. -/
theorem transferCoefficient_zero {h : ℂ} (hh : Complex.exp h = q) (V : ModuleCat.{0} (borel C q))
    (hV : (⨆ ω, Borel.weightSpace C q V ω) = ⊤) (W : TypeOneModule C q) (y : I → ℤ)
    [Module.Finite ℂ (Borel.weightSpace C q V (Borel.weightCharacter C q y))] :
    transferCoefficient C q hh V W 0 y =
      (Module.finrank ℂ (Borel.weightSpace C q V (Borel.weightCharacter C q y)) : ℂ) •
        cartanFactor C q h y W := by
  obtain ⟨e₀, f₀, hp, -⟩ := (quasiRMatrix_existsUnique C q hC hind hq).2.1
  have h0 := (quasiRMatrix_values C q hC hind hq hp).2.1
  rw [transferCoefficient, (twistedTrace_degree_zero C q _ h0 h V hV W y).2.1]

omit hind in
/-- Property. In a weight space only the degrees `mδ` have a trace, so nothing of `R` is left out
of the coefficients of the powers of `z`. -/
theorem weightTrace_degreePart {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (hp : IsNodeZeroPair C q e₀ f₀) (V : ModuleCat.{0} (borel C q))
    (hV : (⨆ ω, Borel.weightSpace C q V ω) = ⊤) (y : I → ℤ) {l : List (Option I)}
    (hl : ∀ m, (fun o => l.count o) ≠ imaginaryDegree C m) :
    weightTrace C q V y (l.map (nodeE C q e₀)).prod = 0 := by
  rw [GarsideBaxter.Transfer.weightTrace_eq]
  refine GarsideBaxter.Transfer.spaceTrace_eq_zero_of_adWeight hC hq hV
    (μ := GarsideBaxter.Transfer.degreeRoot C fun o => l.count o)
    (fun h => hl (l.count none) ?_)
    (GarsideBaxter.Transfer.mem_adWeight_of_mem_raisingSpan hp
      (Submodule.subset_span ⟨l, fun _ => rfl, rfl⟩)) _
  exact GarsideBaxter.Transfer.degreeRoot_injOn C (l.count none) rfl rfl
    (h.trans (GarsideBaxter.Transfer.degreeRoot_imaginaryDegree C _).symm)

/-- Property (the page's `t_{V_a}(z, u) = t_V(z a, u)`). A twist by `τ_a` multiplies the
coefficient of `z^m` by `a^m`. -/
theorem transferCoefficient_shift {h : ℂ} (hh : Complex.exp h = q) {a : ℂˣ}
    {M N : ModuleCat.{0} (borel C q)} (hMN : Borel.IsGradingTwist C q a M N)
    (W : TypeOneModule C q) (m : ℕ) (y : I → ℤ) :
    transferCoefficient C q hh N W m y = (a : ℂ) ^ m • transferCoefficient C q hh M W m y := by
  obtain ⟨e₀, f₀, hp, -⟩ := (quasiRMatrix_existsUnique C q hC hind hq).2.1
  exact GarsideBaxter.Transfer.transferCoefficient_of_isGradingTwist hMN
    (quasiRMatrix_values C q hC hind hq hp).1 h W m y

/-- Property. A tensor product of simple modules has exactly one highest weight and highest
monomial, and its highest weight space is a line. -/
theorem isTensorOfSimples_highest {W : TypeOneModule C q} (hW : IsTensorOfSimples C q W) :
    (∃! top : (I → ℤ) × (I × ℂˣ →₀ ℤ), IsHighestMonomial C q W top.1 top.2) ∧
      ∀ ω top, IsHighestMonomial C q W ω top →
        Module.finrank ℂ (QuantumAffine.weightSpace C q W ω) = 1 :=
  ⟨GarsideBaxter.Transfer.existsUnique_isHighestMonomial hC hind hq hW,
    fun _ _ => GarsideBaxter.Transfer.finrank_weightSpace_highest hC hind hq hW⟩

omit [Fintype I] [DecidableEq I] hC hind hq in
/-- Two homomorphisms that agree on the `k_i^{±1}` agree on their monomials. -/
theorem map_kMonomial_eq (φ ψ : QuantumAffine C q →ₐ[ℂ] QuantumLoop C q)
    (hk : ∀ s i, φ (k C q s i) = ψ (k C q s i)) (μ : I →₀ ℤ) :
    φ (kMonomial C q μ : (QuantumAffine C q)ˣ) = ψ (kMonomial C q μ : (QuantumAffine C q)ˣ) := by
  have h : Units.map (φ : QuantumAffine C q →* QuantumLoop C q) (kMonomial C q μ) =
      Units.map (ψ : QuantumAffine C q →* QuantumLoop C q) (kMonomial C q μ) := by
    unfold kMonomial
    erw [Finset.map_noncommProd, Finset.map_noncommProd]
    refine Finset.noncommProd_congr rfl (fun i _ => ?_) _
    rw [map_zpow, map_zpow, show Units.map (φ : QuantumAffine C q →* QuantumLoop C q)
      (kUnit C q i) =
      Units.map (ψ : QuantumAffine C q →* QuantumLoop C q) (kUnit C q i) from Units.ext (hk 1 i)]
  exact congrArg Units.val h

omit [Fintype I] [DecidableEq I] hC hind hq in
/-- Beck's brackets under two homomorphisms that agree on the `k_i^{±1}` and differ by scalars on
the currents. -/
theorem map_bracket_eq (φ ψ : QuantumAffine C q →ₐ[ℂ] QuantumLoop C q) (c d : ℂ) (s : ℤˣ)
    (r : ℤ) (hk : ∀ t i, φ (k C q t i) = ψ (k C q t i))
    (h0 : ∀ i, φ (x C q s i 0) = c • ψ (x C q s i 0))
    (hr : ∀ j, φ (x C q s j r) = d • ψ (x C q s j r)) (l : List I) (j : I) :
    φ (l.foldr (wOperator C q s) (x C q s j r)) =
      (c ^ l.length * d) • ψ (l.foldr (wOperator C q s) (x C q s j r)) := by
  induction l with
  | nil => simp [hr]
  | cons i l ih =>
    simp only [List.foldr_cons, wOperator, map_sub, map_mul, hk, h0, ih, smul_mul_assoc,
      mul_smul_comm, smul_smul, smul_sub, List.length_cons, pow_succ]
    congr 2 <;> ring

omit hC hind hq in
/-- Property. The grading: an endomorphism `τ_a` that multiplies each current of mode `r` by
`a^r` and fixes the `k_i` multiplies `e_0` by `a` and `f_0` by `a⁻¹`, so `deg e_0 = -deg f_0 = 1`.
-/
theorem nodeZeroPair_grading {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (h : IsNodeZeroPair C q e₀ f₀) (a : ℂˣ) (τ : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q)
    (hx : ∀ s i r, τ (toLoop C q (x C q s i r)) = ((a ^ r : ℂˣ) : ℂ) • toLoop C q (x C q s i r))
    (hk : ∀ s i, τ (toLoop C q (k C q s i)) = toLoop C q (k C q s i)) :
    τ (e₀ : QuantumLoop C q) = (a : ℂ) • (e₀ : QuantumLoop C q) ∧
      τ f₀ = ((a⁻¹ : ℂˣ) : ℂ) • f₀ := by
  obtain ⟨l, j, -, ⟨u, hu⟩, ⟨v, hv⟩, -⟩ := h
  have hb := fun s r => map_bracket_eq C q (τ.comp (toLoop C q)) (toLoop C q) 1
    ((a ^ r : ℂˣ) : ℂ) s r hk (fun i => by simp [hx]) (fun i => hx s i r) l j
  simp only [AlgHom.comp_apply, one_pow, one_mul] at hb
  have hθ : ∀ s, τ (toLoop C q (kTheta C q l j s)) = toLoop C q (kTheta C q l j s) := fun s =>
    map_kMonomial_eq C q (τ.comp (toLoop C q)) (toLoop C q) hk _
  constructor
  · rw [hu, map_smul, eZero, map_mul, map_mul, hb, hθ, smul_mul_assoc, zpow_one, smul_comm]
  · rw [hv, map_smul, fZero, map_mul, map_mul, hb, hθ, mul_smul_comm, zpow_neg_one, smul_comm]

/-- Property. Chari's involution: an endomorphism that sends each `x^±_{i,r}` to a fixed nonzero
multiple (`-1` for `ω̂`) of `x^∓_{i,-r}` and inverts the `k_i` sends `e_0` into `ℂ^* f_0`. -/
theorem nodeZeroPair_involution {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (h : IsNodeZeroPair C q e₀ f₀) (c : ℂˣ) (ω : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q)
    (hx : ∀ s i r, ω (toLoop C q (x C q s i r)) = (c : ℂ) • toLoop C q (x C q (-s) i (-r)))
    (hk : ∀ s i, ω (toLoop C q (k C q s i)) = toLoop C q (k C q (-s) i)) :
    ∃ d : ℂˣ, ω (e₀ : QuantumLoop C q) = (d : ℂ) • f₀ := by
  obtain ⟨d, hd0, hd⟩ := Loop.exists_flip_nodeE hC hind hq h
  obtain ⟨l, j, -, ⟨u, hu⟩, -, -⟩ := h
  have hfx : ∀ s i r, Loop.flip C q (toLoop C q (x C q s i r)) = toLoop C q (x C q (-s) i (-r)) :=
    fun s i r => Loop.flip_xgen s i r
  have hfk : ∀ s i, Loop.flip C q (toLoop C q (k C q s i)) = toLoop C q (k C q (-s) i) :=
    fun s i => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact Loop.flip_kgen i
    · have h' := congrArg (Loop.flip C q) (Loop.flip_kgen (C := C) (q := q) i)
      rw [Loop.flip_flip] at h'
      rw [neg_neg]
      exact h'.symm
  have hk' : ∀ s i, (ω.comp (toLoop C q)) (k C q s i) =
      ((Loop.flip C q).comp (toLoop C q)) (k C q s i) := fun s i => (hk s i).trans (hfk s i).symm
  have hx' : ∀ s i r, (ω.comp (toLoop C q)) (x C q s i r) =
      (c : ℂ) • ((Loop.flip C q).comp (toLoop C q)) (x C q s i r) := fun s i r => by
    simpa [hfx] using hx s i r
  have e1 := map_bracket_eq C q (ω.comp (toLoop C q)) ((Loop.flip C q).comp (toLoop C q)) c c (-1) 1
    hk' (fun i => hx' _ i 0) (fun i => hx' _ i 1) l j
  have e2 : ω (toLoop C q (kTheta C q l j (-1))) =
      Loop.flip C q (toLoop C q (kTheta C q l j (-1))) :=
    map_kMonomial_eq C q (ω.comp (toLoop C q)) ((Loop.flip C q).comp (toLoop C q)) hk' _
  simp only [AlgHom.comp_apply] at e1
  have e3 : ω (e₀ : QuantumLoop C q) =
      ((c : ℂ) ^ l.length * c) • Loop.flip C q (e₀ : QuantumLoop C q) := by
    rw [hu, eZero, map_smul, map_smul, map_mul, map_mul, map_mul, e1, e2, smul_mul_assoc, smul_comm]
  refine ⟨c ^ l.length * c * Units.mk0 _ (hd0 none), ?_⟩
  rw [e3, show Loop.flip C q (e₀ : QuantumLoop C q) = d none • f₀ from hd none, smul_smul]
  simp

/-- Property (the page's definition). `U_q(b⁻) = ω̂(U_q(b))`, where `ω̂` is Chari's involution. -/
theorem oppositeBorel_involution (c : ℂˣ) (ω : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q)
    (hx : ∀ s i r, ω (toLoop C q (x C q s i r)) = (c : ℂ) • toLoop C q (x C q (-s) i (-r)))
    (hk : ∀ s i, ω (toLoop C q (k C q s i)) = toLoop C q (k C q (-s) i)) :
    FurtherTheory.oppositeBorel C q = (borel C q).map ω := by
  obtain ⟨e₀, f₀, hp⟩ := GarsideBaxter.Loop.exists_isNodeZeroPair (C := C) hC hind hq
  obtain ⟨d, hd⟩ := nodeZeroPair_involution C q hC hind hq hp c ω hx hk
  exact FurtherTheory.oppositeBorel_eq_map hC hind hq hp ω hk (c := fun o => o.elim d fun _ => c)
    (Option.rec hd fun i => (hx 1 i 0).trans (by rw [neg_zero]; rfl))

/-- Example. The page's involution exists, with `ω̂(x^±_{i,m}) = -x^∓_{i,-m}` and
`ω̂(φ^±_{i,m}) = φ^∓_{i,-m}`, and `U_q(b⁻) = ω̂(U_q(b))`. -/
theorem oppositeBorel_chari : ∃ ω : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q, (∀ u, ω (ω u) = u) ∧
    (∀ s i m, ω (toLoop C q (x C q s i m)) = -toLoop C q (x C q (-s) i (-m)) ∧
      ω (toLoop C q (phi C q s i m)) = toLoop C q (phi C q (-s) i (-m))) ∧
    FurtherTheory.oppositeBorel C q = (borel C q).map ω :=
  ⟨Loop.chari C q, Loop.chari_chari, fun s i m => ⟨Loop.chari_xgen s i m, Loop.chari_phiGen s i m⟩,
    oppositeBorel_involution C q hC hind hq (-1) _
      (fun s i r => (Loop.chari_xgen s i r).trans (by simp [Loop.xgen]))
      fun s i => by simpa [Loop.phiGen, phi_zero] using Loop.chari_phiGen (C := C) (q := q) s i 0⟩

/-- Property (the page's generators). `U_q(b⁻)` contains the `x^-_{i,-m}` and `φ^-_{i,-m}`, `m ≥ 0`,
and the `x^+_{i,-m}`, `m > 0`. -/
theorem oppositeBorel_modes (i : I) (m : ℕ) :
    toLoop C q (x C q (-1) i (-m)) ∈ FurtherTheory.oppositeBorel C q ∧
      toLoop C q (phi C q (-1) i (-m)) ∈ FurtherTheory.oppositeBorel C q ∧
        toLoop C q (x C q 1 i (-(m + 1))) ∈ FurtherTheory.oppositeBorel C q := by
  rw [oppositeBorel_involution C q hC hind hq 1 (GarsideBaxter.Loop.swap C q)
    (fun s i r => by simp) GarsideBaxter.Loop.swap_k]
  exact ⟨⟨_, GarsideBaxter.Borel.xPlus_mem_borel hC hind hq i (Int.natCast_nonneg m),
      GarsideBaxter.Loop.swap_x 1 i m⟩,
    ⟨_, GarsideBaxter.Borel.phi_mem_borel hC hind hq i m, (GarsideBaxter.Loop.swap_mk _).trans
      (GarsideBaxter.Loop.lift_swapGen_freePhi 1 i m)⟩,
    ⟨_, GarsideBaxter.Borel.xMinus_mem_borel hC hind hq i (r := m + 1) (by omega), by simp⟩⟩

omit [Fintype I] [DecidableEq I] hC hind hq in
/-- Example. The shifts `τ_a` of the quantum loop algebra exist. -/
theorem exists_loopShift (a : ℂˣ) : ∃ τ : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q,
    (∀ s i r, τ (toLoop C q (x C q s i r)) = ((a ^ r : ℂˣ) : ℂ) • toLoop C q (x C q s i r)) ∧
      ∀ s i, τ (toLoop C q (k C q s i)) = toLoop C q (k C q s i) := by
  refine ⟨Loop.scale C q a, fun s i r => Loop.scale_xgen a s i r, fun s i => ?_⟩
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact Loop.scale_kgen a i
  · exact congrArg Units.val (eq_inv_of_mul_eq_one_left
      (show Units.map (Loop.scale C q a : QuantumLoop C q →* QuantumLoop C q) (Loop.kgen C q i)⁻¹ *
        Loop.kgen C q i = 1 by
        rw [map_inv, show Units.map (Loop.scale C q a : QuantumLoop C q →* QuantumLoop C q)
          (Loop.kgen C q i) = Loop.kgen C q i from Units.ext (Loop.scale_kgen a i),
          inv_mul_cancel]))

end node

section page

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  {h : ℂ} (hh : Complex.exp h = q) (W : TypeOneModule C q)

/-- Property (the page's `t_W = t_V + t_{V'}`). The coefficients add on extensions. -/
theorem transferCoefficient_exact {N V P : ModuleCat.{0} (borel C q)}
    (hV : Borel.IsCategoryO C q V) (f : N →ₗ[borel C q] V) (g : V →ₗ[borel C q] P)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    (m : ℕ) (y : I → ℤ) :
    transferCoefficient C q hh V W m y =
      transferCoefficient C q hh N W m y + transferCoefficient C q hh P W m y := by
  simp only [transferCoefficient, twistedTrace, GarsideBaxter.Transfer.weightTrace_eq,
    GarsideBaxter.Transfer.spaceTrace_add_of_exact hV f g hf hg hex, ← add_mul]
  congr 1
  generalize quasiRMatrix C q (imaginaryDegree C m) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul b x => simp
  | add s t hs ht => simp only [map_add, hs, ht]; abel

include hC hind hq in
/-- Property (the page's `t_{V⊗V'} = t_V t_{V'}`). The coefficient of `u^y z^n` of a tensor
product is the sum over the pairs of degrees and of weights of the products. -/
theorem transferCoefficient_tensorProduct {M N T : ModuleCat.{0} (borel C q)}
    (hM : Borel.IsCategoryO C q M) (hN : Borel.IsCategoryO C q N) (hTO : Borel.IsCategoryO C q T)
    (hT : Borel.IsTensorProduct C q ![M, N] T)
    (hlat : ∀ ω, Borel.weightSpace C q M ω ≠ ⊥ → ∃ y, ω = Borel.weightCharacter C q y)
    (n : ℕ) (y : I → ℤ) {S : Finset ((I → ℤ) × (I → ℤ))} (hS : ∀ p ∈ S, p.1 + p.2 = y)
    (hS' : ∀ y₁ y₂, y₁ + y₂ = y → Borel.weightSpace C q M (Borel.weightCharacter C q y₁) ≠ ⊥ →
      Borel.weightSpace C q N (Borel.weightCharacter C q y₂) ≠ ⊥ → (y₁, y₂) ∈ S) :
    transferCoefficient C q hh T W n y = ∑ m ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ p ∈ S,
      transferCoefficient C q hh M W m.1 p.1 * transferCoefficient C q hh N W m.2 p.2 := by
  obtain ⟨e₀, f₀, hp, -⟩ := (quasiRMatrix_existsUnique C q hC hind hq).2.1
  have hΘ := (quasiRMatrix_values C q hC hind hq hp).1
  exact GarsideBaxter.Transfer.transferCoefficient_tensor hC hq
    ((GarsideBaxter.Transfer.isNodeSystem_of_isNodeZeroPair hC hind hq hp).detectsLowering hq)
    hΘ h hM hN hTO hT hlat W n y hS hS'

include hq in
/-- The weights of the lattice that occur in a finite-dimensional module. -/
theorem finite_latticeWeights (V : ModuleCat.{0} (borel C q)) [Module.Finite ℂ V] :
    {y : I → ℤ | Borel.weightSpace C q V (Borel.weightCharacter C q y) ≠ ⊥}.Finite :=
  (WellFoundedGT.finite_ne_bot_of_iSupIndep
    (GarsideBaxter.Borel.iSupIndep_weightSpace C q V)).preimage
      (weightCharacter_inj C q hq).injOn

include hC hind hq in
/-- Property. For finite-dimensional modules `t_{V⊗V'}(z, u) = t_V(z, u) t_{V'}(z, u)` at every
point of the torus. -/
theorem transferMatrix_tensorProduct {M N T : ModuleCat.{0} (borel C q)}
    [Module.Finite ℂ M] [Module.Finite ℂ N] [Module.Finite ℂ T]
    (hM : Borel.IsCategoryO C q M) (hN : Borel.IsCategoryO C q N) (hTO : Borel.IsCategoryO C q T)
    (hT : Borel.IsTensorProduct C q ![M, N] T)
    (hlat : ∀ ω, Borel.weightSpace C q M ω ≠ ⊥ → ∃ y, ω = Borel.weightCharacter C q y)
    (u : I → ℂˣ) (n : ℕ) :
    (transferMatrix C q hh T u n).1 W = ∑ m ∈ Finset.HasAntidiagonal.antidiagonal n,
      (transferMatrix C q hh M u m.1).1 W * (transferMatrix C q hh N u m.2).1 W := by
  classical
  set P := (finite_latticeWeights C q hq M).toFinset ×ˢ (finite_latticeWeights C q hq N).toFinset
  set χ : (I → ℤ) → ℂ := fun y => ((∏ i, u i ^ y i : ℂˣ) : ℂ) with hχdef
  have hχ : ∀ y y', χ (y + y') = χ y * χ y' := fun y y' => by
    simp only [hχdef, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]
  have hbot : ∀ (V : ModuleCat.{0} (borel C q)) [Module.Finite ℂ V] (m : ℕ),
      (transferMatrix C q hh V u m).1 W =
        ∑ y ∈ (finite_latticeWeights C q hq V).toFinset,
          χ y • transferCoefficient C q hh V W m y := fun V _ m => by
    rw [transferMatrix_eval]
    refine finsum_eq_sum_of_support_subset _ fun y hy => ?_
    rw [Set.Finite.coe_toFinset]
    exact fun hb => hy (by
      show _ • _ = _
      rw [transferCoefficient_of_bot C q hh V W m y hb, smul_zero])
  have hco : ∀ y, transferCoefficient C q hh T W n y =
      ∑ m ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ p ∈ P with p.1 + p.2 = y,
        transferCoefficient C q hh M W m.1 p.1 * transferCoefficient C q hh N W m.2 p.2 :=
    fun y => transferCoefficient_tensorProduct C q hC hind hq hh W hM hN hTO hT hlat n y
      (fun p hp => (Finset.mem_filter.1 hp).2)
      fun y₁ y₂ e h₁ h₂ => Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨(Set.Finite.mem_toFinset _).2 h₁, (Set.Finite.mem_toFinset _).2 h₂⟩,
          e⟩
  calc (transferMatrix C q hh T u n).1 W
      = ∑ y ∈ P.image (fun p => p.1 + p.2), χ y • transferCoefficient C q hh T W n y := by
        rw [transferMatrix_eval]
        refine finsum_eq_sum_of_support_subset _ fun y hy => ?_
        by_contra hne
        refine hy ?_
        show _ • _ = _
        rw [hco y, Finset.sum_eq_zero fun m _ => ?_, smul_zero]
        rw [Finset.filter_false_of_mem fun p hp e => hne (Finset.mem_image.2 ⟨p, hp, e⟩),
          Finset.sum_empty]
    _ = ∑ m ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ y ∈ P.image (fun p => p.1 + p.2),
          ∑ p ∈ P with p.1 + p.2 = y, χ (p.1 + p.2) •
            (transferCoefficient C q hh M W m.1 p.1 * transferCoefficient C q hh N W m.2 p.2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hco y, Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
    _ = _ := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp),
          hbot M, hbot N, Finset.sum_mul_sum, Finset.sum_product]
        exact Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => by
          rw [hχ, smul_mul_smul_comm]

include hq in
/-- Property. Transfer matrices of finite-dimensional modules add on extensions. -/
theorem transferMatrix_exact {N V P : ModuleCat.{0} (borel C q)}
    [Module.Finite ℂ N] [Module.Finite ℂ V] [Module.Finite ℂ P]
    (hV : Borel.IsCategoryO C q V) (f : N →ₗ[borel C q] V) (g : V →ₗ[borel C q] P)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    (u : I → ℂˣ) (m : ℕ) :
    (transferMatrix C q hh V u m).1 W =
      (transferMatrix C q hh N u m).1 W + (transferMatrix C q hh P u m).1 W := by
  rw [transferMatrix_eval, transferMatrix_eval, transferMatrix_eval,
    ← finsum_add_distrib ((transferCoefficient_finite_support C q hh N W hq m).subset
        fun y hy h0 => hy (by simp [h0]))
      ((transferCoefficient_finite_support C q hh P W hq m).subset fun y hy h0 =>
        hy (by simp [h0]))]
  exact finsum_congr fun y => by
    rw [transferCoefficient_exact C q hh W hV f g hf hg hex, smul_add]

include hC hind hq in
/-- Property. The transfer matrix is an element of `U_q(b⁻)`: the coefficient of `u^y z^m` is one
combination of products of the `f_o`, the same for all `W`, times the Cartan part. -/
theorem transferCoefficient_mem (V : ModuleCat.{0} (borel C q)) (m : ℕ) (y : I → ℤ) :
    ∃ (e₀ : borel C q) (f₀ : QuantumLoop C q) (X : QuantumLoop C q), IsNodeZeroPair C q e₀ f₀ ∧
      X ∈ Algebra.adjoin ℂ (Set.range (nodeF C q f₀)) ∧
      ∀ W : TypeOneModule C q, transferCoefficient C q hh V W m y =
        W.loopEnd X * cartanFactor C q h y W := by
  obtain ⟨e₀, f₀, hp, h0, hmem, -⟩ := (quasiRMatrix_existsUnique C q hC hind hq).2.1
  set Φ : borel C q ⊗[ℂ] QuantumLoop C q →ₗ[ℂ] QuantumLoop C q :=
    TensorProduct.lift ((LinearMap.lsmul ℂ (QuantumLoop C q)).comp (weightTrace C q V y))
  refine ⟨e₀, f₀, Φ (quasiRMatrix C q (imaginaryDegree C m)), hp,
    (Submodule.span_le (p := (Algebra.adjoin ℂ (Set.range (nodeF C q f₀))).toSubmodule.comap Φ)).2
      ?_ (hmem _), fun W => ?_⟩
  · rintro _ ⟨l, l', -, -, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Subalgebra.mem_toSubmodule, Φ,
      TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.lsmul_apply]
    exact Subalgebra.smul_mem _ (Subalgebra.list_prod_mem _ fun x hx => by
      obtain ⟨o, -, rfl⟩ := List.mem_map.1 hx
      exact Algebra.subset_adjoin ⟨o, rfl⟩) _
  · rw [transferCoefficient, twistedTrace]
    congr 1
    generalize quasiRMatrix C q (imaginaryDegree C m) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b x => simp [Φ]
    | add s t hs ht => simp only [map_add, hs, ht]

include hC hq hh in
/-- Property. The Cartan part at `y = α_i` is the action of `k_i⁻¹`, an element of `U_q(b⁻)`. -/
theorem cartanFactor_simpleRoot (i : I) :
    cartanFactor C q h (C.toWeight (Pi.single i 1)) W =
      W.loopEnd (toLoop C q (QuantumAffine.k C q (-1) i)) := by
  refine GarsideBaxter.Transfer.ext_of_iSup_eq_top W.typeOne.2 fun z w hw => ?_
  rw [GarsideBaxter.Transfer.cartanFactor_apply_of_mem hq h _ W hw,
    GarsideBaxter.Baxter.loopEnd_toLoop_apply]
  have h1 : QuantumAffine.k C q 1 i • w = ((qPow C q i ^ z i : ℂˣ) : ℂ) • w := hw i
  have h2 : QuantumAffine.k C q (-1) i • w = (((qPow C q i ^ z i)⁻¹ : ℂˣ) : ℂ) • w := by
    have hk : QuantumAffine.k C q (-1) i * QuantumAffine.k C q 1 i = 1 := by
      simpa using QuantumAffine.k_mul_k_neg (C := C) (q := q) (-1) i
    have e := congrArg (QuantumAffine.k C q (-1) i • ·) h1
    simp only [← mul_smul, hk, one_smul, smul_comm (QuantumAffine.k C q (-1) i)] at e
    conv_rhs => rw [e]
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  rw [h2, weightPairing_toWeight C hC.det_cartan_pos.ne']
  congr 1
  rw [← zpow_neg, qPow, ← zpow_natCast, ← zpow_mul, Units.val_zpow_eq_zpow_val, ← hh,
    ← Complex.exp_int_mul]
  congr 1
  simp [CartanDatum.form, Pi.single_apply]
  ring

include hC hind hq in
/-- Value (the page's example). The transfer matrix of the line `L(λ̄)` of a weight `λ` is the
monomial `u^λ q^{-(λ,·)}`; `q^{-(ω_i,·)}` is the page's `k̃_i⁻¹`. -/
theorem transferMatrix_line {V : ModuleCat.{0} (borel C q)} {y : I → ℤ}
    (hV : Borel.IsSimpleOfLWeight C q V (Borel.constantLWeight (Borel.weightCharacter C q y)))
    (m : ℕ) (z : I → ℤ) :
    ((transferMatrix C q hh V).coeff m z).1 W =
      if m = 0 ∧ z = y then cartanFactor C q h y W else 0 := by
  obtain ⟨e₀, f₀, hp, -⟩ := (quasiRMatrix_existsUnique C q hC hind hq).2.1
  exact GarsideBaxter.Transfer.transferCoefficient_constant hC hind hq (h := h) (W := W)
    (quasiRMatrix_values C q hC hind hq hp).1 hV m z

include hC hind hq in
/-- Value. At a point `u` of the torus this is `∏ u_i^{λ_i} q^{-(λ,·)}`, without powers of `z`. -/
theorem transferMatrix_constant {V : ModuleCat.{0} (borel C q)} {y : I → ℤ}
    (hV : Borel.IsSimpleOfLWeight C q V (Borel.constantLWeight (Borel.weightCharacter C q y)))
    (u : I → ℂˣ) (m : ℕ) :
    (transferMatrix C q hh V u m).1 W =
      if m = 0 then ((∏ i, u i ^ y i : ℂˣ) : ℂ) • cartanFactor C q h y W else 0 := by
  have hco := fun W => transferMatrix_line C q hC hind hq hh W hV m
  have h0 (z) (hz : z ≠ y) : (transferMatrix C q hh V).coeff m z = 0 :=
    Subtype.ext (funext fun W => (hco W z).trans (if_neg fun e => hz e.2))
  rw [show transferMatrix C q hh V u m = _ from
    finsum_eq_single _ y fun z hz => by rw [h0 z hz, smul_zero]]
  refine (congrArg (((∏ i, u i ^ y i : ℂˣ) : ℂ) • ·) (hco W y)).trans ?_
  split_ifs <;> simp_all

include hC hind hq in
/-- Value (the page's example). At a simple root this is `t_{L(ᾱ_i)} = v_i k_i⁻¹`. -/
theorem transferMatrix_constant_simpleRoot {V : ModuleCat.{0} (borel C q)} (i : I)
    (hV : Borel.IsSimpleOfLWeight C q V (Borel.constantLWeight
      (Borel.weightCharacter C q fun j => C.cartan j i))) (u : I → ℂˣ) :
    (transferMatrix C q hh V u 0).1 W =
      ((∏ j, u j ^ C.cartan j i : ℂˣ) : ℂ) • W.loopEnd (toLoop C q (k C q (-1) i)) := by
  rw [transferMatrix_constant C q hC hind hq hh W hV, if_pos rfl,
    ← cartanFactor_simpleRoot C q hC hq hh]
  congr 3
  exact funext fun j => by simp [CartanDatum.toWeight_apply, Pi.single_apply]

include hC hind hq in
/-- Example. `U_q(b⁻)` lies in its completion: it acts faithfully on the type 1 modules. -/
theorem oppositeBorel_embeds :
    ∃ ι : FurtherTheory.oppositeBorel C q →ₐ[ℂ] FurtherTheory.completedBorel C q,
      Function.Injective ι ∧ ∀ X W, (ι X).1 W = W.loopEnd X :=
  ⟨((AlgHom.pi fun W : TypeOneModule C q => W.loopEnd).comp
      (FurtherTheory.oppositeBorel C q).val).codRestrict _
        fun X => (le_sup_left : _ ≤ FurtherTheory.completedBorel C q) ⟨X, X.2, rfl⟩,
    fun X Y e => Subtype.ext (FurtherTheory.eq_of_mem_oppositeBorel hC hind hq X.2 Y.2
      (congrFun (congrArg Subtype.val e))), fun _ _ => rfl⟩

include hC hq in
/-- Example. The page's `e^{hω}`, `ω ∈ P ⊗ ℂ`, are coefficients of series: every `t ∈ (ℂˣ)^I` gives
one that is `∏ t_i^{ν_i}` on the vectors of weight `ν`. -/
theorem borelSeries_torus (t : I → ℂˣ) :
    ∃ T : FurtherTheory.BorelSeries C q, ∀ (W : TypeOneModule C q) (ν : I → ℤ),
      ∀ w ∈ QuantumAffine.weightSpace C q W ν,
        (T.coeff 0 0).1 W w = ((∏ i, t i ^ ν i : ℂˣ) : ℂ) • w :=
  let ⟨T, hT, h⟩ := FurtherTheory.exists_mem_completedBorel_torus hC hq t
  ⟨⟨fun _ _ => ⟨T, hT⟩⟩, h⟩

/-- Property. A coefficient of a series is given on all type 1 modules at once: it commutes with
their homomorphisms. -/
theorem borelSeries_natural (T : FurtherTheory.BorelSeries C q) (m : ℕ) (y : I → ℤ)
    {W W' : TypeOneModule C q} (f : W →ₗ[QuantumAffine C q] W') (w : W) :
    f ((T.coeff m y).1 W w) = (T.coeff m y).1 W' (f w) :=
  FurtherTheory.map_apply_of_mem_completedBorel (T.coeff m y).2 f w

include hC hind hq in
/-- Property. The coefficient of `z^m u^λ` is the product of exactly one element of `U_q(b⁻)` with
`q^{-(λ,·)}`, for every module `V` over the Borel algebra. -/
theorem transferMatrix_existsUnique (V : ModuleCat.{0} (borel C q)) (m : ℕ) (y : I → ℤ) :
    ∃! X : FurtherTheory.oppositeBorel C q, ∀ W : TypeOneModule C q,
      ((transferMatrix C q hh V).coeff m y).1 W = W.loopEnd X * cartanFactor C q h y W := by
  obtain ⟨X, hX, hW⟩ := FurtherTheory.exists_transferCoefficient_eq hh V m y
  refine ⟨⟨X, hX⟩, hW, fun Y hY => Subtype.ext (FurtherTheory.eq_of_mem_oppositeBorel hC hind hq Y.2
    hX fun W => ?_)⟩
  have hc : cartanFactor C q h y W * cartanFactor C q h (-y) W = 1 :=
    GarsideBaxter.Transfer.ext_of_iSup_eq_top W.typeOne.2 fun z w hw => by
      have hp : weightPairing C (-y) z = -weightPairing C y z := by
        have := (weightPairing_add C y (-y) z z).1
        rw [add_neg_cancel] at this
        have h0 : weightPairing C 0 z = 0 := by simp [weightPairing, ← Pi.zero_def]
        linarith
      rw [Module.End.mul_apply, GarsideBaxter.Transfer.cartanFactor_apply_of_mem hq h _ W hw,
        map_smul, GarsideBaxter.Transfer.cartanFactor_apply_of_mem hq h _ W hw, smul_smul,
        ← Complex.exp_add, hp]
      simp
  have h1 := congrArg (· * cartanFactor C q h (-y) W) ((hY W).symm.trans (hW W))
  simpa [mul_assoc, hc] using h1

include hq in
/-- Property. The values at the points of the torus determine the transfer matrix of a
finite-dimensional module, a finite sum in `u`. -/
theorem transferMatrix_ext {V V' : ModuleCat.{0} (borel C q)} [Module.Finite ℂ V]
    [Module.Finite ℂ V'] (e : ∀ u m, transferMatrix C q hh V u m = transferMatrix C q hh V' u m) :
    transferMatrix C q hh V = transferMatrix C q hh V' := by
  have hfin : ∀ (V : ModuleCat.{0} (borel C q)) [Module.Finite ℂ V] (m : ℕ),
      (Function.support ((transferMatrix C q hh V).coeff m)).Finite := fun V _ m =>
    (finite_latticeWeights C q hq V).subset fun y hy hb =>
      hy (Subtype.ext (funext fun W => transferCoefficient_of_bot C q hh V W m y hb))
  exact FurtherTheory.BorelSeries.ext_eval (hfin V) (hfin V') e

end page

section wholeTrace

variable {h : ℂ}

/-- Property. The transfer matrix is the twisted trace of the universal R-matrix over the whole
module: its matrix coefficient at `ψ`, `w` is the trace of
`v ↦ (Id ⊗ ψ) ((K ⊗ 1) R_{mδ} (v ⊗ w))`, `K` multiplying the vectors of weight `y` by `u^y`. -/
theorem transferMatrix_eq_trace (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (hh : Complex.exp h = q)
    {R : EndFamily C q}
    (hR : IsRMatrixFamily C q h R) (V : ModuleCat.{0} (borel C q)) [Module.Finite ℂ V]
    (hV : (⨆ y : I → ℤ, Borel.weightSpace C q V (Borel.weightCharacter C q y)) = ⊤)
    (W : TypeOneModule C q) (u : I → ℂˣ) (K : Module.End ℂ V)
    (hK : ∀ y : I → ℤ, ∀ v ∈ Borel.weightSpace C q V (Borel.weightCharacter C q y),
      K v = ((∏ i, u i ^ y i : ℂˣ) : ℂ) • v)
    (m : ℕ) (ψ : W →ₗ[ℂ] ℂ) (w : W) :
    ψ ((transferMatrix C q hh V u m).1 W w) =
      LinearMap.trace ℂ V (K ∘ₗ (TensorProduct.rid ℂ V).toLinearMap ∘ₗ ψ.lTensor V ∘ₗ
        R V hV W (imaginaryDegree C m) ∘ₗ (TensorProduct.mk ℂ V W).flip w) := by
  classical
  obtain ⟨-, Θ, hΘ, hf⟩ := hR
  obtain ⟨hu, hq', -⟩ := quasiRMatrix_existsUnique C q hC hind hq
  obtain rfl : Θ = quasiRMatrix C q := hu.unique hΘ hq'
  set p : (I → ℤ) → Submodule ℂ V :=
    fun y => Borel.weightSpace C q V (Borel.weightCharacter C q y)
  have hind' : iSupIndep p :=
    (GarsideBaxter.Borel.iSupIndep_weightSpace C q V).comp (weightCharacter_inj C q hq)
  have htop : ⨆ ω, Borel.weightSpace C q V ω = ⊤ :=
    eq_top_iff.2 (hV.ge.trans (iSup_le fun y =>
      le_iSup (Borel.weightSpace C q V) (Borel.weightCharacter C q y)))
  set s := (finite_latticeWeights C q hq V).toFinset
  set f : Module.End ℂ V := K ∘ₗ (TensorProduct.rid ℂ V).toLinearMap ∘ₗ ψ.lTensor V ∘ₗ
    R V hV W (imaginaryDegree C m) ∘ₗ (TensorProduct.mk ℂ V W).flip w
  have hblock : ∀ y, GarsideBaxter.Transfer.blockTrace p y f =
      ((∏ i, u i ^ y i : ℂˣ) : ℂ) * ψ (transferCoefficient C q hh V W m y w) := by
    intro y
    have hKp : ∀ v : V, componentProjection p y (K v) =
        ((∏ i, u i ^ y i : ℂˣ) : ℂ) • componentProjection p y v := fun v => by
      refine LinearMap.congr_fun (f := componentProjection p y ∘ₗ K)
        (g := ((∏ i, u i ^ y i : ℂˣ) : ℂ) • componentProjection p y)
        (GarsideBaxter.Transfer.ext_of_iSup_eq_top hV fun z x hx => ?_) v
      rw [LinearMap.comp_apply, hK z x hx, map_smul, LinearMap.smul_apply]
      rcases eq_or_ne z y with rfl | hne
      · rfl
      · simp [GarsideBaxter.Transfer.componentProjection_apply_of_ne hind' hV hne hx]
    set c := ((∏ i, u i ^ y i : ℂˣ) : ℂ)
    set w' := cartanFactor C q h y W w
    rw [transferCoefficient, twistedTrace, Module.End.mul_apply]
    show LinearMap.trace ℂ (p y) (componentProjection p y ∘ₗ f ∘ₗ (p y).subtype) = _
    have e : componentProjection p y ∘ₗ f ∘ₗ (p y).subtype =
        c • (TensorProduct.lift
          ((LinearMap.lsmul ℂ ((p y) →ₗ[ℂ] p y)).flip.compl₁₂
            (LinearMap.lcomp ℂ (p y) (p y).subtype ∘ₗ
              LinearMap.llcomp ℂ V V (p y) (componentProjection p y) ∘ₗ
              (Algebra.lsmul ℂ ℂ V).toLinearMap)
            (ψ ∘ₗ LinearMap.applyₗ w' ∘ₗ W.loopEnd.toLinearMap))
          (quasiRMatrix C q (imaginaryDegree C m))) := by
      refine LinearMap.ext fun v => ?_
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, f, LinearMap.flip_apply,
        TensorProduct.mk_apply, hf V hV W (imaginaryDegree C m) y v v.2 w, hKp,
        LinearMap.smul_apply]
      congr 1
      generalize quasiRMatrix C q (imaginaryDegree C m) = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul b x => simp [Module.endTensorEndAlgHom_apply, w']
      | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    rw [e, map_smul, smul_eq_mul]
    congr 1
    have hproj : ∀ v, componentProjection p y v =
        componentProjection (Borel.weightSpace C q V) (Borel.weightCharacter C q y) v := fun v => by
      refine LinearMap.congr_fun (GarsideBaxter.Transfer.ext_of_iSup_eq_top hV fun z x hx => ?_) v
      refine Subtype.ext ?_
      rcases eq_or_ne z y with rfl | hne
      · rw [GarsideBaxter.Transfer.componentProjection_apply_of_mem hind' hV hx,
          GarsideBaxter.Transfer.componentProjection_apply_of_mem
            (GarsideBaxter.Borel.iSupIndep_weightSpace C q V) htop hx]
      · simp [GarsideBaxter.Transfer.componentProjection_apply_of_ne hind' hV hne hx,
          GarsideBaxter.Transfer.componentProjection_apply_of_ne
            (GarsideBaxter.Borel.iSupIndep_weightSpace C q V) htop
            (fun e => hne (weightCharacter_inj C q hq e)) hx]
    generalize quasiRMatrix C q (imaginaryDegree C m) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b x =>
      simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
        LinearMap.lsmul_apply, map_smul, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
        AlgHom.toLinearMap_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.lcomp_apply']
      rw [mul_comm]
      congr 1
      show LinearMap.trace ℂ _ _ = LinearMap.trace ℂ _ _
      congr 1
      exact LinearMap.ext fun v => hproj _
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  rw [StatementNotions.TransferMatrix.trace_eq_sum_blockTrace hind' hV s
    (fun y hy => by_contra fun hne => hy ((Set.Finite.mem_toFinset _).2 hne)) f,
    Finset.sum_congr rfl fun y _ => hblock y, transferMatrix_eval,
    finsum_eq_sum_of_support_subset _ (s := s) fun y hy => ?_, LinearMap.sum_apply, map_sum]
  · simp
  · by_contra hn
    refine hy ?_
    show _ • _ = _
    rw [transferCoefficient_of_bot C q hh V W m y
      (by_contra fun hne => hn (Finset.mem_coe.2 ((Set.Finite.mem_toFinset _).2 hne))), smul_zero]

/-- Value. At `u_i = q^{2 (ω_i, ρ)}` the character is `u^y = q^{2 (y, ρ)}`, the action of
`∏ k̃_i^2` on a vector of weight `y`, and `v_i = q_i^2`. -/
theorem torus_nonTwisted (hC : C.IsFiniteType) (hh : Complex.exp h = q) (u : I → ℂˣ)
    (hu : ∀ i, (u i : ℂ) =
      Complex.exp (2 * h * (weightPairing C (Pi.single i 1) (fun _ => 1) : ℂ))) :
    (∀ y : I → ℤ, ((∏ i, u i ^ y i : ℂˣ) : ℂ) =
        Complex.exp (2 * h * (weightPairing C y (fun _ => 1) : ℂ))) ∧
      ∀ j, (∏ i, u i ^ C.cartan i j : ℂˣ) = qPow C q j ^ 2 := by
  have key : ∀ y : I → ℤ, ((∏ i, u i ^ y i : ℂˣ) : ℂ) =
      Complex.exp (2 * h * (weightPairing C y (fun _ => 1) : ℂ)) := fun y => by
    have hlin : (weightPairing C y fun _ => 1) =
        ∑ i, (y i : ℚ) * weightPairing C (Pi.single i 1) fun _ => 1 := by
      simp only [weightPairing, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.mul_sum, apply_ite, mul_comm,
        mul_left_comm, mul_assoc]
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, hu, ← Complex.exp_int_mul,
      ← Complex.exp_sum, hlin, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  refine ⟨key, fun j => Units.ext ?_⟩
  have hy : (fun i => C.cartan i j) = C.toWeight (Pi.single j 1) := funext fun i => by
    simp [CartanDatum.toWeight, CartanDatum.simpleRoot, Pi.single_apply, Finset.sum_apply,
      apply_ite (fun f : I → ℤ => f i)]
  rw [key (fun i => C.cartan i j), hy, weightPairing_toWeight C hC.det_cartan_pos.ne',
    Units.val_pow_eq_pow_val, qPow, Units.val_pow_eq_pow_val, ← hh, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul]
  congr 1
  simp [CartanDatum.form, Pi.single_apply]
  ring

/-- Property (the page's non-twisted transfer matrix). At `u_i = q^{2 (ω_i, ρ)}` the transfer matrix
is the trace over `V` of `((∏ k̃_i^2) ⊗ 1) R`, `K` the operator `∏ k̃_i^2`, that is `q^{2 (y, ρ)}`
on the vectors of weight `y`. -/
theorem transferMatrix_nonTwisted (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (hh : Complex.exp h = q)
    {R : EndFamily C q}
    (hR : IsRMatrixFamily C q h R) (V : ModuleCat.{0} (borel C q)) [Module.Finite ℂ V]
    (hV : (⨆ y : I → ℤ, Borel.weightSpace C q V (Borel.weightCharacter C q y)) = ⊤)
    (W : TypeOneModule C q) (u : I → ℂˣ)
    (hu : ∀ i, (u i : ℂ) =
      Complex.exp (2 * h * (weightPairing C (Pi.single i 1) (fun _ => 1) : ℂ)))
    (K : Module.End ℂ V)
    (hK : ∀ y : I → ℤ, ∀ v ∈ Borel.weightSpace C q V (Borel.weightCharacter C q y),
      K v = Complex.exp (2 * h * (weightPairing C y (fun _ => 1) : ℂ)) • v)
    (m : ℕ) (ψ : W →ₗ[ℂ] ℂ) (w : W) :
    ψ ((transferMatrix C q hh V u m).1 W w) =
      LinearMap.trace ℂ V (K ∘ₗ (TensorProduct.rid ℂ V).toLinearMap ∘ₗ ψ.lTensor V ∘ₗ
        R V hV W (imaginaryDegree C m) ∘ₗ (TensorProduct.mk ℂ V W).flip w) :=
  transferMatrix_eq_trace C q hC hind hq hh hR V hV W u K
    (fun y v hv => by rw [(torus_nonTwisted C q hC hh u hu).1 y]; exact hK y v hv) m ψ w

/-- Value (the limit `v → 0` of `t_{R^+_{i,a}}(z, u)`, `T_i(za)`, on a highest vector). The
coefficient of `u^0 z^m` of a positive prefundamental module takes a highest vector of a tensor
product `W` of simple modules to `a^m` times the coefficient of `f_i`, in every type and degree. -/
theorem transferCoefficient_prefundamental_top (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hgcd : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) {h : ℂ} (hh : Complex.exp h = q)
    {W : TypeOneModule C q} (hW : IsTensorOfSimples C q W) {ω : I → ℤ} {top : I × ℂˣ →₀ ℤ}
    (hωt : IsHighestMonomial C q W ω top) {w : W} (hw : w ∈ QuantumAffine.weightSpace C q W ω)
    {L : ModuleCat.{0} (borel C q)} {i : I} {a : ℂˣ}
    (hL : Borel.IsSimpleOfLWeight C q L (Borel.prefundamentalLWeight i a 1)) (m : ℕ) :
    transferCoefficient C q hh L W m 0 w =
      ((a : ℂ) ^ m * PowerSeries.coeff m (baxterSeries C q top i)) • w := by
  obtain rfl | hw0 := eq_or_ne w 0
  · simp
  obtain ⟨e₀, f₀, hp, -⟩ := (quasiRMatrix_existsUnique C q hC hind hq).2.1
  have hΘ := (quasiRMatrix_values C q hC hind hq hp).1
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one
    (GarsideBaxter.Transfer.finrank_weightSpace_highest hC hind hq hW hωt)
    (x := (⟨w, hw⟩ : QuantumAffine.weightSpace C q W ω)) (by simpa using hw0)
    ⟨_, GarsideBaxter.Transfer.transferCoefficient_mem_weightSpace hq hΘ h L W m 0 hw⟩
  replace hc : transferCoefficient C q hh L W m 0 w = c • w := (congrArg Subtype.val hc).symm
  obtain ⟨W', S, f, g, s, hS, hg, hs0, hgs, hs, hSt⟩ :=
    FurtherTheory.exists_simple_highest hC hind hq hW hωt hw0 hw
  obtain ⟨F, hF, hFT⟩ := GarsideBaxter.Transfer.exists_prefundamentalScalars hC hind hq hh
    hΘ hSt hs0 hs
  obtain rfl := GarsideBaxter.Transfer.prefundamentalScalars_eq hC hind hgcd hq hh hΘ hSt
    hs0 hs hF hFT
  have hT := FurtherTheory.transferCoefficient_mem_completedBorel hh L m 0
  have h1 := FurtherTheory.map_apply_of_mem_completedBorel hT f w
  have h2 := FurtherTheory.map_apply_of_mem_completedBorel hT g s
  change f (transferCoefficient C q hh L W m 0 w) = _ at h1
  change g (transferCoefficient C q hh L S m 0 s) = _ at h2
  rw [hc, LinearMap.map_smul_of_tower, ← hgs, ← h2, transferCoefficient, (hFT i a L hL m).1,
    LinearMap.map_smul_of_tower] at h1
  rw [hc, smul_left_injective ℂ (fun e => hs0 (hg (e.trans (map_zero g).symm))) h1]

/-- Value (`f_i(za)^{-1} t_V(z, u)` at `v = 0` on a highest vector). The constant term of the
series of `L^+_{i,a}` has the entry `a^m` times the coefficient of `f_i` on the diagonal at a
highest vector, and `0` beside it. -/
theorem transferSeriesMatrix_prefundamental_top (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hgcd : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) {h : ℂ} (hh : Complex.exp h = q)
    {W : TypeOneModule C q} (hW : IsTensorOfSimples C q W) {ω : I → ℤ}
    {top : I × ℂˣ →₀ ℤ} (hωt : IsHighestMonomial C q W ω top)
    {L : ModuleCat.{0} (borel C q)} {i : I} {a : ℂˣ}
    (hL : Borel.IsSimpleOfLWeight C q L (Borel.prefundamentalLWeight i a 1))
    (hV : ∀ χ, Borel.weightSpace C q L χ ≠ ⊥ → ∃ n : I →₀ ℕ,
      χ = Borel.weightCharacter C q fun j => ((-1 : ℤˣ) : ℤ) * ∑ i, C.cartan j i * (n i : ℤ))
    {D : ℕ} (b : Module.Basis (Fin D) ℂ W) (c : Fin D)
    (hc : b c ∈ QuantumAffine.weightSpace C q W ω) (r : Fin D) (m : ℕ) :
    transferSeriesMatrix C q hh (-1) L hV W b m r c 0 =
      if r = c then (a : ℂ) ^ m * PowerSeries.coeff m (baxterSeries C q top i) else 0 := by
  rw [transferSeriesMatrix, loweringSeries_constant]
  simp only [Pi.zero_apply, mul_zero]
  change b.repr (transferCoefficient C q hh L W m 0 (b c)) r = _
  rw [transferCoefficient_prefundamental_top C q hC hind hgcd hq hh hW hωt hc hL, map_smul,
    b.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp only [eq_comm]

end wholeTrace

end general

/-- Value. The projection to a summand fixes it and kills the others. -/
theorem componentProjection_apply {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (p : ι → Submodule ℂ V) (i : ι) (h : IsCompl (p i) (⨆ j ≠ i, p j)) (v : V) :
    (v ∈ p i → (componentProjection p i v : V) = v) ∧
      ∀ j, j ≠ i → v ∈ p j → componentProjection p i v = 0 := by
  rw [componentProjection, dif_pos h]
  exact ⟨fun hv => congrArg Subtype.val (Submodule.projectionOnto_apply_left h ⟨v, hv⟩),
    fun j hj hv => (Submodule.projectionOnto_apply_eq_zero_iff h).2
      (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj hv))⟩

/-- Value. `(ω, ω) = 1/2` for `sl(2)`. -/
theorem weightPairing_slTwo (y z : Fin 1 → ℤ) :
    weightPairing CartanDatum.slTwo y z = (y 0 : ℚ) * (z 0 : ℚ) / 2 := by
  have hd : CartanDatum.slTwo.d 0 = 1 := rfl
  have hc : CartanDatum.slTwo.cartan.map (Int.castRingHom ℚ) = Matrix.of ![![(2 : ℚ)]] := by
    ext i j
    simp [Fin.eq_zero i, Fin.eq_zero j, CartanDatum.slTwo.cartan_diag]
  rw [weightPairing, hc, Fin.sum_univ_one, hd,
    Matrix.inv_subsingleton, Matrix.mulVec_diagonal]
  simp
  ring

/-- Value (the page's example, in category `O`). At `z = 0` the series of the infinite-dimensional
prefundamental module `L^+_a` of `sl(2)` is `∑_n v^n k^n`, `v = u^{-α}`. -/
theorem transferSeriesMatrix_prefundamental_slTwo {q : ℂˣ} (hq : ¬ IsOfFinOrder q) {h : ℂ}
    (hh : Complex.exp h = q) (a : ℂˣ) :
    ∃ hV, ∀ (W : TypeOneModule CartanDatum.slTwo q) {D : ℕ} (b : Module.Basis (Fin D) ℂ W)
      (r c : Fin D) (n : Fin 1 →₀ ℕ),
      transferSeriesMatrix CartanDatum.slTwo q hh (-1)
          (cat (GarsideBaxter.SlTwo.prefundamentalRep hq a)) hV W b 0 r c n =
        b.repr (QuantumAffine.k CartanDatum.slTwo q 1 0 ^ n 0 • b c) r := by
  set ρ := GarsideBaxter.SlTwo.prefundamentalRep hq a
  have hO : Borel.IsCategoryO CartanDatum.slTwo q (cat ρ) :=
    GarsideBaxter.QChar.isCategoryO_of_injective
      (GarsideBaxter.SlTwo.prefundamental_isCategoryO hq a)
      (f := (catEquiv ρ).symm.toLinearMap) (catEquiv ρ).symm.injective
  have hmem (ω : Fin 1 → ℂˣ) (f : ℕ →₀ ℂ) :
      toCat ρ f ∈ Borel.weightSpace CartanDatum.slTwo q (cat ρ) ω ↔
        ∀ j, f j ≠ 0 → qPow CartanDatum.slTwo q 0 ^ (-2 * (j : ℤ)) = ω 0 := by
    rw [← GarsideBaxter.SlTwo.prefundamental_mem_weightSpace hq a]
    simp only [Borel.weightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    refine forall_congr' fun i => ?_
    rw [← map_smul (toCat ρ), ← map_smul (RepModule.of _)]
    exact Iff.rfl
  refine ⟨fun ω hω => ?_, fun W D b r c n => ?_⟩
  · obtain ⟨w, hw, hne⟩ := (Submodule.ne_bot_iff _).1 hω
    obtain ⟨f, rfl⟩ := (toCat ρ).surjective w
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 fun e : f = 0 => hne (by rw [e, map_zero])
    refine ⟨Finsupp.single 0 j, funext fun i => ?_⟩
    rw [Fin.eq_zero i, ← (hmem ω f).1 hw j hj]
    simp [Borel.weightCharacter, CartanDatum.slTwo.cartan_diag]
  · set y : Fin 1 → ℤ := fun _ => -2 * (n 0 : ℤ)
    have hy : Borel.weightSpace CartanDatum.slTwo q (cat ρ)
        (Borel.weightCharacter CartanDatum.slTwo q y) =
          Submodule.span ℂ {toCat ρ (Finsupp.single (n 0) 1)} := by
      refine le_antisymm (fun w hw => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
        ((hmem _ _).2 fun j hj => by rw [(Finsupp.single_apply_ne_zero.1 hj).1]; rfl))
      obtain ⟨f, rfl⟩ := (toCat ρ).surjective w
      refine Submodule.mem_span_singleton.2 ⟨f (n 0), ?_⟩
      rw [← map_smul, Finsupp.smul_single_one]
      refine congrArg (toCat ρ) (Finsupp.ext fun j => ?_)
      obtain rfl | hj := eq_or_ne j (n 0)
      · simp
      · rw [Finsupp.single_eq_of_ne hj]
        by_contra hf
        exact hj (GarsideBaxter.SlTwo.qPow_zpow_injective hq ((hmem _ f).1 hw j (Ne.symm hf)))
    have : Module.Finite ℂ (Borel.weightSpace CartanDatum.slTwo q (cat ρ)
      (Borel.weightCharacter CartanDatum.slTwo q y)) := hO.2.1 _
    have hc : transferCoefficient CartanDatum.slTwo q hh (cat ρ) W 0 y =
        cartanFactor CartanDatum.slTwo q h y W := by
      rw [transferCoefficient_zero CartanDatum.slTwo q (CartanDatum.isFiniteType_typeA 1)
        GarsideBaxter.SlTwo.slTwo_isIndecomposable hq hh _ hO.1 W y, hy,
        finrank_span_singleton (by simp), Nat.cast_one, one_smul]
    have hk : cartanFactor CartanDatum.slTwo q h y W =
        Algebra.lsmul ℂ ℂ W (QuantumAffine.k CartanDatum.slTwo q 1 0 ^ n 0) := by
      refine GarsideBaxter.Transfer.ext_of_iSup_eq_top W.typeOne.2 fun z w hw => ?_
      have h1 : QuantumAffine.k CartanDatum.slTwo q 1 0 • w = Complex.exp (h * z 0) • w := by
        rw [hw 0, qPow, show CartanDatum.slTwo.d 0 = 1 from rfl, pow_one,
          Units.val_zpow_eq_zpow_val, ← hh, ← Complex.exp_int_mul, mul_comm]
      have hkw (m : ℕ) : QuantumAffine.k CartanDatum.slTwo q 1 0 ^ m • w =
          Complex.exp (h * z 0) ^ m • w := by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, mul_smul, h1, smul_comm, ih, smul_smul, pow_succ']
      rw [GarsideBaxter.Transfer.cartanFactor_apply_of_mem hq h y W hw, weightPairing_slTwo]
      refine (congrArg (· • w) ?_).trans (hkw (n 0)).symm
      rw [← Complex.exp_nat_mul]
      congr 1
      simp only [y]
      push_cast
      ring
    refine Eq.trans ?_ (congrArg (b.repr · r) (LinearMap.congr_fun (hc.trans hk) (b c)))
    refine congrArg (fun z => b.repr (transferCoefficient _ q hh _ W 0 z (b c)) r) ?_
    exact funext fun j => by simp [y, Fin.eq_zero j, CartanDatum.slTwo.cartan_diag]

/-- Value. The second fundamental weight of `B2` has `(α_2, ω_2) = 2`. -/
theorem weightPairing_typeB2 :
    weightPairing CartanDatum.typeB2 (fun l => CartanDatum.typeB2.cartan l 1) (Pi.single 1 1) =
      2 := by
  rw [weightPairing_root_fundamental _ (by decide), if_pos rfl]
  rfl

/-- Value. The quantum Cartan matrix of `B2`, `q_1 = q` and `q_2 = q²`. -/
theorem quantumCartanMatrix_typeB2 (v : ℂˣ) : quantumCartanMatrix CartanDatum.typeB2 v =
    !![(v : ℂ) + (v : ℂ)⁻¹, -((v : ℂ) + (v : ℂ)⁻¹); -1, (v : ℂ) ^ 2 + ((v : ℂ) ^ 2)⁻¹] := by
  have hd : CartanDatum.typeB2.d 0 = 1 ∧ CartanDatum.typeB2.d 1 = 2 := ⟨rfl, rfl⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp [quantumCartanMatrix_diag, hd.1]
  · simp [quantumCartanMatrix, show CartanDatum.typeB2.cartan 0 1 = -2 from by decide, qInt_neg,
      qInt_two]
  · simp [quantumCartanMatrix, show CartanDatum.typeB2.cartan 1 0 = -1 from by decide, qInt_neg_one]
  · simp [quantumCartanMatrix_diag, hd.2]

/-- Value. Off the diagonal `C(q)` has the `[C_ij]_q`, not the `[C_ij]_{q_i}`: to double the `d_i` of
`B2` changes nothing there. -/
theorem quantumCartanMatrix_doubled (v : ℂˣ) :
    quantumCartanMatrix
      { CartanDatum.typeB2 with
        d := ![2, 4]
        d_pos := by decide
        symm := by decide } v 0 1 = -((v : ℂ) + (v : ℂ)⁻¹) := by
  simp [quantumCartanMatrix, show CartanDatum.typeB2.cartan 0 1 = -2 from by decide, qInt_neg,
    qInt_two]

/-- The inverse quantum Cartan matrix of `sl(2)`. -/
theorem slTwo_inverse (v : ℂˣ) :
    (quantumCartanMatrix CartanDatum.slTwo v)⁻¹ 0 0 = ((v : ℂ) + ((v⁻¹ : ℂˣ) : ℂ))⁻¹ := by
  rw [Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, quantumCartanMatrix_diag]
  simp [CartanDatum.slTwo, CartanDatum.typeA, CartanDatum.ofSymm]

/-- Value. The first two coefficients of `f` for `Y_b` of `sl(2)`. -/
theorem baxterSeries_slTwo (q b : ℂˣ) :
    let f := baxterSeries CartanDatum.slTwo q (Finsupp.single (0, b) 1) 0
    PowerSeries.coeff 1 f = ((b⁻¹ : ℂˣ) : ℂ) / ((q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ)) ∧
      PowerSeries.coeff 2 f = (((b⁻¹ : ℂˣ) : ℂ) / ((q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ))) ^ 2 / 2 +
        ((b⁻¹ : ℂˣ) : ℂ) ^ 2 / (2 * (((q ^ 2 : ℂˣ) : ℂ) + (((q ^ 2)⁻¹ : ℂˣ) : ℂ))) := by
  have e0 : ∀ a : ℕ → ℂ, expCoeff a 0 = 1 := fun a => expCoeff_zero a
  have h1 : ∀ a : ℕ → ℂ, expCoeff a 1 = a 1 := fun a => by
    have := expCoeff_succ a 0
    simpa [e0] using this
  have h2 : ∀ a : ℕ → ℂ, expCoeff a 2 = a 1 ^ 2 / 2 + a 2 := fun a => by
    have := expCoeff_succ a 1
    simp [Finset.sum_range_succ, e0, h1] at this
    linear_combination this / 2
  constructor
  · rw [baxterSeries, PowerSeries.coeff_mk, h1]
    simp only [pow_one, Finsupp.sum_single_index, Nat.cast_one, inv_one, one_mul, Int.cast_one,
      Int.cast_zero, zero_mul, slTwo_inverse, div_eq_mul_inv]
  · rw [baxterSeries, PowerSeries.coeff_mk, h2]
    simp only [pow_one, Finsupp.sum_single_index, Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul,
      Int.cast_one, Int.cast_zero, zero_mul, slTwo_inverse, div_eq_mul_inv,
      mul_inv, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow]
    ring

/-- Value (the page's). The series `f_1` of the module `W_{N,q^{1-2N}}` of `sl(2)`. -/
theorem baxterSeries_string {q : ℂˣ} (hq : ¬ IsOfFinOrder q) (N : ℕ) :
    baxterSeries CartanDatum.slTwo q
        (∑ t ∈ Finset.range N, Finsupp.single (0, q ^ (1 - 2 * N + 2 * t : ℤ)) 1) 0 =
      PowerSeries.mk (expCoeff fun m : ℕ => (q : ℂ) ^ (N * m) * qInt q (N * m) /
        (m * (qInt q m * ((q : ℂ) ^ m + ((q : ℂ) ^ m)⁻¹)))) := by
  refine congrArg (fun a => PowerSeries.mk (expCoeff a)) (funext fun r => ?_)
  obtain rfl | hr := eq_or_ne r 0
  · simp
  have h := q.ne_zero
  have h1 : qInt q r ≠ 0 := _root_.QuantumAffine.qInt_ne_zero hq (Nat.cast_ne_zero.2 hr)
  have h2 : qInt q (N * r) = qInt q r * qInt (q ^ r) N := by
    have h3 := sub_inv_mul_qInt q (N * r)
    have h4 := sub_inv_mul_qInt q r
    have h5 := sub_inv_mul_qInt (q ^ r) N
    refine mul_left_cancel₀ (FurtherTheory.SlTwoNode.sub_inv_ne_zero hq) ?_
    rw [← mul_assoc, h3, h4, zpow_neg q r, zpow_natCast, h5, mul_comm (N : ℤ), zpow_mul,
      ← mul_neg, zpow_mul, zpow_natCast q r]
  rw [← Finsupp.sum_finsetSum_index (by simp) fun _ _ _ => by push_cast; ring]
  simp only [Finsupp.sum_single_index, Int.cast_zero, zero_mul, Int.cast_one, one_mul,
    slTwo_inverse]
  rw [h2, qInt_natCast (q ^ r) N, ← Finset.sum_mul]
  have h6 : ∑ t ∈ Finset.range N, (((q ^ (1 - 2 * N + 2 * t : ℤ))⁻¹ ^ r : ℂˣ) : ℂ) =
      (q : ℂ) ^ (N * r) * ∑ t ∈ Finset.range N, (((q ^ r) ^ (N - 1 - 2 * t : ℤ) : ℂˣ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_natCast q (N * r),
      ← zpow_natCast q r, ← zpow_neg, ← zpow_mul, ← zpow_mul, ← zpow_add]
    congr 2
    push_cast
    ring
  rw [h6]
  have h7 : ((q ^ r : ℂˣ) : ℂ) + (((q ^ r)⁻¹ : ℂˣ) : ℂ) = (q : ℂ) ^ r + ((q : ℂ) ^ r)⁻¹ := by
    simp
  rw [h7]
  field_simp

/-- Value. For `B2` at `q = 2` the series reads `C̃_ij` in this order of the indices: the linear
term of `f_0` for `Y_{1,b}` is `(4/13) b⁻¹`, that of `f_1` for `Y_{0,b}` is `(8/65) b⁻¹`. -/
theorem baxterSeries_typeB2 (b : ℂˣ) :
    PowerSeries.coeff 1 (baxterSeries CartanDatum.typeB2 (Units.mk0 2 two_ne_zero)
        (Finsupp.single (1, b) 1) 0) = ((b⁻¹ : ℂˣ) : ℂ) * (4 / 13) ∧
      PowerSeries.coeff 1 (baxterSeries CartanDatum.typeB2 (Units.mk0 2 two_ne_zero)
        (Finsupp.single (0, b) 1) 1) = ((b⁻¹ : ℂˣ) : ℂ) * (8 / 65) := by
  set v : ℂˣ := Units.mk0 2 two_ne_zero with hv
  have h1 : ∀ a : ℕ → ℂ, expCoeff a 1 = a 1 := fun a => by
    have := expCoeff_succ a 0
    simpa [expCoeff_zero] using this
  have e : quantumCartanMatrix CartanDatum.typeB2 v = !![5 / 2, -(5 / 2); -1, 17 / 4] := by
    rw [quantumCartanMatrix_typeB2, hv, Units.val_mk0]
    norm_num
  constructor <;>
  · rw [baxterSeries, PowerSeries.coeff_mk, h1]
    simp only [pow_one, Finsupp.sum_single_index, Nat.cast_one, inv_one, one_mul, Int.cast_one,
      Int.cast_zero, zero_mul, e]
    rw [Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    simp
    norm_num

/-- Non-example. For `sl(2)` the action of `e_1` is not in the completed `U_q(b⁻)`, and `e_1` not in
`U_q(b⁻)`. -/
theorem slTwo_e_notMem {q : ℂˣ} (hq : ¬ IsOfFinOrder q) :
    (fun W => W.loopEnd (toLoop _ q (x CartanDatum.slTwo q 1 0 0))) ∉
        FurtherTheory.completedBorel CartanDatum.slTwo q ∧
      toLoop _ q (x CartanDatum.slTwo q 1 0 0) ∉ FurtherTheory.oppositeBorel CartanDatum.slTwo q :=
  ⟨FurtherTheory.e_notMem_completedBorel hq, fun h => FurtherTheory.e_notMem_completedBorel hq
    ((le_sup_left : _ ≤ FurtherTheory.completedBorel CartanDatum.slTwo q) ⟨_, h, rfl⟩)⟩

/-- Example and non-example (the page's). For `sl(2)` the elements `e_0 = k_1⁻¹ x^-_{1,1}` and
`f_0 = x^+_{1,-1} k_1` are a pair, and no other multiple of `e_0` goes with this `f_0`. -/
theorem nodeZeroPair_slTwo_page {q : ℂˣ} (hq : ¬ IsOfFinOrder q) :
    ∃ e₀ : borel CartanDatum.slTwo q, (e₀ : QuantumLoop CartanDatum.slTwo q) =
        toLoop _ q (k CartanDatum.slTwo q (-1) 0 * x CartanDatum.slTwo q (-1) 0 1) ∧
      ∀ c : ℂ, IsNodeZeroPair CartanDatum.slTwo q (c • e₀)
        (toLoop _ q (x CartanDatum.slTwo q 1 0 (-1) * k CartanDatum.slTwo q 1 0)) ↔ c = 1 := by
  open FurtherTheory.SlTwoNode in
  refine ⟨⟨_, toLoop_e.symm ▸ Subalgebra.smul_mem _ (Algebra.subset_adjoin
    (.inr (.inr ⟨[], 0, isHighestRootPath_nil, rfl⟩))) _⟩, rfl, fun c => ⟨?_, ?_⟩⟩
  · rintro ⟨-, -, -, -, -, h⟩
    rw [nodeZero_eq, SetLike.val_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul] at h
    exact (mul_eq_left₀ (sub_inv_ne_zero hq)).1 (eq_of_smul_commutator hq h)
  · rintro rfl
    rw [one_smul]
    exact ⟨[], 0, isHighestRootPath_nil, ⟨q ^ 2, toLoop_e⟩, ⟨(q ^ 2)⁻¹, toLoop_f⟩, by
      rw [nodeZero_eq]; exact smul_commutator hq⟩

open Polynomial in
/-- Baxter's polynomial `Q_1(z, u)` of the page for the vector `w_j` of `W_{N,q^{1-2N}}`, with the
inner sum `∑_{m ≥ r} u^{2m} [m r]_q q^{-m(r+N-2j)}` as a rational function of `x = u^2 q^{2j-N}`. -/
noncomputable def baxterPolynomial (q : ℂˣ) (N j : ℕ) (u : ℂ) : ℂ[X] :=
  let x : ℂ := u ^ 2 * (q : ℂ) ^ (2 * j - N : ℤ)
  ∑ r ∈ Finset.range (j + 1),
    C (((q : ℂ) - (q : ℂ)⁻¹) ^ r * (qFactorial q (N - j + r) / qFactorial q (N - j)) *
        qBinomial q j r * ((q : ℂ) ^ (r * N) / (q : ℂ) ^ (r * (r + 1) / 2)) *
        (x ^ r / ((q : ℂ) ^ (r * r) * ∏ i ∈ Finset.range (r + 1), (1 - x / (q : ℂ) ^ (2 * i))))) *
      (X ^ r * ∏ t ∈ Finset.range (j - r), (1 - C ((q : ℂ) ^ (2 * t)) * X))

/-- The polynomial as a sum. -/
theorem baxterPolynomial_eq (q : ℂˣ) (N j : ℕ) (u : ℂ) : baxterPolynomial q N j u =
    stringSum q N Polynomial.X j (heightValue q (u ^ 2 * (q : ℂ) ^ (2 * j - N : ℤ))) := by
  simp only [baxterPolynomial, stringSum, stringWeight, heightValue, stringProd,
    Polynomial.smul_eq_C_mul]

open Polynomial in
/-- Value (the page's). Baxter's polynomial for `N = j = 1`. -/
theorem baxterPolynomial_one (q : ℂˣ) {u : ℂ} (h1 : u ^ 2 * q ≠ 1) (h2 : u ^ 2 * (q : ℂ)⁻¹ ≠ 1) :
    baxterPolynomial q 1 1 u = C ((1 - u ^ 2 * q) * (1 - u ^ 2 * (q : ℂ)⁻¹))⁻¹ *
      ((1 - X) * C (1 - u ^ 2 * (q : ℂ)⁻¹) + X * C (u ^ 2 * (q - (q : ℂ)⁻¹))) := by
  have h := q.ne_zero
  have h3 : 1 - u ^ 2 * (q : ℂ) ≠ 0 := sub_ne_zero.2 h1.symm
  have h4 : 1 - u ^ 2 * (q : ℂ)⁻¹ ≠ 0 := sub_ne_zero.2 h2.symm
  have h5 : u ^ 2 * (q : ℂ) / (q : ℂ) ^ 2 = u ^ 2 * (q : ℂ)⁻¹ := by
    field_simp
  have h6 : u ^ 2 * q / (q * ((1 - u ^ 2 * q) * (1 - u ^ 2 * (q : ℂ)⁻¹))) =
      u ^ 2 * (1 - u ^ 2 * (q : ℂ)⁻¹)⁻¹ * (1 - u ^ 2 * (q : ℂ))⁻¹ := by
    rw [mul_comm (u ^ 2), mul_div_mul_left _ _ h, div_eq_mul_inv, mul_inv]
    ring
  have h7 : C (1 - u ^ 2 * (q : ℂ)⁻¹)⁻¹ * (1 - C u ^ 2 * C (q : ℂ)⁻¹) = 1 := by
    rw [← C_pow, ← C_mul, ← C_1, ← C_sub, ← C_mul, inv_mul_cancel₀ h4]
  simp [baxterPolynomial, Finset.sum_range_succ, Finset.prod_range_succ, h5, h6]
  linear_combination -(C (1 - u ^ 2 * (q : ℂ))⁻¹ * (1 - X)) * h7

open Polynomial in
/-- Value. The inner sums of Baxter's polynomials, as power series in `x`. -/
theorem baxterPolynomial_innerSum (q : ℂˣ) (r : ℕ) :
    PowerSeries.mk (fun m => qBinomial q m r / (q : ℂ) ^ (r * m)) *
        ((∏ i ∈ Finset.range (r + 1), (1 - C ((q : ℂ) ^ (2 * i))⁻¹ * X) : ℂ[X]) : PowerSeries ℂ) =
      ((C ((q : ℂ) ^ (r * r))⁻¹ * X ^ r : ℂ[X]) : PowerSeries ℂ) := by
  simpa only [one_pow, one_mul, one_div, heightWeight] using mk_heightWeight_mul (q := q) 1 r

/-- Value. At every `u` that is no pole Baxter's polynomial `Q_1(z, u)` for the vector `w_j` of
`W_{N,q^{1-2N}}` has degree `j`. -/
theorem natDegree_baxterPolynomial {q : ℂˣ} (hq : ¬ IsOfFinOrder q) {N j : ℕ} (hj : j ≤ N) {u : ℂ}
    (hu : ∀ i ≤ N, u ^ 2 * (q : ℂ) ^ (N - 2 * i : ℤ) ≠ 1) :
    (baxterPolynomial q N j u).natDegree = j := by
  have h0 := q.ne_zero
  rw [baxterPolynomial_eq]
  refine natDegree_stringSum hq hj (fun i hi => sub_ne_zero.2 fun h1 => ?_) fun i hi =>
    sub_ne_zero.2 fun h1 => ?_
  · refine hu (N - j + i) (by omega) (Eq.trans ?_ h1.symm)
    rw [mul_div_assoc, ← zpow_natCast (q : ℂ) (2 * i), ← zpow_sub₀ h0]
    congr 2
    push_cast [hj]
    ring
  · refine hu i (hi.le.trans hj) (Eq.trans ?_ h1.symm)
    rw [mul_assoc, ← zpow_add₀ h0]
    congr 2
    ring

open _root_.QuantumAffine in
/-- The page's action of `k`, `x^+_{1,0}` and `φ^+_{1,1}` on a basis of `R^+_{1,1}`. -/
def HasPageAction (q : ℂˣ) {V : ModuleCat.{0} (borel CartanDatum.slTwo q)}
    (v : Module.Basis ℕ ℂ V) : Prop :=
  ∃ hφ : toLoop _ q (phi CartanDatum.slTwo q 1 0 1) ∈ borel CartanDatum.slTwo q,
    ∀ n, Borel.k CartanDatum.slTwo q 1 0 • v n = (q : ℂ) ^ (2 * n) • v n ∧
      Borel.e CartanDatum.slTwo q 0 • v n = (q : ℂ) ^ (2 * n) • v (n + 1) ∧
      (⟨_, hφ⟩ : borel CartanDatum.slTwo q) • v n = -(q : ℂ) ^ (2 * n) • v n

/-- The page's eigenvalue on the vector `w_j` of `W_{N,q^{1-2N}}`: the series `f_1(z)` times
Baxter's polynomial `Q_1(z, u)`. -/
noncomputable def baxterEigenvalue (q : ℂˣ) (N j : ℕ) (u : ℂ) : PowerSeries ℂ :=
  baxterSeries CartanDatum.slTwo q
      (∑ t ∈ Finset.range N, Finsupp.single (0, q ^ (1 - 2 * N + 2 * t : ℤ)) 1) 0 *
    (baxterPolynomial q N j u : PowerSeries ℂ)

open _root_.QuantumAffine in
/-- Value (the page's). On `R^+_{1,1}`, with the page's action, the transfer matrix acts on the
vector `w_j` of `W_{N,q^{1-2N}}`, of weight `N - 2j`, as `f_1(z)` times Baxter's polynomial
`Q_1(z, u)`: the series in `u` expands a rational function with these values, at every `u` that is
no pole. -/
theorem transferMatrix_baxterPolynomial {q : ℂˣ} (hq : ¬ IsOfFinOrder q) {h : ℂ}
    (hh : Complex.exp h = q) :
    ∃ (V : ModuleCat.{0} (borel CartanDatum.slTwo q)) (v : Module.Basis ℕ ℂ V), HasPageAction q v ∧
      ∀ (N : ℕ) (W : TypeOneModule CartanDatum.slTwo q),
      IsKirillovReshetikhin CartanDatum.slTwo q W 0 N (q ^ (1 - 2 * N : ℤ)) →
      ∀ u : Fin 1 → ℂˣ, (∀ i ≤ N, (u 0 : ℂ) ^ 2 * (q : ℂ) ^ (N - 2 * i : ℤ) ≠ 1) → ∀ j ≤ N,
        ∀ w ∈ QuantumAffine.weightSpace CartanDatum.slTwo q W (fun _ => N - 2 * j), ∀ m X,
          IsTorusValue (fun y => transferCoefficient CartanDatum.slTwo q hh V W m y w) u X ↔
            X = PowerSeries.coeff m (baxterEigenvalue q N j (u 0)) • w := by
  have hC : CartanDatum.slTwo.IsFiniteType := CartanDatum.isFiniteType_typeA 1
  obtain ⟨e₀, he₀, hp⟩ := nodeZeroPair_slTwo_page hq
  replace hp := (hp 1).2 rfl
  rw [one_smul] at hp
  have hΘ := (quasiRMatrix_values CartanDatum.slTwo q hC
    GarsideBaxter.SlTwo.slTwo_isIndecomposable hq hp).1
  obtain ⟨φ, hφ⟩ := exists_ascendingRep hq hp
  set v : Module.Basis ℕ ℂ (cat φ) := Finsupp.basisSingleOne.map (toCat φ) with hvdef
  have hvj (n) : v n = toCat φ (Finsupp.single n 1) := by simp [hvdef]
  have hvk (n) : Borel.k CartanDatum.slTwo q 1 0 • v n = ((q ^ (2 * (n : ℤ)) : ℂˣ) : ℂ) • v n := by
    rw [hvj, smul_toCat, (hφ n).1, map_smul, Units.val_one, mul_one]
  have hve (n) : Borel.e CartanDatum.slTwo q 0 • v n = (q : ℂ) ^ (2 * n) • v (n + 1) := by
    rw [hvj, hvj, smul_toCat, (hφ n).2.1, map_smul]
  have hvf (n : ℕ) : e₀ • v n = ((q : ℂ) ^ 2 * ((q : ℂ) ^ (2 * n))⁻¹ *
      stepValue q (n - 1)) • v (n - 1) := by
    rw [hvj, hvj, smul_toCat, (hφ n).2.2, map_smul]
  obtain ⟨hm, hmv⟩ := phi_one_smul hq he₀ v hvk hve hvf
  refine ⟨cat φ, v, ⟨hm, fun n => ⟨(hvk n).trans (by norm_cast), hve n, hmv n⟩⟩,
    fun N W hW u hu j hj w hw m X => ?_⟩
  have h1 := isTorusValue_string hq hh hΘ he₀ v hvk hve hvf hW
    (fun i hi => sub_ne_zero.2 (hu i hi).symm) hj hw m
  rw [baxterEigenvalue, baxterPolynomial_eq]
  simp only [stringExponent, zpow_add, zpow_mul, zpow_natCast, zpow_ofNat, pow_mul] at h1 ⊢
  exact ⟨fun h => isTorusValue_unique h h1, fun h => h ▸ h1⟩

section slTwo

open QuantumAffineBorelSanity
open QuantumAffine.SlTwoExample (fTheta fZero_slTwo toLoop_commutator nodeZero_q
  eTheta_fTheta_commutator loopEval entry entry_toLoop)

/-- Example. Beck's pair is a node-zero pair. -/
theorem nodeZeroPair_slTwo : IsNodeZeroPair CartanDatum.slTwo (Units.mk0 2 two_ne_zero) (eTheta _)
    fTheta := by
  refine ⟨[], 0, isHighestRootPath_nil, ⟨1, by simp; rfl⟩, ⟨1, by simp [fTheta]⟩, ?_⟩
  have hv : (SlTwoExample.two : ℂ) - (SlTwoExample.two⁻¹ : ℂˣ) ≠ 0 := by
    simp [SlTwoExample.two, Units.val_inv_eq_inv_val]
    norm_num
  rw [nodeZero_q, ← eq_inv_smul_iff₀ hv]
  exact eTheta_fTheta_commutator

/-- The evaluation module at `1`, as a representation of the loop algebra. -/
noncomputable def loopEval : QuantumLoop CartanDatum.slTwo two →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) :=
  RingQuot.liftAlgHom ℂ ⟨evalEnd CartanDatum.slTwo two 1 two_sub_ne, by
    rintro _ _ ⟨rfl, rfl⟩
    refine LinearMap.ext fun w => funext fun p => ?_
    fin_cases p <;> simp [evalEnd_apply, evalRep, cHalf, freeC, evalGen]⟩

/-- A matrix entry on the evaluation module at `1`. -/
noncomputable def entry (r c : Fin 2) : QuantumLoop CartanDatum.slTwo two →ₗ[ℂ] ℂ :=
  (LinearMap.proj r).comp
    ((LinearMap.applyₗ (Pi.single c 1)).comp loopEval.toLinearMap)

/-- Its values. -/
theorem entry_toLoop (r c : Fin 2) (u : QuantumAffine CartanDatum.slTwo two) :
    entry r c (toLoop CartanDatum.slTwo two u) =
      evalRep CartanDatum.slTwo two 1 two_sub_ne u r c := by
  show loopEval (toLoop CartanDatum.slTwo two u) (Pi.single c 1) r = _
  rw [show loopEval (toLoop CartanDatum.slTwo two u) =
    evalEnd CartanDatum.slTwo two 1 two_sub_ne u from RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ u]
  simp [evalEnd_apply]

/-- Example. In rank two: both orders of the simple roots of `A₂` carry a pair at `q = 2`, and its
`e_0` has weight `-θ = -(α_1 + α_2)`. -/
theorem nodeZeroPair_slThree : ∃ e₀ f₀, IsNodeZeroPair (CartanDatum.typeA 2) two e₀ f₀ ∧
    ∀ i, toLoop (CartanDatum.typeA 2) two (QuantumAffine.k (CartanDatum.typeA 2) two 1 i) * e₀ =
      (2⁻¹ : ℂ) • ((e₀ : QuantumLoop (CartanDatum.typeA 2) two) *
        toLoop (CartanDatum.typeA 2) two (QuantumAffine.k (CartanDatum.typeA 2) two 1 i)) := by
  obtain ⟨hC, hind⟩ := CartanDatum.typeA2_isFiniteType_and_isIndecomposable
  have hq : ¬ IsOfFinOrder two := fun h => by
    obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    rw [← zpow_natCast, ← zpow_zero two] at he
    have := two_zpow_injective he
    omega
  obtain ⟨e₀, f₀, h, -⟩ := (nodeZeroPair_path _ _ hC hind hq slThree_paths.1).1
  refine ⟨e₀, f₀, h, fun i => ?_⟩
  rw [(nodeZeroPair_weight _ _ h i).1]
  congr 1
  rw [CartanDatum.typeA2_highestRoot]
  fin_cases i <;> simp [CartanDatum.toWeight, CartanDatum.simpleRoot, Fin.sum_univ_two, qPow, two,
    CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]

/-- Non-example. Doubling `e_0` alone spoils the pair. -/
theorem nodeZeroPair_double_not :
    ¬ IsNodeZeroPair CartanDatum.slTwo (Units.mk0 2 two_ne_zero) ((2 : ℂ) • eTheta _) fTheta := by
  rintro ⟨-, -, -, -, -, h⟩
  have hv : (SlTwoExample.two : ℂ) - (SlTwoExample.two⁻¹ : ℂˣ) ≠ 0 := by
    simp [SlTwoExample.two, Units.val_inv_eq_inv_val]
    norm_num
  rw [nodeZero_q, ← eq_inv_smul_iff₀ hv, SetLike.val_smul, smul_mul_assoc,
    mul_smul_comm, ← smul_sub, eTheta_fTheta_commutator] at h
  have h' := congrArg (entry 0 0) h
  have e : entry 0 0
        (Borel.kZero CartanDatum.slTwo (Units.mk0 (2 : ℂ) two_ne_zero) 1 : QuantumLoop _ _) = 2⁻¹ ∧
      entry 0 0 (Borel.kZero CartanDatum.slTwo (Units.mk0 (2 : ℂ) two_ne_zero) (-1) :
        QuantumLoop _ _) = 2 := SlTwoExample.entry_kZero
  simp [map_smul, map_sub, SlTwoExample.two, e.1, e.2] at h'
  norm_num at h'

/-- Property. The first components of an R-matrix family: `Θ_0 = 1` and
`Θ_{α_1} = -(q - q⁻¹) e ⊗ f`. -/
theorem rMatrix_simpleRoot {Θ : (Option (Fin 1) → ℕ) →
      borel CartanDatum.slTwo two ⊗[ℂ] QuantumLoop CartanDatum.slTwo two}
    {g : borel CartanDatum.slTwo two} {g' : QuantumLoop CartanDatum.slTwo two}
    (h : IsRaisingIntertwiner CartanDatum.slTwo two g g' Θ) :
    Θ 0 = 1 ∧ Θ (Pi.single (some 0) 1) = (-((two : ℂ) - (two⁻¹ : ℂˣ))) •
      (Borel.e CartanDatum.slTwo two 0 ⊗ₜ[ℂ]
        toLoop CartanDatum.slTwo two (x CartanDatum.slTwo two (-1) 0 0)) := by
  refine ⟨h.2.1, ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • (Borel.e CartanDatum.slTwo two 0 ⊗ₜ[ℂ]
      toLoop CartanDatum.slTwo two (x CartanDatum.slTwo two (-1) 0 0)) =
        Θ (Pi.single (some 0) 1) := by
    refine Submodule.mem_span_singleton.1 ((Submodule.span_le.2 ?_) (h.2.2.1 _))
    rintro _ ⟨l, l', hl, hl', rfl⟩
    have key : ∀ l : List (Option (Fin 1)),
        (∀ o, l.count o = (Pi.single (some 0) 1 : Option (Fin 1) → ℕ) o) → l = [some 0] := by
      intro l hl
      have hmem : ∀ o ∈ l, o = some 0 := fun o ho => by
        by_contra hne
        have := List.count_pos_iff.2 ho
        rw [hl, Pi.single_eq_of_ne hne] at this
        omega
      have hlen := hl (some 0)
      rw [Pi.single_eq_same, List.count_eq_length.2 fun o ho => (hmem o ho).symm] at hlen
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlen
      rw [hmem a (List.mem_singleton_self a)]
    rw [key l hl, key l' hl']
    simp [nodeE, nodeF, Submodule.mem_span_singleton_self]
  have e := h.2.2.2 (Pi.single (some 0) 1) (some 0)
  rw [IntertwinesCoproduct, if_neg (by simp), show (Pi.single (some 0) 1 - Pi.single (some 0) 1 :
      Option (Fin 1) → ℕ) = 0 from funext fun o => Nat.sub_self _, h.2.1, ← hc] at e
  simp only [nodeE, nodeK, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul] at e
  have hcomm := congrArg (toLoop CartanDatum.slTwo two)
    (x_zero_commutator (C := CartanDatum.slTwo) (q := two) 0)
  simp only [map_sub, map_mul, map_smul, qPow_two] at hcomm
  let Φ : borel CartanDatum.slTwo two ⊗[ℂ] QuantumLoop CartanDatum.slTwo two →ₗ[ℂ] ℂ :=
    TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
      ((entry 0 1).comp (borel CartanDatum.slTwo two).val.toLinearMap) (entry 0 0))
  have hE : ∀ u, Φ (Borel.e CartanDatum.slTwo two 0 ⊗ₜ[ℂ] toLoop CartanDatum.slTwo two u) =
      evalRep CartanDatum.slTwo two 1 two_sub_ne u 0 0 := fun u => by
    show entry 0 1 (toLoop CartanDatum.slTwo two (x CartanDatum.slTwo two 1 0 0)) *
      entry 0 0 (toLoop CartanDatum.slTwo two u) = _
    rw [entry_toLoop, entry_toLoop]
    simp [evalRep, x, freeX, evalGen]
  have hk : ∀ s : ℤˣ, evalRep CartanDatum.slTwo two 1 two_sub_ne
      (QuantumAffine.k CartanDatum.slTwo two s 0) 0 0 = ((two ^ (s : ℤ) : ℂˣ) : ℂ) := fun s => by
    simp [evalRep, QuantumAffine.k, freeK, evalGen, qPow_two]
  have e' := congrArg Φ e
  simp only [map_add, map_smul, Borel.e, Borel.k] at e'
  rw [← map_mul, ← map_mul] at e'
  erw [hE, hE, hE, hE] at e'
  rw [hk, hk] at e'
  have hef := congrArg (fun M => M 0 0)
    (congrArg (evalRep CartanDatum.slTwo two 1 two_sub_ne)
      (x_zero_commutator (C := CartanDatum.slTwo) (q := two) 0))
  simp only [map_sub, map_smul, qPow_two, Matrix.sub_apply, Matrix.smul_apply, hk] at hef
  rw [← hc]
  congr 1
  simp at e' hef ⊢
  linear_combination (-1 : ℂ) * e' - c * hef

/-- `q = 2` is no root of unity. -/
theorem two_not_isOfFinOrder : ¬ IsOfFinOrder (Units.mk0 (2 : ℂ) two_ne_zero) := fun h => by
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  rw [← zpow_natCast, ← zpow_zero (Units.mk0 (2 : ℂ) two_ne_zero)] at he
  have := two_zpow_injective he
  omega

/-- Non-example. A pair of generators with `e_0` doubled alone has no R-matrix family: the family
belongs to a pair with the commutator of the algebra. -/
theorem rMatrix_double_not (Θ : (Option (Fin 1) → ℕ) →
      borel CartanDatum.slTwo two ⊗[ℂ] QuantumLoop CartanDatum.slTwo two) :
    ¬ IsRaisingIntertwiner CartanDatum.slTwo two ((2 : ℂ) • eTheta _) fTheta Θ :=
  fun h => nodeZeroPair_double_not h.1

/-- Non-example. The trivial family is no R-matrix. -/
theorem rMatrix_trivial_not :
    ¬ IsRaisingIntertwiner CartanDatum.slTwo (Units.mk0 2 two_ne_zero) (eTheta _) fTheta
      (fun β => if β = 0 then 1 else 0) := by
  intro h
  obtain ⟨-, h1⟩ := rMatrix_simpleRoot h
  have hne : (Pi.single (some 0) 1 : Option (Fin 1) → ℕ) ≠ 0 := fun e => by
    simpa using congrFun e (some 0)
  rw [if_neg hne] at h1
  let Φ : borel CartanDatum.slTwo two ⊗[ℂ] QuantumLoop CartanDatum.slTwo two →ₗ[ℂ] ℂ :=
    TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
      ((entry 0 1).comp (borel CartanDatum.slTwo two).val.toLinearMap) (entry 1 0))
  have h2 := congrArg Φ h1
  rw [map_zero, map_smul] at h2
  have hval : Φ (Borel.e CartanDatum.slTwo two 0 ⊗ₜ[ℂ]
      toLoop CartanDatum.slTwo two (x CartanDatum.slTwo two (-1) 0 0)) = 1 := by
    show entry 0 1 (toLoop CartanDatum.slTwo two (x CartanDatum.slTwo two 1 0 0)) *
      entry 1 0 (toLoop CartanDatum.slTwo two (x CartanDatum.slTwo two (-1) 0 0)) = 1
    rw [entry_toLoop, entry_toLoop]
    simp [evalRep, x, freeX, evalGen]
  rw [hval] at h2
  norm_num at h2

/-- Non-example. The zero family is no R-matrix. -/
theorem rMatrix_zero_not :
    ¬ IsRaisingIntertwiner CartanDatum.slTwo (Units.mk0 2 two_ne_zero) (eTheta _) fTheta 0 := by
  rintro ⟨-, h0, -, -⟩
  let Φ : borel CartanDatum.slTwo two ⊗[ℂ] QuantumLoop CartanDatum.slTwo two →ₗ[ℂ] ℂ :=
    TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
      ((entry 0 0).comp (borel CartanDatum.slTwo two).val.toLinearMap) (entry 0 0))
  have h1 : Φ 0 = Φ 1 := congrArg Φ h0
  have hval : Φ 1 = 1 := by
    rw [Algebra.TensorProduct.one_def]
    show entry 0 0 ((1 : borel CartanDatum.slTwo two) : QuantumLoop CartanDatum.slTwo two) *
      entry 0 0 1 = 1
    rw [OneMemClass.coe_one, ← map_one (toLoop CartanDatum.slTwo two), entry_toLoop]
    simp
  rw [map_zero, hval] at h1
  exact zero_ne_one h1

/-- Value. At `q = 2` the quasi-R-matrix of `sl(2)` is `-(q - q⁻¹) e ⊗ f` in the degree `α_1`, which
intertwines the coproducts of `e` and those of `f` there. -/
theorem intertwines_simpleRoot :
    let α : Option (Fin 1) → ℕ := Pi.single (some 0) 1
    let X := (-((two : ℂ) - (two⁻¹ : ℂˣ))) • (Borel.e CartanDatum.slTwo two 0 ⊗ₜ[ℂ]
      toLoop CartanDatum.slTwo two (x CartanDatum.slTwo two (-1) 0 0))
    IntertwinesCoproduct CartanDatum.slTwo two (eTheta _) (fun β => if β = 0 then 1 else X) α
        (some 0) ∧
      IntertwinesCoproductLowering CartanDatum.slTwo two fTheta
        (fun β => if β = 0 then 1 else X) α (some 0) ∧
      ∀ Θ, IsQuasiRMatrix CartanDatum.slTwo two Θ → Θ α = X := by
  dsimp only
  have hne : (Pi.single (some 0) 1 : Option (Fin 1) → ℕ) ≠ 0 := fun e => by
    simpa using congrFun e (some 0)
  have h1 : (two : ℂ) - ((two⁻¹ : ℂˣ) : ℂ) ≠ 0 := by norm_num [two]
  have hcomm := congrArg (toLoop CartanDatum.slTwo two)
    (x_zero_commutator (C := CartanDatum.slTwo) (q := two) 0)
  simp only [map_sub, map_mul, map_smul, qPow_two] at hcomm
  have h2 : toLoop CartanDatum.slTwo two (QuantumAffine.k CartanDatum.slTwo two 1 0) -
      toLoop CartanDatum.slTwo two (QuantumAffine.k CartanDatum.slTwo two (-1) 0) =
      ((two : ℂ) - ((two⁻¹ : ℂˣ) : ℂ)) •
        (toLoop CartanDatum.slTwo two (x CartanDatum.slTwo two 1 0 0) *
          toLoop CartanDatum.slTwo two (x CartanDatum.slTwo two (-1) 0 0) -
        toLoop CartanDatum.slTwo two (x CartanDatum.slTwo two (-1) 0 0) *
          toLoop CartanDatum.slTwo two (x CartanDatum.slTwo two 1 0 0)) := by
    rw [hcomm, smul_smul, mul_inv_cancel₀ h1, one_smul]
  refine ⟨?_, ?_, fun Θ hΘ => ?_⟩
  · simp only [IntertwinesCoproduct, hne, Pi.single_eq_same, one_ne_zero, if_false, if_true,
      show (Pi.single (some 0) 1 - Pi.single (some 0) 1 : Option (Fin 1) → ℕ) = 0 from
        funext fun o => Nat.sub_self _]
    simp only [nodeE, nodeK, Borel.e, Borel.k, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      Algebra.TensorProduct.tmul_mul_tmul, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_add]
    congr 1
    linear_combination (norm := module) -h2
  · simp only [IntertwinesCoproductLowering, hne, Pi.single_eq_same, one_ne_zero, if_false, if_true,
      show (Pi.single (some 0) 1 - Pi.single (some 0) 1 : Option (Fin 1) → ℕ) = 0 from
        funext fun o => Nat.sub_self _]
    simp only [map_one, map_smul, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
      Subalgebra.coe_val, nodeF, nodeK, Borel.e, Borel.k, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul',
      ← TensorProduct.add_tmul]
    congr 1
    linear_combination (norm := module) h2
  · obtain ⟨hu, hq, -⟩ := quasiRMatrix_existsUnique CartanDatum.slTwo two
      CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
      CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 two_not_isOfFinOrder
    rw [hu.unique hΘ hq, (quasiRMatrix_values CartanDatum.slTwo two
      CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
      CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 two_not_isOfFinOrder
      nodeZeroPair_slTwo).2.2.2 0, qPow_two]

/-- Non-example. The trivial and the zero family are no quasi-R-matrix. -/
theorem quasiRMatrix_trivial_not :
    ¬ IsQuasiRMatrix CartanDatum.slTwo two (fun β => if β = 0 then 1 else 0) ∧
      ¬ IsQuasiRMatrix CartanDatum.slTwo two 0 := by
  refine ⟨fun ⟨e₀, f₀, hp, h0, hmem, hrel⟩ => ?_, fun ⟨e₀, f₀, hp, h0, hmem, hrel⟩ => ?_⟩ <;>
    have h : IsRaisingIntertwiner CartanDatum.slTwo two e₀ f₀ _ :=
      ⟨hp, h0, hmem, fun β o => (hrel β o).1⟩
  · exact rMatrix_trivial_not (h.of_isNodeZeroPair
      CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
      CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 two_not_isOfFinOrder
        nodeZeroPair_slTwo)
  · exact rMatrix_zero_not (h.of_isNodeZeroPair
      CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
      CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 two_not_isOfFinOrder
        nodeZeroPair_slTwo)

/-- Example. Beck's pair has an R-matrix family at `q = 2`, so the transfer matrices below are
those of an actual one. -/
theorem exists_rMatrix_slTwo :
    ∃ Θ, IsRaisingIntertwiner CartanDatum.slTwo (Units.mk0 2 two_ne_zero) (eTheta _) fTheta Θ :=
  Loop.exists_isRaisingIntertwiner CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
    CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2
    two_not_isOfFinOrder nodeZeroPair_slTwo

/-- Value. The quasi-R-matrix of the transfer matrices of `sl(2)` at `q = 2` begins with `1`. -/
theorem quasiRMatrix_slTwo :
    quasiRMatrix CartanDatum.slTwo (Units.mk0 2 two_ne_zero) 0 = 1 := by
  obtain ⟨Θ, hΘ⟩ := exists_rMatrix_slTwo
  obtain ⟨e₀, f₀, h⟩ := exists_isRaisingIntertwiner_quasiRMatrix ⟨Θ, hΘ.isQuasiRMatrix
    CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
    CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 two_not_isOfFinOrder⟩
  exact h.2.1

/-- The integer powers of `q_1 = 2` are distinct. -/
theorem weightCharacter_injective {y z : Fin 1 → ℤ}
    (h : Borel.weightCharacter CartanDatum.slTwo two y =
      Borel.weightCharacter CartanDatum.slTwo two z) : y = z := by
  funext i
  have := congrFun h i
  rw [Borel.weightCharacter, Borel.weightCharacter, Fin.eq_zero i, qPow_two] at this
  rw [Fin.eq_zero i]
  exact two_zpow_injective this

/-- The one-dimensional module of the weight `y ω`. -/
noncomputable abbrev charModule (y : ℤ) : ModuleCat.{0} (borel CartanDatum.slTwo two) :=
  cat (charRep (two ^ y))

/-- It is finite-dimensional. -/
instance (y : ℤ) : Module.Finite ℂ (charModule y) :=
  Module.Finite.equiv (toCat (charRep (two ^ y)))

/-- Its weight lies in `-Q^+` for `y = -2`. -/
theorem charModule_below_zero (ω : Fin 1 → ℂˣ)
    (hω : Borel.weightSpace CartanDatum.slTwo two (charModule (-2)) ω ≠ ⊥) :
    ∃ n : Fin 1 →₀ ℕ, ω = Borel.weightCharacter CartanDatum.slTwo two
      (fun j => ((-1 : ℤˣ) : ℤ) * ∑ i, CartanDatum.slTwo.cartan j i * (n i : ℤ)) := by
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hω
  obtain ⟨a, rfl⟩ := (toCat (charRep (two ^ (-2 : ℤ)))).surjective w
  refine ⟨Finsupp.single 0 1, funext fun i => Units.ext ?_⟩
  have ha : a ≠ 0 := fun e => hw0 (by rw [e, map_zero])
  have h := (mem_weightSpace _ _ _ _).1 hw 0
  rw [char_smul, ← map_smul, (toCat _).injective.eq_iff, borelCharacter_k] at h
  rw [Fin.eq_zero i, Borel.weightCharacter, qPow_two, Fin.sum_univ_one,
    CartanDatum.slTwo.cartan_diag]
  simpa using (mul_right_cancel₀ ha (by simpa using h)).symm

/-- Its weight lies in `Q^+` for `y = 2`. -/
theorem charModule_above_zero (ω : Fin 1 → ℂˣ)
    (hω : Borel.weightSpace CartanDatum.slTwo two (charModule 2) ω ≠ ⊥) :
    ∃ n : Fin 1 →₀ ℕ, ω = Borel.weightCharacter CartanDatum.slTwo two
      (fun j => ((1 : ℤˣ) : ℤ) * ∑ i, CartanDatum.slTwo.cartan j i * (n i : ℤ)) := by
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hω
  obtain ⟨a, rfl⟩ := (toCat (charRep (two ^ (2 : ℤ)))).surjective w
  refine ⟨Finsupp.single 0 1, funext fun i => Units.ext ?_⟩
  have ha : a ≠ 0 := fun e => hw0 (by rw [e, map_zero])
  have h := (mem_weightSpace _ _ _ _).1 hw 0
  rw [char_smul, ← map_smul, (toCat _).injective.eq_iff, borelCharacter_k] at h
  rw [Fin.eq_zero i, Borel.weightCharacter, qPow_two, Fin.sum_univ_one,
    CartanDatum.slTwo.cartan_diag]
  simpa using (mul_right_cancel₀ ha (by simpa using h)).symm

/-- Its weight space. -/
theorem charModule_weightSpace (y : ℤ) (z : Fin 1 → ℤ) :
    Borel.weightSpace CartanDatum.slTwo two (charModule y)
      (Borel.weightCharacter CartanDatum.slTwo two z) = if z 0 = y then ⊤ else ⊥ := by
  split_ifs with hz
  · refine Submodule.eq_top_iff'.2 fun w => (mem_weightSpace _ _ _ _).2 fun i => ?_
    obtain ⟨a, rfl⟩ := (toCat (charRep (two ^ y))).surjective w
    rw [char_smul, ← map_smul, borelCharacter_k, Borel.weightCharacter, Fin.eq_zero i, qPow_two,
      hz]
    simp
  · refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
    obtain ⟨a, rfl⟩ := (toCat (charRep (two ^ y))).surjective w
    have h := (mem_weightSpace _ _ _ _).1 hw 0
    rw [char_smul, ← map_smul, (toCat _).injective.eq_iff, borelCharacter_k,
      Borel.weightCharacter, qPow_two] at h
    rw [LinearEquiv.map_eq_zero_iff]
    by_contra ha
    exact hz (two_zpow_injective (Units.ext (mul_right_cancel₀ ha (by simpa using h)))).symm

/-- The trace on its weight spaces. -/
theorem charModule_weightTrace (y : ℤ) (z : Fin 1 → ℤ) (b : borel CartanDatum.slTwo two) :
    weightTrace CartanDatum.slTwo two (charModule y) z b =
      if z 0 = y then borelCharacter two_sub_ne (two ^ y) b else 0 := by
  set p := Borel.weightSpace CartanDatum.slTwo two (charModule y)
    (Borel.weightCharacter CartanDatum.slTwo two z) with hp
  show LinearMap.trace ℂ p (componentProjection _ _ ∘ₗ Algebra.lsmul ℂ ℂ _ b ∘ₗ p.subtype) = _
  split_ifs with hz
  · have htop : p = ⊤ := by rw [hp, charModule_weightSpace, if_pos hz]
    have hcompl : IsCompl p
        (⨆ ω ≠ Borel.weightCharacter CartanDatum.slTwo two z,
          Borel.weightSpace CartanDatum.slTwo two (charModule y) ω) := by
      have hbot : (⨆ ω ≠ Borel.weightCharacter CartanDatum.slTwo two z,
          Borel.weightSpace CartanDatum.slTwo two (charModule y) ω) = ⊥ := by
        refine iSup_eq_bot.2 fun ω => iSup_eq_bot.2 fun hω =>
          (Submodule.eq_bot_iff (Borel.weightSpace CartanDatum.slTwo two (charModule y) ω)).2
            fun w hw => ?_
        obtain ⟨a, rfl⟩ := (toCat (charRep (two ^ y))).surjective w
        have h := (mem_weightSpace _ _ _ _).1 hw 0
        rw [char_smul, ← map_smul, (toCat _).injective.eq_iff, borelCharacter_k] at h
        rw [LinearEquiv.map_eq_zero_iff]
        by_contra ha
        refine hω (funext fun i => ?_)
        rw [Fin.eq_zero i, Borel.weightCharacter, qPow_two, hz]
        exact (Units.ext (mul_right_cancel₀ ha (by simpa using h))).symm
      rw [htop, hbot]
      exact isCompl_top_bot
    have hscal : componentProjection (Borel.weightSpace CartanDatum.slTwo two (charModule y))
        (Borel.weightCharacter CartanDatum.slTwo two z) ∘ₗ Algebra.lsmul ℂ ℂ _ b ∘ₗ p.subtype =
        borelCharacter two_sub_ne (two ^ y) b • LinearMap.id := by
      refine LinearMap.ext fun w => Subtype.ext ?_
      rw [LinearMap.comp_apply, (componentProjection_apply _ _ hcompl _).1
        (Submodule.eq_top_iff'.1 htop _)]
      obtain ⟨a, ha⟩ := (toCat (charRep (two ^ y))).surjective (w : charModule y)
      show b • (w : charModule y) = borelCharacter two_sub_ne (two ^ y) b • (w : charModule y)
      rw [← ha, char_smul, ← map_smul, smul_eq_mul]
    have : Module.Finite ℂ (charModule y) := Module.Finite.equiv (toCat (charRep (two ^ y)))
    rw [hscal, map_smul, LinearMap.trace_id, htop, finrank_top,
      ← LinearEquiv.finrank_eq (toCat (charRep (two ^ y)))]
    simp
  · have : Subsingleton p := by
      rw [hp, charModule_weightSpace, if_neg hz]
      infer_instance
    rw [Subsingleton.elim (componentProjection _ _ ∘ₗ Algebra.lsmul ℂ ℂ _ b ∘ₗ p.subtype) 0,
      map_zero]

/-- A vector, in the evaluation module. -/
noncomputable def toEval (a : ℂˣ) : (Fin 2 → ℂ) ≃ₗ[ℂ] evalModule a where
  toFun f := RepModule.of (evalEnd CartanDatum.slTwo two a two_sub_ne) f
  invFun w := (RepModule.of (evalEnd CartanDatum.slTwo two a two_sub_ne)).symm w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The basis vector `w_p` of the evaluation module, of weight `1` or `-1`. -/
noncomputable def evalVector (a : ℂˣ) (p : Fin 2) : evalModule a :=
  toEval a (Pi.single p 1)

/-- The weight of `w_p`. -/
def evalWeight (p : Fin 2) : ℤ :=
  if p = 0 then 1 else -1

/-- The weight spaces of the evaluation module. -/
theorem mem_evalModule_weightSpace (a : ℂˣ) (u : Fin 2 → ℂ) (z : Fin 1 → ℤ) :
    toEval a u ∈
        QuantumAffine.weightSpace CartanDatum.slTwo two (evalModule a) z ↔
      ∀ p, u p ≠ 0 → z 0 = evalWeight p := by
  refine (QuantumAffineModuleSanity.eval_mem_weightSpace CartanDatum.slTwo two a two_sub_ne
    u z).trans ?_
  rw [qPow_two]
  constructor
  · intro h p hp
    have := congrFun h p
    fin_cases p
    · exact two_zpow_injective (Units.ext
        (mul_right_cancel₀ hp (by simpa [evalWeight] using this.symm)))
    · exact two_zpow_injective (Units.ext
        (mul_right_cancel₀ hp (by simpa [evalWeight] using this.symm)))
  · intro h
    funext p
    fin_cases p
    · rcases eq_or_ne (u 0) 0 with e | e
      · simp [e]
      · simp [h 0 e, evalWeight]
    · rcases eq_or_ne (u 1) 0 with e | e
      · simp [e]
      · simp [h 1 e, evalWeight]

/-- The value of `q^{-t}` on the basis of the evaluation module. -/
theorem cartanFactor_eval (a : ℂˣ) (h : ℂ) (y : Fin 1 → ℤ) (p : Fin 2) :
    cartanFactor CartanDatum.slTwo two h y (evalModule a) (evalVector a p) =
      Complex.exp (-h * ((y 0 : ℂ) * (evalWeight p : ℂ) / 2)) • evalVector a p := by
  have hmem : evalVector a p ∈
      QuantumAffine.weightSpace CartanDatum.slTwo two (evalModule a) (fun _ => evalWeight p) :=
    (mem_evalModule_weightSpace a _ _).2 fun r hr => by
      rcases eq_or_ne r p with rfl | hne
      · rfl
      · exact absurd (Pi.single_eq_of_ne hne _) hr
  have hcompl : ∀ z : Fin 1 → ℤ,
      IsCompl (QuantumAffine.weightSpace CartanDatum.slTwo two (evalModule a) z)
      (⨆ z' ≠ z, QuantumAffine.weightSpace CartanDatum.slTwo two (evalModule a) z') := by
    intro z
    refine ⟨disjoint_iff.2 ((Submodule.eq_bot_iff _).2 fun w hw => ?_), codisjoint_iff.2 ?_⟩
    · obtain ⟨u, rfl⟩ := (toEval a).surjective w
      have h1 := (mem_evalModule_weightSpace a u z).1 (Submodule.mem_inf.1 hw).1
      let S : Submodule ℂ (evalModule a) :=
        (Submodule.pi Set.univ fun r => if z 0 = evalWeight r then ⊥ else ⊤).map
          (toEval a).toLinearMap
      have hle : (⨆ z' ≠ z, QuantumAffine.weightSpace CartanDatum.slTwo two (evalModule a) z') ≤
          S := by
        refine iSup₂_le fun z' hz' v hv => ?_
        obtain ⟨u', rfl⟩ := (toEval a).surjective v
        refine Submodule.mem_map_of_mem fun r _ => ?_
        show u' r ∈ (if z 0 = evalWeight r then (⊥ : Submodule ℂ ℂ) else ⊤)
        split_ifs with e
        · rw [Submodule.mem_bot]
          by_contra hr
          exact hz' (funext fun i => by
            rw [Fin.eq_zero i, (mem_evalModule_weightSpace a u' z').1 hv r hr, ← e])
        · trivial
      obtain ⟨u', hu', he⟩ := hle (Submodule.mem_inf.1 hw).2
      cases (toEval a).injective he
      rw [show u = 0 from funext fun r => not_not.1 fun e => by
        have : u r ∈ (if z 0 = evalWeight r then (⊥ : Submodule ℂ ℂ) else ⊤) :=
          hu' r (Set.mem_univ r)
        rw [if_pos (h1 r e), Submodule.mem_bot] at this
        exact e this, map_zero]
    · refine eq_top_iff.2 fun v _ => ?_
      obtain ⟨u, rfl⟩ := (toEval a).surjective v
      rw [show u = Pi.single 0 (u 0) + Pi.single 1 (u 1) from funext fun r => by
        fin_cases r <;> simp, map_add]
      have hs : ∀ r₀ : Fin 2, toEval a (Pi.single r₀ (u r₀)) ∈
          QuantumAffine.weightSpace CartanDatum.slTwo two (evalModule a) z ⊔
            ⨆ z' ≠ z, QuantumAffine.weightSpace CartanDatum.slTwo two (evalModule a) z' := by
        intro r₀
        rw [← iSup_split_single]
        refine Submodule.mem_iSup_of_mem (fun _ => evalWeight r₀)
          ((mem_evalModule_weightSpace a _ _).2 fun r hr => ?_)
        rcases eq_or_ne r r₀ with rfl | hne
        · rfl
        · exact absurd (Pi.single_eq_of_ne hne _) hr
      exact add_mem (hs 0) (hs 1)
  rw [cartanFactor, finsum_eq_sum_of_support_subset _
    (s := Finset.univ.image fun r : Fin 2 => fun _ : Fin 1 => evalWeight r) fun z hz => ?_,
    LinearMap.sum_apply, Finset.sum_eq_single (fun _ => evalWeight p)]
  · rw [LinearMap.smul_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      (componentProjection_apply _ _ (hcompl _) _).1 hmem, weightPairing_slTwo]
    congr 2
    push_cast
    ring
  · intro z _ hz
    rw [LinearMap.smul_apply, LinearMap.comp_apply,
      (componentProjection_apply _ _ (hcompl z) _).2 _ (Ne.symm hz) hmem, map_zero, smul_zero]
  · exact fun hn => absurd (Finset.mem_image_of_mem _ (Finset.mem_univ p)) hn
  · by_contra hn
    have hbot : QuantumAffine.weightSpace CartanDatum.slTwo two (evalModule a) z = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
      obtain ⟨u, rfl⟩ := (toEval a).surjective w
      rw [show u = 0 from funext fun r => not_not.1 fun e => hn (Finset.mem_coe.2
        (Finset.mem_image.2 ⟨r, Finset.mem_univ r, funext fun i => by
          rw [Fin.eq_zero i, (mem_evalModule_weightSpace a u z).1 hw r e]⟩)), map_zero]
    refine hz (smul_eq_zero_of_right _ (LinearMap.ext fun w => ?_))
    exact (Submodule.eq_bot_iff _).1 hbot _ (componentProjection _ z w).2

/-- Value. The transfer coefficient of a one-dimensional module is the value of `Θ_{mδ}` times
`q^{-(λ, ν)}`, and only at its weight. -/
theorem twistedTrace_char (Θ : (Option (Fin 1) → ℕ) →
      borel CartanDatum.slTwo two ⊗[ℂ] QuantumLoop CartanDatum.slTwo two) (h : ℂ)
    (a : ℂˣ) (y : ℤ) (z : Fin 1 → ℤ) (m : ℕ) {b : borel CartanDatum.slTwo two}
    {u : QuantumAffine CartanDatum.slTwo two}
    (hΘ : Θ (imaginaryDegree CartanDatum.slTwo m) = b ⊗ₜ toLoop CartanDatum.slTwo two u)
    (p : Fin 2) :
    twistedTrace CartanDatum.slTwo two Θ h (charModule y) (evalModule a) m z
        (evalVector a p) =
      if z 0 = y then (borelCharacter two_sub_ne (two ^ y) b *
        Complex.exp (-h * ((y : ℂ) * (evalWeight p : ℂ) / 2))) • (u • evalVector a p)
      else 0 := by
  rw [twistedTrace, hΘ, Module.End.mul_apply, cartanFactor_eval]
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.lsmul_apply,
    AlgHom.toLinearMap_apply, LinearMap.smul_apply, map_smul, loopEnd_toLoop,
    charModule_weightTrace]
  split_ifs with hz
  · rw [hz, smul_smul, mul_comm]
  · simp

/-- The basis of the evaluation module. -/
noncomputable def evalBasis (a : ℂˣ) : Module.Basis (Fin 2) ℂ (evalModule a) :=
  (Pi.basisFun ℂ (Fin 2)).map (toEval a)

/-- Its vectors. -/
theorem evalBasis_apply (a : ℂˣ) (p : Fin 2) : evalBasis a p = evalVector a p := by
  rw [evalBasis, Module.Basis.map_apply, Pi.basisFun_apply, evalVector]

/-- The component of degree `0` of an R-matrix family. -/
theorem imaginaryDegree_zero_value {Θ : (Option (Fin 1) → ℕ) →
      borel CartanDatum.slTwo two ⊗[ℂ] QuantumLoop CartanDatum.slTwo two} (h0 : Θ 0 = 1) :
    Θ (imaginaryDegree CartanDatum.slTwo 0) =
      (1 : borel CartanDatum.slTwo two) ⊗ₜ toLoop CartanDatum.slTwo two 1 := by
  rw [show imaginaryDegree CartanDatum.slTwo 0 = 0 from funext fun o => by
    cases o <;> simp [imaginaryDegree], h0, map_one, Algebra.TensorProduct.one_def]

/-- Value. For a family with `Θ_0 = 1` the constant term of the one-dimensional module of weight
`y ω`, summed over the torus, multiplies `w_p` by `v^y q^{∓y/2}`. -/
theorem torusSum_char {Θ : (Option (Fin 1) → ℕ) →
      borel CartanDatum.slTwo two ⊗[ℂ] QuantumLoop CartanDatum.slTwo two}
    (h0 : Θ 0 = 1) (h : ℂ) (a v : ℂˣ) (y : ℤ) (p : Fin 2) :
    torusSum (twistedTrace CartanDatum.slTwo two Θ h (charModule y) (evalModule a) 0) (fun _ => v)
        (evalVector a p) =
      (((v ^ y : ℂˣ) : ℂ) * Complex.exp (-h * ((y : ℂ) * (evalWeight p : ℂ) / 2))) •
        evalVector a p := by
  have hΘ := imaginaryDegree_zero_value h0
  have key : ∀ (z : Fin 1 → ℤ), z ≠ (fun _ => y) → ∀ r,
      twistedTrace CartanDatum.slTwo two Θ h (charModule y) (evalModule a) 0 z
        (evalVector a r) = 0 := fun z hz r => by
    rw [twistedTrace_char Θ h a y z 0 hΘ,
      if_neg fun e => hz (funext fun i => by rw [Fin.eq_zero i, e])]
  have key' : ∀ (z : Fin 1 → ℤ), z ≠ (fun _ => y) →
      twistedTrace CartanDatum.slTwo two Θ h (charModule y) (evalModule a) 0 z = 0 :=
    fun z hz => (evalBasis a).ext fun r => by rw [evalBasis_apply, key z hz, LinearMap.zero_apply]
  rw [torusSum, finsum_eq_single _ (fun _ => y) fun z hz => by rw [key' z hz, smul_zero],
    LinearMap.smul_apply, twistedTrace_char Θ h a y _ 0 hΘ, if_pos rfl, map_one, one_smul, one_mul,
    smul_smul]
  simp

/-- The weights of `[y ω]` span it. -/
theorem charModule_iSup (y : ℤ) : (⨆ z : Fin 1 → ℤ, Borel.weightSpace CartanDatum.slTwo two
    (charModule y) (Borel.weightCharacter CartanDatum.slTwo two z)) = ⊤ :=
  eq_top_iff.2 (le_iSup_of_le (fun _ => y) (by rw [charModule_weightSpace, if_pos rfl]))

/-- Property. On a one-dimensional module the universal R-matrix in degree `mδ` is the coefficient
of `u^y z^m` of the transfer matrix. -/
theorem rMatrixFamily_transferCoefficient {h : ℂ} (hh : Complex.exp h = (two : ℂ))
    {R : ∀ V : ModuleCat.{0} (borel CartanDatum.slTwo two),
      (⨆ z : Fin 1 → ℤ, Borel.weightSpace CartanDatum.slTwo two V
        (Borel.weightCharacter CartanDatum.slTwo two z)) = ⊤ →
        ∀ W : TypeOneModule CartanDatum.slTwo two, (Option (Fin 1) → ℕ) →
          Module.End ℂ (V ⊗[ℂ] W)}
    (hR : IsRMatrixFamily CartanDatum.slTwo two h R) (a : ℂˣ) (y : ℤ) (m : ℕ) (p : Fin 2)
    (v : charModule y) :
    R (charModule y) (charModule_iSup y) (evalModule a) (imaginaryDegree CartanDatum.slTwo m)
        (v ⊗ₜ evalVector a p) =
      v ⊗ₜ transferCoefficient CartanDatum.slTwo two hh (charModule y) (evalModule a) m
        (fun _ => y) (evalVector a p) := by
  obtain ⟨hu, hq', -⟩ := quasiRMatrix_existsUnique CartanDatum.slTwo two
    CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
    CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 two_not_isOfFinOrder
  obtain ⟨-, Θ, hΘ, hf⟩ := hR
  obtain rfl : Θ = quasiRMatrix CartanDatum.slTwo two := hu.unique hΘ hq'
  rw [hf _ _ _ _ (fun _ => y) v (by rw [charModule_weightSpace, if_pos rfl]; trivial) _,
    transferCoefficient, twistedTrace, Module.End.mul_apply, cartanFactor_eval,
    TensorProduct.tmul_smul, map_smul, map_smul, TensorProduct.tmul_smul]
  congr 1
  generalize quasiRMatrix CartanDatum.slTwo two (imaginaryDegree CartanDatum.slTwo m) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp [hs, ht, TensorProduct.tmul_add]
  | tmul b u =>
    rw [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply, TensorProduct.lift.tmul,
      LinearMap.compl₁₂_apply, LinearMap.lsmul_apply, LinearMap.smul_apply,
      AlgHom.toLinearMap_apply,
      charModule_weightTrace, if_pos rfl, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    obtain ⟨c, rfl⟩ := (toCat (charRep (two ^ y))).surjective v
    show (b • toCat _ c) ⊗ₜ _ = _
    rw [char_smul, ← map_smul, smul_eq_mul]

/-- Non-example. The zero family and `Θ` without its Cartan part are no universal R-matrix. -/
theorem rMatrixFamily_not {h : ℂ} (hh : Complex.exp h = (two : ℂ)) :
    (¬ IsRMatrixFamily CartanDatum.slTwo two h fun _ _ _ _ => 0) ∧
      ¬ IsRMatrixFamily CartanDatum.slTwo two h fun V _ W β =>
        Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (M := V) (N := W)
          (Algebra.TensorProduct.map (Algebra.lsmul ℂ ℂ V) W.loopEnd
            (quasiRMatrix CartanDatum.slTwo two β)) := by
  set v := toCat (charRep (two ^ (2 : ℤ))) 1
  set w := evalVector 1 0
  let Φ : charModule 2 ⊗[ℂ] evalModule 1 →ₗ[ℂ] ℂ :=
    TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
      (toCat (charRep (two ^ (2 : ℤ)))).symm.toLinearMap
      ((LinearMap.proj 0).comp (toEval 1).symm.toLinearMap))
  have hΦ : Φ (v ⊗ₜ w) = 1 := by simp [Φ, v, w, evalVector]
  have hv : v ∈ Borel.weightSpace CartanDatum.slTwo two (charModule 2)
      (Borel.weightCharacter CartanDatum.slTwo two fun _ => 2) := by
    rw [charModule_weightSpace, if_pos rfl]
    trivial
  have hw : w ∈ QuantumAffine.weightSpace CartanDatum.slTwo two (evalModule 1)
      (fun _ => evalWeight 0) :=
    (mem_evalModule_weightSpace 1 _ _).2 fun r hr => by
      rcases eq_or_ne r 0 with rfl | hne
      · rfl
      · exact absurd (Pi.single_eq_of_ne hne _) hr
  have hexp : ∀ {R : ∀ V : ModuleCat.{0} (borel CartanDatum.slTwo two),
      (⨆ z : Fin 1 → ℤ, Borel.weightSpace CartanDatum.slTwo two V
        (Borel.weightCharacter CartanDatum.slTwo two z)) = ⊤ →
        ∀ W : TypeOneModule CartanDatum.slTwo two, (Option (Fin 1) → ℕ) →
          Module.End ℂ (V ⊗[ℂ] W)}, IsRMatrixFamily CartanDatum.slTwo two h R →
      Φ (R (charModule 2) (charModule_iSup 2) (evalModule 1) 0 (v ⊗ₜ w)) = 2⁻¹ := fun hR => by
    rw [(rMatrixFamily_values CartanDatum.slTwo two
      CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
      CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 two_not_isOfFinOrder hR _ _ _ _ _ v hv
      w hw).1, map_smul, hΦ, weightPairing_slTwo]
    simp [evalWeight, Complex.exp_neg, hh, two]
  refine ⟨fun hR => ?_, fun hR => ?_⟩ <;> have e := hexp hR
  · simp at e
  · rw [quasiRMatrix_slTwo, map_one, Algebra.TensorProduct.one_def,
      Module.endTensorEndAlgHom_apply] at e
    erw [hΦ] at e
    norm_num at e

section family

variable {h : ℂ} (hh : Complex.exp h = (two : ℂ))
include hh

/-- Value. The constant term of the transfer matrix of `[ω]` has the values `u q^{∓1/2}`. -/
theorem transferMatrix_char (a v : ℂˣ) :
    (transferMatrix CartanDatum.slTwo two hh (charModule 1) (fun _ => v) 0).1 (evalModule a)
        (evalVector a 0) = ((v : ℂ) * Complex.exp (-h / 2)) • evalVector a 0 ∧
      (transferMatrix CartanDatum.slTwo two hh (charModule 1) (fun _ => v) 0).1 (evalModule a)
        (evalVector a 1) = ((v : ℂ) * Complex.exp (h / 2)) • evalVector a 1 := by
  rw [FurtherTheory.TransferNaturality.transferMatrix_eq_torusSum]
  constructor <;>
  · refine (torusSum_char quasiRMatrix_slTwo h a v 1 _).trans ?_
    simp [evalWeight, neg_div]
    ring_nf

/-- Value. The page's example: the transfer matrix of the one-dimensional module of weight `α` is
`v k⁻¹`, `v = u²` the value of `α`; this fixes the sign of `t` and the relation `q = exp h`. -/
theorem transferMatrix_simpleRoot (a v : ℂˣ) (p : Fin 2) :
    (transferMatrix CartanDatum.slTwo two hh (charModule 2) (fun _ => v) 0).1 (evalModule a)
        (evalVector a p) =
      ((v ^ 2 : ℂˣ) : ℂ) • (QuantumAffine.k CartanDatum.slTwo two (-1) 0 • evalVector a p) := by
  have hk : QuantumAffine.k CartanDatum.slTwo two (-1) 0 • evalVector a p =
      ((two ^ (-evalWeight p) : ℂˣ) : ℂ) • evalVector a p := by
    show toEval a (evalEnd CartanDatum.slTwo two a two_sub_ne
      (QuantumAffine.k CartanDatum.slTwo two (-1) 0) (Pi.single p 1)) = _
    rw [evalVector, ← map_smul, evalEnd_apply]
    congr 1
    funext r
    fin_cases p <;> fin_cases r <;>
      simp [evalRep, QuantumAffine.k, freeK, evalGen, evalWeight, qPow_two, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
  rw [FurtherTheory.TransferNaturality.transferMatrix_eq_torusSum]
  refine (torusSum_char quasiRMatrix_slTwo h a v 2 p).trans ?_
  rw [hk, smul_smul]
  congr 2
  rw [Units.val_zpow_eq_zpow_val, ← hh, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- Value. For `[-α]` the constant term of the series is `y q^{±1}` on the diagonal: the entry at
`y^n` is the coefficient of `u^{-nα}`. -/
theorem transferSeriesMatrix_char (a : ℂˣ) (r c : Fin 2) (n : Fin 1 →₀ ℕ) :
    transferSeriesMatrix CartanDatum.slTwo two hh (-1) (charModule (-2)) charModule_below_zero
        (evalModule a) (evalBasis a)
        0 r c n =
      if n 0 = 1 ∧ r = c then Complex.exp (h * (evalWeight c : ℂ)) else 0 := by
  have hΘ0 := imaginaryDegree_zero_value quasiRMatrix_slTwo
  have hb := evalBasis_apply a c
  rw [transferSeriesMatrix]
  simp only [Units.val_neg, Units.val_one, neg_neg, one_mul]
  show (evalBasis a).repr (twistedTrace CartanDatum.slTwo two
    (quasiRMatrix CartanDatum.slTwo two) h (charModule (-2))
    (evalModule a) 0 (fun j => -∑ i, CartanDatum.slTwo.cartan j i * (n i : ℤ)) (evalBasis a c)) r =
      _
  rw [hb, twistedTrace_char _ h a (-2) _ 0 hΘ0, ← hb]
  simp only [Fin.sum_univ_one, CartanDatum.slTwo.cartan_diag, map_one, one_smul, one_mul]
  by_cases hn : n 0 = 1
  · rw [if_pos (by omega), map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    rcases eq_or_ne r c with rfl | hrc
    · rw [Finsupp.single_eq_same, mul_one, if_pos ⟨hn, rfl⟩]
      congr 1
      push_cast
      ring
    · rw [Finsupp.single_eq_of_ne hrc, mul_zero, if_neg fun e => hrc e.2]
  · rw [if_neg (by omega), map_zero, Finsupp.zero_apply, if_neg fun e => hn e.1]

/-- Value. For `[α]` the constant term of the series is `v q^{∓1}` on the diagonal: the entry at
`v^n` is the coefficient of `u^{nα}`, as in the page's `t_{L(α)} = v k⁻¹`. -/
theorem transferSeriesMatrix_char_one (a : ℂˣ) (r c : Fin 2) (n : Fin 1 →₀ ℕ) :
    transferSeriesMatrix CartanDatum.slTwo two hh 1 (charModule 2) charModule_above_zero
        (evalModule a) (evalBasis a)
        0 r c n =
      if n 0 = 1 ∧ r = c then Complex.exp (-h * (evalWeight c : ℂ)) else 0 := by
  have hΘ0 := imaginaryDegree_zero_value quasiRMatrix_slTwo
  have hb := evalBasis_apply a c
  rw [transferSeriesMatrix]
  show (evalBasis a).repr (twistedTrace CartanDatum.slTwo two
    (quasiRMatrix CartanDatum.slTwo two) h (charModule 2)
    (evalModule a) 0 (fun j => -((1 : ℤˣ) : ℤ) * -∑ i, CartanDatum.slTwo.cartan j i * (n i : ℤ))
    (evalBasis a c)) r = _
  rw [hb, twistedTrace_char _ h a 2 _ 0 hΘ0, ← hb]
  simp only [Fin.sum_univ_one, CartanDatum.slTwo.cartan_diag, map_one, one_smul, one_mul,
    Units.val_one, neg_mul, neg_neg]
  by_cases hn : n 0 = 1
  · rw [if_pos (by omega), map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    rcases eq_or_ne r c with rfl | hrc
    · rw [Finsupp.single_eq_same, mul_one, if_pos ⟨hn, rfl⟩]
      congr 1
      push_cast
      ring
    · rw [Finsupp.single_eq_of_ne hrc, mul_zero, if_neg fun e => hrc e.2]
  · rw [if_neg (by omega), map_zero, Finsupp.zero_apply, if_neg fun e => hn e.1]

/-- Value. For `s = 1` a weight off `0` has its coefficient in the series: the variables are
`v_i = u^{α_i}`, not their inverses. -/
theorem transferSeriesMatrix_one_exists :
    ∃ (V : ModuleCat.{0} (borel CartanDatum.slTwo two))
      (hV : ∀ ω, Borel.weightSpace CartanDatum.slTwo two V ω ≠ ⊥ → ∃ n : Fin 1 →₀ ℕ,
        ω = Borel.weightCharacter CartanDatum.slTwo two
          fun j => ((1 : ℤˣ) : ℤ) * ∑ i, CartanDatum.slTwo.cartan j i * (n i : ℤ))
      (W : TypeOneModule CartanDatum.slTwo two) (D : ℕ) (b : Module.Basis (Fin D) ℂ W) (r c : Fin D)
      (n : Fin 1 →₀ ℕ), n 0 ≠ 0 ∧
        transferSeriesMatrix CartanDatum.slTwo two hh 1 V hV W b 0 r c n ≠ 0 := by
  refine ⟨charModule 2, charModule_above_zero, evalModule 1, 2, evalBasis 1, 0, 0,
    Finsupp.single 0 1, by simp, ?_⟩
  rw [transferSeriesMatrix_char_one hh, if_pos ⟨Finsupp.single_eq_same, rfl⟩]
  exact Complex.exp_ne_zero _

end family

/-- Example. The evaluation module is a tensor product of simple modules. -/
theorem eval_isTensorOfSimples (a : ℂˣ) :
    IsTensorOfSimples CartanDatum.slTwo two (evalModule a) := by
  refine .simple _ ?_
  have : Nontrivial (evalModule a) := inferInstanceAs (Nontrivial (Fin 2 → ℂ))
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨inferInstance, fun w hw v => ?_⟩
  obtain ⟨f, rfl⟩ := (toEval a).surjective w
  obtain ⟨g, rfl⟩ := (toEval a).surjective v
  have hE : (evalRep CartanDatum.slTwo two a two_sub_ne (x CartanDatum.slTwo two 1 0 0)).mulVec f =
      ![f 1, 0] := by
    funext p
    fin_cases p <;>
      simp [evalRep, x, freeX, evalGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hF : (evalRep CartanDatum.slTwo two a two_sub_ne
      (x CartanDatum.slTwo two (-1) 0 0)).mulVec ![1, 0] = ![0, 1] := by
    funext p
    fin_cases p <;>
      simp [evalRep, x, freeX, evalGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨z, hz⟩ : ∃ z, (evalRep CartanDatum.slTwo two a two_sub_ne z).mulVec f = ![1, 0] := by
    rcases eq_or_ne (f 1) 0 with h1 | h1
    · have hf0 : f 0 ≠ 0 := fun e => hw (by
        rw [show f = 0 from funext fun p => by fin_cases p <;> simp [e, h1], map_zero])
      refine ⟨algebraMap ℂ _ (f 0)⁻¹, funext fun p => ?_⟩
      fin_cases p <;>
        simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, h1, hf0]
    · refine ⟨(f 1)⁻¹ • x CartanDatum.slTwo two 1 0 0, ?_⟩
      rw [map_smul, Matrix.smul_mulVec, hE]
      funext p
      fin_cases p <;> simp [h1]
  refine ⟨(g 0 • 1 + g 1 • x CartanDatum.slTwo two (-1) 0 0) * z, ?_⟩
  show toEval a (evalEnd CartanDatum.slTwo two a two_sub_ne
    ((g 0 • 1 + g 1 • x CartanDatum.slTwo two (-1) 0 0) * z) f) = toEval a g
  congr 1
  rw [evalEnd_apply, map_mul, ← Matrix.mulVec_mulVec, hz, map_add, map_smul, map_smul, map_one,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hF]
  funext p
  fin_cases p <;> simp

/-- Example. A product of two evaluation modules that is not simple is a tensor product of simple
modules. -/
theorem exists_isTensorOfSimples_not_simple :
    ∃ T : TypeOneModule CartanDatum.slTwo (Units.mk0 2 two_ne_zero),
      IsTensorOfSimples CartanDatum.slTwo (Units.mk0 2 two_ne_zero) T ∧
        ¬ IsSimpleModule (QuantumAffine CartanDatum.slTwo (Units.mk0 2 two_ne_zero)) T := by
  obtain ⟨T, hT, hns⟩ := EvalTensor.exists_isTensorProduct_not_simple
  exact ⟨T, .tensor _ _ T (.simple _ (EvalTensor.isSimpleModule_evalTypeOne 1))
    (EvalTensor.isSimpleModule_evalTypeOne _) hT, hns⟩

/-- A vector of weight `z` of the evaluation module is not zero at the index of that weight. -/
theorem evalModule_weight_cases {a : ℂˣ} {z : Fin 1 → ℤ}
    (hz : QuantumAffine.weightSpace CartanDatum.slTwo two (evalModule a) z ≠ ⊥) :
    z 0 = 1 ∨ z 0 = -1 := by
  obtain ⟨w, hw, hne⟩ := (Submodule.ne_bot_iff _).1 hz
  obtain ⟨u, rfl⟩ := (toEval a).surjective w
  obtain ⟨p, hp⟩ := Function.ne_iff.1 fun e : u = 0 => hne (by rw [e, map_zero])
  have := (mem_evalModule_weightSpace a u z).1 hw p hp
  fin_cases p <;> simp [evalWeight] at this <;> simp [this]

/-- The powers of `2` are distinct. -/
theorem qPow_two_not_finOrder : ¬ IsOfFinOrder (qPow CartanDatum.slTwo two 0) := fun h => by
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  rw [qPow_two, ← zpow_natCast, ← zpow_zero two] at he
  have := two_zpow_injective he
  omega

/-- Example. The evaluation module at `a` has highest weight `ω` and highest monomial
`Y_{a q⁻¹}`, and no other. -/
theorem eval_isHighestMonomial (a : ℂˣ) (ω : Fin 1 → ℤ) (top : Fin 1 × ℂˣ →₀ ℤ) :
    IsHighestMonomial CartanDatum.slTwo two (evalModule a) ω top ↔
      ω = (fun _ => 1) ∧ top = Finsupp.single (0, a * two⁻¹) 1 := by
  have hne : ∀ p : Fin 2,
      QuantumAffine.weightSpace CartanDatum.slTwo two (evalModule a) (fun _ => evalWeight p) ≠
        ⊥ := fun p => (Submodule.ne_bot_iff _).2 ⟨toEval a (Pi.single p 1),
      (mem_evalModule_weightSpace a _ _).2 fun r hr => by
        rcases eq_or_ne r p with rfl | h
        · rfl
        · exact absurd (Pi.single_eq_of_ne h _) hr,
      fun e => by simpa using congrFun ((toEval a).map_eq_zero_iff.1 e) p⟩
  have hl := QuantumAffineQCharacterSanity.eval_mem_lWeightSpace CartanDatum.slTwo two a
    two_sub_ne qPow_two_not_finOrder
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hω : ω = fun _ => 1 := funext fun i => by
      obtain ⟨ht, hht⟩ := h2 _ (hne 0)
      have := hht 0
      simp [evalWeight, CartanDatum.slTwo.cartan_diag] at this
      rw [Fin.eq_zero i]
      rcases evalModule_weight_cases h1 with h | h <;> omega
    refine ⟨hω, ?_⟩
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 h3
    obtain ⟨u, rfl⟩ := (toEval a).surjective w
    obtain ⟨p, hp⟩ := Function.ne_iff.1 fun e : u = 0 => hw0 (by rw [e, map_zero])
    have ht := (hl top u).1 hw p hp
    fin_cases p
    · simpa [QuantumAffineQCharacterSanity.evalMonomial, qPow_two] using ht
    · have := h4 0
      rw [ht, hω] at this
      simp [QuantumAffineQCharacterSanity.evalMonomial, -Finsupp.single_neg] at this
  · rintro ⟨rfl, rfl⟩
    refine ⟨hne 0, fun y hy => ⟨fun _ => if y 0 = 1 then 0 else 1, fun j => ?_⟩, ?_, fun i => ?_⟩
    · rw [Fin.eq_zero j, Fin.sum_univ_one, CartanDatum.slTwo.cartan_diag]
      rcases evalModule_weight_cases hy with h | h <;> simp [h]
    · refine (Submodule.ne_bot_iff _).2 ⟨toEval a (Pi.single 0 1), (hl _ _).2 fun j hj => ?_,
        fun e => by simpa using congrFun ((toEval a).map_eq_zero_iff.1 e) 0⟩
      fin_cases j
      · simp [QuantumAffineQCharacterSanity.evalMonomial, qPow_two]
      · simp at hj
    · simp [Fin.eq_zero i]

/-- Example. At `q = 2` the two-dimensional evaluation module at `1` has highest weight `ω` and
highest monomial `Y_{1/2}`. -/
theorem evalTwo_isHighestMonomial
    (hv : (qPow (CartanDatum.typeA 1) (Units.mk0 2 two_ne_zero) 0 : ℂ) -
      ((qPow (CartanDatum.typeA 1) (Units.mk0 (2 : ℂ) two_ne_zero) 0)⁻¹ : ℂˣ) ≠ 0) :
    IsHighestMonomial (CartanDatum.typeA 1) (Units.mk0 2 two_ne_zero)
      (QuantumAffineExampleModules.evalTwo (Units.mk0 2 two_ne_zero) 1 hv) (fun _ => 1)
      (Finsupp.single (0, (Units.mk0 (2 : ℂ) two_ne_zero)⁻¹) 1) :=
  (eval_isHighestMonomial 1 _ _).2 ⟨rfl, by rw [one_mul]⟩

/-- Value. At `q = 2` the Cartan part on the first vector of the evaluation module, of weight `ω`,
is `q^{-y/2}`; the coefficients of the transfer matrices are elements of `U_q(b⁻)` times it. -/
theorem cartanFactor_evalTwo :
    let q : ℂˣ := Units.mk0 2 two_ne_zero
    ∀ (hv : (qPow (CartanDatum.typeA 1) q 0 : ℂ) - ((qPow (CartanDatum.typeA 1) q 0)⁻¹ : ℂˣ) ≠ 0)
      (h : ℂ) (y : Fin 1 → ℤ),
    cartanFactor (CartanDatum.typeA 1) q h y (QuantumAffineExampleModules.evalTwo q 1 hv)
        (RepModule.of (evalEnd _ _ 1 hv) ![1, 0]) =
      Complex.exp (-h * ((y 0 : ℂ) / 2)) • RepModule.of (evalEnd _ _ 1 hv) ![1, 0] ∧
    ∀ (hh : Complex.exp h = q) V (m : ℕ), ∃ X ∈ FurtherTheory.oppositeBorel (CartanDatum.typeA 1) q,
      ∀ W, transferCoefficient (CartanDatum.typeA 1) q hh V W m y =
        W.loopEnd X * cartanFactor (CartanDatum.typeA 1) q h y W := by
  intro q hv h y
  refine ⟨?_, fun hh V m => FurtherTheory.exists_transferCoefficient_eq hh V m y⟩
  refine (GarsideBaxter.Transfer.cartanFactor_apply_of_mem two_not_isOfFinOrder h y _
    (z := fun _ => 1)
    ((QuantumAffineExampleModules.eval_mem_weightSpace _ _ _ hv ![1, 0] _).2
      (by funext j; fin_cases j <;> simp))).trans ?_
  show Complex.exp (-h * (weightPairing CartanDatum.slTwo y (fun _ => 1) : ℂ)) • _ = _
  rw [weightPairing_slTwo]
  push_cast
  rw [mul_one]
  rfl

/-- Property. A tensor product of simple modules is not zero. -/
theorem isTensorOfSimples_nontrivial {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {q : ℂˣ} {W : TypeOneModule C q} (h : IsTensorOfSimples C q W) : Nontrivial W := by
  induction h with
  | simple S hS => exact IsSimpleModule.nontrivial (QuantumAffine C q) S
  | tensor W S T _ hS hT ih =>
    obtain ⟨l, j, -, φ, -⟩ := hT
    have := IsSimpleModule.nontrivial (QuantumAffine C q) S
    refine Module.nontrivial_of_finrank_pos (R := ℂ) ?_
    rw [← LinearEquiv.finrank_eq φ, Module.finrank_tensorProduct]
    exact Nat.mul_pos Module.finrank_pos Module.finrank_pos

/-- The zero module. -/
noncomputable def zeroModule : TypeOneModule CartanDatum.slTwo two :=
  letI : Module (QuantumAffine CartanDatum.slTwo two) (Fin 0 → ℂ) :=
    Module.compHom (Fin 0 → ℂ) ((Algebra.ofId ℂ (Module.End ℂ (Fin 0 → ℂ))).comp
      (trivialHom CartanDatum.slTwo two)).toRingHom
  { carrier := Fin 0 → ℂ
    isScalarTower := ⟨fun _ _ _ => Subsingleton.elim _ _⟩
    typeOne := ⟨fun _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩ }

/-- Non-example. The zero module is no tensor product of simple modules. -/
theorem zero_not_isTensorOfSimples :
    ¬ IsTensorOfSimples CartanDatum.slTwo two zeroModule := fun h =>
  have h' : Nontrivial (Fin 0 → ℂ) := isTensorOfSimples_nontrivial h
  @false_of_nontrivial_of_subsingleton (Fin 0 → ℂ) h' _

/-- Value. `e_0` acts on the one-dimensional modules as zero. -/
theorem borelCharacter_e_zero {e₀ : borel CartanDatum.slTwo two}
    {f₀ : QuantumLoop CartanDatum.slTwo two} (hp : IsNodeZeroPair CartanDatum.slTwo two e₀ f₀)
    (μ : ℂˣ) : borelCharacter two_sub_ne μ e₀ = 0 := by
  have hk := (nodeZeroPair_weight CartanDatum.slTwo two hp 0).1
  set c := CartanDatum.slTwo.toWeight CartanDatum.slTwo.highestRoot 0 with hc
  have hk' : Borel.k CartanDatum.slTwo two 1 0 * e₀ =
      ((qPow CartanDatum.slTwo two 0 ^ (-c) : ℂˣ) : ℂ) •
        (e₀ * Borel.k CartanDatum.slTwo two 1 0) := Subtype.ext hk
  have h := congrArg (borelCharacter two_sub_ne μ) hk'
  rw [map_mul, map_smul, map_mul, smul_eq_mul, borelCharacter_k, qPow_two] at h
  have hc2 : c = 2 := by
    rw [hc, show CartanDatum.slTwo.highestRoot = ![1] from CartanDatum.typeA1_highestRoot]
    simp [CartanDatum.toWeight, CartanDatum.simpleRoot, CartanDatum.slTwo.cartan_diag]
  rw [hc2] at h
  simp only [Units.val_one, zpow_one] at h
  have h2 : ((two ^ (-2 : ℤ) : ℂˣ) : ℂ) ≠ 1 := by
    rw [Units.val_zpow_eq_zpow_val]
    norm_num
  have := μ.ne_zero
  by_contra he
  exact h2 (mul_right_cancel₀ (mul_ne_zero he this)
    (by linear_combination -h))

/-- Value. On a one-dimensional module no positive power of `z` occurs: with the values in degree
`0` this is the page's example `t_{L(α)} = v k⁻¹` in every degree. -/
theorem transferMatrix_char_succ {h : ℂ} (hh : Complex.exp h = (two : ℂ)) (y : ℤ)
    (W : TypeOneModule CartanDatum.slTwo two) (v : Fin 1 → ℂˣ) (m : ℕ) :
    (transferMatrix CartanDatum.slTwo two hh (charModule y) v (m + 1)).1 W = 0 := by
  obtain ⟨e₀, f₀, hp, -⟩ := (quasiRMatrix_existsUnique CartanDatum.slTwo two
    CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
    CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 two_not_isOfFinOrder).2.1
  have hΘ := (quasiRMatrix_values CartanDatum.slTwo two
    CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
    CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 two_not_isOfFinOrder hp).1
  have hc : ∀ z, transferCoefficient CartanDatum.slTwo two hh (charModule y) W (m + 1) z = 0 := by
    intro z
    rw [transferCoefficient, twistedTrace]
    refine mul_eq_zero_of_left ?_ _
    set L := TensorProduct.lift ((LinearMap.lsmul ℂ (Module.End ℂ W)).compl₁₂
      (weightTrace CartanDatum.slTwo two (charModule y) z) W.loopEnd.toLinearMap)
    have hmem : quasiRMatrix CartanDatum.slTwo two (imaginaryDegree CartanDatum.slTwo (m + 1)) ∈
        LinearMap.ker L := by
      refine (Submodule.span_le.2 ?_) (hΘ.2.2.1 _)
      rintro _ ⟨l, l', hl, -, rfl⟩
      have hmem : (none : Option (Fin 1)) ∈ l :=
        List.count_pos_iff.1 (by rw [hl]; exact Nat.succ_pos m)
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
      simp [L, charModule_weightTrace, nodeE, borelCharacter_e_zero hp]
    exact hmem
  rw [transferMatrix_eval]
  simp [hc]

/-- The highest weight space of the evaluation module is a line. -/
theorem evalModule_weightSpace_top (a : ℂˣ) :
    QuantumAffine.weightSpace CartanDatum.slTwo two (evalModule a) (fun _ => 1) =
      ℂ ∙ evalVector a 0 := by
  refine le_antisymm (fun w hw => ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).2
      ((mem_evalModule_weightSpace a _ _).2 fun r hr => ?_))
  · obtain ⟨u, rfl⟩ := (toEval a).surjective w
    have h1 : u 1 = 0 := by
      by_contra h
      simpa [evalWeight] using (mem_evalModule_weightSpace a u _).1 hw 1 h
    refine Submodule.mem_span_singleton.2 ⟨u 0, ?_⟩
    rw [evalVector, ← map_smul]
    congr 1
    funext p
    fin_cases p <;> simp [h1]
  · rcases eq_or_ne r 0 with rfl | hne
    · rfl
    · exact absurd (Pi.single_eq_of_ne hne _) hr

/-- Value. The coefficient of `u z`: with `V`, `W` the evaluation modules at `a`, `b` it takes the
top vector to `-(a/b) (q - q⁻¹)/(q + q⁻¹)` times its constant term `q^{-1/2}`. -/
theorem transferCoefficient_eval {h : ℂ} (hh : Complex.exp h = (two : ℂ)) (a b : ℂˣ) :
    transferCoefficient CartanDatum.slTwo two hh
        (Borel.restrict CartanDatum.slTwo two (evalModule a)) (evalModule b) 1 (fun _ => 1)
        (evalVector b 0) =
      (Complex.exp (-h / 2) * (-(3 / 5) * ((a : ℂ) / b))) • evalVector b 0 := by
  obtain ⟨hC, hind⟩ : CartanDatum.slTwo.IsFiniteType ∧ CartanDatum.slTwo.IsIndecomposable :=
    CartanDatum.typeA1_isFiniteType_and_isIndecomposable
  have hq : ¬ IsOfFinOrder two := two_not_isOfFinOrder
  obtain ⟨e₀, f₀, hp, -⟩ := (quasiRMatrix_existsUnique CartanDatum.slTwo two hC hind hq).2.1
  have hΘ := (quasiRMatrix_values CartanDatum.slTwo two hC hind hq hp).1
  have hV := QuantumAffineModuleSanity.eval_isKirillovReshetikhin CartanDatum.slTwo two a two_sub_ne
  have hW := QuantumAffineModuleSanity.eval_isKirillovReshetikhin CartanDatum.slTwo two b two_sub_ne
  have : IsSimpleModule (QuantumAffine CartanDatum.slTwo two) (evalModule b) := hW.2.2.1
  have htop :=
    (eval_isHighestMonomial b (fun _ => 1) (Finsupp.single (0, b * two⁻¹) 1)).2 ⟨rfl, rfl⟩
  have hwe := evalModule_weightSpace_top a
  have hwb := evalModule_weightSpace_top b
  have hw0 : ∀ c : ℂˣ, evalVector c 0 ≠ 0 := fun c e => by
    simpa using congrFun ((toEval c).map_eq_zero_iff.1 e) 0
  set V := Borel.restrict CartanDatum.slTwo two (evalModule a)
  set u : V := GarsideBaxter.Baxter.toRestrict (evalModule a) (evalVector a 0)
  have hu : Borel.weightSpace CartanDatum.slTwo two V
      (Borel.weightCharacter CartanDatum.slTwo two fun _ => 1) = ℂ ∙ u := by
    rw [GarsideBaxter.Baxter.weightSpace_restrict, hwe, Submodule.map_span, Set.image_singleton]
    rfl
  have hVtop := GarsideBaxter.Baxter.iSup_weightSpace_restrict (evalModule a)
  have hVind := GarsideBaxter.Borel.iSupIndep_weightSpace CartanDatum.slTwo two V
  obtain ⟨φ, hφu, hφ⟩ := GarsideBaxter.Transfer.exists_coord hVind hVtop hu
    (fun e => hw0 a ((GarsideBaxter.Baxter.toRestrict (evalModule a)).map_eq_zero_iff.1 e))
  obtain ⟨ψ, hψw, hψ⟩ := GarsideBaxter.Transfer.exists_coord
    (QuantumAffine.iSupIndep_weightSpace (C := CartanDatum.slTwo) (q := two)
      (V := evalModule b) fun i => GarsideBaxter.Borel.not_isOfFinOrder_qPow hq i)
    (evalModule b).typeOne.2 hwb (hw0 b)
  rw [transferCoefficient, GarsideBaxter.Transfer.transferCoefficient_apply_eq hC hq hΘ h hVind
    hVtop hu hφu hφ hwb hψw hψ,
    GarsideBaxter.Transfer.thetaMode_fundamental_top hC hind (by rfl) hq hh hΘ htop (hw0 b)
      (hwb ▸ Submodule.mem_span_singleton_self _) hV (u := evalVector a 0)
      (by
        rw [show (Pi.single 0 1 : Fin 1 → ℤ) = fun _ => 1 from funext fun i => by
          rw [Fin.eq_zero i, Pi.single_eq_same], hwe]
        exact Submodule.mem_span_singleton_self _), map_smul,
    GarsideBaxter.Transfer.pairCoord_tmul, hφu, hψw, weightPairing_slTwo]
  congr 1
  rw [show Complex.exp
    (-h * ((((fun _ => 1 : Fin 1 → ℤ) 0 : ℚ) * ((fun _ => 1 : Fin 1 → ℤ) 0 : ℚ) / 2 : ℚ) : ℂ)) =
      Complex.exp (-h / 2) by
    congr 1; push_cast; ring]
  simp only [mul_one, smul_eq_mul]
  congr 1
  rw [GarsideBaxter.Transfer.monomialRatio, Finsupp.prod_single_index (zpow_zero _), zpow_one,
    StatementNotions.TransferMatrix.coeff_one_ratioUnit,
    show (0, a * (qPow CartanDatum.slTwo two 0)⁻¹).1 = (0 : Fin 1) from rfl,
    (baxterSeries_slTwo two (b * two⁻¹)).1, qPow_two,
    show CartanDatum.slTwo.d (0 : Fin 1) = 1 from rfl]
  simp [two, Units.val_inv_eq_inv_val]
  field_simp
  ring

end slTwo

/-- The tensor products of simple modules are the tensor products of the nonempty lists of simple
modules. -/
theorem isTensorOfSimples_iff_isTensorProductList {I : Type} [Fintype I] [DecidableEq I]
    {C : CartanDatum I} {q : ℂˣ} (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (T : TypeOneModule C q) :
    IsTensorOfSimples C q T ↔ ∃ L : List (TypeOneModule C q), L ≠ [] ∧
      (∀ V ∈ L, IsSimpleModule (QuantumAffine C q) V) ∧ IsTensorProductList C q L T :=
  SharedLemmasB.isTensorOfSimples_iff hC hind hq T

end QuantumAffineTransferMatrixSanity

end QuantumGroup
