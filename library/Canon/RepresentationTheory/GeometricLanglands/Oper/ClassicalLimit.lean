import Canon.RepresentationTheory.GeometricLanglands.Oper.ClassicalCenter
import Canon.RepresentationTheory.GeometricLanglands.Oper.Poisson
import Canon.RepresentationTheory.GeometricLanglands.Oper.QuantumCenter

universe u

open scoped TensorProduct PowerSeries
noncomputable section

namespace LieAlgebra.FormalLoopAlgebra

variable (k : Type*) [Field k] (g : Type*) [LieRing g] [LieAlgebra k g]

/-- The coadjoint action of `𝔤 ⊗ K = k((t)) ⊗ 𝔤` on `𝔤* ⊗ ω_K = k((t)) ⊗ 𝔤*` (`dt` trivialised):
`(f ⊗ X)·(h ⊗ ξ) = fh ⊗ (-ξ ∘ ad X)`, i.e. `⟨x·φ, y⟩ = -⟨φ, [x, y]⟩` for the residue pairing.
See more: beilinson-drinfeld-hitchin, §2.9.8, unnumbered.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
def coadjointAction :
    LaurentSeries k ⊗[k] g →ₗ[k] Module.End k (LaurentSeries k ⊗[k] Module.Dual k g) :=
  TensorProduct.lift ((TensorProduct.mapBilinear (.id k) _ _ _ _).compl₁₂
    (LinearMap.mul k (LaurentSeries k))
    (Module.Dual.transpose ∘ₗ (-(LieAlgebra.ad k g : g →ₗ[k] Module.End k g))))

variable {k g}

/-- A polynomial function on `𝔤* ⊗ ω_K`: on each piece `t^{-N} 𝔤*[[t]] dt = {φ | J^X_n(φ) = 0 for
`n ≥ N`}` it is a polynomial in finitely many modes `J^X_n`.
See more: beilinson-drinfeld-hitchin, §2.9.8, unnumbered.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
def IsPolynomialFunction (F : LaurentSeries k ⊗[k] Module.Dual k g → k) : Prop :=
  ∀ N : ℤ, ∃ p : MvPolynomial (g × ℤ) k, ∀ φ,
    (∀ (X : g) (n : ℤ), N ≤ n → modeFunctional k X n φ = 0) →
    F φ = MvPolynomial.eval (fun i => modeFunctional k i.1 i.2 φ) p

variable (g) in
/-- `F` is `𝔤 ⊗ K`-invariant: for every `x ∈ 𝔤 ⊗ K` and `φ`, `ε ↦ F(φ + ε x·φ)` is a polynomial
in `ε` with no linear term (the derivative of `F` along the coadjoint vector field of `x`).
See more: beilinson-drinfeld-hitchin, §2.9.8, unnumbered.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
def IsLoopInvariant (F : LaurentSeries k ⊗[k] Module.Dual k g → k) : Prop :=
  ∀ (x : LaurentSeries k ⊗[k] g) (φ : LaurentSeries k ⊗[k] Module.Dual k g),
    ∃ q : Polynomial k, (∀ ε : k, q.eval ε = F (φ + ε • coadjointAction k g x φ)) ∧ q.coeff 1 = 0

variable (k g) in
/-- `Z^cl`: the algebra of `𝔤 ⊗ K`-invariant polynomial functions on `𝔤* ⊗ ω_K`, over an
infinite field `k`.
See more: beilinson-drinfeld-hitchin, §2.9.8, unnumbered.
Catalogue: rt-def-algebra-zcl-invariant-polynomial-functions-g-k. -/
def invariantPolynomialFunctions [Infinite k] :
    Subalgebra k (LaurentSeries k ⊗[k] Module.Dual k g → k) where
  carrier := {F | IsPolynomialFunction F ∧ IsLoopInvariant g F}
  mul_mem' {F G} hF hG := by
    refine ⟨fun N => ?_, fun x φ => ?_⟩
    · obtain ⟨p, hp⟩ := hF.1 N
      obtain ⟨q, hq⟩ := hG.1 N
      exact ⟨p * q, fun φ hφ => by simp only [Pi.mul_apply, hp φ hφ, hq φ hφ, map_mul]⟩
    · obtain ⟨p, hp, hp1⟩ := hF.2 x φ
      obtain ⟨q, hq, hq1⟩ := hG.2 x φ
      refine ⟨p * q, fun ε => by simp only [Polynomial.eval_mul, hp, hq, Pi.mul_apply], ?_⟩
      simp only [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ, zero_add,
        Finset.HasAntidiagonal.antidiagonal_zero, Finset.map_singleton,
        Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_apply,
        Nat.succ_eq_add_one, Function.Embedding.refl_apply, Finset.cons_eq_insert,
        Finset.mem_singleton, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self,
        not_false_eq_true, Finset.sum_insert, hq1, mul_zero, Finset.sum_singleton, hp1, zero_mul,
        add_zero]
  add_mem' {F G} hF hG := by
    refine ⟨fun N => ?_, fun x φ => ?_⟩
    · obtain ⟨p, hp⟩ := hF.1 N
      obtain ⟨q, hq⟩ := hG.1 N
      exact ⟨p + q, fun φ hφ => by simp only [Pi.add_apply, hp φ hφ, hq φ hφ, map_add]⟩
    · obtain ⟨p, hp, hp1⟩ := hF.2 x φ
      obtain ⟨q, hq, hq1⟩ := hG.2 x φ
      exact ⟨p + q, fun ε => by simp only [Polynomial.eval_add, hp, hq, Pi.add_apply],
        by simp only [Polynomial.coeff_add, hp1, hq1, add_zero]⟩
  algebraMap_mem' c :=
    ⟨fun _ => ⟨MvPolynomial.C c, fun _ _ => by
        simp only [Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          MvPolynomial.eval_C]⟩,
      fun _ _ => ⟨Polynomial.C c, fun _ => by
        simp only [Polynomial.eval_C, Pi.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply], by simp only [Polynomial.coeff_C_succ]⟩⟩

end LieAlgebra.FormalLoopAlgebra

namespace Derivation

variable {k R V : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing V] [Algebra k V]

/-- The derivation `D ⊗ 1 + 1 ⊗ T` of `R ⊗_k V`: the connection `∂ ⊗ 1 + 1 ⊗ ρ(L₋₁)` of the
twist `V_U = R ⊗ V` of a `Der O`-algebra `V` on a chart `U = Spec R` with vector field `∂ = D`.
See more: beilinson-drinfeld-hitchin, §2.7.1, unnumbered.
Catalogue: rt-def-classical-d-x-algebra-z-cl. -/
def tensorProduct (D : Derivation k R R) (T : Derivation k V V) :
    Derivation k (R ⊗[k] V) (R ⊗[k] V) :=
  Derivation.mk' (D.toLinearMap.rTensor V + T.toLinearMap.lTensor R) fun a b => by
    induction a using TensorProduct.induction_on with
    | zero => simp only [zero_mul, map_zero, zero_smul, smul_zero, add_zero]
    | add a a' ha ha' => simp only [add_mul, map_add, ha, ha', add_smul, smul_add]; abel
    | tmul r v =>
      induction b using TensorProduct.induction_on with
      | zero => simp only [mul_zero, map_zero, zero_smul, smul_zero, add_zero]
      | add b b' hb hb' => simp only [mul_add, map_add, hb, hb', smul_add, add_smul]; abel
      | tmul r' v' =>
        simp only [LinearMap.add_apply, Algebra.TensorProduct.tmul_mul_tmul,
          LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, Derivation.coeFn_coe,
          Derivation.leibniz, smul_eq_mul, TensorProduct.add_tmul, TensorProduct.tmul_add,
          mul_add]
        rw [mul_comm v' v, mul_comm r' r]
        abel

end Derivation

namespace LieAlgebra

variable (k g : Type*) [CommRing k] [LieRing g] [LieAlgebra k g]
  (R : Type*) [CommRing R] [Algebra k R]

/-- The classical `D_X`-algebra `z^cl` on an affine chart `U = Spec R` of the curve:
`Spec z^cl = Hitch = J(C_{ω_X})` restricted to `U` is `R ⊗ J((Sym 𝔤)^𝔤) = R ⊗ z^cl_𝔤(O)`.
See more: beilinson-drinfeld-hitchin, §2.7.1, unnumbered.
Catalogue: rt-def-classical-d-x-algebra-z-cl. -/
abbrev ClassicalHitchinAlgebra : Type _ := R ⊗[k] ClassicalFeiginFrenkelAlgebra k g

end LieAlgebra

namespace LieAlgebra

variable (k : Type u) [CommRing k] (g : Type*) [LieRing g] [LieAlgebra k g]
  {R : Type u} [CommRing R] [Algebra k R]

/-- The connection of `z^cl` along the vector field `∂ = c.deriv = ∂_t` of the chart's coordinate
`c`: `∇_∂ = ∂ ⊗ 1 + 1 ⊗ ρ(L₋₁)`, `L₋₁ = -∂_t ∈ Der O`, so the Taylor jet `Σₙ x_{P,n} tⁿ` is
horizontal (`∇ x_{P,n} = (n + 1) x_{P,n+1}`). Since `Der R = R·∂`, it determines
`∇_{f∂} = f ∇_∂` for every vector field.
See more: beilinson-drinfeld-hitchin, §2.7.1, unnumbered.
Catalogue: rt-def-classical-d-x-algebra-z-cl. -/
def classicalHitchinConnection (c : AlgebraicGeometry.CurveCoordinate k R) :
    Derivation k (ClassicalHitchinAlgebra k g R) (ClassicalHitchinAlgebra k g R) :=
  c.deriv.tensorProduct (classicalFeiginFrenkelDerivation k g (-PowerSeries.derivative k))

end LieAlgebra

namespace LieAlgebra

variable (k g : Type u) [CommRing k] [LieRing g] [LieAlgebra k g] {R : Type u} [CommRing R]
  [Algebra k R]

/-- The classical `D_X`-algebra `z^cl` on the chart with coordinate `c`, as a `D_U`-algebra:
`R ⊗ z^cl_𝔤(O)` with the connection `∇_∂ = ∂ ⊗ 1 + 1 ⊗ ρ(L₋₁)`, which extends `∂` on `R`.
See more: beilinson-drinfeld-hitchin, §2.7.1, unnumbered.
Catalogue: rt-def-classical-d-x-algebra-z-cl. -/
def classicalHitchinDAlgebra (c : AlgebraicGeometry.CurveCoordinate k R) :
    AlgebraicGeometry.DAlgebra c (ClassicalHitchinAlgebra k g R) where
  conn := classicalHitchinConnection k g c
  conn_algebraMap r := by
    simp only [classicalHitchinConnection, Derivation.tensorProduct,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Derivation.coe_mk', LinearMap.add_apply, LinearMap.rTensor_tmul, Derivation.coeFn_coe,
      LinearMap.lTensor_tmul, Derivation.map_one_eq_zero, TensorProduct.tmul_zero, add_zero]

end LieAlgebra
