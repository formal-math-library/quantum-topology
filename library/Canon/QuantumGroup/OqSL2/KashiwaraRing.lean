/-
Kashiwara's quantized coordinate ring of `SL₂`.
-/
import Canon.QuantumGroup.OqSL2.KashiwaraModule
import Canon.QuantumGroup.QuantumSlTwo.UpperGlobalBasis
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Integrable
import Canon.Lemmas.Hopf.MatrixCoefficient

/-!
# Kashiwara's quantized coordinate ring `A_v(sl₂)`

Let `U` be the quantum group of `sl₂` over `ℚ(v)` with Kashiwara's coproduct. A linear form `ξ` and
a vector `w` of a finite-dimensional integrable representation of `U` give the linear form
`x ↦ ξ (x w)` on `U`, a matrix coefficient. Kashiwara's quantized coordinate ring `A_v(sl₂)` is the
space of linear forms on `U` that these matrix coefficients span, with the Hopf algebra structure
dual to the one of `U`.

## Main definitions

* `ComparisonTheorems.KashiwaraBasis.kashiwaraRing`: the quantized coordinate ring, a Hopf algebra over
  `ℚ(v)`. Its elements are functions on `QuantumGroup.QuantumSlTwo`.
* `ComparisonTheorems.KashiwaraBasis.matrixCoefficient n`: the map `Φ_n` from `V(n)* ⊗ V(n)` to the
  coordinate ring.
-/

noncomputable section

open CategoryTheory MonoidalCategory QuantumGroup QuantumSlTwo WithConv

open scoped TensorProduct

namespace ComparisonTheorems.KashiwaraBasis

open kashiwaraSlTwo

/-- The finite-dimensional integrable representations of `U`. -/
def integrableReps : ObjectProperty (Hopf.FDRep (RatFunc ℚ) kashiwaraSlTwo) := fun M =>
  IsIntegrable M.ρ

instance isMonoidal_integrableReps : integrableReps.IsMonoidal where
  prop_unit := isIntegrable_unit
  prop_tensor _ _ := isIntegrable_tensor

/-- The algebra under Kashiwara's quantized coordinate ring: the span of the matrix coefficients
`x ↦ ξ (x w)` of the finite-dimensional integrable representations of type 1, in the algebra of the
linear forms on `U` with the product `(φ ψ) x = ∑ φ x₁ * ψ x₂`. -/
def coordinateSubalgebra :
    Subalgebra (RatFunc ℚ) (WithConv (kashiwaraSlTwo →ₗ[RatFunc ℚ] RatFunc ℚ)) :=
  Hopf.FDRep.coeffSubalgebra integrableReps

/-- Kashiwara's quantized coordinate ring `A_v(sl₂)` over `ℚ(v)`, as a Hopf algebra.

Let `U` be the quantum group of `sl₂` over `ℚ(v)` with generators `e`, `f`, `t^{±1}` and with
Kashiwara's coproduct. The elements of `A_v(sl₂)` are the linear forms on `U` in the span of the
matrix coefficients `x ↦ ξ (x w)`, where `w` is a vector and `ξ` a linear form on a
finite-dimensional representation of `U` that is integrable of type 1. The structure maps are the
transposes of those of `U`:
* the product is `(φ ψ) x = ∑ φ x₁ * ψ x₂` for the coproduct `∑ x₁ ⊗ x₂` of `x`, and the unit is the
  counit of `U`;
* the coproduct sends `φ` to the tensor `∑ φ₁ ⊗ φ₂` with `φ (x y) = ∑ φ₁ x * φ₂ y`, and the counit
  is `φ ↦ φ 1`;
* the antipode is `φ ↦ φ ∘ S`, for the antipode `S` of `U`.

Original citation: Kashiwara, Global crystal bases of quantum groups.
See more: Saito, Quantized coordinate rings, PBW-type bases and q-boson algebras, arXiv:1411.7824 (after
Kashiwara, 1993)
Convention: only integrable representations give coefficients, as Kashiwara has it, not the other finite-dimensional ones, on which `t` has eigenvalues `-v ^ m`; the coproduct of `U` is the one with `Δ e = e ⊗ t⁻¹ + 1 ⊗ e`, `Δ f = f ⊗ 1 + t ⊗ f` and `Δ t = t ⊗ t`. -/
def kashiwaraRing : HopfAlgCat.{0} (RatFunc ℚ) :=
  @HopfAlgCat.of (RatFunc ℚ) _ coordinateSubalgebra _
    (Hopf.DualSubalgebra.hopfAlgebra coordinateSubalgebra
      (Hopf.FDRep.isClosed_coeffSubalgebra (P := integrableReps) fun _ => isIntegrable_dual))

/-- The linear form on `U` under an element of the coordinate ring. -/
def toDual : kashiwaraRing →ₗ[RatFunc ℚ] Module.Dual (RatFunc ℚ) kashiwaraSlTwo :=
  Hopf.DualSubalgebra.val coordinateSubalgebra

/-- The elements of the coordinate ring are functions on the quantum group of `sl₂`. -/
instance instFunLike : FunLike kashiwaraRing
    (QuantumSlTwo (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)) (RatFunc ℚ) where
  coe φ x := toDual φ (ofAlgebra x)
  coe_injective _ _ h := Hopf.DualSubalgebra.val_injective coordinateSubalgebra
    (LinearMap.ext (congrFun h))

/-- The simple module `V(n)` of highest weight `n`, on the space `ℚ(v)^(n+1)` with the action
`QuantumGroup.QuantumSlTwo.simpleRep n`, as a representation of `U`. -/
def simpleModule (n : ℕ) : Hopf.FDRep (RatFunc ℚ) kashiwaraSlTwo where
  V := Fin n.succ → RatFunc ℚ
  ρ := (Matrix.toLinAlgEquiv' (R := RatFunc ℚ) (n := Fin n.succ)).toAlgHom.comp
    ((simpleRep n).comp ofAlgebra.symm.toAlgHom)

/-- The module `V(n)` is integrable. -/
theorem isIntegrable_simpleModule (n : ℕ) : integrableReps (simpleModule n) :=
  isIntegrable_simpleRep n

/-- The map `Φ_n : V(n)* ⊗ V(n) → A_v(sl₂)` that sends `ξ ⊗ w` to the matrix coefficient
`x ↦ ξ (x w)` of the simple module `V(n)` of highest weight `n`.

The module `V(n)` is the space `ℚ(v)^(n+1)`, whose standard basis consists of the vectors `f^(k) u`,
`0 ≤ k ≤ n`, for the divided powers `f^(k)` of `f` and a highest weight vector `u`. For `n = 1` the
matrix coefficients of the coordinate forms and the basis vectors are the four elements `a`, `b`,
`c`, `d` of `A_v(sl₂)`, the entries of the matrix by which `U` acts on `V(1)`.

Original citation: Kashiwara, Global crystal bases of quantum groups.
See more: Saito, Quantized coordinate rings, PBW-type bases and q-boson algebras, arXiv:1411.7824 (after
Kashiwara, 1993)
Convention: `V(n)` is realised on `ℚ(v)^(n+1)`, with the vector `f^(k) u` as the basis vector with the index `k`. -/
def matrixCoefficient (n : ℕ) :
    Module.Dual (RatFunc ℚ) (Fin n.succ → RatFunc ℚ) ⊗[RatFunc ℚ] (Fin n.succ → RatFunc ℚ)
      →ₗ[RatFunc ℚ] kashiwaraRing :=
  TensorProduct.lift (LinearMap.mk₂ (RatFunc ℚ)
    (fun ξ w => (⟨toConv ((simpleModule n).coeff w ξ), Hopf.FDRep.toConv_coeff_mem_coeffSpan
      (isIntegrable_simpleModule n) w ξ⟩ : coordinateSubalgebra))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun ξ w w' => Subtype.ext (WithConv.ext (LinearMap.ext fun x =>
      (congrArg ξ (map_add ((simpleModule n).ρ x) w w')).trans (map_add ξ _ _))))
    (fun c ξ w => Subtype.ext (WithConv.ext (LinearMap.ext fun x =>
      (congrArg ξ (map_smul ((simpleModule n).ρ x) c w)).trans (map_smul ξ _ _)))))

end ComparisonTheorems.KashiwaraBasis
