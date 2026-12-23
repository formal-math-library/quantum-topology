import Canon.Other.Proofs.FiniteType.Associator.Series
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Category
import Canon.Other.Proofs.QuantumGroup.WeylGroup
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The Drinfeld category of a root datum

Weight representations over `k⟦ℏ⟧` at the parameter `1` are the formal representations of the
reductive group of a root datum. An invariant form gives each of them a Casimir operator, each
pair the action of the Casimir tensor `t`, and so, for a Drinfeld associator `Φ`, an associativity
constraint `Φ(ℏ t₁₂, ℏ t₂₃)` and a braiding, the flip after `exp (ℏ t / 2)`. With these constraints
they form the Drinfeld category.

## Main definitions

* `Canon.WeightRepresentation.IsCasimirOperator`: the Casimir operator of a form.
* `Canon.WeightRepresentation.IsCasimirTensorAction`: the action of the Casimir tensor on a pair.
* `Canon.WeightRepresentation.IsDrinfeldCategory`: the constraints of the Drinfeld category.
-/

open scoped TensorProduct
open CategoryTheory PowerSeries

noncomputable section

namespace Canon.WeightRepresentation

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {k : Type u} [Field k]

section Casimir

variable (B : X →ₗ[ℤ] X →ₗ[ℤ] k)

/-- The value `B(μ, μ + 2ρ)`, where `2ρ` is the sum of the positive roots. -/
def casimirValue (R : RootDatum D X) (μ : X) : k :=
  B μ μ + ∑ᶠ β ∈ D.positiveRoots, B μ (R.rootHom β)

variable (V W : WeightRepresentation R (1 : (PowerSeries k)ˣ))

/-- `T` is the action on `V` of the quadratic Casimir element of the nondegenerate invariant
symmetric form `B`: the datum is of finite type, `B` is symmetric, nondegenerate on `X ⊗ k` and
invariant under the simple reflections, and `T` is the one operator that commutes with every `E i`
and `F i`, keeps weights, and is `B(μ, μ + 2ρ)` on the vectors of weight `μ` killed by every `E i`.


-/
def IsCasimirOperator [CharZero k] {S : Type*} [CommRing S] [Algebra k S]
    (V : WeightRepresentation R (1 : Sˣ)) (T : Module.End S V.space) : Prop :=
  D.IsFiniteType ∧ (∀ μ ν, B μ ν = B ν μ) ∧ Function.Injective (B.liftBaseChange k) ∧
    (∀ i μ ν, B (R.reflection i μ) (R.reflection i ν) = B μ ν) ∧
    (∀ i, T * V.E i = V.E i * T) ∧ (∀ i, T * V.F i = V.F i * T) ∧
    (∀ μ, ∀ v ∈ V.weightSpace μ, T v ∈ V.weightSpace μ) ∧
    (∀ μ, ∀ v ∈ V.weightSpace μ, (∀ i, V.E i v = 0) →
      T v = algebraMap k S (casimirValue B R μ) • v) ∧
    ∀ T' : Module.End S V.space,
      (∀ i, T' * V.E i = V.E i * T') → (∀ i, T' * V.F i = V.F i * T') →
      (∀ μ, ∀ v ∈ V.weightSpace μ, T' v ∈ V.weightSpace μ) →
      (∀ μ, ∀ v ∈ V.weightSpace μ, (∀ i, V.E i v = 0) →
        T' v = algebraMap k S (casimirValue B R μ) • v) →
      T' = T

/-- `Ω` is the action on `V ⊗ W` of the Casimir tensor `t` of the invariant form `B`: for the
Casimir element `c`, `c` on `V ⊗ W` is `c ⊗ 1 + 1 ⊗ c + 2 Ω`.


-/
def IsCasimirTensorAction [CharZero k]
    (Ω : Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space)) : Prop :=
  ∃ (S : Module.End (PowerSeries k) V.space) (T : Module.End (PowerSeries k) W.space)
    (U : Module.End (PowerSeries k) (tensor V W).space),
    IsCasimirOperator B V S ∧ IsCasimirOperator B W T ∧ IsCasimirOperator B (tensor V W) U ∧
      U = S.rTensor W.space + T.lTensor V.space + (2 : PowerSeries k) • Ω

end Casimir

section Series

variable [CharZero k]

variable {M : Type*} [AddCommGroup M] [Module (PowerSeries k) M]

/-- `P` is the sum `∑ ℏⁿ u n`: modulo every `ℏᴺ` it is the partial sum. -/
def IsAdicSum (u : ℕ → Module.End (PowerSeries k) M) (P : Module.End (PowerSeries k) M) : Prop :=
  ∀ (N : ℕ) (m : M), ∃ r : M,
    P m - ∑ n ∈ Finset.range N, (PowerSeries.X : PowerSeries k) ^ n • u n m =
      (PowerSeries.X : PowerSeries k) ^ N • r

/-- The part of degree `n` of the series `Φ` at the operators `a`, `b`. -/
def seriesTerm (Φ : FreeSeries k (Fin 2)) (a b : Module.End (PowerSeries k) M) (n : ℕ) :
    Module.End (PowerSeries k) M :=
  ∑ f : Fin n → Fin 2,
    C (FreeSeries.coeff (List.ofFn f) Φ) • ((List.ofFn f).map ![a, b]).prod

/-- The part of degree `n` of the exponential of the operator `a`. -/
def expTerm (a : Module.End (PowerSeries k) M) (n : ℕ) :
    Module.End (PowerSeries k) M :=
  C (algebraMap ℚ k (1 / n.factorial)) • a ^ n

end Series

variable [CharZero k] (B : X →ₗ[ℤ] X →ₗ[ℤ] k)

/-- `α` is `Φ(ℏ t₁₂, ℏ t₂₃)` acting on `(U ⊗ V) ⊗ W`, followed by the rebracketing. -/
def IsSeriesAssociator (Φ : FreeSeries k (Fin 2))
    (U V W : WeightRepresentation R (1 : (PowerSeries k)ˣ))
    (α : tensor (tensor U V) W ⟶ tensor U (tensor V W)) : Prop :=
  ∃ (Ω₁₂ : Module.End (PowerSeries k) (U.space ⊗[PowerSeries k] V.space))
    (Ω₂₃ : Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space))
    (P : Module.End (PowerSeries k)
      ((U.space ⊗[PowerSeries k] V.space) ⊗[PowerSeries k] W.space)),
    IsCasimirTensorAction B U V Ω₁₂ ∧ IsCasimirTensorAction B V W Ω₂₃ ∧
      IsAdicSum (seriesTerm Φ (Ω₁₂.rTensor W.space)
        ((TensorProduct.assoc _ U.space V.space W.space).symm.conj
          (Ω₂₃.lTensor U.space))) P ∧
      α.toLinearMap = (TensorProduct.assoc _ U.space V.space W.space).toLinearMap ∘ₗ P

/-- `c` is the flip after `exp (ℏ t / 2)` on `V ⊗ W`. -/
def IsExpBraiding (V W : WeightRepresentation R (1 : (PowerSeries k)ˣ))
    (c : tensor V W ⟶ tensor W V) : Prop :=
  ∃ (Ω P : Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space)),
    IsCasimirTensorAction B V W Ω ∧ IsAdicSum (expTerm (C (algebraMap ℚ k (1 / 2)) • Ω)) P ∧
      c.toLinearMap = (TensorProduct.comm _ V.space W.space).toLinearMap ∘ₗ P

/-- The monoidal structure `M` and braiding `b` on formal representations are those of the
Drinfeld category of the form `B` and the Drinfeld associator `Φ`: objects, morphisms, tensor
product and units are those of formal representations, the associativity constraint acts by
`Φ(ℏ t₁₂, ℏ t₂₃)` and the braiding is the flip after `exp (ℏ t / 2)`. Being an associator, `Φ` is
`1 + ℏ²/24 [t₁₂, t₂₃]` up to higher order there.


-/
def IsDrinfeldCategory (Φ : FreeSeries k (Fin 2))
    (M : MonoidalCategory (WeightRepresentation R (1 : (PowerSeries k)ˣ)))
    (b : @BraidedCategory (WeightRepresentation R (1 : (PowerSeries k)ˣ)) _ M) : Prop :=
  FiniteType.IsDrinfeldSeries Φ ∧
  ∃ (α : ∀ U V W : WeightRepresentation R (1 : (PowerSeries k)ˣ),
      tensor (tensor U V) W ≅ tensor U (tensor V W))
    (c : ∀ V W : WeightRepresentation R (1 : (PowerSeries k)ˣ), tensor V W ≅ tensor W V),
    M.toMonoidalCategoryStruct = tensorStruct R 1 α ∧ (∀ V W, HEq (b.braiding V W) (c V W)) ∧
      (∀ U V W, IsSeriesAssociator B Φ U V W (α U V W).hom) ∧
      ∀ V W, IsExpBraiding B V W (c V W).hom

end Canon.WeightRepresentation

end
