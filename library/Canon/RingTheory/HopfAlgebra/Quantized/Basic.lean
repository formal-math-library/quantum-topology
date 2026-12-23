import Canon.RingTheory.HopfAlgebra.Topological.Basic
import Canon.RingTheory.HopfAlgebra.Drinfeld.Basic
import Mathlib.RingTheory.LaurentSeries


open TensorProduct CompletedTensorProduct PowerSeries

universe u v w

noncomputable section

variable {k : Type u} [Field k]

local notation "𝔥" => Ideal.span {(X : PowerSeries k)}

namespace PowerSeries

variable {I J K : Type*}

def outerProduct (x : I → PowerSeries k) (y : J → PowerSeries k) : I × J → PowerSeries k :=
  fun p => x p.1 * y p.2

def IsCoordContinuous (f : (I → PowerSeries k) →ₗ[PowerSeries k] (K → PowerSeries k)) : Prop :=
  ∀ (c : K) (n : ℕ), ∃ s : Finset I, ∀ x, (∀ i ∈ s, X ^ n ∣ x i) → X ^ n ∣ f x c

end PowerSeries

local notation "𝕜" => PowerSeries k

variable (k) in
structure QFSHAlgebra (B : Type v) [Ring B] [Algebra 𝕜 B] (J : Type w) where
  coord : B ≃ₗ[𝕜] (J → 𝕜)
  comul : B →ₗ[𝕜] (J × J → 𝕜)
  counit : B →ₐ[𝕜] 𝕜
  antipode : B →ₗ[𝕜] B
  continuous_mul : ∃ m : (J × J → 𝕜) →ₗ[𝕜] (J → 𝕜), IsCoordContinuous m ∧
    ∀ a b, m (outerProduct (coord a) (coord b)) = coord (a * b)
  continuous_comul : IsCoordContinuous (comul ∘ₗ coord.symm.toLinearMap)
  continuous_counit :
    IsCoordContinuous (LinearMap.pi fun _ : Unit => counit.toLinearMap ∘ₗ coord.symm.toLinearMap)
  continuous_antipode : IsCoordContinuous (coord.toLinearMap ∘ₗ antipode ∘ₗ coord.symm.toLinearMap)
  coassoc : ∃ F G : (J × J → 𝕜) →ₗ[𝕜] (J × (J × J) → 𝕜),
    IsCoordContinuous F ∧ IsCoordContinuous G ∧
    (∀ a b, F (outerProduct (coord a) (coord b)) =
      outerProduct (comul a) (coord b) ∘ (Equiv.prodAssoc J J J).symm) ∧
    (∀ a b, G (outerProduct (coord a) (coord b)) = outerProduct (coord a) (comul b)) ∧
    F ∘ₗ comul = G ∘ₗ comul
  comul_mul : ∃ M : (J × J → 𝕜) →ₗ[𝕜] (J × J → 𝕜) →ₗ[𝕜] (J × J → 𝕜),
    (∀ t, IsCoordContinuous (M t)) ∧ (∀ t, IsCoordContinuous (M.flip t)) ∧
    (∀ a b c d, M (outerProduct (coord a) (coord b)) (outerProduct (coord c) (coord d)) =
      outerProduct (coord (a * c)) (coord (b * d))) ∧
    ∀ a b, comul (a * b) = M (comul a) (comul b)
  comul_one : comul 1 = outerProduct (coord 1) (coord 1)
  counit_comul : ∃ L L' : (J × J → 𝕜) →ₗ[𝕜] (J → 𝕜), IsCoordContinuous L ∧ IsCoordContinuous L' ∧
    (∀ a b, L (outerProduct (coord a) (coord b)) = counit a • coord b) ∧
    (∀ a b, L' (outerProduct (coord a) (coord b)) = counit b • coord a) ∧
    ∀ a, L (comul a) = coord a ∧ L' (comul a) = coord a
  antipode_comul : ∃ L L' : (J × J → 𝕜) →ₗ[𝕜] (J → 𝕜), IsCoordContinuous L ∧ IsCoordContinuous L' ∧
    (∀ a b, L (outerProduct (coord a) (coord b)) = coord (antipode a * b)) ∧
    (∀ a b, L' (outerProduct (coord a) (coord b)) = coord (a * antipode b)) ∧
    ∀ a, L (comul a) = coord (algebraMap 𝕜 B (counit a)) ∧
      L' (comul a) = coord (algebraMap 𝕜 B (counit a))
  classicalLimit : ∃ (σ : Type) (π : B →+* MvPowerSeries σ k), Function.Surjective π ∧
    (∀ b, π b = 0 ↔ ∃ b', b = (X : 𝕜) • b') ∧
    (∀ (c : 𝕜) b, π (c • b) = MvPowerSeries.C (constantCoeff c) * π b) ∧
    (∀ d, ∃ s : Finset J, ∀ b, (∀ j ∈ s, X ∣ coord b j) → MvPowerSeries.coeff d (π b) = 0) ∧
    ∀ j, ∃ D : Finset (σ →₀ ℕ), ∀ b, (∀ d ∈ D, MvPowerSeries.coeff d (π b) = 0) → X ∣ coord b j

variable (k) in
structure HFormalGroup where
  Functions : Type v
  [ring : Ring Functions]
  [algebra : Algebra 𝕜 Functions]
  Index : Type v
  qfsh : QFSHAlgebra k Functions Index

attribute [instance] HFormalGroup.ring HFormalGroup.algebra

namespace TopologicalHopfAlgebra

variable {H : Type v} [Ring H] [Algebra (PowerSeries k) H] (𝓗 : TopologicalHopfAlgebra k H)

def IsQuantizationOf (g : Type v) [LieRing g] [LieAlgebra k g] : Prop :=
  ∃ π : H →+* UniversalEnvelopingAlgebra k g, Function.Surjective π ∧
    (∀ a, π a = 0 ↔ ∃ b, a = (X : 𝕜) • b) ∧ (∀ (c : 𝕜) a, π (c • a) = constantCoeff c • π a) ∧
    (∀ a, Coalgebra.counit (R := k) (π a) = constantCoeff (𝓗.counit a)) ∧
    ∀ a, ∃ l : List (H × H), AdicCompletion.eval 𝔥 _ 1 (𝓗.comul a) =
        Submodule.Quotient.mk (l.map fun p => p.1 ⊗ₜ[𝕜] p.2).sum ∧
      (l.map fun p => π p.1 ⊗ₜ[k] π p.2).sum = Coalgebra.comul (R := k) (π a)

def reducedComul (n : ℕ) : H →ₗ[𝕜] AdicCompletion 𝔥 (⨂[𝕜]^n H) :=
  map (PiTensorProduct.map fun _ => LinearMap.id - Algebra.linearMap 𝕜 H ∘ₗ 𝓗.counit.toLinearMap)
    ∘ₗ 𝓗.comulIter n

def drinfeldSubmodule : Submodule 𝕜 H :=
  ⨅ n, (𝔥 ^ n • ⊤ : Submodule 𝕜 (AdicCompletion 𝔥 (⨂[𝕜]^n H))).comap (𝓗.reducedComul n)

def drinfeldMaxIdeal : Submodule 𝕜 H :=
  𝓗.drinfeldSubmodule ⊓ Submodule.comap 𝓗.counit.toLinearMap (𝔥 : Submodule 𝕜 𝕜)

def queDual : Submodule 𝕜 (Module.Dual 𝕜 𝓗.drinfeldSubmodule) where
  carrier := {φ | ∀ n : ℕ, ∀ᶠ N in Filter.atTop, ∀ a : 𝓗.drinfeldSubmodule,
    (a : H) ∈ 𝓗.drinfeldMaxIdeal ^ N → X ^ n ∣ φ a}
  zero_mem' _ := Filter.Eventually.of_forall fun _ _ _ => dvd_zero _
  add_mem' hφ hψ n := ((hφ n).and (hψ n)).mono fun _ h a ha => dvd_add (h.1 a ha) (h.2 a ha)
  smul_mem' c _ hφ n := (hφ n).mono fun _ h a ha => Dvd.dvd.mul_left (h a ha) c

structure DualFormalGroup where
  toHFormalGroup : HFormalGroup.{u, v} k
  toDual : toHFormalGroup.Functions ≃ₗ[𝕜] Module.Dual 𝕜 H
  toDual_one : toDual 1 = 𝓗.counit.toLinearMap
  toDual_mul : ∀ b b' a (n : ℕ) (l : List (H × H)), AdicCompletion.eval 𝔥 _ n (𝓗.comul a) =
      Submodule.Quotient.mk (l.map fun p => p.1 ⊗ₜ[𝕜] p.2).sum →
    X ^ n ∣ toDual (b * b') a - (l.map fun p => toDual b p.1 * toDual b' p.2).sum
  toDual_comul : ∀ a a' : H, ∃ P : (toHFormalGroup.Index × toHFormalGroup.Index → 𝕜) →ₗ[𝕜]
      (Unit → 𝕜), IsCoordContinuous P ∧
    (∀ b b', P (outerProduct (toHFormalGroup.qfsh.coord b) (toHFormalGroup.qfsh.coord b')) =
      fun _ => toDual b a * toDual b' a') ∧
    ∀ b, P (toHFormalGroup.qfsh.comul b) = fun _ => toDual b (a * a')

end TopologicalHopfAlgebra

namespace QFSHAlgebra

variable {B : Type v} [Ring B] [Algebra (PowerSeries k) B] {J : Type w} (𝓑 : QFSHAlgebra k B J)

def maximalIdeal : Submodule 𝕜 B := Submodule.comap 𝓑.counit.toLinearMap (𝔥 : Submodule 𝕜 𝕜)

def rescaledSpan : Submodule 𝕜 (LaurentSeries k ⊗[𝕜] B) :=
  ⨆ n : ℕ, (𝓑.maximalIdeal ^ n).map
    (TensorProduct.mk 𝕜 (LaurentSeries k) B (HahnSeries.single (-(n : ℤ)) 1))

abbrev rescaledCompletion : Type _ := AdicCompletion 𝔥 𝓑.rescaledSpan

end QFSHAlgebra
