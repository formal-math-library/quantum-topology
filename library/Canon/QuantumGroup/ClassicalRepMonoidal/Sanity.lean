/-
Tests for the monoidal category `Rep(G)`.
-/
import Canon.QuantumGroup.ClassicalRepMonoidal
import Canon.Lemmas.QuantumGroup.ClassicalRepExamples
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for the tensor product of `Rep(G)`

* `𝔤` acts by the Leibniz rule, weights add, the unit is `k` with the counit, the braiding
  exchanges the factors, and the constraints are those of vector spaces.
* Tensoring a morphism with an object on the left applies it to the right factor, and conversely.
* On `k² ⊗ k²` for `SL₂` the raising operator takes `v₂ ⊗ v₂` to `v₁ ⊗ v₂ + v₂ ⊗ v₁`, which is
  not zero, `v₁ ⊗ v₂` has weight zero, and the braiding moves it to another vector.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace QuantumGroup.ClassicalRepMonoidalSanity

open ReductiveDatum ReductiveDatum.envelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type u) [Field k] [CharZero k]

/-- On a tensor product an element of `𝔤` acts by the Leibniz rule. -/
theorem tensor_leibniz (X Y : ClassicalRep G k) (x : G.lieAlgebra k) (v : X.V) (w : Y.V) :
    (X ⊗ Y).ρ (ι G k x) (v ⊗ₜ[k] w) =
      X.ρ (ι G k x) v ⊗ₜ[k] w + v ⊗ₜ[k] Y.ρ (ι G k x) w :=
  ClassicalRep.tensorRep_ι X Y x v w

/-- Weights add in a tensor product. -/
theorem tensor_weight_add (X Y : ClassicalRep G k) {x y : Λ} {v : X.V} {w : Y.V}
    (hv : v ∈ X.weight x) (hw : w ∈ Y.weight y) (μ : Λ →+ ℤ) :
    (X ⊗ Y).ρ (ι G k (lieAlgebra.h G k μ)) (v ⊗ₜ[k] w) =
      (μ (x + y) : k) • (v ⊗ₜ[k] w : X.V ⊗[k] Y.V) := by
  refine (tensor_leibniz G k X Y _ v w).trans ?_
  rw [mem_weightSpace.1 hv μ, mem_weightSpace.1 hw μ, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, ← add_smul, map_add, Int.cast_add]

/-- The braiding exchanges the factors. -/
theorem braiding_tmul (X Y : ClassicalRep G k) (v : X.V) (w : Y.V) :
    (β_ X Y).hom.1 (v ⊗ₜ[k] w) = w ⊗ₜ[k] v :=
  rfl

/-- The unit object is `k` with the action by the counit. -/
theorem unit_apply (a : G.envelopingAlgebra k) (c : k) :
    (𝟙_ (ClassicalRep G k)).ρ a c = Coalgebra.counit (R := k) a * c :=
  rfl

end General

/-- The left unit constraint of `Rep(SL₂)` is `c ⊗ v ↦ c v`. -/
theorem sl2_leftUnitor :
    ∀ (X : ClassicalRep sl2 ℂ) (v : X.V), (λ_ X).hom.1 ((1 : ℂ) ⊗ₜ[ℂ] v) = v :=
  fun _ v => one_smul ℂ v

/-- The right unit constraint and the associativity constraint are those of vector spaces. -/
theorem sl2_rightUnitor_associator (X Y Z : ClassicalRep sl2 ℂ) (v : X.V) (w : Y.V) (z : Z.V) :
    (ρ_ X).hom.1 (v ⊗ₜ[ℂ] (1 : ℂ)) = v ∧
      (α_ X Y Z).hom.1 ((v ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] z) = (v ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] z) : X.V ⊗[ℂ] (Y.V ⊗[ℂ] Z.V)) :=
  ⟨one_smul ℂ v, rfl⟩

/-- In `Rep(SL₂)` a morphism tensored with an object acts on its own factor alone. -/
theorem sl2_whiskerLeft_whiskerRight :
    ∀ (X : ClassicalRep sl2 ℂ) (f : X ⟶ X) (v w : X.V),
      (X ◁ f).1 (v ⊗ₜ[ℂ] w) = (v ⊗ₜ[ℂ] f.1 w : X.V ⊗[ℂ] X.V) ∧
        (f ▷ X).1 (v ⊗ₜ[ℂ] w) = (f.1 v ⊗ₜ[ℂ] w : X.V ⊗[ℂ] X.V) :=
  fun _ _ _ _ => ⟨rfl, rfl⟩

/-- The first basis vector of the defining representation. -/
abbrev vHigh : Fin 2 → ℂ := Pi.single (0 : Fin 2) (1 : ℂ)

/-- The second basis vector of the defining representation. -/
abbrev vLow : Fin 2 → ℂ := Pi.single (1 : Fin 2) (1 : ℂ)

/-- The coefficient of `v₁ ⊗ v₂`. -/
abbrev coeffHighLow :
    (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.proj (0 : Fin 2)) (LinearMap.proj (1 : Fin 2))

/-- On `k² ⊗ k²` the raising operator takes `v₂ ⊗ v₂` to `v₁ ⊗ v₂ + v₂ ⊗ v₁`, which is not
zero. -/
theorem sl2_tensor_raise (i : Fin 1) :
    (ClassicalRep.sl2Std ℂ ⊗ ClassicalRep.sl2Std ℂ).ρ (ι sl2 ℂ (lieAlgebra.e sl2 ℂ i))
        (vLow ⊗ₜ[ℂ] vLow) = vHigh ⊗ₜ[ℂ] vLow + vLow ⊗ₜ[ℂ] vHigh ∧
      (vHigh ⊗ₜ[ℂ] vLow + vLow ⊗ₜ[ℂ] vHigh :
        (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · refine (tensor_leibniz sl2 ℂ _ _ _ _ _).trans ?_
    exact congrArg₂ (fun a b : Fin 2 → ℂ => (a ⊗ₜ[ℂ] vLow + vLow ⊗ₜ[ℂ] b :
      (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)))
      (sl2StdRep_e_single_one ℂ i) (sl2StdRep_e_single_one ℂ i)
  · simpa [coeffHighLow, vHigh, vLow] using congrArg coeffHighLow h

/-- In `k² ⊗ k²` the vector `v₁ ⊗ v₂` has weight `1 + (-1) = 0`. -/
theorem sl2_tensor_weight_zero (μ : ℤ →+ ℤ) :
    (ClassicalRep.sl2Std ℂ ⊗ ClassicalRep.sl2Std ℂ).ρ (ι sl2 ℂ (lieAlgebra.h sl2 ℂ μ))
        (vHigh ⊗ₜ[ℂ] vLow) =
      (0 : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) := by
  have hw := tensor_weight_add sl2 ℂ (ClassicalRep.sl2Std ℂ) (ClassicalRep.sl2Std ℂ)
    (x := (1 : ℤ)) (y := (-1 : ℤ))
    (single_zero_mem_weightSpace_sl2StdRep ℂ) (single_one_mem_weightSpace_sl2StdRep ℂ) μ
  rw [show ((μ ((1 : ℤ) + -1) : ℤ) : ℂ) = 0 by simp, zero_smul] at hw
  exact hw

/-- The braiding of `k² ⊗ k²` takes `v₁ ⊗ v₂` to `v₂ ⊗ v₁`, another vector. -/
theorem sl2_braiding_moves :
    (β_ (ClassicalRep.sl2Std ℂ) (ClassicalRep.sl2Std ℂ)).hom.1 (vHigh ⊗ₜ[ℂ] vLow) =
        vLow ⊗ₜ[ℂ] vHigh ∧
      (vLow ⊗ₜ[ℂ] vHigh : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) ≠
        vHigh ⊗ₜ[ℂ] vLow := by
  refine ⟨rfl, fun h => ?_⟩
  simpa [coeffHighLow, vHigh, vLow] using congrArg coeffHighLow h

end QuantumGroup.ClassicalRepMonoidalSanity

end
