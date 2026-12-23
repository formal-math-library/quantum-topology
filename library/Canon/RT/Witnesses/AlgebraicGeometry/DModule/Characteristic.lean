import Canon.AlgebraicGeometry.DModule.Characteristic
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Field.Rat

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.DModule.Characteristic

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R n m : Type*} [CommRing R] [LieRing n] [LieAlgebra R n] [LieRing m] [LieAlgebra R m]

/-- The canonical morphism `n_♥ → m_♥` induced by a Lie algebra morphism `φ : n → m`:
`ι_x ↦ ι_{φ x}`, `L_y ↦ L_{φ y}`, `Q ↦ Q`. -/
def heartMap (φ : n →ₗ⁅R⁆ m) :
    HeartHom R n (m × m × R) (heartGrading R m) (heartBracket R m) where
  toLinearMap := LinearMap.prodMap (φ : n →ₗ[R] m)
    (LinearMap.prodMap (φ : n →ₗ[R] m) LinearMap.id)
  map_mem' i v hv := by
    obtain ⟨x, y, c⟩ := v
    simp only [heartGrading, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq] at hv ⊢
    obtain ⟨h1, h2, h3⟩ := hv
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      simp [LinearMap.prodMap_apply, h1, h2, h3, h]
  map_bracket' a b := by
    obtain ⟨x, y, c⟩ := a
    obtain ⟨x', y', c'⟩ := b
    ext <;> simp [LinearMap.prodMap_apply, heartBracket]

/-- The canonical morphism `sl₂(ℚ)_♥ → gl₂(ℚ)_♥` induced by the inclusion
`sl₂(ℚ) ⊂ gl₂(ℚ)`: `ι_x ↦ ι_x`, `L_y ↦ L_y`, `Q ↦ Q`. -/
def sl2Hom :
    HeartHom ℚ (SpecialLinear.sl (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ ×
      Matrix (Fin 2) (Fin 2) ℚ × ℚ) (heartGrading ℚ (Matrix (Fin 2) (Fin 2) ℚ))
      (heartBracket ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
  heartMap (SpecialLinear.sl (Fin 2) ℚ).incl

end RT.Witnesses.AlgebraicGeometry.DModule.Characteristic
