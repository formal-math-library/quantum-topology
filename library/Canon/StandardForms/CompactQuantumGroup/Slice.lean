import Canon.Analysis.CStarAlgebra.MinTensor

/-!
# The two slice maps of a functional

A functional `φ` on a unital C*-algebra `A` can be applied to either leg of the minimal tensor
square.

## Main definitions

* `StandardForms.CompactQuantumGroup.IsSlicePair φ L R`: `L` is `id ⊗ φ` and `R` is `φ ⊗ id`.
-/

noncomputable section

open CStarMinTensor

universe u

namespace StandardForms.CompactQuantumGroup

/-- The bounded linear maps `L`, `R : A ⊗ A → A` are the slice maps `id ⊗ φ` and `φ ⊗ id` of the
functional `φ`: they send `a ⊗ b` to `φ b • a` and to `φ a • b`.

See more: bdv-ergodic-coactions-with p.5
Convention: the pair is given by its values on elementary tensors, whose span is dense; such maps are determined by them, and exist for every state. -/
structure IsSlicePair {A : Type u} [CStarAlgebra A] (φ : A →ₗ[ℂ] ℂ)
    (L R : CStarMinTensor A A →L[ℂ] A) : Prop where
  /-- `L` applies `φ` to the second leg. -/
  applyRight : ∀ a b, L (tmul a b) = φ b • a
  /-- `R` applies `φ` to the first leg. -/
  applyLeft : ∀ a b, R (tmul a b) = φ a • b

end StandardForms.CompactQuantumGroup

end
