import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.CrossingData

/-!
# The value of two families of curves on a surface

Two transverse families of simple closed curves on an oriented surface have a crossing code, hence
a value for each invariant value of codes.

## Main definitions

* `CodeValue.IsCurveValue E o a b z`: the value, as a relation.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.CodeValue

open Kuperberg

universe u

variable {k : Type u} [Field k]
  {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- The value `z` is that of the crossings of the lower family `a` and the upper family `b`. -/
def IsCurveValue (E : CodeValue k) (o : ManifoldOrientation (𝓡 2) F) {m m' : ℕ}
    (a : Fin m → SimpleClosedCurve (𝓡 2) F) (b : Fin m' → SimpleClosedCurve (𝓡 2) F)
    (z : k) : Prop :=
  ∃ (n : ℕ) (upper : Fin m' → List (Fin n)) (lower : Fin m → List (Fin n))
    (isPositive : Fin n → Bool) (lowerTime upperTime : Fin n → ℝ),
    IsCrossingCode o a b upper lower isPositive lowerTime upperTime ∧
      E.value ⟨upper, lower, isPositive⟩ = z

end Canon.CodeValue

end
