import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Systems.Crossing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Invariance.Naturality
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Code

/-!
# The value of two maximal cut systems

Two maximal cut systems of a surface, made transverse by an isotopy of the second, have a
value, which is divided by a power of the factor of a handle.

## Main definitions

* `CodeValue.IsSystemValue E o x y z`: the number of the lower system `x` and the upper `y`.

## Main results

* `exists_isSystemValue`: there is one;
* `IsSystemValue.map`: orientation-preserving diffeomorphisms keep it.
-/

noncomputable section

open Set Module Function
open scoped Manifold ContDiff

namespace Canon.CodeValue

universe u

variable {k : Type u} [Field k] (E : CodeValue k)
  {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {g : ℕ}

/-- `z` is the value of the lower system and of a system isotopic to the upper one and
transverse to the lower one, divided by the `g`-th power of the factor of a handle. -/
def IsSystemValue (o : ManifoldOrientation (𝓡 2) F) (x y : CutVertex g F) (z : k) : Prop :=
  ∃ (y' : CutVertex g F) (w : k), y.IsIsotopyStep y' ∧
    (∀ i j, (x.curve j).IsTransverse (y'.curve i)) ∧
      IsCurveValue E o x.curve y'.curve w ∧ z = (E.handleFactor ^ g)⁻¹ * w

variable {E} {o : ManifoldOrientation (𝓡 2) F} {x x' y y' : CutVertex g F} {z z' : k}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The curves of a system are pairwise disjoint. -/
theorem pairwise_disjoint_curve (x : CutVertex g F) :
    Pairwise (Disjoint on fun i => (x.curve i).range) :=
  fun _ _ h => x.isCutSystem.1 h

/-- Two systems have a number. -/
theorem exists_isSystemValue (o : ManifoldOrientation (𝓡 2) F) (x y : CutVertex g F) :
    ∃ z : k, IsSystemValue E o x y z := by
  obtain ⟨y', hy', ht⟩ := CutVertex.exists_isTransverse_family o x.curve y
  obtain ⟨w, hw⟩ := exists_isCurveValue (E := E) o
    (pairwise_disjoint_curve x) (pairwise_disjoint_curve y') fun i j => ht j i
  exact ⟨_, y', w, hy', fun i j => ht j i, hw, rfl⟩

omit [T2Space F] in
/-- An orientation-preserving diffeomorphism keeps the number. -/
theorem IsSystemValue.map {G : Type} [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) G] [IsManifold (𝓡 2) ∞ G]
    {o' : ManifoldOrientation (𝓡 2) G} (h : IsSystemValue E o x y z) (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ G)
    (hφ : IsOrientationPreserving o o' φ) : IsSystemValue E o' (x.map φ) (y.map φ) z := by
  obtain ⟨y₁, w, h₁, ht₁, hw, rfl⟩ := h
  exact ⟨y₁.map φ, w, h₁.map φ, fun i j => (ht₁ i j).mapDiffeomorph φ, hw.mapDiffeomorph φ hφ, rfl⟩

end Canon.CodeValue

end
