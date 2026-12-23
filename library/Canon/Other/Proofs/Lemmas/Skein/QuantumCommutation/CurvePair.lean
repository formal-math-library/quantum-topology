import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.Commutator
import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.PillowNeighbourhood
import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.TorusNeighbourhood

/-!
# The relations of two curves meeting once or twice

Two transverse simple closed curves on an oriented surface with one common point, or with two
common points of opposite signs, satisfy the quadratic commutation relation in the skein algebra,
with parameter `A²` or `A⁴`.

## Main results

* `Canon.QuantumCommutation.quadratic_relation_of_meet_once`;
* `Canon.QuantumCommutation.exists_commute_quadratic_of_meet_twice`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.QuantumCommutation

open Skein Skein.Torus

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] (o : ManifoldOrientation (𝓡 2) F) (R : Type*) [CommRing R] (A : Rˣ)
  {c d : SimpleClosedCurve (𝓡 2) F}

/-- The relation of two transverse curves with one common point. -/
theorem quadratic_relation_of_meet_once (ht : c.IsTransverse d) {p : F}
    (h : c.range ∩ d.range = {p}) :
    let C := SkeinAlgebra.mk o R A c.flatLift
    let D := SkeinAlgebra.mk o R A d.flatLift
    C * C * D - ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • (C * D * C) + D * C * C =
      -((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ 2 • D := by
  intro C D
  obtain ⟨j, hj, hinj, ho, hc, hd⟩ := exists_puncturedTorus o ht h
  have e := sq_mul_add_mul_sq_of_puncturedTorus R A hj hinj ho c d hc hd
  simpa only [pow_two, mul_assoc] using e

/-- Two transverse curves with two common points of opposite signs satisfy the commutation
relation for `A⁴`. -/
theorem exists_commute_quadratic_of_meet_twice (ht : c.IsTransverse d) {s₀ s₁ t₀ t₁ : ℝ}
    (h₀ : c s₀ = d t₀) (h₁ : c s₁ = d t₁) (hne : c s₀ ≠ c s₁)
    (h : c.range ∩ d.range = {c s₀, c s₁})
    (hsign : c.IsPositiveSide o planeOrientation s₀ (d.velocity t₀) ↔
      ¬c.IsPositiveSide o planeOrientation s₁ (d.velocity t₁)) :
    let C := SkeinAlgebra.mk o R A c.flatLift
    let D := SkeinAlgebra.mk o R A d.flatLift
    ∃ a : R, Commute C
      (C * C * D - ((A : R) ^ 4 + (↑A⁻¹ : R) ^ 4) • (C * D * C) + D * C * C - a • D) := by
  intro C D
  obtain ⟨P, hP, hc, hd⟩ := exists_pillowMap o ht h₀ h₁ hne h hsign
  refine ⟨-((A : R) ^ 4 - (↑A⁻¹ : R) ^ 4) ^ 2, ?_⟩
  have h4 : ∀ x : R, x * x * (x * x) = x ^ 4 := fun x => by ring
  have e := hP.commute_sq_mul_add_mul_sq finrank_euclideanSpace_fin R A c d hc hd
  simp only [h4] at e
  simpa only [pow_two, mul_assoc, neg_smul, sub_neg_eq_add] using e

end Canon.QuantumCommutation

end
