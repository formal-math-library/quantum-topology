import Canon.Other.Proofs.Lemmas.StateSum.BendingLinear

/-!
# Canonical elements of trace pairings

The sum of the tensors of a basis of morphisms with its dual under the trace pairing does not
depend on the basis, commutes with morphisms of the objects, and is carried to itself by bending a
leg. These are the identities by which a vertex slides along a resolved line.
-/

open CategoryTheory MonoidalCategory

namespace Canon.StateSum

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleSpherical k C] {M : Type*} [AddCommGroup M] [Module k M]

section Naturality

variable {A X Y : C} {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- Sliding a morphism of the objects from one member of the canonical element to the other. -/
theorem sum_apply_traceDual_comp (T : (A ⟶ Y) →ₗ[k] (X ⟶ A) →ₗ[k] M)
    (bX : Module.Basis κ k (A ⟶ X)) (bY : Module.Basis μ k (A ⟶ Y)) (f : X ⟶ Y) :
    ∑ i, T (bY i) (f ≫ traceDual bY i) = ∑ j, T (bX j ≫ f) (traceDual bX j) := by
  calc
    _ = ∑ i, ∑ j, traceScalar k A (bX j ≫ f ≫ traceDual bY i) • T (bY i) (traceDual bX j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [← sum_traceScalar_smul_dual bX (f ≫ traceDual bY i), map_sum]
      simp only [map_smul]
    _ = ∑ j, ∑ i, traceScalar k A (bX j ≫ f ≫ traceDual bY i) • T (bY i) (traceDual bX j) :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_rhs => rw [← sum_traceScalar_smul bY (bX j ≫ f), map_sum, LinearMap.sum_apply]
      simp only [map_smul, LinearMap.smul_apply, Category.assoc]

/-- The canonical element does not depend on the basis. -/
theorem sum_apply_traceDual_eq (T : (A ⟶ X) →ₗ[k] (X ⟶ A) →ₗ[k] M)
    (b : Module.Basis κ k (A ⟶ X)) (b' : Module.Basis μ k (A ⟶ X)) :
    ∑ i, T (b i) (traceDual b i) = ∑ j, T (b' j) (traceDual b' j) := by
  simpa using sum_apply_traceDual_comp T b' b (𝟙 X)

end Naturality

section Bend

variable {a a' b c c' : C} {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- Bending the right leg carries the canonical element to the canonical element. -/
theorem sum_apply_bendR'_traceDual (φ : a' ≅ aᘁ)
    (T : (c ⟶ b ⊗ a') →ₗ[k] (b ⊗ a' ⟶ c) →ₗ[k] M)
    (B : Module.Basis κ k (b ⟶ c ⊗ a)) (D : Module.Basis μ k (c ⟶ b ⊗ a')) :
    ∑ i, T (bendR' φ (traceDual B i)) (bendR φ (B i)) = ∑ j, T (D j) (traceDual D j) := by
  rw [← sum_apply_traceDual_eq T ((traceDual B).map (bendR'Equiv k φ)) D]
  exact Finset.sum_congr rfl fun i _ => by rw [traceDual_map_bendR'Equiv]; rfl

end Bend

/-- The composite of a basis vector out of an object with scalar endomorphisms and a dual vector
is a multiple of the identity by the inverse dimension, and zero off the diagonal. -/
theorem basis_comp_traceDual {A X : C} [HasScalarEnd_o k A] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ k (A ⟶ X)) (i j : κ) :
    b i ≫ traceDual b j = (if i = j then (qdim k A)⁻¹ else 0) • 𝟙 A := by
  conv_lhs => rw [← endScalar_smul_id (k := k) (b i ≫ traceDual b j)]
  rw [endScalar_eq_traceScalar_div, ← homTracePairing_apply, traceDual, pairing_pairingDualBasis]
  split_ifs <;> simp

end Canon.StateSum
