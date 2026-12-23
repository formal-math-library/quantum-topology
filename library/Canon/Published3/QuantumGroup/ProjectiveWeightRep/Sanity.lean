/-
Tests of the rigid monoidal category of the finitely generated projective weight representations.
-/
import Canon.Lemmas.Links3.QuantumGroup.WeightRepExample
import Canon.Published3.QuantumGroup.ProjectiveWeightRep

/-!
# Finitely generated projective weight representations, tested

Over a field these are the representations of finite dimension. The evaluations are those of the
dual module, and the dual of a morphism is the transposed map. A module of infinite rank is not
among them.
-/

namespace Published3.ProjectiveWeightRepSanity

universe u

open CategoryTheory MonoidalCategory TensorProduct
open _root_.QuantumGroup Published3.QuantumGroup Published3.QuantumGroup.WeightRep

section General

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u}

/-- Over a field the objects are the weight representations of finite dimension. -/
theorem isFiniteProjective_iff [Field k] {q : kˣ} (M : WeightRep D k q) :
    isFiniteProjective D k q M ↔ FiniteDimensional k M.V :=
  ⟨And.left, fun h => ⟨h, inferInstance⟩⟩

variable [CommRing k] {q : kˣ} (M N : ProjectiveWeightRep D k q)

/-- The evaluation of the dual evaluates a functional at a vector. -/
theorem evaluation_tmul (f : Module.Dual k M.obj.V) (v : M.obj.V) :
    (ε_ M Mᘁ).hom.1 (f ⊗ₜ[k] v) = f v :=
  rfl

/-- The evaluation of the dual on the other side evaluates a functional at a vector. -/
theorem leftEvaluation_tmul (f : Module.Dual k M.obj.V) (v : M.obj.V) :
    (ε_ (ᘁM) M).hom.1 (v ⊗ₜ[k] f) = f v :=
  rfl

/-- The dual of a morphism is the transposed map. -/
theorem rightAdjointMate_apply (g : M ⟶ N) (f : Module.Dual k N.obj.V) :
    gᘁ.hom.1 f = (f ∘ₗ g.hom.1 : Module.Dual k M.obj.V) :=
  LinearMap.ext fun v : M.obj.V =>
    congrArg (fun t => t.hom.1 (f ⊗ₜ[k] v)) (rightAdjointMate_comp_evaluation g)

end General

/-- The evaluation of the dual of a line at the coordinate and the basis vector is one. -/
theorem evaluation_line : (ProjectiveWeightRep.rightRigidCategory.rightDual (⟨torusRep ℚ 1 ![(1 : ℤ)],
    inferInstanceAs (Module.Finite ℚ (Fin 1 → ℚ)), inferInstanceAs (Module.Projective ℚ (Fin 1 → ℚ))⟩ :
      ProjectiveWeightRep _ ℚ 1)).exact.evaluation'.hom.1
        ((LinearMap.proj 0 : (Fin 1 → ℚ) →ₗ[ℚ] ℚ) ⊗ₜ[ℚ] (1 : Fin 1 → ℚ)) = (1 : ℚ) :=
  rfl

/-- The evaluation of the dual on the other side of a line at the basis vector and the coordinate is
one. -/
theorem leftEvaluation_line : (ProjectiveWeightRep.leftRigidCategory.leftDual (⟨torusRep ℚ 1 ![(1 : ℤ)],
    inferInstanceAs (Module.Finite ℚ (Fin 1 → ℚ)), inferInstanceAs (Module.Projective ℚ (Fin 1 → ℚ))⟩ :
      ProjectiveWeightRep _ ℚ 1)).exact.evaluation'.hom.1
        ((1 : Fin 1 → ℚ) ⊗ₜ[ℚ] (LinearMap.proj 0 : (Fin 1 → ℚ) →ₗ[ℚ] ℚ)) = (1 : ℚ) :=
  rfl

/-- A graded module of infinite rank is not among the objects. -/
theorem exists_not_isFiniteProjective : ∃ M : WeightRep (C := noRoots) (α := fun i : Empty => (i.elim : ℤ))
    (h := fun i => i.elim) (fun i => i.elim) ℚ 1, ¬ isFiniteProjective _ ℚ 1 M :=
  ⟨{  V := ℕ →₀ ℚ
      weight := singleDegree ℚ (ℕ →₀ ℚ) 0
      iSupIndep_weight := iSupIndep_singleDegree ℚ _ 0
      iSup_weight := iSup_singleDegree ℚ _ 0
      E := fun i => i.elim
      F := fun i => i.elim
      E_mem := fun i => i.elim
      F_mem := fun i => i.elim
      lie_self := fun i => i.elim
      lie_of_ne := fun i => i.elim
      serre_E := fun i => i.elim
      serre_F := fun i => i.elim }, fun h => by
    have h1 : Module.Finite ℚ (ℕ →₀ ℚ) := h.1
    have h2 := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
    exact not_finite ℕ⟩

end Published3.ProjectiveWeightRepSanity
