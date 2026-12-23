import Canon.Published3.Frobenius.KnowledgeableVectorSpace
import Canon.Frobenius.OpenClosed.KnowledgeableAlgebra.Sanity
import Canon.Lemmas.Frobenius.OpenClosed.ModuleCatIso
import Canon.Lemmas.Links3.Frobenius.MatrixObject

/-!
# Tests for knowledgeable Frobenius algebras in vector spaces

* Products, units, forms and the two maps between the algebras are the ten structure maps.
* Every pair of algebras with forms, a central map and its adjoint, subject to the Cardy condition,
  arises, and two knowledgeable Frobenius algebras in vector spaces are isomorphic exactly if their
  data are.
* Values for the `2 × 2` matrices over the scalars: the order of the factors, the disc has the value
  `2` and the sphere the value `1`.
* The matrices and the scalars over themselves have data which are not isomorphic.
-/

namespace Published3.KnowledgeableFrobenius

open CategoryTheory MonoidalCategory MonObj ComonObj
open scoped TensorProduct

universe u

section General

variable {k : Type u} [Field k] (P Q : KnowledgeableFrobenius (ModuleCat.{u} k))

/-- The product, the unit and the form of the open algebra. -/
theorem toAlgebra_open (a b : (toAlgebra P).openAlgebra) :
    a * b = μ[P.A].hom ((show P.A from a) ⊗ₜ[k] (show P.A from b)) ∧
      (1 : (toAlgebra P).openAlgebra) = η[P.A].hom (1 : k) ∧
      (toAlgebra P).openCounit a = ε[P.A].hom a :=
  ⟨rfl, rfl, rfl⟩

/-- The product, the unit and the form of the closed algebra. -/
theorem toAlgebra_closed (c d : (toAlgebra P).closedAlgebra) :
    c * d = μ[P.C].hom ((show P.C from c) ⊗ₜ[k] (show P.C from d)) ∧
      (1 : (toAlgebra P).closedAlgebra) = η[P.C].hom (1 : k) ∧
      (toAlgebra P).closedAlgebra.form c = ε[P.C].hom c :=
  ⟨rfl, rfl, rfl⟩

attribute [local instance] ModuleCat.coalgebraOfComonObj in
open scoped ModuleCat.MonModuleEquivalenceAlgebra in
/-- Two knowledgeable Frobenius algebras in vector spaces are isomorphic exactly if their data
are. -/
theorem nonempty_iso_iff : Nonempty ((toAlgebra P).Iso (toAlgebra Q)) ↔ Nonempty (P ≅ Q) := by
  constructor
  · rintro ⟨i⟩
    exact ModuleCat.knowledgeable_nonempty_iso P Q i.openEquiv i.closedEquiv
      i.openCounit_openEquiv i.form_closedEquiv i.toOpen_comm
  · rintro ⟨e⟩
    have hA := e.hom.isFrobeniusHomA
    have hC := e.hom.isFrobeniusHomC
    let eA : P.A ≅ Q.A := ⟨e.hom.homA, e.inv.homA,
      congrArg KnowledgeableFrobenius.Hom.homA e.hom_inv_id,
      congrArg KnowledgeableFrobenius.Hom.homA e.inv_hom_id⟩
    let eC : P.C ≅ Q.C := ⟨e.hom.homC, e.inv.homC,
      congrArg KnowledgeableFrobenius.Hom.homC e.hom_inv_id,
      congrArg KnowledgeableFrobenius.Hom.homC e.inv_hom_id⟩
    exact ⟨
      { closedEquiv := AlgEquiv.ofLinearEquiv eC.toLinearEquiv
          (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsMonHom.one_hom e.hom.homC)) (1 : k) :)
          fun c d => (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1
            (IsMonHom.mul_hom e.hom.homC)) (c ⊗ₜ[k] d) :)
        openEquiv := AlgEquiv.ofLinearEquiv eA.toLinearEquiv
          (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsMonHom.one_hom e.hom.homA)) (1 : k) :)
          fun a b => (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1
            (IsMonHom.mul_hom e.hom.homA)) (a ⊗ₜ[k] b) :)
        form_closedEquiv := fun c => (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1
          (IsComonHom.hom_counit e.hom.homC)) c :)
        openCounit_openEquiv := fun a => (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1
          (IsComonHom.hom_counit e.hom.homA)) a :)
        toOpen_comm := fun c => (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 e.hom.ι_comm) c :) }⟩

open OpenClosed.KnowledgeableAlgebraSanity in
/-- Every pair of algebras with forms, a central map and its adjoint, subject to the Cardy
condition, comes from a knowledgeable Frobenius algebra in vector spaces. -/
theorem exists_iso_toAlgebra (L : OpenClosed.KnowledgeableAlgebra.{u, u} k) :
    ∃ P : KnowledgeableFrobenius (ModuleCat.{u} k), Nonempty ((toAlgebra P).Iso L) := by
  have := L.closedAlgebra.isFrobeniusForm.finite
  obtain ⟨n, e, e', h⟩ := exists_dual_bases L
  obtain ⟨FC, FA, mC, mA, ⟨εC, εA⟩, hC, hA, hK⟩ :=
    ModuleCat.exists_knowledgeable_of_linear L.closedAlgebra
      L.openAlgebra L.closedAlgebra.form L.openCounit (form_nondegenerate L)
      (eq_zero_of_openCounit L) (openCounit_mul_comm L) L.toOpen L.central L.toClosed L.adjoint_spec
      e e' (fun i j => by rw [openCounit_mul_comm L, h]; exact if_congr eq_comm rfl rfl)
      (L.cardy n e e' h)
  refine ⟨@KnowledgeableFrobenius.mk (ModuleCat.{u} k) _ _ _ (ModuleCat.of k L.openAlgebra)
    (ModuleCat.of k L.closedAlgebra) FA hA FC hC _ _ hK, ⟨?_⟩⟩
  exact
    { closedEquiv := AlgEquiv.ofLinearEquiv (LinearEquiv.refl k L.closedAlgebra)
        (by
          have := congrArg (fun m : MonObj (ModuleCat.of k L.closedAlgebra) => m.one.hom (1 : k)) mC
          exact this.trans (map_one (algebraMap k L.closedAlgebra)))
        fun c d => congrArg
          (fun m : MonObj (ModuleCat.of k L.closedAlgebra) => m.mul.hom (c ⊗ₜ[k] d)) mC
      openEquiv := AlgEquiv.ofLinearEquiv (LinearEquiv.refl k L.openAlgebra)
        (by
          have := congrArg (fun m : MonObj (ModuleCat.of k L.openAlgebra) => m.one.hom (1 : k)) mA
          exact this.trans (map_one (algebraMap k L.openAlgebra)))
        fun a b => congrArg
          (fun m : MonObj (ModuleCat.of k L.openAlgebra) => m.mul.hom (a ⊗ₜ[k] b)) mA
      form_closedEquiv := fun c => (LinearMap.congr_fun εC c).symm
      openCounit_openEquiv := fun a => (LinearMap.congr_fun εA a).symm
      toOpen_comm := fun _ => rfl }

end General

section Matrices

/-- A matrix unit in the open algebra of the `2 × 2` matrices. -/
noncomputable def matrixUnit (i j : Fin 2) : (toAlgebra matrixObject).openAlgebra :=
  (Matrix.single i j 1 : Matrix (Fin 2) (Fin 2) ℚ)

/-- The order of the factors: `E₀₁ E₁₀ = E₀₀`, which is not `E₁₁`. -/
theorem matrixUnit_mul :
    matrixUnit 0 1 * matrixUnit 1 0 = matrixUnit 0 0 ∧ matrixUnit 0 0 ≠ matrixUnit 1 1 := by
  constructor
  · have h : (Matrix.single 0 1 1 * Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.single 0 0 1 := by simp
    exact h
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [matrixUnit] at this

/-- The disc has the value `2` and the sphere the value `1`. -/
theorem matrixObject_disc_sphere :
    (toAlgebra matrixObject).openCounit 1 = 2 ∧
      (toAlgebra matrixObject).closedAlgebra.form 1 = 1 := by
  constructor
  · change Matrix.trace (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) 1) = 2
    simp
  · rfl

/-- The data of the matrices are not those of the algebra of scalars. -/
theorem matrixObject_not_comm :
    ¬ ∀ a b : (toAlgebra matrixObject).openAlgebra, a * b = b * a := fun h => by
  have h₁ : (Matrix.single 1 0 1 * Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) =
    Matrix.single 1 1 1 := by simp
  exact matrixUnit_mul.2 (matrixUnit_mul.1.symm.trans ((h _ _).trans h₁))

end Matrices

end Published3.KnowledgeableFrobenius
