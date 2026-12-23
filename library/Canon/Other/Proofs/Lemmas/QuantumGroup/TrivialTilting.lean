import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModule
import Canon.Other.Proofs.QuantumGroup.TiltingCategory

/-!
# The trivial module is tilting

The Weyl module of weight zero is the trivial module, on which the algebra acts by the counit; so
the unit of the category of finite-dimensional modules is a tilting module of type 1.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

variable {I : Type*} {D : CartanDatum I}

namespace LusztigSpecialisation

variable {k : Type*} [Field k] [CharZero k] {ζ : kˣ}

variable (D ζ) in
lemma weylZero_smul (a : LusztigSpecialisation D ζ) (x : WeylModule D ζ (0 : I → ℕ)) :
    a • x = Coalgebra.counit (R := k) a • x := by
  obtain ⟨c, rfl⟩ := exists_smul_weylVector_zero x
  rw [smul_comm a c, smul_weylVector_zero, smul_comm c]

section

variable {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] (e : k ≃ₗ[k] V)
  (hV : ∀ (a : LusztigSpecialisation D ζ) (x : V), a • x = Coalgebra.counit (R := k) a • x)
include hV

/-- A one-dimensional module with the action of the counit is the Weyl module of weight zero. -/
def equivWeylZero : V ≃ₗ[LusztigSpecialisation D ζ] WeylModule D ζ (0 : I → ℕ) :=
  (e.symm.trans weylModuleZeroEquiv.symm).toAddEquiv.toLinearEquiv fun a x => by
    simp [hV, weylZero_smul]

include e in
/-- A one-dimensional module with the action of the counit is contragredient to the Weyl module of
weight zero. -/
lemma isContragredientOf_weylZero :
    IsContragredientOf k (LusztigSpecialisation D ζ) V (WeylModule D ζ (0 : I → ℕ)) :=
  ⟨e.symm.trans ((LinearMap.ringLmapEquivSelf k k k).symm.trans weylModuleZeroEquiv.dualMap),
    fun a x w => by simp [hV, weylZero_smul, HopfAlgebra.counit_antipode]⟩

end

/-- A one-dimensional module with the action of the counit is tilting. -/
lemma isTilting_of_counit {V : Type*} [AddCommGroup V] [Module k V]
    [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
    (e : k ≃ₗ[k] V)
    (hV : ∀ (a : LusztigSpecialisation D ζ) (x : V), a • x = Coalgebra.counit (R := k) a • x) :
    IsTilting D ζ V := by
  let Q := ↥(⊤ : Submodule (LusztigSpecialisation D ζ) V) ⧸
    (⊥ : Submodule (LusztigSpecialisation D ζ) V).submoduleOf ⊤
  let q : Q ≃ₗ[LusztigSpecialisation D ζ] V :=
    (Submodule.quotEquivOfEqBot _ (by simp [Submodule.submoduleOf])).trans Submodule.topEquiv
  let e' : k ≃ₗ[k] Q := e.trans (q.symm.restrictScalars k)
  have hQ : ∀ (a : LusztigSpecialisation D ζ) (x : Q), a • x = Coalgebra.counit (R := k) a • x :=
    fun a x => q.injective (by
      rw [map_smul, hV]
      exact ((q.restrictScalars k).map_smul _ x).symm)
  refine ⟨⟨1, ![⊥, ⊤], rfl, rfl, fun j => ?_⟩, ⟨1, ![⊥, ⊤], rfl, rfl, fun j => ?_⟩⟩ <;>
    fin_cases j <;> refine ⟨bot_le, 0, ?_⟩
  · exact ⟨equivWeylZero e' hQ⟩
  · exact isContragredientOf_weylZero e' hQ

lemma unit_smul (a : LusztigSpecialisation D ζ)
    (x : (𝟙_ (FinDimModule k (LusztigSpecialisation D ζ)) :
      FinDimModule k (LusztigSpecialisation D ζ))) :
    a • x = Coalgebra.counit (R := k) a • x := rfl

/-- Every vector of the trivial module has weight zero. -/
lemma mem_weightSpace_unit
    (x : (𝟙_ (FinDimModule k (LusztigSpecialisation D ζ)) :
      FinDimModule k (LusztigSpecialisation D ζ))) :
    x ∈ weightSpace D ζ (𝟙_ (FinDimModule k (LusztigSpecialisation D ζ)) :
      FinDimModule k (LusztigSpecialisation D ζ)) 0 := by
  refine mem_weightSpace.2 ⟨?_, ?_⟩
  all_goals
    have h := mem_weightSpace.1 (weylVector_mem_weightSpace (D := D) (ζ := ζ) (n := (0 : I → ℕ)))
    simp only [Pi.zero_apply, Nat.cast_zero] at h ⊢
  · intro i
    have h' := h.1 i
    rw [smul_weylVector_zero] at h'
    rw [unit_smul, smul_left_injective k (weylVector_ne_zero D ζ 0) h']
  · intro i t
    have h' := h.2 i t
    rw [smul_weylVector_zero] at h'
    rw [unit_smul, smul_left_injective k (weylVector_ne_zero D ζ 0) h']

/-- The trivial module is a tilting module of type 1. -/
theorem tiltingModules_unit :
    tiltingModules D ζ (𝟙_ (FinDimModule k (LusztigSpecialisation D ζ))) :=
  ⟨eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem 0 (mem_weightSpace_unit x),
    isTilting_of_counit (LinearEquiv.refl k k) unit_smul⟩

end LusztigSpecialisation

end Canon
