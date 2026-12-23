import Canon.CategoryTheory.Monoidal.Fusion.Witt
import Canon.TensorCat.EtaleAlgebra
import Canon.TensorCat.Condensable.Sanity
import Canon.TensorCat.SeparableAlgebra.Sanity
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Jacobson.Semiprimary

/-!
# Tests for étale algebras

General facts, in a braided monoidal category:

* the unit object is étale;
* the multiplication of an étale algebra is not changed by the braiding, nor by its inverse;
* an algebra object is étale exactly when it is commutative and its multiplication has a section
  in Mathlib's category of bimodule objects;
* in a braided linear monoidal category the condensable algebras (`TensorCat.IsCondensable`) are
  the étale algebras whose morphisms from the unit object form a line;
* the étale algebras are those of the declaration `CategoryTheory.MonObj.IsEtale`.

In the category of modules over a commutative ring `k`, with the exchange of factors as
braiding, a `k`-algebra is étale exactly when its multiplication is commutative and it has a
separability idempotent.  So `ℤ / n` is an étale algebra of the category of abelian groups, the
`2 × 2` matrices are separable and not étale, and the dual numbers are commutative and not
étale.  Over a field an étale algebra is finite dimensional and has no nilpotent elements, and
over an algebraically closed field every finite-dimensional commutative algebra without
nilpotent elements is étale.

Examples in the toric code, the braided fusion category `TensorCat.ChargeFluxRep` of
representations of `ℤˣ × ℤˣ` whose braiding is `x ⊗ y ↦ (-1)^{charge(x) flux(y)} y ⊗ x`:

* the algebras `𝟙 ⊕ e` and `𝟙 ⊕ m` are étale;
* the algebra `𝟙 ⊕ 𝟙` is étale, and not condensable: an étale algebra need not be connected;
* the algebra `𝟙 ⊕ f` of the fermion is separable and not étale: it is not commutative;
* the dual numbers with a nilpotent of charge `-1` are commutative and not étale: they are not
  separable.
-/

namespace TensorCat

namespace EtaleAlgebraSanity

open CategoryTheory MonoidalCategory MonObj
open scoped TensorProduct

section General

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The unit object, with its canonical algebra structure, is étale. -/
theorem isEtaleAlgebra_unit : IsEtaleAlgebra (𝟙_ C) :=
  ⟨inferInstance, isSeparableAlgebra_unit⟩

/-- The multiplication of an étale algebra is not changed by the braiding. -/
theorem braiding_hom_comp_mul_of_isEtaleAlgebra {A : C} [MonObj A] (h : IsEtaleAlgebra A) :
    (β_ A A).hom ≫ μ[A] = μ[A] :=
  h.1.mul_comm

/-- The multiplication of an étale algebra is not changed by the inverse of the braiding
either. -/
theorem braiding_inv_comp_mul_of_isEtaleAlgebra {A : C} [MonObj A] (h : IsEtaleAlgebra A) :
    (β_ A A).inv ≫ μ[A] = μ[A] := by
  rw [Iso.inv_comp_eq]
  exact h.1.mul_comm.symm

/-- An étale algebra is separable. -/
theorem isSeparableAlgebra_of_isEtaleAlgebra {A : C} [MonObj A] (h : IsEtaleAlgebra A) :
    IsSeparableAlgebra A :=
  h.2

/-- An algebra object is étale exactly when its multiplication is not changed by the braiding
and, as a morphism in Mathlib's category of bimodule objects, has a section in that category. -/
theorem isEtaleAlgebra_iff_exists_bimod_section (A : Mon C) :
    IsEtaleAlgebra A.X ↔ (β_ A.X A.X).hom ≫ μ[A.X] = μ[A.X] ∧
      ∃ s : Bimod.regular A ⟶ outerBimod A, s ≫ mulBimodHom A = 𝟙 (Bimod.regular A) :=
  ⟨fun h => ⟨h.1.mul_comm, (isSeparableAlgebra_iff_exists_bimod_section A).1 h.2⟩,
    fun h => ⟨⟨h.1⟩, (isSeparableAlgebra_iff_exists_bimod_section A).2 h.2⟩⟩

/-- In a braided linear monoidal category over a field `k`, the condensable algebras are the
étale algebras that are connected: the morphisms from the unit object to the algebra form a
line. -/
theorem isCondensable_iff_isEtaleAlgebra_and_finrank (k : Type w) [Field k] [Preadditive C]
    [Linear k C] (A : C) [MonObj A] :
    IsCondensable k A ↔ IsEtaleAlgebra A ∧ Module.finrank k (𝟙_ C ⟶ A) = 1 :=
  and_assoc.symm

/-- The étale algebras are those of the declaration `CategoryTheory.MonObj.IsEtale`, which asks
for a commutative algebra object that is separable in the sense of
`CategoryTheory.MonObj.IsSeparable`. -/
theorem isEtaleAlgebra_iff_isEtale (A : C) [MonObj A] : IsEtaleAlgebra A ↔ MonObj.IsEtale A :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.isCommMonObj, h.exists_section⟩⟩

end General

section Module

universe u

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- A `k`-algebra `A`, seen as an algebra object of the category of `k`-modules, is commutative
as an algebra object exactly when its multiplication is commutative. -/
theorem isCommMonObj_moduleCat_iff :
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)
    IsCommMonObj (ModuleCat.of k A) ↔ ∀ a b : A, a * b = b * a := by
  let _ := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)
  constructor
  · intro h a b
    exact congrArg (fun g => g.hom (b ⊗ₜ[k] a)) h.mul_comm
  · intro h
    refine ⟨?_⟩
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    exact h b a

/-- A `k`-algebra `A`, seen as an algebra object of the category of `k`-modules, is étale
exactly when its multiplication is commutative and it has a separability idempotent: an element
of `A ⊗ A` that is central for the two outer actions of `A` and multiplies to `1`. -/
theorem isEtaleAlgebra_moduleCat_iff :
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)
    IsEtaleAlgebra (ModuleCat.of k A) ↔
      (∀ a b : A, a * b = b * a) ∧ Frobenius.IsSeparableAlgebra k A :=
  and_congr isCommMonObj_moduleCat_iff isSeparableAlgebra_moduleCat_iff

/-- The ring `ℤ / n` is an étale algebra of the category of abelian groups. -/
theorem isEtaleAlgebra_int_zmod (n : ℕ) :
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℤ (ZMod n))
    IsEtaleAlgebra (ModuleCat.of ℤ (ZMod n)) :=
  isEtaleAlgebra_moduleCat_iff.mpr
    ⟨mul_comm, Frobenius.QuotientWitness.isSeparableAlgebra_int_zmod n⟩

/-- The algebra of `2 × 2` matrices over a nontrivial commutative ring `k` is a separable
algebra object of the category of `k`-modules, and it is not étale: it is not commutative. -/
theorem not_isEtaleAlgebra_matrix (k : Type u) [CommRing k] [Nontrivial k] :
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj
      (AlgCat.of k (Matrix (Fin 2) (Fin 2) k))
    ¬ IsEtaleAlgebra (ModuleCat.of k (Matrix (Fin 2) (Fin 2) k)) := fun h => by
  have hc := (isEtaleAlgebra_moduleCat_iff.mp h).1 !![0, 1; 0, 0] !![0, 0; 1, 0]
  have h00 := congrFun (congrFun hc 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- The algebra of dual numbers `k[ε]`, `ε² = 0`, over a nontrivial commutative ring `k` is a
commutative algebra object of the category of `k`-modules, and it is not étale: it is not
separable. -/
theorem not_isEtaleAlgebra_dualNumber (k : Type u) [CommRing k] [Nontrivial k] :
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k (DualNumber k))
    ¬ IsEtaleAlgebra (ModuleCat.of k (DualNumber k)) := fun h =>
  not_isSeparableAlgebra_dualNumber k h.2

end Module

section Field

universe u

variable {K : Type u} [Field K] {B : Type u} [CommRing B] [Algebra K B]

/-- A commutative algebra over a field that is an étale algebra object of the category of vector
spaces is finite dimensional and has no nilpotent elements other than zero. -/
theorem finite_and_isReduced_of_isEtaleAlgebra_moduleCat
    (h : letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of K B)
      IsEtaleAlgebra (ModuleCat.of K B)) : Module.Finite K B ∧ IsReduced B := by
  have := isSemisimpleRing_of_isSeparableAlgebra_moduleCat h.2
  exact ⟨finite_of_isSeparableAlgebra_moduleCat h.2, inferInstance⟩

/-- Over an algebraically closed field, a finite-dimensional commutative algebra is an étale
algebra object of the category of vector spaces exactly when it has no nilpotent elements other
than zero. -/
theorem isEtaleAlgebra_moduleCat_iff_isReduced [IsAlgClosed K] [FiniteDimensional K B] :
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of K B)
    IsEtaleAlgebra (ModuleCat.of K B) ↔ IsReduced B := by
  constructor
  · intro h
    exact (finite_and_isReduced_of_isEtaleAlgebra_moduleCat h).2
  · intro h
    have : IsArtinianRing B := IsArtinianRing.of_finite K B
    exact ⟨isCommMonObj_moduleCat_iff.mpr mul_comm,
      isSeparableAlgebra_moduleCat_iff_isSemisimpleRing.mpr
        (IsArtinianRing.isSemisimpleRing_of_isReduced B)⟩

end Field

section Toric

open ChargeFluxRep

/-- In the toric code, the Drinfeld centre of `ℤ/2`-graded vector spaces, the algebra `𝟙 ⊕ e`
of functions on two points exchanged by the charge operator is étale. -/
theorem isEtaleAlgebra_chargeAlg : IsEtaleAlgebra chargeAlg :=
  ⟨inferInstance,
    ⟨ToricRep.permSection (MonoidHom.fst ℤˣ ℤˣ), ToricRep.permSection_comp_mul _,
      ToricRep.whiskerLeft_permSection _, ToricRep.permSection_whiskerRight _⟩⟩

/-- In the toric code the algebra `𝟙 ⊕ m` of functions on two points exchanged by the flux
operator is étale. -/
theorem isEtaleAlgebra_fluxAlg : IsEtaleAlgebra (permAlg (MonoidHom.snd ℤˣ ℤˣ)) :=
  ⟨⟨(ToricRep.isCommMonObj_permAlg_of_charge (MonoidHom.snd ℤˣ ℤˣ) rfl).mul_comm⟩,
    ⟨ToricRep.permSection (MonoidHom.snd ℤˣ ℤˣ), ToricRep.permSection_comp_mul _,
      ToricRep.whiskerLeft_permSection _, ToricRep.permSection_whiskerRight _⟩⟩

/-- In the toric code the algebra `𝟙 ⊕ 𝟙` of functions on two points with trivial action is
étale. -/
theorem isEtaleAlgebra_trivAlg : IsEtaleAlgebra trivAlg :=
  ⟨inferInstance,
    ⟨ToricRep.permSection 1, ToricRep.permSection_comp_mul _,
      ToricRep.whiskerLeft_permSection _, ToricRep.permSection_whiskerRight _⟩⟩

/-- An étale algebra need not be connected: in the toric code the algebra `𝟙 ⊕ 𝟙` is not
condensable. -/
theorem not_isCondensable_of_isEtaleAlgebra_trivAlg : ¬ IsCondensable ℂ trivAlg :=
  CondensableSanity.not_isCondensable_trivAlg.2.2

/-- In the toric code the algebra `𝟙 ⊕ f` of the fermion is separable. -/
theorem isSeparableAlgebra_fermionAlg : IsSeparableAlgebra fermionAlg :=
  CondensableSanity.not_isCondensable_fermionAlg.1

/-- In the toric code the algebra `𝟙 ⊕ f` of the fermion is not étale: it is not commutative,
the braiding of the fermion with itself being the opposite of the exchange of factors. -/
theorem not_isEtaleAlgebra_fermionAlg : ¬ IsEtaleAlgebra fermionAlg := fun h =>
  ToricRep.not_isCommMonObj_permAlg_fermionSign ⟨h.1.mul_comm⟩

/-- In the toric code the dual numbers with a nilpotent of charge `-1` are not étale: they are
commutative, but the multiplication has no section that is a morphism of bimodules. -/
theorem not_isEtaleAlgebra_dualAlg : ¬ IsEtaleAlgebra dualAlg := fun h => by
  obtain ⟨s, hs, hl, hr⟩ := h.2
  exact ToricRep.dualAlg_no_section s hs hl hr

end Toric

end EtaleAlgebraSanity

end TensorCat
