import Canon.TensorCat.SeparableAlgebra
import Canon.CategoryTheory.Monoidal.Module.Twisted
import Canon.Frobenius.Witnesses.Examples
import Canon.Lemmas.TensorCat.ModuleCatAlgebra
import Canon.Lemmas.Frobenius.ClassicallySeparable
import Canon.Lemmas.Frobenius.EnvelopingProjective
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Tests for separable algebra objects

* In any monoidal category the unit object is a separable algebra object.
* The separability that module categories use, `CategoryTheory.MonObj.IsSeparable`, is the same.
* Separability of `A` is the existence of a section of the multiplication in Mathlib's category
  `Bimod A A` of bimodule objects; an algebra object that is projective as a bimodule over
  itself is separable.  Conversely, when the unit object is projective, a separable algebra
  object lifts along every morphism of bimodules that is an epimorphism of the ambient
  category, and it is a projective bimodule as soon as epimorphisms of bimodules are such.
* Over a separable algebra object, every module object is a retract of a free module.
* For a `k`-algebra `A`, seen as an algebra object of the category of `k`-modules, separability
  is the existence of a separability idempotent (`Frobenius.IsSeparableAlgebra`), and it is
  projectivity of `A` over its enveloping algebra `A ⊗ Aᵐᵒᵖ`.  Hence matrix algebras are
  separable algebra objects, and the dual numbers are not.
* Over a field a separable algebra object of the category of vector spaces is finite
  dimensional and semisimple; over an algebraically closed field the finite-dimensional
  semisimple algebras are exactly the separable ones.
-/

namespace TensorCat

universe v u

open CategoryTheory MonoidalCategory MonObj
open scoped TensorProduct
open TensorCat.ModuleCatAlgebra

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The unit object, with its canonical algebra structure, is separable. -/
theorem isSeparableAlgebra_unit : IsSeparableAlgebra (𝟙_ C) := by
  refine ⟨(λ_ (𝟙_ C)).inv, ?_, ?_, ?_⟩
  · simp
  · simp
    monoidal_coherence
  · simp
    monoidal_coherence

/-- The algebra objects that are separable here are those that are separable in the theory of
module categories. -/
theorem isSeparableAlgebra_iff_isSeparable (A : C) [MonObj A] :
    IsSeparableAlgebra A ↔ CategoryTheory.MonObj.IsSeparable A :=
  Iff.rfl

/-- The object `A ⊗ A` as a bimodule over the algebra object `A`, which acts by multiplication
on the two outer factors. -/
def outerBimod (A : Mon C) : Bimod A A where
  X := A.X ⊗ A.X
  actLeft := (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X
  actRight := (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]
  one_actLeft := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
    monoidal
  left_assoc := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc]
    monoidal
  actRight_one := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, MonObj.mul_one]
    monoidal
  right_assoc := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, MonObj.mul_assoc_flip]
    monoidal
  middle_assoc := by
    rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, ← whisker_exchange]
    monoidal

/-- The multiplication of an algebra object `A`, as a morphism of bimodules from `A ⊗ A`
to `A`. -/
def mulBimodHom (A : Mon C) : outerBimod A ⟶ Bimod.regular A where
  hom := μ[A.X]
  left_act_hom := by
    change ((α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) ≫ μ[A.X] = A.X ◁ μ[A.X] ≫ μ[A.X]
    rw [Category.assoc, MonObj.mul_assoc, Iso.inv_hom_id_assoc]
  right_act_hom := by
    change ((α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) ≫ μ[A.X] = μ[A.X] ▷ A.X ≫ μ[A.X]
    rw [Category.assoc, MonObj.mul_assoc]

/-- An algebra object is separable exactly when its multiplication, a morphism in Mathlib's
category of bimodule objects, has a section in that category. -/
theorem isSeparableAlgebra_iff_exists_bimod_section (A : Mon C) :
    IsSeparableAlgebra A.X ↔
      ∃ s : Bimod.regular A ⟶ outerBimod A, s ≫ mulBimodHom A = 𝟙 (Bimod.regular A) := by
  constructor
  · rintro ⟨s, h1, h2, h3⟩
    refine ⟨{ hom := s, left_act_hom := ?_, right_act_hom := ?_ }, ?_⟩
    · exact h2.symm
    · exact h3.symm
    · ext
      exact h1
  · rintro ⟨s, hs⟩
    exact ⟨s.hom, congrArg Bimod.Hom.hom hs, s.left_act_hom.symm, s.right_act_hom.symm⟩

/-- The multiplication is an epimorphism of bimodules. -/
theorem epi_mulBimodHom (A : Mon C) : Epi (mulBimodHom A) := by
  refine ⟨fun {Z} g h hgh => ?_⟩
  ext
  have e := congrArg Bimod.Hom.hom hgh
  change μ[A.X] ≫ g.hom = μ[A.X] ≫ h.hom at e
  have key : ∀ t : A.X ⟶ Z.X, (λ_ A.X).inv ≫ η[A.X] ▷ A.X ≫ μ[A.X] ≫ t = t := fun t => by
    rw [MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]
  exact (key g.hom).symm.trans ((congrArg (fun t => (λ_ A.X).inv ≫ η[A.X] ▷ A.X ≫ t) e).trans
    (key h.hom))

/-- An algebra object that is projective as a bimodule over itself is separable. -/
theorem isSeparableAlgebra_of_projective (A : Mon C) [Projective (Bimod.regular A)] :
    IsSeparableAlgebra A.X := by
  rw [isSeparableAlgebra_iff_exists_bimod_section]
  have := epi_mulBimodHom A
  exact ⟨Projective.factorThru (𝟙 (Bimod.regular A)) (mulBimodHom A),
    Projective.factorThru_comp _ _⟩

/-- The morphism `A ⟶ M`, `a ↦ a · x`, given by a morphism `x` from the unit object to a
bimodule `M`. -/
def actOnUnitHom (A : Mon C) (M : Bimod A A) (x : 𝟙_ C ⟶ M.X) : A.X ⟶ M.X :=
  (ρ_ A.X).inv ≫ A.X ◁ x ≫ M.actLeft

theorem mul_actOnUnitHom (A : Mon C) (M : Bimod A A) (x : 𝟙_ C ⟶ M.X) :
    μ[A.X] ≫ actOnUnitHom A M x = A.X ◁ actOnUnitHom A M x ≫ M.actLeft := by
  unfold actOnUnitHom
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, M.left_assoc]
  monoidal

/-- The morphism of bimodules `A ⊗ A ⟶ M`, `a ⊗ b ↦ (a · x) · b`, given by a morphism `x`
from the unit object to a bimodule `M`. -/
def freeBimodHom (A : Mon C) (M : Bimod A A) (x : 𝟙_ C ⟶ M.X) : outerBimod A ⟶ M where
  hom := actOnUnitHom A M x ▷ A.X ≫ M.actRight
  left_act_hom := by
    change ((α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) ≫ actOnUnitHom A M x ▷ A.X ≫ M.actRight =
      A.X ◁ (actOnUnitHom A M x ▷ A.X ≫ M.actRight) ≫ M.actLeft
    rw [Category.assoc, ← comp_whiskerRight_assoc, mul_actOnUnitHom, comp_whiskerRight_assoc,
      M.middle_assoc]
    monoidal
  right_act_hom := by
    change ((α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) ≫ actOnUnitHom A M x ▷ A.X ≫ M.actRight =
      (actOnUnitHom A M x ▷ A.X ≫ M.actRight) ▷ A.X ≫ M.actRight
    rw [Category.assoc, whisker_exchange_assoc, M.right_assoc]
    monoidal

/-- Composing the morphism `a ⊗ b ↦ (a · x) · b` with a morphism of bimodules `p` gives the
morphism `a ⊗ b ↦ (a · p x) · b`. -/
theorem freeBimodHom_comp (A : Mon C) {M N : Bimod A A} (x : 𝟙_ C ⟶ M.X) (p : M ⟶ N) :
    freeBimodHom A M x ≫ p = freeBimodHom A N (x ≫ p.hom) := by
  ext
  change (actOnUnitHom A M x ▷ A.X ≫ M.actRight) ≫ p.hom =
    actOnUnitHom A N (x ≫ p.hom) ▷ A.X ≫ N.actRight
  unfold actOnUnitHom
  rw [Category.assoc, p.right_act_hom, ← comp_whiskerRight_assoc, Category.assoc, Category.assoc,
    p.left_act_hom, whiskerLeft_comp, Category.assoc]

/-- A morphism `φ : A ⟶ N` that commutes with the left actions is `a ↦ a · φ 1`. -/
theorem actOnUnitHom_one_comp (A : Mon C) (N : Bimod A A) (φ : A.X ⟶ N.X)
    (hL : μ[A.X] ≫ φ = A.X ◁ φ ≫ N.actLeft) : actOnUnitHom A N (η[A.X] ≫ φ) = φ := by
  unfold actOnUnitHom
  rw [whiskerLeft_comp, Category.assoc, ← hL, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]

/-- The morphism `a ⊗ b ↦ (a · f 1) · b` given by the value at the unit of a morphism of
bimodules `f` out of `A` is the multiplication followed by `f`. -/
theorem freeBimodHom_one_comp (A : Mon C) {N : Bimod A A} (f : Bimod.regular A ⟶ N) :
    freeBimodHom A N (η[A.X] ≫ f.hom) = mulBimodHom A ≫ f := by
  ext
  have h1 : actOnUnitHom A N (η[A.X] ≫ f.hom) = f.hom :=
    actOnUnitHom_one_comp A N f.hom f.left_act_hom
  have h2 : μ[A.X] ≫ f.hom = f.hom ▷ A.X ≫ N.actRight := f.right_act_hom
  exact (congrArg (fun t => t ▷ A.X ≫ N.actRight) h1).trans h2.symm

/-- If the unit object is projective, a separable algebra object `A` is projective as a
bimodule over itself relative to the morphisms of bimodules that are epimorphisms of the
ambient category: every morphism of bimodules from `A` lifts along them. -/
theorem exists_lift_of_isSeparableAlgebra (A : Mon C) (h : IsSeparableAlgebra A.X)
    [Projective (𝟙_ C)] {M N : Bimod A A} (p : M ⟶ N) [Epi p.hom] (f : Bimod.regular A ⟶ N) :
    ∃ g : Bimod.regular A ⟶ M, g ≫ p = f := by
  obtain ⟨s, hs⟩ := (isSeparableAlgebra_iff_exists_bimod_section A).mp h
  refine ⟨s ≫ freeBimodHom A M (Projective.factorThru (η[A.X] ≫ f.hom) p.hom), ?_⟩
  rw [Category.assoc, freeBimodHom_comp, Projective.factorThru_comp, freeBimodHom_one_comp,
    ← Category.assoc, hs, Category.id_comp]

/-- If the unit object is projective and the functor forgetting the actions preserves
epimorphisms, a separable algebra object is projective as a bimodule over itself. -/
theorem projective_regular_of_isSeparableAlgebra (A : Mon C) (h : IsSeparableAlgebra A.X)
    [Projective (𝟙_ C)] [(Bimod.forget (A := A) (B := A)).PreservesEpimorphisms] :
    Projective (Bimod.regular A) where
  factors {M N} f p hp := by
    have : Epi p.hom := (Bimod.forget (A := A) (B := A)).map_epi p
    exact exists_lift_of_isSeparableAlgebra A h p f

/-- Over a separable algebra object `A` every module object `M` is a retract of the free module
`A ⊗ M`, as a module: the action `A ⊗ M ⟶ M` has a section that commutes with the actions of
`A`. -/
theorem exists_section_smul_of_isSeparableAlgebra {A : C} [MonObj A] (h : IsSeparableAlgebra A)
    (M : C) [ModObj A M] :
    ∃ σ : M ⟶ A ⊗ M, σ ≫ γ[A, M] = 𝟙 M ∧
      γ[A, M] ≫ σ = A ◁ σ ≫ (α_ A A M).inv ≫ μ[A] ▷ M := by
  obtain ⟨s, h1, h2, h3⟩ := h
  have hL : s = (ρ_ A).inv ≫ A ◁ η[A] ≫ A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
    rw [h2, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]
  have hR : s = (λ_ A).inv ≫ η[A] ▷ A ≫ s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
    rw [h3, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]
  refine ⟨(λ_ M).inv ≫ (η[A] ≫ s) ▷ M ≫ (α_ A A M).hom ≫ A ◁ γ[A, M], ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, Category.assoc, ModObj.mul_smul_self_flip,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Category.assoc, h1, Category.comp_id,
      ModObj.one_smul_self, Iso.inv_hom_id]
  · trans s ▷ M ≫ (α_ A A M).hom ≫ A ◁ γ[A, M]
    · rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
        associator_naturality_right_assoc, ← whiskerLeft_comp, ModObj.mul_smul_self_flip]
      nth_rw 2 [hR]
      monoidal
    · rw [whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
        Category.assoc, associator_inv_naturality_right_assoc, whisker_exchange]
      nth_rw 1 [hL]
      monoidal

end General

section Module

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- For a `k`-algebra `A`, seen as an algebra object of the category of `k`-modules,
separability as an algebra object is the existence of a separability idempotent: a central
element of `A ⊗ A` that multiplies to `1`. -/
theorem isSeparableAlgebra_moduleCat_iff :
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)
    IsSeparableAlgebra (ModuleCat.of k A) ↔ Frobenius.IsSeparableAlgebra k A := by
  let _ := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)
  constructor
  · rintro ⟨s, h1, h2, h3⟩
    obtain ⟨f, rfl⟩ : ∃ f : A →ₗ[k] A ⊗[k] A, s = ModuleCat.ofHom f := ⟨s.hom, rfl⟩
    refine ⟨f 1, ?_, ?_⟩
    · intro w
      have e2 := congrArg (fun g => g.hom (w ⊗ₜ[k] (1 : A))) h2
      have e3 := congrArg (fun g => g.hom ((1 : A) ⊗ₜ[k] w)) h3
      dsimp only at e2 e3
      rw [whiskerLeft_ofHom_mul_apply, mul_comp_ofHom_apply] at e2
      rw [whiskerRight_ofHom_mul_apply, mul_comp_ofHom_apply] at e3
      rw [e2, e3, _root_.mul_one, _root_.one_mul]
    · have e1 := congrArg (fun g => g.hom (1 : A)) h1
      dsimp only at e1
      rw [ofHom_comp_mul_apply] at e1
      exact e1
  · rintro ⟨e, hc, he⟩
    refine ⟨ModuleCat.ofHom (mulLeftTmulOne e), ?_, ?_, ?_⟩
    · ext a
      rw [ofHom_comp_mul_apply, mulLeftTmulOne_apply]
      show LinearMap.mul' k A ((a ⊗ₜ[k] (1 : A)) * e) = a
      rw [mul'_tmul_one_mul, he, _root_.mul_one]
    · apply ModuleCat.MonoidalCategory.tensor_ext
      intro a b
      rw [whiskerLeft_ofHom_mul_apply, mul_comp_ofHom_apply, mulLeftTmulOne_apply,
        mulLeftTmulOne_apply, ← _root_.mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
        _root_.mul_one]
    · apply ModuleCat.MonoidalCategory.tensor_ext
      intro a b
      rw [whiskerRight_ofHom_mul_apply, mul_comp_ofHom_apply, mulLeftTmulOne_apply,
        mulLeftTmulOne_apply, _root_.mul_assoc, ← hc b, ← _root_.mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one]

/-- For a `k`-algebra `A`, seen as an algebra object of the category of `k`-modules,
separability as an algebra object is projectivity of `A` as a module over its enveloping
algebra `A ⊗ Aᵐᵒᵖ`, acting by `(a ⊗ bᵒᵖ) • x = a * x * b`: projectivity of `A` as a bimodule
over itself. -/
theorem isSeparableAlgebra_moduleCat_iff_projective [Module (A ⊗[k] Aᵐᵒᵖ) A]
    (h : ∀ a b x : A, (a ⊗ₜ[k] MulOpposite.op b : A ⊗[k] Aᵐᵒᵖ) • x = a * x * b) :
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)
    IsSeparableAlgebra (ModuleCat.of k A) ↔ Module.Projective (A ⊗[k] Aᵐᵒᵖ) A :=
  isSeparableAlgebra_moduleCat_iff.trans
    (Frobenius.CentralTensor.exists_central_iff_projective_of_smul h)

end Module

section Field

variable {K : Type u} [Field K] {B : Type u} [Ring B] [Algebra K B]

/-- An algebra over a field that is a separable algebra object of the category of vector
spaces is finite dimensional. -/
theorem finite_of_isSeparableAlgebra_moduleCat
    (h : letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of K B)
      IsSeparableAlgebra (ModuleCat.of K B)) : Module.Finite K B :=
  (isSeparableAlgebra_moduleCat_iff.mp h).finite_of_projective

/-- An algebra over a field that is a separable algebra object of the category of vector
spaces is a semisimple ring. -/
theorem isSemisimpleRing_of_isSeparableAlgebra_moduleCat
    (h : letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of K B)
      IsSeparableAlgebra (ModuleCat.of K B)) : IsSemisimpleRing B :=
  (isSeparableAlgebra_moduleCat_iff.mp h).isSemisimpleRing

/-- Over an algebraically closed field, a finite-dimensional algebra is a separable algebra
object of the category of vector spaces exactly when it is a semisimple ring. -/
theorem isSeparableAlgebra_moduleCat_iff_isSemisimpleRing [IsAlgClosed K]
    [FiniteDimensional K B] :
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of K B)
    IsSeparableAlgebra (ModuleCat.of K B) ↔ IsSemisimpleRing B :=
  isSeparableAlgebra_moduleCat_iff.trans
    Frobenius.IsSeparableAlgebra.iff_isSemisimpleRing_of_isAlgClosed

end Field

/-- The algebra of `n × n` matrices over a commutative ring `k` is a separable algebra object of
the category of `k`-modules. -/
theorem isSeparableAlgebra_matrix (k : Type u) [CommRing k] (n : ℕ) :
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj
      (AlgCat.of k (Matrix (Fin n) (Fin n) k))
    IsSeparableAlgebra (ModuleCat.of k (Matrix (Fin n) (Fin n) k)) :=
  isSeparableAlgebra_moduleCat_iff.mpr Frobenius.MatrixWitness.isSeparableAlgebra_matrix

/-- The algebra of dual numbers `k[ε]`, `ε² = 0`, over a nontrivial commutative ring `k` is not
a separable algebra object of the category of `k`-modules. -/
theorem not_isSeparableAlgebra_dualNumber (k : Type u) [CommRing k] [Nontrivial k] :
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k (DualNumber k))
    ¬ IsSeparableAlgebra (ModuleCat.of k (DualNumber k)) := fun h =>
  Frobenius.DualNumberWitness.not_isSeparableAlgebra_dualNumber
    (isSeparableAlgebra_moduleCat_iff.mp h)

end TensorCat
