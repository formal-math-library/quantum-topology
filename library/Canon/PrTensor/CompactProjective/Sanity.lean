/-
Tests for compact projective objects and categories with enough compact projectives.
-/
import Canon.PrTensor.CompactProjective
import Canon.CategoryTheory.Linear.CompactProjective
import Canon.Lemmas.PrTensor.Basic
import Canon.Lemmas.PrTensor.CompactProjectiveAbelian
import Canon.Lemmas.PrTensor.CommAlgebra
import Canon.Lemmas.PrTensor.CompactProjective
import Canon.Lemmas.PrTensor.DayRepresentable
import Canon.Lemmas.PrTensor.RightExact
import Canon.Lemmas.PrTensor.TorsionModule
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Linear.FunctorCategory

namespace PrTensor

open CategoryTheory CategoryTheory.Limits Opposite

universe u

section Vect

variable (k : Type u) [Field k]

/-- In the category of vector spaces the compact projective objects are exactly the
finite-dimensional spaces. -/
theorem isCompactProjective_moduleCat_iff (V : ModuleCat.{u} k) :
    IsCompactProjective k V ↔ Module.Finite k V :=
  ⟨PrTensorLemmas.finite_of_preservesColimits_linearCoyoneda k V,
    fun _ => PrTensorLemmas.preservesColimits_linearCoyoneda_of_finite k V⟩

/-- The ground field is a compact projective vector space. -/
theorem isCompactProjective_moduleCat_unit : IsCompactProjective k (ModuleCat.of k k) :=
  PrTensorLemmas.preservesColimits_linearCoyoneda_of_finite k (ModuleCat.of k k)

/-- The space of finitely supported sequences is not compact projective. -/
theorem not_isCompactProjective_moduleCat_finsupp :
    ¬ IsCompactProjective k (ModuleCat.of k (ℕ →₀ k)) := fun h =>
  PrTensorLemmas.not_finite_finsupp_nat k
    (PrTensorLemmas.finite_of_preservesColimits_linearCoyoneda k (ModuleCat.of k (ℕ →₀ k)) h)

/-- The category of vector spaces has enough compact projectives: the ground field alone
generates it under small colimits. -/
theorem hasEnoughCompactProjectives_moduleCat :
    HasEnoughCompactProjectives k (ModuleCat.{u} k) :=
  ⟨inferInstance, PUnit.{u + 1}, fun _ => ModuleCat.of k k,
    fun _ => PrTensorLemmas.preservesColimits_linearCoyoneda_of_finite k (ModuleCat.of k k),
    PrTensorLemmas.colimitsClosure_ofObj_unit_eq_top k⟩

end Vect

section General

variable (k : Type u) [Field k] {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]

/-- The notion is the compact projectivity of linear categories over any commutative ring, at a
field. -/
theorem isCompactProjective_iff_linear (c : C) :
    IsCompactProjective k c ↔ CategoryTheory.Linear.IsCompactProjective k c :=
  Iff.rfl

/-- A compact projective object is compact, that is finitely presentable. -/
theorem isFinitelyPresentable_of_isCompactProjective (c : C) (h : IsCompactProjective k c) :
    IsFinitelyPresentable.{u} c :=
  PrTensorLemmas.isFinitelyPresentable_of_preservesColimits_linearCoyoneda k c h

/-- A compact projective object is projective. -/
theorem projective_of_isCompactProjective (c : C) (h : IsCompactProjective k c) :
    Projective c :=
  PrTensorLemmas.projective_of_preservesColimits_linearCoyoneda k c h

/-- A category with enough compact projectives is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_of_hasEnoughCompactProjectives
    (h : HasEnoughCompactProjectives k C) : IsLocallyFinitelyPresentable.{u} C := by
  obtain ⟨hcolim, ι, G, hG, hclosure⟩ := h
  exact PrTensorLemmas.isLocallyFinitelyPresentable_of_colimitsClosure_eq_top k G hG hclosure

/-- In a category with enough compact projectives in which every compact projective object
is a zero object, every object is a zero object. -/
theorem isZero_of_hasEnoughCompactProjectives (h : HasEnoughCompactProjectives k C)
    (h0 : ∀ c : C, IsCompactProjective k c → IsZero c) (c : C) : IsZero c := by
  obtain ⟨-, ι, G, hG, hclosure⟩ := h
  exact PrTensorLemmas.isZero_of_colimitsClosure_ofObj G (fun i => h0 _ (hG i)) c
    (by rw [hclosure]; trivial)

/-- A category with enough compact projectives is abelian, for its own addition of morphisms. -/
theorem exists_abelian_of_hasEnoughCompactProjectives (h : HasEnoughCompactProjectives k C) :
    ∃ hC : Abelian C, hC.toPreadditive = ‹Preadditive C› := by
  obtain ⟨hcolim, ι, G, hG, hclosure⟩ := h
  exact ⟨PrTensorLemmas.CompactGenerators.abelian (k := k) (G := G) ⟨hG, hclosure⟩, rfl⟩

end General

section RightExact

variable (k : Type u) [Field k] {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]

/-- Remark 2.5. In a cocomplete linear category an object is compact projective exactly when it
is compact and its linear Hom functor is right exact, that is preserves finite colimits. -/
theorem isCompactProjective_iff_isFinitelyPresentable_and_preservesFiniteColimits
    [HasColimitsOfSize.{u, u} C] (c : C) :
    IsCompactProjective k c ↔ IsFinitelyPresentable.{u} c ∧
      PreservesFiniteColimits ((linearCoyoneda k C).obj (op c)) :=
  ⟨fun h => ⟨PrTensorLemmas.isFinitelyPresentable_of_preservesColimits_linearCoyoneda k c h,
      h.preservesFiniteColimits⟩,
    fun h => PrTensorLemmas.preservesColimits_linearCoyoneda_of_preservesFiniteColimits
      k c h.1 h.2⟩

end RightExact

section Abelian

variable (k : Type u) [Field k] {C : Type (u + 1)} [Category.{u} C] [Abelian C] [Linear k C]

/-- Remark 2.5, with projectivity as the lifting property. In a cocomplete abelian linear
category an object is compact projective exactly when it is compact and projective: every
morphism out of it factors through every epimorphism onto the target. -/
theorem isCompactProjective_iff_isFinitelyPresentable_and_projective
    [HasColimitsOfSize.{u, u} C] (c : C) :
    IsCompactProjective k c ↔ IsFinitelyPresentable.{u} c ∧ Projective c :=
  ⟨fun h => ⟨PrTensorLemmas.isFinitelyPresentable_of_preservesColimits_linearCoyoneda k c h,
      PrTensorLemmas.projective_of_preservesColimits_linearCoyoneda k c h⟩,
    fun h => by
      have := h.2
      exact PrTensorLemmas.preservesColimits_linearCoyoneda_of_preservesFiniteColimits k c h.1
        (PrTensorLemmas.preservesFiniteColimits_linearCoyoneda_of_projective k c)⟩

end Abelian

section CommAlgebra

open Polynomial

variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]

/-- The category of modules over a commutative `k`-algebra has enough compact projectives:
the algebra itself generates it under small colimits. -/
theorem hasEnoughCompactProjectives_moduleCat_algebra :
    HasEnoughCompactProjectives k (ModuleCat.{u} R) :=
  ⟨inferInstance, PUnit.{u + 1}, fun _ => ModuleCat.of R R,
    fun _ => PrTensorLemmas.preservesColimits_linearCoyoneda_regular k R,
    PrTensorLemmas.colimitsClosure_ofObj_regular_eq_top R⟩

/-- A compact object need not be compact projective: over the polynomial ring `k[X]` the
module `k[X] ⧸ (X)` is finitely presentable and not compact projective. -/
theorem isFinitelyPresentable_and_not_isCompactProjective_polynomial_quotient :
    IsFinitelyPresentable.{u} (ModuleCat.of k[X] (k[X] ⧸ Ideal.span {(X : k[X])})) ∧
      ¬ IsCompactProjective k (ModuleCat.of k[X] (k[X] ⧸ Ideal.span {(X : k[X])})) :=
  ⟨PrTensorLemmas.isFinitelyPresentable_quotient_span_singleton _,
    PrTensorLemmas.not_preservesColimits_linearCoyoneda_quotient_span_singleton k _
      (mem_nonZeroDivisors_of_ne_zero X_ne_zero) not_isUnit_X⟩

end CommAlgebra

section Diagrams

variable (k : Type u) [Field k] (J : Type u) [SmallCategory J]

/-- The morphisms from the free diagram on the ground field at the place `j` to a diagram of vector
spaces are the vectors of its value at `j`. -/
noncomputable def freeLineEquiv (j : J) (X : J ⥤ ModuleCat.{u} k) :
    ((evaluationLeftAdjoint (ModuleCat.{u} k) j).obj (ModuleCat.of k k) ⟶ X) ≃ₗ[k] X.obj j where
  toFun f := ((evaluationAdjunctionRight (ModuleCat.{u} k) j).homEquiv _ X f).hom (1 : k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ((evaluationAdjunctionRight (ModuleCat.{u} k) j).homEquiv _ X).symm
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ v))
  left_inv f := (Equiv.symm_apply_eq _).2 (ModuleCat.hom_ext (LinearMap.ext_ring (by simp)))
  right_inv v := by simp

/-- Diagrams of vector spaces of a small shape have enough compact projectives: the free diagrams on
the ground field, one for each place of the shape, generate them. -/
theorem hasEnoughCompactProjectives_functor_moduleCat :
    HasEnoughCompactProjectives k (J ⥤ ModuleCat.{u} k) := by
  refine ⟨inferInstance, J,
    fun j => (evaluationLeftAdjoint (ModuleCat.{u} k) j).obj (ModuleCat.of k k), fun j => ?_,
    PrTensorLemmas.colimitsClosure_eq_top_of_epi_sigma _ fun X => ⟨Σ j, X.obj j, Sigma.fst,
      Sigma.desc fun s => (freeLineEquiv k J s.1 X).symm s.2, ⟨fun {Y} a b hab => ?_⟩⟩⟩
  · let e : (linearCoyoneda k (J ⥤ ModuleCat.{u} k)).obj
        (op ((evaluationLeftAdjoint (ModuleCat.{u} k) j).obj (ModuleCat.of k k))) ≅
          (evaluation J (ModuleCat.{u} k)).obj j :=
      NatIso.ofComponents fun X => (freeLineEquiv k J j X).toModuleIso
    exact preservesColimits_of_natIso e.symm
  · ext j v
    have h := congrArg (freeLineEquiv k J j Y) (Sigma.ι (fun s : Σ j, X.obj j =>
      (evaluationLeftAdjoint (ModuleCat.{u} k) s.1).obj (ModuleCat.of k k)) ⟨j, v⟩ ≫= hab)
    simp only [Sigma.ι_desc_assoc] at h
    have key : ∀ φ : X ⟶ Y, freeLineEquiv k J j Y ((freeLineEquiv k J j X).symm v ≫ φ) =
        (φ.app j).hom v := fun φ =>
      congrArg (φ.app j).hom ((freeLineEquiv k J j X).apply_symm_apply v)
    rwa [key, key] at h

end Diagrams

section LocallyNilpotent

open Polynomial

variable (k : Type u) [Field k]

/-- The modules over the polynomial ring `k[X]` on which `X` acts locally nilpotently, a full
subcategory of the category of all modules, form a category with all small colimits. -/
theorem hasColimits_fullSubcategory_locallyNilpotent :
    HasColimitsOfSize.{u, u} (ObjectProperty.FullSubcategory
      fun M : ModuleCat.{u} k[X] => ∀ m : M, ∃ n : ℕ, (X : k[X]) ^ n • m = 0) :=
  inferInstanceAs (HasColimitsOfSize.{u, u}
    (PrTensorLemmas.powerTorsion (X : k[X])).FullSubcategory)

/-- In the category of modules over `k[X]` on which `X` acts locally nilpotently, every
compact projective object is a zero object. -/
theorem isZero_of_isCompactProjective_locallyNilpotent
    (M : ObjectProperty.FullSubcategory
      fun M : ModuleCat.{u} k[X] => ∀ m : M, ∃ n : ℕ, (X : k[X]) ^ n • m = 0)
    (h : IsCompactProjective k M) : IsZero M := by
  have : Projective M := PrTensorLemmas.projective_of_preservesColimits_linearCoyoneda k M h
  exact PrTensorLemmas.isZero_of_projective_powerTorsion
    (mem_nonZeroDivisors_of_ne_zero X_ne_zero) M

/-- The category of modules over `k[X]` on which `X` acts locally nilpotently does not have
enough compact projectives, although it has all small colimits. -/
theorem not_hasEnoughCompactProjectives_locallyNilpotent :
    ¬ HasEnoughCompactProjectives k (ObjectProperty.FullSubcategory
      fun M : ModuleCat.{u} k[X] => ∀ m : M, ∃ n : ℕ, (X : k[X]) ^ n • m = 0) := by
  rintro ⟨-, ι, G, hG, hclosure⟩
  exact PrTensorLemmas.colimitsClosure_ne_top_powerTorsion k
    (mem_nonZeroDivisors_of_ne_zero X_ne_zero) not_isUnit_X G hG hclosure

/-- The category of modules over `k[X]` on which `X` acts locally nilpotently is generated
under small colimits by a small family of compact objects, the modules `k[X] ⧸ (X ^ n)`. -/
theorem exists_isFinitelyPresentable_colimitsClosure_eq_top_locallyNilpotent :
    ∃ (ι : Type u) (G : ι → ObjectProperty.FullSubcategory
        fun M : ModuleCat.{u} k[X] => ∀ m : M, ∃ n : ℕ, (X : k[X]) ^ n • m = 0),
      (∀ i, IsFinitelyPresentable.{u} (G i)) ∧
        (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤ :=
  PrTensorLemmas.exists_isFinitelyPresentable_colimitsClosure_eq_top_powerTorsion (X : k[X])

/-- The converse of the remark that enough compact projectives imply local finite
presentability fails: the category of modules over `k[X]` on which `X` acts locally
nilpotently is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_locallyNilpotent :
    IsLocallyFinitelyPresentable.{u} (ObjectProperty.FullSubcategory
      fun M : ModuleCat.{u} k[X] => ∀ m : M, ∃ n : ℕ, (X : k[X]) ^ n • m = 0) := by
  obtain ⟨ι, G, hG, hclosure⟩ :=
    PrTensorLemmas.exists_isFinitelyPresentable_colimitsClosure_eq_top_powerTorsion (X : k[X])
  exact
    PrTensorLemmas.isLocallyFinitelyPresentable_of_isFinitelyPresentable_of_colimitsClosure_eq_top
      G hG hclosure

end LocallyNilpotent

section Generation

variable (k : Type u) [Field k] {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]

/-- A category with enough compact projectives is generated under small colimits by the class of
all its compact projective objects. -/
theorem colimitsClosure_isCompactProjective_eq_top (h : HasEnoughCompactProjectives k C) :
    ObjectProperty.colimitsClosure (fun c : C => IsCompactProjective k c)
      (fun J : Cat.{u, u} => (J : Type u)) = ⊤ := by
  obtain ⟨-, ι, G, hG, hclosure⟩ := h
  refine top_le_iff.1 ?_
  rw [← hclosure]
  refine ObjectProperty.colimitsClosure_monotone _ ?_
  rintro _ ⟨i⟩
  exact hG i

/-- In a category with enough compact projectives the compact projective objects detect the
equality of morphisms: two morphisms `f g : c ⟶ d` with `a ≫ f = a ≫ g` for every morphism `a`
from a compact projective object to `c` are equal. -/
theorem eq_of_hasEnoughCompactProjectives (h : HasEnoughCompactProjectives k C) {c d : C}
    (f g : c ⟶ d) (hfg : ∀ p : C, IsCompactProjective k p → ∀ a : p ⟶ c, a ≫ f = a ≫ g) :
    f = g := by
  obtain ⟨-, ι, G, hG, hclosure⟩ := h
  refine (PrTensorLemmas.isStrongGenerator_of_colimitsClosure_eq_top _ hclosure).1 f g ?_
  rintro _ ⟨i⟩ a
  exact hfg _ (hG i) a

/-- In a category with enough compact projectives every object is a quotient of a small coproduct
of compact projective objects. -/
theorem exists_epi_sigma_of_hasEnoughCompactProjectives (h : HasEnoughCompactProjectives k C)
    (c : C) :
    ∃ (J : Type u) (P : J → C) (_ : HasCoproduct P) (π : ∐ P ⟶ c),
      (∀ j, IsCompactProjective k (P j)) ∧ Epi π := by
  obtain ⟨hcolim, ι, G, hG, hclosure⟩ := h
  have : HasCoproduct fun j : Σ i, (G i ⟶ c) => G j.1 := inferInstance
  refine ⟨Σ i, (G i ⟶ c), fun j => G j.1, this, Sigma.desc fun j => j.2,
    fun j => hG j.1, ⟨fun {d} a b hab => ?_⟩⟩
  refine (PrTensorLemmas.isStrongGenerator_of_colimitsClosure_eq_top _ hclosure).1 a b ?_
  rintro _ ⟨i⟩ g
  have h1 := congrArg (fun t => Sigma.ι (fun j : Σ i, (G i ⟶ c) => G j.1) ⟨i, g⟩ ≫ t) hab
  simpa only [Sigma.ι_desc_assoc] using h1

/-- Lemma 5.11 of Brochier, Jordan and Snyder: in a category with enough compact projectives
every morphism that is both a monomorphism and an epimorphism is an isomorphism. -/
theorem balanced_of_hasEnoughCompactProjectives (h : HasEnoughCompactProjectives k C) :
    Balanced C := by
  obtain ⟨-, ι, G, hG, hclosure⟩ := h
  have hsg := PrTensorLemmas.isStrongGenerator_of_colimitsClosure_eq_top _ hclosure
  rw [ObjectProperty.isStrongGenerator_iff] at hsg
  refine ⟨fun {X Y} f _ _ => hsg.2 f ?_⟩
  rintro _ ⟨i⟩ g
  have : Projective (G i) :=
    PrTensorLemmas.projective_of_preservesColimits_linearCoyoneda k _ (hG i)
  exact ⟨Projective.factorThru g f, Projective.factorThru_comp g f⟩

/-- The category of finite-dimensional vector spaces does not have enough compact projectives:
it does not have all small colimits. -/
theorem not_hasEnoughCompactProjectives_fgModuleCat :
    ¬ HasEnoughCompactProjectives k (FGModuleCat.{u} k) := fun h =>
  haveI := h.1
  PrTensorLemmas.not_hasFilteredColimits_fgModuleCat k inferInstance

end Generation

end PrTensor
