/-
Tests for sum diagrams and the Γ-space of a symmetric monoidal category.
-/
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.Links2.GammaCategory.UnderlyingSum
import Canon.Published2.GammaSpace.SumDiagram
import Canon.Published3.HigherCat.GammaCategory.Sanity
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for sum diagrams

* There are sum diagrams with any objects at the elements, and a morphism is the same as a family of
  morphisms of these objects.  Over `⟨0⟩` there is one sum diagram.
* The Γ-category of sum diagrams is special, and its symmetric monoidal category at `⟨1⟩` is the
  category itself.
* The Γ-space is special, and its simplicial set at `⟨1⟩` is the nerve of the category.
* Example: in a sum diagram of sets the number of elements at a union is the product.
* Non-example: no sum diagram of sets over `⟨2⟩` has two elements at each of the two elements and at
  the set of both.
-/

namespace Published2.SumDiagramSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HigherCat SumDiagram

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {m : ℕ}

/-- There is a sum diagram with given objects at the elements. -/
theorem exists_sumDiagram (c : Fin m → C) :
    ∃ X : SumDiagram C m, ∀ (i : Fin m) (S : Index m), S.1 = {i.succ} →
      Nonempty (X.obj S ≅ c i) := by
  obtain ⟨X, hX⟩ := exists_obj c
  exact ⟨X, fun i S hS => elements_singleton hS ▸ hX i⟩

/-- A morphism of sum diagrams is the same as a family of morphisms over `⟨1⟩`, one for each
element. -/
theorem bijective_hom (X Y : SumDiagram C m) : Function.Bijective
    fun (f : X ⟶ Y) (i : Fin m) => (push (SegalGamma.segalMorphism m i)).map f := by
  have := segalDiagram_gammaCategory C m
  exact (Functor.FullyFaithful.ofFullyFaithful (gammaSegal (gammaCategory C) m)).map_bijective X Y

/-- Over the set with the base point alone there is one sum diagram. -/
theorem existsUnique_zero : ∃! _ : SumDiagram C 0, True :=
  ⟨unit C 0, trivial, fun X _ => eq_unit_of_zero X⟩

/-- The Γ-category of a symmetric monoidal category is special. -/
theorem isSpecial_gammaCategory : Published3.GammaCategory.IsSpecial (gammaCategory C) :=
  segalDiagram_gammaCategory C

/-- The symmetric monoidal category that the Γ-category carries at `⟨1⟩` is the given one, with its
tensor product and its symmetry: taking the object at `1` is an isomorphism of categories. -/
theorem exists_isIso_braided :
    letI := (segalDiagram_gammaCategory C).monoidalCategory
    letI := (segalDiagram_gammaCategory C).symmetricCategory
    ∃ F : gammaLevel (gammaCategory C) 1 ⥤ C, F.IsIso ∧ Nonempty F.Braided ∧
      ∀ (X : SumDiagram C 1) (S : Index 1), S.1 = {1} → F.obj X = X.obj S :=
  ⟨underlying C, inferInstance, nonempty_braided_underlying C, fun X _ hS =>
    congrArg X.obj (elements_singleton (i := 0) hS)⟩

/-- The simplicial set of the Γ-space at `⟨1⟩` is the nerve of the category: its simplices are the
chains of morphisms. -/
theorem nonempty_iso_nerve : Nonempty ((gammaSpace C).obj (1 : ℕ) ≅ nerve C) :=
  ⟨nerveOneIso C⟩

/-- Two functors out of a category that are together an equivalence to the product of their targets
give a weak equivalence of nerves. -/
theorem isWeakEquivalence_lift_nerveMap {C D E : Type u} [Category.{v} C] [Category.{v} D]
    [Category.{v} E] (F : C ⥤ D) (G : C ⥤ E) (h : (F.prod' G).IsEquivalence) :
    IsWeakEquivalence (lift (nerveMap F) (nerveMap G)) := by
  let p := lift (nerveMap (CategoryTheory.Prod.fst D E)) (nerveMap (CategoryTheory.Prod.snd D E))
  have : IsIso p := ⟨{ app n := ↾fun p => Functor.prod' p.1 p.2 }, rfl, rfl⟩
  exact (isWeakEquivalence_nerveMap_of_isEquivalence (F.prod' G)).comp
    (isWeakEquivalence_of_isIso p)

variable (C) in
/-- The nerve of the sum diagrams over `⟨0⟩` is a point. -/
theorem isWeakEquivalence_toUnit_zero : IsWeakEquivalence (toUnit (nerve (SumDiagram C 0))) := by
  have h (n : SimplexCategoryᵒᵖ) : Subsingleton ((nerve (SumDiagram C 0)).obj n) :=
    ⟨fun (F G : ComposableArrows (SumDiagram C 0) n.unop.len) =>
      CategoryTheory.Functor.ext (fun i => (eq_unit_of_zero _).trans (eq_unit_of_zero _).symm)
        fun _ _ _ => hom_ext_elements fun i => i.elim0⟩
  have : IsIso (toUnit (nerve (SumDiagram C 0))) :=
    ⟨{ app n := ↾fun _ => (Functor.const _).obj (.unit C 0) }, by
      ext n x
      exact Subsingleton.elim _ _, toUnit_unique _ _⟩
  exact isWeakEquivalence_of_isIso _

/-- The Γ-space of a symmetric monoidal category is special. -/
theorem isSpecialGamma_gammaSpace : IsSpecialGamma (gammaSpace C) := by
  obtain ⟨h, -⟩ := (Published3.GammaCategorySanity.isSpecial_iff_wedge _).1
    (segalDiagram_gammaCategory C)
  exact ⟨fun k l => isWeakEquivalence_lift_nerveMap _ _ (h k l), isWeakEquivalence_toUnit_zero C⟩

/-- In a sum diagram of sets the number of elements at a union of disjoint sets is the product of
the numbers at the two sets. -/
theorem card_obj (X : SumDiagram (Type u) m) {S T U : Index m} (h : S.IsSum T U) :
    Nat.card (X.obj U) = Nat.card (X.obj S) * Nat.card (X.obj T) :=
  (Nat.card_congr (X.sum h).toEquiv).symm.trans (Nat.card_prod _ _)

/-- Non-example: no sum diagram of sets over `⟨2⟩` has two elements at every set that is not
empty. -/
theorem not_exists_card_two :
    ¬ ∃ X : SumDiagram (Type u) 2, ∀ S : Index 2, S ≠ .empty → Nat.card (X.obj S) = 2 := by
  rintro ⟨X, hX⟩
  have hne {i : Finset (Fin 2)} (hi : i ≠ ∅) : elements i ≠ .empty := fun h =>
    hi (elements_injective (h.trans elements_empty.symm))
  have h : Disjoint (elements {(0 : Fin 2)}).1 (elements {1}).1 := disjoint_elements.2 (by decide)
  have e := card_obj X (Index.isSum_union h)
  rw [← elements_union, hX _ (hne (by decide)), hX _ (hne (by decide)), hX _ (hne (by decide))] at e
  omega

end Published2.SumDiagramSanity
