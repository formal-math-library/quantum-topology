/-
Tests for sum diagrams in a symmetric monoidal category.
-/
import Canon.AlgebraicTopology.Spectrum.GammaSpace
import Canon.Lemmas.CategoryTheory.Monoidal.OneObject
import Canon.Lemmas.Links3.HigherCategory.OrderedSums
import Canon.Published3.HigherCategory.SumDiagram

/-!
# Tests for sum diagrams in a symmetric monoidal category

* The maps between two sum diagrams are the families of maps between their objects at the sets with
  one element, and every family of objects is the one of a sum diagram, up to isomorphism.
* A sum diagram of natural numbers with the values `2` and `3` has the value `5` at the union, and
  none has the value `6`.
* In a category with one object any two sum diagrams are isomorphic, also when the object has
  several automorphisms.
-/

namespace Published3.SumDiagramSanity

universe v u

open CategoryTheory MonoidalCategory FinBasedSet SumDiagrams

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {A : FinitePointed}

/-- Property: a map of sum diagrams is determined by its values at the sets with one element, and
these can be chosen freely. -/
theorem bijective_app_single (X Y : SumDiagram C A) : Function.Bijective
    fun (f : X ⟶ Y) (a : {a // a ≠ A.obj.point}) => f.app (single a.1 a.2) :=
  ⟨fun _ _ h => SumDiagrams.hom_ext fun a ha => congrFun h ⟨a, ha⟩,
    fun g => (exists_hom fun a ha => g ⟨a, ha⟩).imp fun _ hf => funext fun a => hf a.1 a.2⟩

/-- Property: every family of objects is the one of a sum diagram, up to isomorphism. -/
theorem exists_sumDiagram (x : A.obj.X → C) :
    ∃ X : SumDiagram C A, ∀ a ha, Nonempty (X.obj (single a ha) ≅ x a) :=
  exists_iso x

end General

/-! ### A category with one object -/

open FreeEndUnitExample

/-- Value: any two sum diagrams over a set with four elements are isomorphic in the category with
one object that has the signs as its automorphisms. -/
theorem nonempty_iso_sign (X Y : SumDiagram (BM ℤˣ) (plus 3)) : Nonempty (X ≅ Y) :=
  let F := Functor.pi' fun a : {a // a ≠ (plus 3).obj.point} => value (BM ℤˣ) (plus 3) a.1 a.2
  have : F.IsEquivalence := isEquivalence_pi'_value _ _ (Equiv.refl _)
  ⟨F.preimageIso (Pi.isoMk fun _ => BM.oneIso _ _)⟩

/-- Value: over the set with only the base point there is only one map. -/
theorem subsingleton_hom_sign (X Y : SumDiagram (BM ℤˣ) (plus 0)) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => SumDiagrams.hom_ext fun a ha =>
    absurd (Subsingleton.elim (α := Option (Fin 0)) a none) ha⟩

/-- Value: this is so as well when the object has an endomorphism that is idempotent. -/
theorem subsingleton_hom_idempotent (X Y : SumDiagram (BM ℕ) (plus 0)) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => SumDiagrams.hom_ext fun a ha =>
    absurd (Subsingleton.elim (α := Option (Fin 0)) a none) ha⟩

/-- Value: over a set with three elements a map is determined by two signs. -/
theorem hom_ext_sign (X Y : SumDiagram (BM ℤˣ) (plus 2)) (f g : X ⟶ Y)
    (h : ∀ i : Fin 2, f.app ⟨{some i}, by simp⟩ = g.app ⟨{some i}, by simp⟩) : f = g :=
  SumDiagrams.hom_ext fun (a : Option (Fin 2)) ha => by
    obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 ha
    exact h i

/-! ### The natural numbers -/

section Natural

attribute [local instance] OrderedSums.monoidal OrderedSums.symmetric

/-- Value: the object at a union is the sum. -/
theorem obj_union_nat {A : FinitePointed} (X : SumDiagram ℕ A) {S T R : UnbasedSet A}
    (h : Disjoint S.1 T.1) (hR : S.1 ∪ T.1 = R.1) : X.obj R = X.obj S + X.obj T :=
  le_antisymm (leOfHom (X.sum h hR).inv) (leOfHom (X.sum h hR).hom)

/-- Example: there is a sum diagram with the values `2` and `3`; its value at the union is `5`. -/
theorem exists_sumDiagram_nat : ∃ X : SumDiagram ℕ (plus 2),
    X.obj (single (some 0) (Option.some_ne_none 0)) = 2 ∧
      X.obj (single (some 1) (Option.some_ne_none 1)) = 3 ∧
        X.obj ⟨{some 0, some 1}, by simp⟩ = 5 := by
  let X : SumDiagram ℕ (plus 2) := OrderedSums.sums rfl (fun _ _ => rfl)
    fun a => Option.casesOn a 0 ![2, 3]
  have h₀ : X.obj (single (some 0) (Option.some_ne_none 0)) = 2 := OrderedSums.sums_single ..
  have h₁ : X.obj (single (some 1) (Option.some_ne_none 1)) = 3 := OrderedSums.sums_single ..
  refine ⟨X, h₀, h₁, (obj_union_nat X (S := single (some 0) (Option.some_ne_none 0))
    (T := single (some 1) (Option.some_ne_none 1)) (by simp [single]) rfl).trans ?_⟩
  rw [h₀, h₁]

end Natural

end Published3.SumDiagramSanity
