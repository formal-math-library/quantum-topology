/-
Tests for the components of a graded extension as bimodule categories.
-/
import Canon.Lemmas.Links2.GradedExtension.GradedVect
import Canon.Lemmas.TensorCat.GradedExtension.Invertible
import Canon.Published2.GradedExtension.Component

/-!
# Tests for the components of a graded extension

* In the category of vector spaces graded by a finite group, the line of degree `g` lies in the
  component of degree `g` and in no other.
* The category `C` acts on a component by the tensor product, from both sides.
* The component of degree one is `C`, as a bimodule category over itself.
* The components are semisimple, and they are invertible bimodule categories.
-/

namespace Published2.GradedExtension.Sanity

open CategoryTheory MonoidalCategory TensorCat groupCohomology
open scoped MonoidalLeftAction MonoidalRightAction

/-- In the category of vector spaces graded by a finite group, the line of degree `h` lies in the
component of degree `h` only. -/
theorem exists_inclusion_eq_single_iff : ∀ {G : Type} [Group G] [Finite G] (g h : G),
    (∃ x, (inclusion (gradedVect G) g).obj x = VecG.single ℚ 1 h) ↔ g = h := by
  refine fun g h => ⟨fun ⟨x, hx⟩ => ?_, fun e => ⟨⟨VecG.single ℚ 1 h, fun _ => e.symm⟩, rfl⟩⟩
  have h1 := x.property
  change (gradedVect _).grading.component _ ((inclusion (gradedVect _) g).obj x) at h1
  rw [hx] at h1
  exact (h1 PUnit.unit).symm

section

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  (E : TensorCat.GradedExtension C G)

/-- The component of degree `g` is the full subcategory of the objects of degree `g`. -/
theorem essImage_inclusion (g : G) : (inclusion E g).Full ∧ (inclusion E g).Faithful ∧
    (inclusion E g).essImage = E.grading.component g := by
  have := E.grading.isClosedUnderIsomorphisms g
  refine ⟨inferInstanceAs (E.grading.component g).ι.Full,
    inferInstanceAs (E.grading.component g).ι.Faithful, funext fun x => propext ⟨?_, ?_⟩⟩
  · exact fun ⟨y, ⟨e⟩⟩ => (E.grading.component g).prop_of_iso e y.property
  · exact fun hx => ⟨⟨x, hx⟩, ⟨Iso.refl _⟩⟩

/-- The category `C` acts by the tensor product of the extension, from both sides. -/
theorem inclusion_action (g : G) (c : C.carrier) (x : (component E g).carrier) :
    (inclusion E g).obj (c ⊙ₗ x) = E.incl.obj c ⊗ (inclusion E g).obj x ∧
      (inclusion E g).obj (x ⊙ᵣ c) = (inclusion E g).obj x ⊗ E.incl.obj c :=
  ⟨rfl, rfl⟩

/-- The component of degree one is `C`, as a bimodule category over itself. -/
theorem exists_regular_isEquivalence :
    ∃ F : FinBimodCat.regular C ⟶ component E 1, F.toFunctor.IsEquivalence :=
  ⟨E.ιBimod, E.ι_isEquivalence⟩

/-- The components are semisimple. -/
theorem isSemisimple_component (g : G) : IsSemisimple (component E g).carrier :=
  have := E.isFusion
  have := E.isStableUnderRetracts g
  SemisimpleAbelian.isSemisimple_fullSubcategory k (E.grading.component g)

/-- The components are invertible bimodule categories. -/
theorem isInvertible_component (g : G) : (component E g).IsInvertible :=
  E.isInvertible_component g

end

end Published2.GradedExtension.Sanity
