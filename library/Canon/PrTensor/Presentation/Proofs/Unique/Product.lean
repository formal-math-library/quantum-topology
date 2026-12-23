/-
The monoidal product in two presentations of one Morita category.
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure.ExistenceProducts
import Canon.FusionFieldTheory.Framed.Proofs.Converse.ProductClass
import Canon.PrTensor.Presentation.Proofs.Unique.Composition

/-!
# The monoidal product in two presentations

The homotopy category of a presentation of a sub-4-category of `BrTens` has the monoidal product
of its diagram of homotopy categories. A functor between the homotopy categories of two
presentations that carries each label to the same label carries the one product to the other.

## Main results

* `RefinedNotions.BrTensCells.nonempty_tensorFunctor_comp_iso`
-/

universe v v' u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open BraidedDualizability FusionFieldTheory TensorCat

namespace RefinedNotions.BrTensCells

variable {k : Type u} [Field k] {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {A' : SegalGamma ⥤ NUpleSimplicialSpace.{v'} 4} (P : BrTensPresentation S A)
  (P' : BrTensPresentation S A')

/-- In the homotopy category every object is isomorphic to a labelled one. -/
theorem exists_iso_objLabel (p : hoCat (A.obj (1 : ℕ))) :
    ∃ X, Nonempty (hoCat.mk (P.obj X) ≅ p) := by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨X, hX⟩ := P.obj_essSurj x
  exact ⟨X, hoCat.nonempty_iso_of_isEquivalentObj hX⟩

/-- In the homotopy category every morphism between labelled objects is labelled. -/
theorem exists_homMk_one_eq {X Y : S.Obj}
    (f : (hoCat.mk (P.obj X) : hoCat (A.obj (1 : ℕ))) ⟶ hoCat.mk (P.obj Y)) :
    ∃ C, hoCat.homMk (P.one C) = f := by
  obtain ⟨y, rfl⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice P.complete).1 f
  obtain ⟨C, hC⟩ := P.one_essSurj y
  exact ⟨C, hoCat.homMk_eq_of_isEquivalentObj hC⟩

/-- **The monoidal product in two presentations**: a functor that carries the objects and
1-morphisms labelled by the cells of `S` to those with the same label carries products to
products. -/
theorem nonempty_tensorFunctor_comp_iso {E : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (A'.obj (1 : ℕ))}
    (φ : ∀ X, E.obj (hoCat.mk (P.obj X)) ≅ hoCat.mk (P'.obj X))
    (h : ∀ {X Y} (C : S.One X Y), E.map (hoCat.homMk (P.one C)) ≫ (φ Y).hom =
      (φ X).hom ≫ hoCat.homMk (P'.one C)) :
    Nonempty ((segalDiagram_hoDiagram P.monoidal).tensorFunctor ⋙ E ≅
      E.prod E ⋙ (segalDiagram_hoDiagram P'.monoidal).tensorFunctor) := by
  have hf : foldMorphism = gammaFold := SegalGamma.hom_ext (by decide)
  obtain ⟨c, hc⟩ := exists_foldIso_of_isSymmetricProduct (segalDiagram_hoDiagram P.monoidal) hf
    P.matchesProduct.1.2
  obtain ⟨c', hc'⟩ := exists_foldIso_of_isSymmetricProduct (segalDiagram_hoDiagram P'.monoidal) hf
    P'.matchesProduct.1.2
  refine nonempty_comp_iso c (fun s => (hc s).symm) c' (fun s => (hc' s).symm)
    (fun τ => φ τ.1.1) (fun τ => φ τ.1.2.1) (fun τ => φ τ.1.2.2) (fun s => h s.1.1)
    (fun s => h s.1.2.1) (fun s => h s.1.2.2) ?_ ?_
  · rintro ⟨p, q⟩
    obtain ⟨X, ⟨i⟩⟩ := exists_iso_objLabel P p
    obtain ⟨Y, ⟨j⟩⟩ := exists_iso_objLabel P q
    obtain ⟨Z, hZ, ⟨T⟩⟩ := Closure.exists_obj_product S X.1 Y.1 X.2 Y.2
    exact ⟨⟨(X, Y, ⟨Z, hZ⟩), T⟩, ⟨i.prod j⟩⟩
  · rintro ⟨⟨X, Y, Z⟩, T⟩ ⟨⟨X', Y', Z'⟩, T'⟩ ⟨f, g⟩
    obtain ⟨C, rfl⟩ := exists_homMk_one_eq P f
    obtain ⟨D, rfl⟩ := exists_homMk_one_eq P g
    obtain ⟨E, hE, ⟨e⟩⟩ := Closure.exists_one_product S T T' C.1 D.1 C.2 D.2
    exact ⟨⟨(C, D, ⟨E, hE⟩), e⟩, rfl⟩

end RefinedNotions.BrTensCells
