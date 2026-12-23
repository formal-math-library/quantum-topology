/-
The monoidal product in two presentations of the Morita category of tensor categories.
-/
import Canon.BraidedDualizability.Base.Proofs.ExternalProduct
import Canon.BraidedDualizability.Base.Proofs.Product
import Canon.FusionFieldTheory.Framed.Proofs.Converse.ProductClass
import Canon.PrTensor.Presentation.Proofs.Unique.Composition

/-!
# The monoidal product in two presentations of `Tens`

The homotopy category of a presentation of `Tens` has the monoidal product of its diagram of
homotopy categories. A functor between the homotopy categories of two presentations that carries
each label to the same label carries the one product to the other.

## Main results

* `RefinedNotions.TensCells.nonempty_tensorFunctor_comp_iso`
-/

universe v v' u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open BraidedDualizability FusionFieldTheory TensorCat

namespace RefinedNotions.TensCells

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
  {A' : SegalGamma ⥤ NUpleSimplicialSpace.{v'} 3} (P : TensPresentation k A)
  (P' : TensPresentation k A')

/-- In the homotopy category every object is isomorphic to a labelled one. -/
theorem exists_iso_objLabel (p : hoCat (A.obj (1 : ℕ))) :
    ∃ C, Nonempty (hoCat.mk (P.obj C) ≅ p) := by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨C, hC⟩ := P.obj_essSurj x
  exact ⟨C, hoCat.nonempty_iso_of_isEquivalentObj hC⟩

/-- In the homotopy category every morphism between labelled objects is labelled. -/
theorem exists_homMk_one_eq {C D : TensCat k}
    (f : (hoCat.mk (P.obj C) : hoCat (A.obj (1 : ℕ))) ⟶ hoCat.mk (P.obj D)) :
    ∃ M, hoCat.homMk (P.one M) = f := by
  obtain ⟨y, rfl⟩ := hoCat.exists_homMk_eq
    (isCompleteSegalSpace_zeroSlice (P.monoidal.2 (1 : ℕ))).1 f
  obtain ⟨M, hM⟩ := P.one_essSurj y
  exact ⟨M, hoCat.homMk_eq_of_isEquivalentObj hM⟩

/-- **The monoidal product in two presentations**: a functor that carries the objects and
1-morphisms labelled by tensor categories and bimodule categories to those with the same label
carries products to products. -/
theorem nonempty_tensorFunctor_comp_iso {E : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (A'.obj (1 : ℕ))}
    (φ : ∀ C, E.obj (hoCat.mk (P.obj C)) ≅ hoCat.mk (P'.obj C))
    (h : ∀ {C D} (M : BimodCatB C D), E.map (hoCat.homMk (P.one M)) ≫ (φ D).hom =
      (φ C).hom ≫ hoCat.homMk (P'.one M)) :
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
    obtain ⟨C, ⟨i⟩⟩ := exists_iso_objLabel P p
    obtain ⟨D, ⟨j⟩⟩ := exists_iso_objLabel P q
    obtain ⟨E, ⟨T⟩⟩ := exists_tensProduct C D
    exact ⟨⟨(C, D, E), T⟩, ⟨i.prod j⟩⟩
  · rintro ⟨⟨C, D, E⟩, T⟩ ⟨⟨C', D', E'⟩, T'⟩ ⟨f, g⟩
    obtain ⟨M, rfl⟩ := exists_homMk_one_eq P f
    obtain ⟨N, rfl⟩ := exists_homMk_one_eq P g
    obtain ⟨Q, ⟨e⟩⟩ := exists_externalProduct (M := M) (N := N) (TA := T) (TB := T')
    exact ⟨⟨(M, N, Q), e⟩, rfl⟩

end RefinedNotions.TensCells
