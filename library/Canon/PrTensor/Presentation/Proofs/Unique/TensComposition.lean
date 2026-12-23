/-
Composition in two presentations of the Morita category of tensor categories.
-/
import Canon.PrTensor.Presentation.Proofs.Unique.Composition

/-!
# Composition in two presentations of Tens

Two spaces may be presented as the Morita category of tensor categories. Functors between the
homotopy categories of their spaces of arrows that carry each label to the same label carry
composition to composition.

## Main results

* `RefinedNotions.TensCells.nonempty_one_comp_iso`: composition along an object.
* `RefinedNotions.TensCells.nonempty_two_comp_iso`: composition along a 1-morphism.
-/

universe v v' u

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open BraidedDualizability BraidedDualizability.Reading

namespace RefinedNotions.TensCells

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
  {A' : SegalGamma ⥤ NUpleSimplicialSpace.{v'} 3} (P : TensPresentation k A)
  (P' : TensPresentation k A')

/-- **Composition along an object in two presentations of Tens**: functors that carry the labels of
the one to those of the other carry composition to composition. -/
theorem nonempty_one_comp_iso (C D E : TensCat k)
    {E₁ : hoCat ((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)) ⥤
      hoCat ((A'.obj (1 : ℕ)).homSpace (P'.obj C) (P'.obj D))}
    {E₂ : hoCat ((A.obj (1 : ℕ)).homSpace (P.obj D) (P.obj E)) ⥤
      hoCat ((A'.obj (1 : ℕ)).homSpace (P'.obj D) (P'.obj E))}
    {E₃ : hoCat ((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj E)) ⥤
      hoCat ((A'.obj (1 : ℕ)).homSpace (P'.obj C) (P'.obj E))}
    (φ₁ : ∀ M, E₁.obj (hoCat.mk (P.one M)) ≅ hoCat.mk (P'.one M))
    (φ₂ : ∀ M, E₂.obj (hoCat.mk (P.one M)) ≅ hoCat.mk (P'.one M))
    (φ₃ : ∀ M, E₃.obj (hoCat.mk (P.one M)) ≅ hoCat.mk (P'.one M))
    (h₁ : ∀ {M N} (f : M ⟶ N), E₁.map (hoCat.homMk (P.two f)) ≫ (φ₁ N).hom =
      (φ₁ M).hom ≫ hoCat.homMk (P'.two f))
    (h₂ : ∀ {M N} (f : M ⟶ N), E₂.map (hoCat.homMk (P.two f)) ≫ (φ₂ N).hom =
      (φ₂ M).hom ≫ hoCat.homMk (P'.two f))
    (h₃ : ∀ {M N} (f : M ⟶ N), E₃.map (hoCat.homMk (P.two f)) ≫ (φ₃ N).hom =
      (φ₃ M).hom ≫ hoCat.homMk (P'.two f)) :
    Nonempty (compFunctor P.complete (P.obj C) (P.obj D) (P.obj E) ⋙ E₃ ≅
      E₁.prod E₂ ⋙ compFunctor P'.complete (P'.obj C) (P'.obj D) (P'.obj E)) := by
  obtain ⟨R⟩ := nonempty_spanReading (P.one_hcomp C D E)
  obtain ⟨R'⟩ := nonempty_spanReading (P'.one_hcomp C D E)
  refine nonempty_comp_iso (R.composeIso (compFunctorIso P.complete _ _ _))
    (R.composeIso_natural (compFunctorIso P.complete _ _ _))
    (R'.composeIso (compFunctorIso P'.complete _ _ _))
    (R'.composeIso_natural (compFunctorIso P'.complete _ _ _)) (fun τ => φ₁ τ.1.1)
    (fun τ => φ₂ τ.1.2.1) (fun τ => φ₃ τ.1.2.2) (fun s => h₁ s.1.1) (fun s => h₂ s.1.2.1)
    (fun s => h₃ s.1.2.2) ?_ ?_
  · rintro ⟨p, q⟩
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨M, hM⟩ := P.one_essSurj x
    obtain ⟨N, hN⟩ := P.one_essSurj y
    obtain ⟨Q, ⟨c⟩⟩ := exists_bimodComposite M N
    exact ⟨⟨(M, N, Q), c⟩, ⟨(hoCat.nonempty_iso_of_isEquivalentObj hM).some.prod
      (hoCat.nonempty_iso_of_isEquivalentObj hN).some⟩⟩
  · rintro ⟨⟨M, N, Q⟩, c⟩ ⟨⟨M', N', Q'⟩, c'⟩ ⟨f, g⟩
    obtain ⟨x, rfl⟩ := hoCat.exists_homMk_eq
      (isCompleteNFoldSegal_homSpace P.complete _ _).1.isSegalSpace_zeroSlice f
    obtain ⟨y, rfl⟩ := hoCat.exists_homMk_eq
      (isCompleteNFoldSegal_homSpace P.complete _ _).1.isSegalSpace_zeroSlice g
    obtain ⟨F, hF⟩ := P.two_essSurj x
    obtain ⟨G, hG⟩ := P.two_essSurj y
    obtain ⟨H, hH⟩ := PrTensorLemmas.exists_bimodCatHom_isInducedFunctor c c' F G
    exact ⟨⟨(F, G, H), hH⟩, Prod.ext (hoCat.homMk_eq_of_isEquivalentObj hF)
      (hoCat.homMk_eq_of_isEquivalentObj hG)⟩

/-- **Composition along a 1-morphism in two presentations of Tens**: functors that carry the labels
of the one to those of the other carry composition to composition. -/
theorem nonempty_two_comp_iso {C D : TensCat k} (M N Q : BimodCatB C D)
    {E₁ : hoCat (((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).homSpace (P.one M) (P.one N)) ⥤
      hoCat (((A'.obj (1 : ℕ)).homSpace (P'.obj C) (P'.obj D)).homSpace (P'.one M) (P'.one N))}
    {E₂ : hoCat (((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).homSpace (P.one N) (P.one Q)) ⥤
      hoCat (((A'.obj (1 : ℕ)).homSpace (P'.obj C) (P'.obj D)).homSpace (P'.one N) (P'.one Q))}
    {E₃ : hoCat (((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).homSpace (P.one M) (P.one Q)) ⥤
      hoCat (((A'.obj (1 : ℕ)).homSpace (P'.obj C) (P'.obj D)).homSpace (P'.one M) (P'.one Q))}
    (φ₁ : ∀ f, E₁.obj (hoCat.mk (P.two f)) ≅ hoCat.mk (P'.two f))
    (φ₂ : ∀ f, E₂.obj (hoCat.mk (P.two f)) ≅ hoCat.mk (P'.two f))
    (φ₃ : ∀ f, E₃.obj (hoCat.mk (P.two f)) ≅ hoCat.mk (P'.two f))
    (h₁ : ∀ {f g : M ⟶ N} (η : f ⟶ g), E₁.map (hoCat.homMk (P.three η)) ≫ (φ₁ g).hom =
      (φ₁ f).hom ≫ hoCat.homMk (P'.three η))
    (h₂ : ∀ {f g : N ⟶ Q} (η : f ⟶ g), E₂.map (hoCat.homMk (P.three η)) ≫ (φ₂ g).hom =
      (φ₂ f).hom ≫ hoCat.homMk (P'.three η))
    (h₃ : ∀ {f g : M ⟶ Q} (η : f ⟶ g), E₃.map (hoCat.homMk (P.three η)) ≫ (φ₃ g).hom =
      (φ₃ f).hom ≫ hoCat.homMk (P'.three η)) :
    Nonempty (compFunctor (isCompleteNFoldSegal_homSpace P.complete (P.obj C) (P.obj D))
        (P.one M) (P.one N) (P.one Q) ⋙ E₃ ≅
      E₁.prod E₂ ⋙ compFunctor (isCompleteNFoldSegal_homSpace P'.complete (P'.obj C) (P'.obj D))
        (P'.one M) (P'.one N) (P'.one Q)) := by
  have hH := isCompleteNFoldSegal_homSpace P.complete (P.obj C) (P.obj D)
  have hH' := isCompleteNFoldSegal_homSpace P'.complete (P'.obj C) (P'.obj D)
  obtain ⟨R⟩ := nonempty_spanReading (P.two_hcomp M N Q)
  obtain ⟨R'⟩ := nonempty_spanReading (P'.two_hcomp M N Q)
  refine nonempty_comp_iso (R.composeIso (compFunctorIso hH _ _ _))
    (R.composeIso_natural (compFunctorIso hH _ _ _)) (R'.composeIso (compFunctorIso hH' _ _ _))
    (R'.composeIso_natural (compFunctorIso hH' _ _ _)) (fun τ => φ₁ τ.1) (fun τ => φ₂ τ.2)
    (fun τ => φ₃ (τ.1 ≫ τ.2)) (fun s => h₁ s.1) (fun s => h₂ s.2)
    (fun {τ τ'} s => h₃ ((s.1 ▷ τ.2) ≫ (τ'.1 ◁ s.2))) ?_ ?_
  · rintro ⟨p, q⟩
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨f, hf⟩ := P.two_essSurj x
    obtain ⟨g, hg⟩ := P.two_essSurj y
    exact ⟨(f, g), ⟨(hoCat.nonempty_iso_of_isEquivalentObj hf).some.prod
      (hoCat.nonempty_iso_of_isEquivalentObj hg).some⟩⟩
  · rintro ⟨f, g⟩ ⟨f', g'⟩ ⟨x, y⟩
    obtain ⟨x, rfl⟩ := hoCat.exists_homMk_eq
      (isCompleteNFoldSegal_homSpace hH _ _).1.isSegalSpace_zeroSlice x
    obtain ⟨y, rfl⟩ := hoCat.exists_homMk_eq
      (isCompleteNFoldSegal_homSpace hH _ _).1.isSegalSpace_zeroSlice y
    obtain ⟨η, hη⟩ := P.three_surjective x
    obtain ⟨θ, hθ⟩ := P.three_surjective y
    exact ⟨(η, θ), Prod.ext (hoCat.homMk_eq_of_isEquivalentObj hη)
      (hoCat.homMk_eq_of_isEquivalentObj hθ)⟩

end RefinedNotions.TensCells
