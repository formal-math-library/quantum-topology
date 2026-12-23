import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.HomologyComposition
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.TheoremFour
import Canon.Other.Proofs.Knot.Cobordism.Category
import Canon.Other.Proofs.LinkHomology.Khovanov.MovieHomology

/-!
# Proof that Khovanov homology is functorial under link cobordisms up to sign
-/

namespace Canon.LinkHomology

open CategoryTheory

/-- Khovanov homology is a functor up to sign.

Route: Bar-Natan's Theorem 4, as `LinkHomology.Movie.exists_isFormalMovieMap` and
`LinkCobordism.toKobUpToSign_map_eq_of_isIsotopicRelBoundary`, passes to homology over any ring by
the tautological functor and a change of coefficients
(`exists_sign_movieMap_of_toKobUpToSign_eq`, `khovanovHomology_functorial_of_formalMaps`).
Departure: the proofs of Jacobsson and Khovanov, which run through the movie moves, are not
followed. -/
theorem khovanovHomology_functorial_upToSign_proved (R : Type*) [CommRing R] :
    (∀ (L₀ L₁ : Link) (S : LinkCobordism L₀ L₁) (D₀ D₁ : LinkDiagram) (V₀ : D₀.Drawing L₀)
        (V₁ : D₁.Drawing L₁),
      Nonempty S.Representation ∧
      (∀ J : S.Representation,
        J.movie.degree = eulerCharacteristic S.carrier ∧
        (∃ φ, J.movie.IsMovieMap R φ) ∧
        (∀ φ, J.movie.IsMovieMap R φ →
          IsKhovanovChainMap R J.first J.last (eulerCharacteristic S.carrier) φ) ∧
        ∃ θ, J.IsHomologyMap R V₀ V₁ θ) ∧
      ∀ (J J' : S.Representation) θ θ',
        J.IsHomologyMap R V₀ V₁ θ → J'.IsHomologyMap R V₀ V₁ θ' →
          ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ i j : ℤ, θ' i j = (ε : R) • θ i j) ∧
    (∀ (L : Link) (S : CollaredCobordism L L), S.toHom = 𝟙 L →
      ∀ (D : LinkDiagram) (V : D.Drawing L) (J : S.toLinkCobordism.Representation) θ,
        J.IsHomologyMap R V V θ →
          ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ (i j : ℤ) (v : khovanovCycles R D i j),
            ∃ w : khovanovCycles R D i (j + eulerCharacteristic S.carrier),
              w.1 = (ε : R) • v.1 ∧
                θ i j (Submodule.Quotient.mk v) = Submodule.Quotient.mk w) ∧
    ∀ (L₀ L₁ L₂ : Link) (S : CollaredCobordism L₀ L₁) (S' : CollaredCobordism L₁ L₂)
      (T : CollaredCobordism L₀ L₂), S.toHom ≫ S'.toHom = T.toHom →
      ∀ (D₀ D₁ D₂ : LinkDiagram) (V₀ : D₀.Drawing L₀) (V₁ : D₁.Drawing L₁)
        (V₂ : D₂.Drawing L₂) (J : S.toLinkCobordism.Representation)
        (J' : S'.toLinkCobordism.Representation) (K : T.toLinkCobordism.Representation) θ θ' η,
        J.IsHomologyMap R V₀ V₁ θ → J'.IsHomologyMap R V₁ V₂ θ' →
          K.IsHomologyMap R V₀ V₂ η →
          ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
            ∀ (i j : ℤ) (v : khovanovCycles R D₀ i j)
              (w : khovanovCycles R D₁ i (j + eulerCharacteristic S.carrier))
              (u : khovanovCycles R D₂ i
                (j + eulerCharacteristic S.carrier + eulerCharacteristic S'.carrier)),
              θ i j (Submodule.Quotient.mk v) = Submodule.Quotient.mk w →
                θ' i _ (Submodule.Quotient.mk w) = Submodule.Quotient.mk u →
                ∃ u' : khovanovCycles R D₂ i (j + eulerCharacteristic T.carrier),
                  u'.1 = (ε : R) • u.1 ∧
                    η i j (Submodule.Quotient.mk v) = Submodule.Quotient.mk u' :=
  khovanovHomology_functorial_of_formalMaps (fun _ _ hX hY _ J => J.exists_isFormalMovieMap hX hY)
    LinkCobordism.toKobUpToSign_map_eq_of_isIsotopicRelBoundary R

end Canon.LinkHomology
