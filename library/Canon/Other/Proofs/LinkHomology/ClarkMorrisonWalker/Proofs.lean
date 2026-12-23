import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Assembly
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.HomologyClauses
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.MoveExistence
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MoveLifts
import Canon.Other.Proofs.KnotPolynomial.KhovanovBracket
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Homology
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Movie
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Presentation
import Canon.Other.Proofs.LinkHomology.Khovanov.MovieHomology

/-!
# Functoriality of Khovanov homology without sign ambiguity: proof
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology

/-- Clark, Morrison and Walker's theorem holds.

Route: the disoriented complex is compared with Bar-Natan's formal bracket state by state
(`exists_drawnComparison`), and every step of a movie has a map of its degree
(`exists_isDisorientedStepMap_of_isMovieStep`). Departure: the sign is not checked movie move by
movie move. Each step map is the lift of a formal one divided by its value at the oriented
resolutions (`exists_isNormalisedStep_of_isMovieStep`), every map of a Reidemeister move being
worth one there (`exists_isLiftUpToUnit_and_hasValueOne`). These values multiply and are the same
across changes of a fine surface in one window, a movie existing for each
(`LinkCobordism.exists_isotopic_collared_movie`, `LinkCobordism.hasMorseGenerators`,
`normalised_eq_windingCycle`), so isotopic cobordisms have homotopic maps
(`disorientedKhovanov_functorial_of_local`). In the three-sphere the swings over and under the
point at infinity agree (`IsMovieFunctor.swingsAgree`), so rotation loops are forgotten
(`SwingsAgree.forgetsRotationLoops`). The Euler characteristic is `finite_and_khEulerChar_eq`; the
agreement with Khovanov's homology is `exists_equiv_khovanovHomology_windingCycle`, which rests on
Bar-Natan's functoriality up to sign,
`LinkCobordism.toKobUpToSign_map_eq_of_isIsotopicRelBoundary`. -/
theorem disorientedKhovanov_functorial_proved :
    (∀ (X Y : DrawnDiagram) (T : LinkCobordism X.link Y.link)
        (J : Movie T 0 X.drawing 1 Y.drawing),
      ∃ φ, J.IsDisorientedMovieMap GaussianInt gaussianUnitI
        (isSquareZero _ _ _) (isSquareZero _ _ _) φ) ∧
    (∀ (X Y : DrawnDiagram) (T : LinkCobordism X.link Y.link)
        (Φ : X.disorientedKh (isSquareZero GaussianInt gaussianUnitI _) ⟶ Y.disorientedKh),
      IsMovieClass T Φ → IsHomogeneousClass Φ (eulerCharacteristic T.carrier) ∧
        ∀ T' Φ', IsMovieClass T' Φ' → T.IsIsotopicRelBoundary T' → Φ = Φ') ∧
    (∀ (X : Link → DrawnDiagram) (τ : ∀ L, CollaredCobordism L (X L).link),
      (∀ L, (τ L).toLinkCobordism.IsTrack) →
      (∀ (L L' : Link) (f : L ⟶ L'), Nonempty (Presentation (τ L) (τ L') f)) ∧
      (∃! Kh : ∀ L L' : Link, (L ⟶ L') →
          ((X L).disorientedKh (isSquareZero GaussianInt gaussianUnitI _) ⟶ (X L').disorientedKh),
        (∀ L, Kh L L (𝟙 L) = 𝟙 _) ∧
        (∀ L L' L'' (f : L ⟶ L') (g : L' ⟶ L''), Kh L L'' (f ≫ g) = Kh L L' f ≫ Kh L' L'' g) ∧
        (∀ L L' f (P : Presentation (τ L) (τ L') f) Φ,
          IsMovieClass P.cobordism.toLinkCobordism Φ → Kh L L' f = Φ) ∧
        ∀ (L L' : Link) (S : CollaredCobordism L L'),
          IsHomogeneousClass (Kh L L' S.toHom) (eulerCharacteristic S.carrier) ∧
            (S.toLinkCobordism.IsTrack →
              IsIso (Kh L L' S.toHom) ∧ IsHomogeneousClass (Kh L L' S.toHom) 0)) ∧
      ∃! θ : ∀ L L' : Link, (L ⟶ L') → ∀ r j j',
          KhHomology GaussianInt gaussianUnitI (X L).diagram r j →ₗ[GaussianInt]
            KhHomology GaussianInt gaussianUnitI (X L').diagram r j',
        (∀ L r j, θ L L (𝟙 L) r j j = LinearMap.id) ∧
        (∀ L L' L'' (f : L ⟶ L') (g : L' ⟶ L'') r j j'',
          θ L L'' (f ≫ g) r j j'' = ∑ᶠ j', θ L' L'' g r j' j'' ∘ₗ θ L L' f r j j') ∧
        ∀ (L L' : Link) (S : CollaredCobordism L L') (P : Presentation (τ L) (τ L') S.toHom),
          IsMovieHomologyMap (isSquareZero _ _ _) (isSquareZero _ _ _) P.cobordism.toLinkCobordism
            (eulerCharacteristic S.carrier) (θ L L' S.toHom)) ∧
    (∀ (X : SphereLink → DrawnDiagram) (σ : ∀ L, SphereIsotopy L (X L).link.toSphereLink),
      (∀ (L L' : SphereLink) (f : SphereIsotopy L L'),
        ∃ T', IsSpherePresentation (σ L) (σ L') f T') ∧
      ∃! Kh : ∀ L L' : SphereLink, SphereIsotopy L L' →
          ((X L).disorientedKh (isSquareZero GaussianInt gaussianUnitI _) ⟶ (X L').disorientedKh),
        (∀ L L' (f f' : SphereIsotopy L L'), f.IsIsotopic f' → Kh L L' f = Kh L L' f') ∧
        (∀ L, Kh L L (.refl L) = 𝟙 _) ∧
        (∀ L L' L'' (f : SphereIsotopy L L') (g : SphereIsotopy L' L''),
          Kh L L'' (f.trans g) = Kh L L' f ≫ Kh L' L'' g) ∧
        (∀ L L' (f : SphereIsotopy L L'), IsIso (Kh L L' f) ∧
          IsHomogeneousClass (Kh L L' f) 0) ∧
        ∀ L L' f T' Φ, IsSpherePresentation (σ L) (σ L') f T' → IsMovieClass T' Φ →
          Kh L L' f = Φ) ∧
    (∀ X : DrawnDiagram,
      ({p : ℤ × ℤ | Nontrivial (KhHomology GaussianInt gaussianUnitI X.diagram p.1 p.2)}).Finite ∧
      khEulerChar GaussianInt gaussianUnitI X.diagram = X.diagram.unnormalizedJones) ∧
    ∃ e : ∀ (X : DrawnDiagram) r j,
        KhHomology GaussianInt gaussianUnitI X.diagram r j ≃ₗ[GaussianInt]
          khovanovHomology GaussianInt X.diagram r j,
      ∀ (X Y : DrawnDiagram) (S : LinkCobordism X.link Y.link), S.IsTrack →
        ∀ (J : S.Representation) θ', J.IsHomologyMap GaussianInt X.drawing Y.drawing θ' →
        ∀ T θ, S.IsIsotopicRelBoundary T →
          IsMovieHomologyMap (isSquareZero _ _ _) (isSquareZero _ _ _) T
              (eulerCharacteristic S.carrier) θ →
            ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ r j x,
              θ' r j (e X r j x) =
                (ε : GaussianInt) • e Y r (j + eulerCharacteristic S.carrier) (θ r j _ x) := by
  obtain ⟨κ, hκ⟩ := exists_drawnComparison
  have hstep := exists_isNormalisedStep_of_isMovieStep hκ
    (exists_isLiftUpToUnit_and_hasValueOne hκ)
  exact disorientedKhovanov_functorial_of_local (G := plainFunctor GaussianInt gaussianUnitI)
    (fun _ _ _ _ hx => plainFunctor_map_mem_ofEulerChar hx) κ
    exists_isDisorientedStepMap_of_isMovieStep hstep (finite_and_khEulerChar_eq κ)
    (exists_equiv_khovanovHomology_windingCycle κ hstep)

end Canon.ClarkMorrisonWalker

end
