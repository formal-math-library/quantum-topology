import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Homology
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.HomotopyComplex
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.IsotopyComposition
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Movie

/-!
# Cobordisms between chosen diagrams and their maps up to homotopy

The disoriented complexes of drawn diagrams are objects of the category of complexes up to
homotopy, and movies between them give morphisms there. A morphism between links is presented by
movies between chosen diagrams of them, composing it at both ends with the isotopies to those
diagrams.
-/

noncomputable section

open CategoryTheory

namespace Canon.ClarkMorrisonWalker

/-- A movie presenting the morphism `f` between two links in drawings of them. The identifications
`τ`, `τ'` of the links with the drawn ones, which are in general position, are tracks of isotopies;
the cobordism swept out by the sequence of Reidemeister and Morse moves is, up to isotopy, the
composite of `f` at its ends with these.



-/
structure Presentation {L L' : Link} {X Y : DrawnDiagram} (τ : CollaredCobordism L X.link)
    (τ' : CollaredCobordism L' Y.link) (f : L ⟶ L') where
  /-- The first link goes to the drawn one by an isotopy. -/
  isTrack_source : τ.toLinkCobordism.IsTrack
  /-- The second link goes to the drawn one by an isotopy. -/
  isTrack_target : τ'.toLinkCobordism.IsTrack
  /-- The cobordism between the drawn links. -/
  cobordism : CollaredCobordism X.link Y.link
  /-- The sequence of moves between the drawings that sweeps it out. -/
  movie : LinkHomology.Movie cobordism.toLinkCobordism 0 X.drawing 1 Y.drawing
  /-- It is `f` read between the drawn links. -/
  comp_eq : τ.toHom ≫ cobordism.toHom = f ≫ τ'.toHom

/-- The cobordism `T'` between two drawn links presents an isotopy `f` in the sphere by a movie: it
is, up to isotopy, the track of an isotopy `g` in `ℝ³` with `σ` followed by `g` isotopic in the
sphere to `f` followed by `σ'`, and some movie between the drawings sweeps it out.



-/
def IsSpherePresentation {L L' : SphereLink} {X Y : DrawnDiagram}
    (σ : SphereIsotopy L X.link.toSphereLink) (σ' : SphereIsotopy L' Y.link.toSphereLink)
    (f : SphereIsotopy L L') (T' : LinkCobordism X.link Y.link) : Prop :=
  ∃ (T : LinkCobordism X.link Y.link) (g : SphereIsotopy X.link.toSphereLink Y.link.toSphereLink),
    T.IsTrackOf g ∧ (σ.trans g).IsIsotopic (f.trans σ') ∧ T.IsIsotopicRelBoundary T' ∧
      Nonempty (LinkHomology.Movie T' 0 X.drawing 1 Y.drawing)

open LinkHomology

variable {R : Type} [CommRing R] {ω : Rˣ} {X Y : DrawnDiagram}
  {hX : IsSquareZero R ω X.diagram} {hY : IsSquareZero R ω Y.diagram}

/-- The morphism up to homotopy is the class of a composite of the maps of the moves of some movie
that sweeps out the cobordism `T`: what the functor from movies to complexes gives.



-/
def IsMovieClass (T : LinkCobordism X.link Y.link)
    (Φ : X.disorientedKh hX ⟶ Y.disorientedKh hY) : Prop :=
  ∃ (J : Movie T 0 X.drawing 1 Y.drawing) (φ : _),
    J.IsDisorientedMovieMap R ω hX hY φ ∧ Φ = (HomotopyCategory.quotient _ _).map φ

/-- `θ` is the map on disoriented Khovanov homology of some movie of the cobordism `T`, of quantum
degree `d`: the map that a chain map of the movie induces.



-/
def IsMovieHomologyMap (hX : IsSquareZero R ω X.diagram)
    (hY : IsSquareZero R ω Y.diagram) (T : LinkCobordism X.link Y.link) (d : ℤ)
    (θ : ∀ r j j', KhHomology R ω X.diagram r j →ₗ[R] KhHomology R ω Y.diagram r j') : Prop :=
  ∃ (J : Movie T 0 X.drawing 1 Y.drawing) (φ : _),
    J.IsDisorientedMovieMap R ω hX hY φ ∧ IsInducedMap φ d θ

/-- The morphism up to homotopy is the class of a chain map of quantum degree `d`.

-/
def IsHomogeneousClass (Φ : X.disorientedKh hX ⟶ Y.disorientedKh hY) (d : ℤ) : Prop :=
  ∃ ψ, IsHomogeneous ψ d ∧ Φ = (HomotopyCategory.quotient _ _).map ψ

end Canon.ClarkMorrisonWalker
