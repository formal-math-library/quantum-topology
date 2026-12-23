/-
Tests for chord diagrams as Jacobi diagrams.
-/
import Canon.FiniteTypeFoundations.QTangleIntegral.ChordMap.Sanity
import Canon.Lemmas.Jacobi.StrandResolution.Bijective
import Canon.Lemmas.Links3.Jacobi.CircleChords
import Canon.Published2.ChordsAsJacobi

/-!
# Tests for chord diagrams as Jacobi diagrams

* The legs on a strand come in the order of the end points, and an edge joins two legs when a chord
  joins the end points; there are no trivalent vertices.
* One chord between two intervals is the edge between them. On a circle two chords side by side are
  two nested chords; on intervals the order of two chords matters.
* On intervals the linear map is an isomorphism; on the formal series it is the map of the library.
* For one closed strand it is the Jacobi diagram that the library has for a chord diagram on a
  circle.
-/

noncomputable section

namespace Published2.ChordsAsJacobi.Sanity

open StrandChord Jacobi FiniteTypeFoundations

variable {X : Type} [DecidableEq X]

/-- Property. The diagram has no trivalent vertices, and as many legs as the chords have ends. -/
theorem card_diagram (D : StrandChord.Diagram X) :
    Fintype.card (diagram D).V = 0 ∧ Fintype.card (diagram D).L = 2 * D.degree := by
  refine ⟨Fintype.card_fin 0, ?_⟩
  change Fintype.card {z // z ∈ Raw.points D.chords} = _
  rw [Fintype.card_coe, D.card_points_eq_two_mul_degree]

/-- Property. An edge joins two legs exactly when a chord joins the two end points. -/
theorem diagram_pair (D : StrandChord.Diagram X) (z w : {z // z ∈ Raw.points D.chords}) :
    (diagram D).graph.pair (Sum.inr z) = Sum.inr w ↔ s(z.1, w.1) ∈ D.chords :=
  ChordMapSanity.chordTangle_pair D z w

/-- Property. The legs on a strand are the end points on it, from the lowest to the highest. -/
theorem diagram_legs (D : StrandChord.Diagram X) (x : X) :
    (((diagram D).legs x).map Subtype.val).Pairwise (fun a b : X × ℕ => a.2 < b.2) ∧
      ∀ z, z ∈ ((diagram D).legs x).map Subtype.val ↔ z ∈ Raw.points D.chords ∧ z.1 = x :=
  ChordMapSanity.chordTangle_legs D x

variable (R : Type*) [CommRing R] (closed : X → Bool)

/-- Property. The linear map sends a chord diagram to its class. -/
theorem spaceMap_of (D : StrandChord.Diagram X) :
    spaceMap R closed (ChordAlgebra.of R X D) = diagramClass R closed D :=
  chordsToJacobi_of R closed D

/-- Property. No chord diagram has class zero. -/
theorem diagramClass_ne_zero [Nontrivial R] (D : StrandChord.Diagram X) :
    diagramClass R closed D ≠ 0 :=
  TangleSpace.of_ne_zero_of_card_eq_zero R _ _ (Fintype.card_fin 0)

/-- Property. On intervals the linear map is an isomorphism. -/
theorem spaceMap_bijective [Fintype X] : Function.Bijective (spaceMap R fun _ : X => false) :=
  StrandResolution.chordsToJacobi_bijective R

/-- Property. The linear map is applied to each term of a formal series of chord diagrams. -/
theorem completedChordsToJacobi_eq (x : CompletedChordAlgebra R X) (d : ℕ) :
    (completedChordsToJacobi R closed x).1 d =
      spaceMap R closed (GradedCompletion.component (ChordAlgebra.degreePart R X) d x) :=
  rfl

open Jacobi.SmallDiagram (strandChord) in
/-- Value. One chord between two intervals is the edge between them. -/
theorem diagramClass_oneChord :
    diagramClass R (fun _ : Fin 2 => false) ChordMapSanity.oneChord =
      TangleSpace.of R (skeletonKinds fun _ : Fin 2 => false) (strandChord (0 : Fin 2) 1) := by
  have h := ChordMapSanity.apply_oneChord R
  rwa [ChordMapSanity.apply_ofDiagram,
    if_pos (show 1 = ChordMapSanity.oneChord.degree from rfl)] at h

/-- Value. On a circle two chords side by side are two nested chords. -/
theorem diagramClass_sideBySide :
    diagramClass R (fun _ : Fin 1 => true) ChordMapSanity.sideBySide =
      diagramClass R (fun _ : Fin 1 => true) ChordMapSanity.nested := by
  have h := congrArg (fun y => y.1 2) (ChordMapSanity.sideBySide_eq_nested R)
  simp only [ChordMapSanity.apply_ofDiagram] at h
  rwa [if_pos (show 2 = ChordMapSanity.sideBySide.degree from rfl),
    if_pos (show 2 = ChordMapSanity.nested.degree from rfl)] at h

/-- Non-example. On three intervals two chords with a common strand do not commute. -/
theorem diagramClass_lowFirst_ne :
    diagramClass ℚ (fun _ : Fin 3 => false) ChordMapSanity.lowFirst ≠
      diagramClass ℚ (fun _ : Fin 3 => false) ChordMapSanity.highFirst := fun h =>
  ChordMapSanity.lowFirst_ne_highFirst <| Subtype.ext <| funext fun d => by
    rw [ChordMapSanity.apply_ofDiagram, ChordMapSanity.apply_ofDiagram,
      show ChordMapSanity.highFirst.degree = ChordMapSanity.lowFirst.degree from rfl]
    exact if_congr Iff.rfl h rfl

/-- On a closed strand the diagram has the class of the Jacobi diagram of the chord diagram on the
circle with the same word. -/
theorem of_diagram_circle (k : Type*) [CommRing k] (D : StrandChord.Diagram Unit)
    {l : List (Unit × ℕ)} (hl : l.Pairwise fun z w => z.2 < w.2)
    (hmem : ∀ z, z ∈ l ↔ z ∈ Raw.points D.chords) {c : Unit × ℕ → ℕ}
    (hc : ∀ z w, s(z, w) ∈ D.chords → c z = c w)
    (hw : ChordDiagram.IsCode fun _ : Fin 1 => l.map c) :
    TangleSpace.of k (fun _ => SiteKind.circle) (diagram D) =
      TangleSpace.of k _ (ofChordDiagram (ChordDiagram.OnCircles.mk _ hw)) :=
  of_diagram_eq_of_ofChordDiagram k D hl hmem hc hw

end Published2.ChordsAsJacobi.Sanity

end
