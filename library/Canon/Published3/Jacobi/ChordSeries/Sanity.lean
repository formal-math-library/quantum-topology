import Canon.Published3.Jacobi.ChordSeries
import Canon.Published3.Jacobi.ChordsAsJacobi.Sanity

/-!
# Tests of the expansion into chord diagrams

* A chord between two strands goes to this chord, a vertex joined to three strands to a commutator
  of two chords.
* Scalars go through `φ`; without a change of scalars the expansion is bijective.
* It is the inverse of the isomorphism of the completed algebras, followed by a change of scalars.
-/

namespace Published3.ChordSeries.Sanity

open Jacobi StrandChord StrandResolution

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A series whose only term, in degree `d`, is the class of the diagram `D` of this degree. -/
noncomputable def ofTangle (R : Type*) [CommRing R] {X : Type} (D : TangleDiagram X) (d : ℕ)
    (hd : D.degree = d) :
    GradedCompletion (TangleSpace.degreePart R fun _ : X => SiteKind.interval) :=
  GradedCompletion.ofHomogeneous _ d
    ⟨TangleSpace.of R _ D, Submodule.subset_span ⟨D, hd, rfl⟩⟩

section general

variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- The identity of the coefficients changes nothing. -/
theorem baseChange_id (a : ChordAlgebra R X) : ChordAlgebra.baseChange (RingHom.id R) a = a := by
  induction a using ChordAlgebra.induction_smul_of with
  | zero => exact map_zero _
  | add a b ha hb => rw [map_add, ha, hb]
  | smul_of c D => rw [ChordAlgebra.baseChange_smul, ChordAlgebra.baseChange_of, RingHom.id_apply]

/-- The expansion is the inverse of the isomorphism of the completed algebras, followed by the
change of scalars. -/
theorem chordExpansion_eq (φ : R →+* S)
    (x : GradedCompletion (TangleSpace.degreePart R fun _ : X => SiteKind.interval)) :
    chordExpansion X φ x =
      CompletedChordAlgebra.baseChange φ ((completedDownEquiv R X).symm x) := by
  refine congrArg (CompletedChordAlgebra.baseChange φ) (GradedCompletion.ext fun d => ?_)
  refine (GradedCompletion.component_map _ _ d x).trans ?_
  rw [component_completedDownEquiv_symm]
  refine (AlgEquiv.symm_apply_eq _).2 ?_
  rw [AlgEquiv.coe_ofBijective, chordsAsJacobi_apply]
  exact ((downEquiv R X).apply_symm_apply _).symm

/-- The terms of the expansion are the expansions of the terms. -/
theorem component_chordExpansion (φ : R →+* S) (d : ℕ)
    (x : GradedCompletion (TangleSpace.degreePart R fun _ : X => SiteKind.interval)) :
    GradedCompletion.component (ChordAlgebra.degreePart S X) d (chordExpansion X φ x) =
      ChordAlgebra.baseChange φ ((downEquiv R X).symm (GradedCompletion.component _ d x)) := by
  rw [← component_completedDownEquiv_symm, chordExpansion_eq]
  exact CompletedChordAlgebra.component_baseChange φ d _

/-- Read as Jacobi diagrams again, the expansion has the terms of the given series. -/
theorem chordsAsJacobi_component_chordExpansion (d : ℕ)
    (x : GradedCompletion (TangleSpace.degreePart R fun _ : X => SiteKind.interval)) :
    chordsAsJacobi R X
        (GradedCompletion.component _ d (chordExpansion X (RingHom.id R) x)) =
      GradedCompletion.component _ d x := by
  rw [component_chordExpansion, baseChange_id, chordsAsJacobi_apply]
  exact (downEquiv R X).apply_symm_apply _

/-- A scalar goes through the homomorphism of the coefficients. -/
theorem chordExpansion_smul (φ : R →+* S) (c : R)
    (x : GradedCompletion (TangleSpace.degreePart R fun _ : X => SiteKind.interval)) :
    chordExpansion X φ (c • x) = φ c • chordExpansion X φ x := by
  rw [chordExpansion_eq, chordExpansion_eq, map_smul, CompletedChordAlgebra.baseChange_smul]

/-- The term of the expansion of one diagram. -/
theorem component_chordExpansion_ofTangle (φ : R →+* S) (D : TangleDiagram X) (d : ℕ)
    (hd : D.degree = d) :
    GradedCompletion.component (ChordAlgebra.degreePart S X) d
        (chordExpansion X φ (ofTangle R D d hd)) =
      ChordAlgebra.baseChange φ ((downEquiv R X).symm (TangleSpace.of R _ D)) :=
  (component_chordExpansion φ d _).trans <| congrArg
    (fun a => ChordAlgebra.baseChange φ ((downEquiv R X).symm a))
    (GradedCompletion.component_ofHomogeneous_self d _)

/-- The chord between two strands goes to the chord between these strands. -/
theorem component_chordExpansion_strandChord (φ : R →+* S) {i j : X} (h : i ≠ j) :
    GradedCompletion.component (ChordAlgebra.degreePart S X) 1
        (chordExpansion X φ (ofTangle R (Published2.LinkConfiguration.chord i j) 1
          (Published2.LinkConfiguration.ChordSanity.degree_chord i j))) =
      ChordAlgebra.of S X (StrandChord.Diagram.chord i j) := by
  have key : (downEquiv R X).symm (TangleSpace.of R _ (Published2.LinkConfiguration.chord i j)) =
      ChordAlgebra.of R X (StrandChord.Diagram.chord i j) :=
    (downEquiv R X).symm_apply_eq.2 <| (ChordsAsJacobi.Sanity.chordsAsJacobi_chord R h).symm.trans
      (chordsAsJacobi_apply R X _)
  rw [component_chordExpansion_ofTangle, key, ChordAlgebra.baseChange_of]

/-- Without a change of the coefficients the expansion is bijective. -/
theorem bijective_chordExpansion (R : Type*) [CommRing R] (X : Type) [Fintype X] [DecidableEq X] :
    Function.Bijective (chordExpansion X (RingHom.id R)) := by
  have h' : ⇑(chordExpansion X (RingHom.id R)) = (completedDownEquiv R X).symm :=
    funext fun x => GradedCompletion.ext fun d => by
      rw [component_chordExpansion, baseChange_id, component_completedDownEquiv_symm]
  rw [h']
  exact (completedDownEquiv R X).symm.bijective

end general

/-- The vertex joined to three strands has degree two. -/
theorem degree_strandTripod : (SmallDiagram.strandTripod (1 : Fin 3) 2 0).degree = 2 := by
  decide

/-- A vertex joined to three strands goes to a commutator of two chords. -/
theorem component_chordExpansion_strandTripod (φ : R →+* S) :
    GradedCompletion.component (ChordAlgebra.degreePart S (Fin 3)) 2
        (chordExpansion (Fin 3) φ
          (ofTangle R (SmallDiagram.strandTripod (1 : Fin 3) 2 0) 2 degree_strandTripod)) =
      ChordAlgebra.of S (Fin 3) (StrandChord.Diagram.chord 0 1) *
          ChordAlgebra.of S (Fin 3) (StrandChord.Diagram.chord 1 2) -
        ChordAlgebra.of S (Fin 3) (StrandChord.Diagram.chord 1 2) *
          ChordAlgebra.of S (Fin 3) (StrandChord.Diagram.chord 0 1) := by
  have key := (downEquiv R (Fin 3)).symm_apply_eq.2
    ((ChordsAsJacobi.Sanity.chordsAsJacobi_commutator R).symm.trans (chordsAsJacobi_apply R _ _))
  rw [component_chordExpansion_ofTangle, key]
  simp only [map_sub, map_mul, ChordAlgebra.baseChange_of]

end Published3.ChordSeries.Sanity
