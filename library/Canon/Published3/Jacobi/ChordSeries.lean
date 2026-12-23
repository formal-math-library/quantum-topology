/-
The expansion of a series of Jacobi diagrams on strands into chord diagrams.
-/
import Canon.Lemmas.StrandChord.BaseChange
import Canon.Published3.Jacobi.ChordsAsJacobi

/-!
# Series of Jacobi diagrams as series of chord diagrams

Every Jacobi diagram on strands is a combination of chord diagrams by the relation `S = T - U`, so
that the algebras of Jacobi diagrams and of chord diagrams on strands are isomorphic.

## Main definitions

* `Published3.chordExpansion X φ`: the homomorphism that expands a series of Jacobi diagrams on the
  strands `X` into chord diagrams and applies `φ` to the coefficients.
-/

namespace Published3

open Jacobi StrandChord StrandResolution

variable (R : Type*) [CommRing R] (X : Type) [Fintype X] [DecidableEq X]

/-- Reading chord diagrams as Jacobi diagrams is the isomorphism of the two algebras. -/
theorem chordsAsJacobi_apply (a : ChordAlgebra R X) :
    chordsAsJacobi R X a = downAlgEquiv R X a := by
  have h : chordsAsJacobi R X = (downAlgEquiv R X).toAlgHom :=
    ChordAlgebra.algHom_ext R fun D => (ChordAlgebra.lift_of R _ _ D).trans (of_fallingTangle R D)
  exact DFunLike.congr_fun h a

theorem bijective_chordsAsJacobi : Function.Bijective (chordsAsJacobi R X) := by
  rw [show ⇑(chordsAsJacobi R X) = downAlgEquiv R X from funext (chordsAsJacobi_apply R X)]
  exact (downAlgEquiv R X).bijective

/-- The inverse keeps the degree. -/
theorem symm_chordsAsJacobi_mem_degreePart (d : ℕ)
    (x : TangleSpace R fun _ : X => SiteKind.interval)
    (hx : x ∈ TangleSpace.degreePart R (fun _ : X => SiteKind.interval) d) :
    (AlgEquiv.ofBijective _ (bijective_chordsAsJacobi R X)).symm.toAlgHom x ∈
      ChordAlgebra.degreePart R X d := by
  have h : (AlgEquiv.ofBijective _ (bijective_chordsAsJacobi R X)).symm x =
      (downAlgEquiv R X).symm x := by
    rw [AlgEquiv.symm_apply_eq, AlgEquiv.coe_ofBijective, chordsAsJacobi_apply,
      AlgEquiv.apply_symm_apply]
  exact h ▸ downEquiv_symm_mem_degreePart hx

variable {R}

/-- The homomorphism from the series of Jacobi diagrams on the strands `X`, with coefficients in
`R`, to the series of chord diagrams on these strands, with coefficients in `S`.  In every degree it
is the inverse of `Published3.chordsAsJacobi`: the trivalent vertices are removed one after the
other by the relation `S = T - U`, which leaves a combination of chord diagrams, well defined modulo
the four-term relations.  Then the ring homomorphism `φ` is applied to the coefficients.

See more: bar-natan-vassiliev-invariants p.15
See more: cdm-vassiliev-book p.155
Convention: the sources expand finite combinations of diagrams over one ring; here series are expanded degree by degree, and `φ`, the identity in the sources, changes the coefficients; the strands `X` are intervals. -/
noncomputable def chordExpansion {S : Type*} [CommRing S] (φ : R →+* S) :
    GradedCompletion (TangleSpace.degreePart R fun _ : X => SiteKind.interval) →+*
      CompletedChordAlgebra S X :=
  (CompletedChordAlgebra.baseChange φ).comp
    (GradedCompletion.map (AlgEquiv.ofBijective _ (bijective_chordsAsJacobi R X)).symm.toAlgHom
      (symm_chordsAsJacobi_mem_degreePart R X)).toRingHom

end Published3
