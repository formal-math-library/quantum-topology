import Canon.Topology.Knot.FiniteType.ChordDiagram.Long
import Canon.Topology.Knot.FiniteType.ChordDiagram.Long.Widening.Agreement

noncomputable section

namespace LinearChordDiagram

variable (R : Type*) [CommRing R]

/-- `(A^fr)_long = ⨁ₙ (A^fr_n)_long` is linearly equivalent to `A(↑)`, the class of a diagram of
order `n` in the summand `n` going to its class in `A(↑)`. Module:
`Canon.Topology.Knot.FiniteType.ChordDiagram.Long`.
See more: cdm-vassiliev-book, §4.7, unnumbered.
Catalogue: qt-not-a-n-fr-long-and-a-fr-long. -/
theorem exists_gradedFramedModule_equiv :
    ∃ e : GradedFramedModule R ≃ₗ[R] LinearChordDiagramAlgebra R,
      ∀ n (D : {D : LinearChordDiagram // D.degree = n}),
        e (DirectSum.of (FramedModule R) n (Submodule.Quotient.mk (Finsupp.single D 1))) =
          LinearChordDiagramAlgebra.mk R D.1 :=
  ⟨gradedEquivAlgebra R, fun n D => by
    rw [← DirectSum.lof_eq_of R]
    exact gradedEquivAlgebra_lof R D⟩

end LinearChordDiagram

end
