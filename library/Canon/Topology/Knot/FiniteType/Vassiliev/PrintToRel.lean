import Canon.Topology.Knot.FiniteType.Vassiliev
import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra

noncomputable section

namespace ChordDiagramAlgebra

variable (R : Type*) [CommRing R]

/-- The linear map from the printed `A^c = span(D^c) / span{4T}` to `ChordDiagramAlgebra R`: a chord
diagram goes to the class of any of its cuts (well defined by the rotation relation), and a 4T
combination `D₂ + D₄ - D₁ - D₃` goes to zero (by the 4T relation).
See more: Bar-Natan, On the Vassiliev knot invariants, Definition 1.7.
Catalogue: qt-def-algebra-of-chord-diagrams-modulo-the-4t-relation. -/
def printToRel : ((ChordDiagram →₀ R) ⧸ Submodule.span R
    {x : ChordDiagram →₀ R | ∃ A₁ A₂ A₃ A₄ : LinearChordDiagram,
      LinearChordDiagram.IsFourTerm A₁ A₂ A₃ A₄ ∧
      x = Finsupp.single (ChordDiagram.mk A₂) 1 + Finsupp.single (ChordDiagram.mk A₄) 1 -
        Finsupp.single (ChordDiagram.mk A₁) 1 - Finsupp.single (ChordDiagram.mk A₃) 1}) →ₗ[R]
    ChordDiagramAlgebra R :=
  Submodule.liftQ _ (Finsupp.linearCombination R fun C : ChordDiagram => Quot.liftOn C
      (fun D => RingQuot.mkAlgHom R (LinearChordDiagram.circleRel R)
          (MonoidAlgebra.of R LinearChordDiagram D))
      fun _ _ h => RingQuot.mkAlgHom_rel R (LinearChordDiagram.circleRel.rotate h))
    (Submodule.span_le.2 fun x ⟨A₁, A₂, A₃, A₄, h, hx⟩ => by
      rw [SetLike.mem_coe, LinearMap.mem_ker, hx, map_sub, map_sub, map_add,
        Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
        one_smul, one_smul, sub_sub, sub_eq_zero]
      change RingQuot.mkAlgHom R _ _ + RingQuot.mkAlgHom R _ _ =
        RingQuot.mkAlgHom R _ _ + RingQuot.mkAlgHom R _ _
      exact ((map_add _ _ _).symm.trans
        (RingQuot.mkAlgHom_rel R (LinearChordDiagram.circleRel.fourTerm h))).trans (map_add _ _ _))

/-- The rule of `printToRel` in degree `n`: from `G_n A^c`, the tree's
`ChordDiagram.FramedModule R n` (the order-`n` chord diagrams modulo the 4T relators) to
`ChordDiagramAlgebra R`, a diagram going to the class of any of its cuts.
See more: Bar-Natan, On the Vassiliev knot invariants, Definition 1.7.
Catalogue: qt-def-algebra-of-chord-diagrams-modulo-the-4t-relation. -/
def printToRelDeg (n : ℕ) : ChordDiagram.FramedModule R n →ₗ[R] ChordDiagramAlgebra R :=
  Submodule.liftQ _ (Finsupp.linearCombination R fun C : {C : ChordDiagram // C.degree = n} =>
      Quot.liftOn C.1
        (fun D => RingQuot.mkAlgHom R (LinearChordDiagram.circleRel R)
            (MonoidAlgebra.of R LinearChordDiagram D))
        fun _ _ h => RingQuot.mkAlgHom_rel R (LinearChordDiagram.circleRel.rotate h))
    (Submodule.span_le.2 fun x ⟨D, hD, h, hx⟩ => by
      rw [SetLike.mem_coe, LinearMap.mem_ker, hx, map_sub, map_add, map_sub,
        Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
        one_smul, one_smul, sub_add_eq_add_sub, sub_sub, sub_eq_zero]
      change RingQuot.mkAlgHom R _ _ + RingQuot.mkAlgHom R _ _ =
        RingQuot.mkAlgHom R _ _ + RingQuot.mkAlgHom R _ _
      exact ((map_add _ _ _).symm.trans
        (RingQuot.mkAlgHom_rel R (LinearChordDiagram.circleRel.fourTerm h))).trans (map_add _ _ _))

end ChordDiagramAlgebra
