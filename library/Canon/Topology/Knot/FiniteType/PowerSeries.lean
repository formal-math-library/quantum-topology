import Canon.Topology.Knot.FiniteType.Order
import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra
import Canon.Topology.Knot.Kontsevich.Integral
import Canon.RingTheory.GradedAlgebra.Completion


noncomputable section

namespace FramedKnotType

variable {R : Type*} [CommRing R]

def IsSymbol (n : ℕ) (v : FramedKnotType → R) (w : ChordDiagram → R) : Prop :=
  (∀ C : ChordDiagram, C.degree ≠ n → w C = 0) ∧
    ∀ (C : ChordDiagram) (K : SingularFramedKnot) (ρ : K.Resolutions), C.degree = n →
      C.IsRealizedBy K.toFun → ρ.zeros = ∅ → ρ.extension v = w C

end FramedKnotType

namespace LinearChordDiagram

def gaussCode (D : LinearChordDiagram) : List ℕ :=
  (List.range (2 * D.degree)).map fun i =>
    ((Finset.range (min i (D.pair i))).filter fun j => j < D.pair j).card + 1

end LinearChordDiagram

def ChordDiagram.IsStandardGaussCode (C : ChordDiagram) (c : List ℕ) : Prop :=
  (∃ D, ChordDiagram.mk D = C ∧ D.gaussCode = c) ∧
    ∀ D, ChordDiagram.mk D = C → c ≤ D.gaussCode
