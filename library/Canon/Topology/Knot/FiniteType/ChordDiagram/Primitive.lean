import Canon.Topology.Knot.FiniteType.Goussarov
import Canon.Algebra.Lie.UniversalEnveloping.Symmetrization
import Canon.Topology.Knot.FiniteType.LieWeightSystem.Universal
import Mathlib.LinearAlgebra.Eigenspace.Basic


noncomputable section

namespace ChordDiagram

variable (R : Type*) [CommRing R]

def reverseWeight : Module.End R (ChordDiagram → R) :=
  LinearMap.funLeft R R fun C => ChordDiagram.mk (Quot.out C).reverse

variable {R}

variable (R)

def glStandardWeight : ChordDiagram → Polynomial R := fun C =>
  Polynomial.X ^ (Quot.out C).resolutionComponents ⟨(Quot.out C).chords, Finset.Subset.refl _⟩

def slStandardWeightLimit : ChordDiagram → R := fun C =>
  (deframeWeight (glStandardWeight R) C).coeff 1

end ChordDiagram

namespace ChordDiagramAlgebra

variable (R : Type*) [CommRing R]

def IsAntisymmetric (x : ChordDiagramAlgebra R) : Prop :=
  orientationReversal R x = -x

def evenPart : Submodule R (ChordDiagramAlgebra R) :=
  Module.End.eigenspace (orientationReversal R).toLinearMap 1

def oddPart : Submodule R (ChordDiagramAlgebra R) :=
  Module.End.eigenspace (orientationReversal R).toLinearMap (-1)

end ChordDiagramAlgebra

namespace ReducedChordDiagramAlgebra

variable (R : Type*) [CommRing R]


def ofFramed : ChordDiagramAlgebra R →ₐ[R] ReducedChordDiagramAlgebra R :=
  RingQuot.liftAlgHom R ⟨RingQuot.mkAlgHom R (LinearChordDiagram.reducedRel R),
    fun _ _ h => RingQuot.mkAlgHom_rel R (Or.inl h)⟩

def reducedOrientationReversal :
    ReducedChordDiagramAlgebra R →ₐ[R] ReducedChordDiagramAlgebra R :=
  RingQuot.liftAlgHom R ⟨(ofFramed R).comp ((ChordDiagramAlgebra.orientationReversal R).comp
    (RingQuot.mkAlgHom R (LinearChordDiagram.circleRel R))), by
    intro a b h
    rcases h with h | ⟨D, hD, rfl, rfl⟩
    · exact congrArg (fun y => ofFramed R (ChordDiagramAlgebra.orientationReversal R y))
        (RingQuot.mkAlgHom_rel R h)
    ·
      obtain ⟨i, hi, hk⟩ := hD
      have hiN : i < 2 * D.degree := by
        by_contra h
        have := (D.pair_eq_self i).2 (not_lt.1 h)
        omega
      have hpN : D.pair i < 2 * D.degree := by
        by_contra h
        have := (D.pair_eq_self (D.pair i)).2 (not_lt.1 h)
        rw [D.pair_pair] at this
        omega
      have hrev : ∀ j, j < 2 * D.degree →
          D.reverse.pair j = 2 * D.degree - 1 - D.pair (2 * D.degree - 1 - j) :=
        fun j hj => if_pos hj
      have hrp : D.reverse.pair (2 * D.degree - 1 - D.pair i) = 2 * D.degree - 1 - i := by
        rw [hrev _ (by omega), show 2 * D.degree - 1 - (2 * D.degree - 1 - D.pair i) = D.pair i by
          omega, D.pair_pair]
      have hiso : D.reverse.HasIsolatedChord := by
        refine ⟨2 * D.degree - 1 - D.pair i, by rw [hrp]; omega, fun k hk1 hk2 => ?_⟩
        rw [hrp] at hk2 ⊢
        have := hk (2 * D.degree - 1 - k) (by omega) (by omega)
        rw [hrev k (by omega)]
        omega
      show ofFramed R (ChordDiagramAlgebra.orientationReversal R
        (RingQuot.mkAlgHom R (LinearChordDiagram.circleRel R)
            (MonoidAlgebra.of R LinearChordDiagram D))) =
        ofFramed R (ChordDiagramAlgebra.orientationReversal R
          (RingQuot.mkAlgHom R (LinearChordDiagram.circleRel R) 0))
      rw [map_zero, map_zero, map_zero]
      delta ChordDiagramAlgebra.orientationReversal
      rw [RingQuot.liftAlgHom_mkAlgHom_apply, LinearChordDiagram.liftMul_of, ofFramed,
        RingQuot.liftAlgHom_mkAlgHom_apply]
      exact (RingQuot.mkAlgHom_rel R (LinearChordDiagram.reducedRel.isolated hiso)).trans
          (map_zero _)⟩


def IsSymmetricElement (x : ReducedChordDiagramAlgebra R) : Prop :=
  reducedOrientationReversal R x = x

def IsAntisymmetricElement (x : ReducedChordDiagramAlgebra R) : Prop :=
  reducedOrientationReversal R x = -x

end ReducedChordDiagramAlgebra
