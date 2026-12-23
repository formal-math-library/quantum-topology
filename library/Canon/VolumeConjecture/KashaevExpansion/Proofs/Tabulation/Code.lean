import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Knot.Sphere
import Canon.Other.Proofs.Knot.Diagram.Reidemeister
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.SignedWord

/-!
# Signed Gauss words of knots in the 3-sphere

* `VolumeConjecture.Expansion.SignedWord.IsCodeOf`: a word is the word of a diagram of a knot of
  the 3-sphere, with one of its two directions.
* `VolumeConjecture.Expansion.SignedWord.Equivalent`: two planar words whose diagrams differ by
  Reidemeister moves.
-/

open scoped Manifold

namespace VolumeConjecture.Expansion.SignedWord

/-- The word `W` is the signed Gauss word of a diagram of the knot `K` of the 3-sphere, run
through in one of its two directions. -/
def IsCodeOf (W : SignedWord)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  W.Valid ∧ ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
    W.diagram.Represents L.toPeriodOne ∧
      (L.toSphere.IsotopicB K ∨ L.toSphere.reverse.IsotopicB K)

/-- The diagrams of two planar words differ by Reidemeister moves between planar diagrams. -/
def Equivalent (W W' : SignedWord) : Prop :=
  W.diagram.IsPlanar ∧ W'.diagram.IsPlanar ∧ W.diagram.ReidemeisterEquiv W'.diagram

/-- Equivalence of words is transitive. -/
theorem Equivalent.trans {W W' W'' : SignedWord} (h : W.Equivalent W')
    (h' : W'.Equivalent W'') : W.Equivalent W'' :=
  ⟨h.1, h'.2.1, .trans _ _ _ h.2.2 h'.2.2⟩

/-- Equivalence of words is symmetric. -/
theorem Equivalent.symm {W W' : SignedWord} (h : W.Equivalent W') : W'.Equivalent W :=
  ⟨h.2.1, h.1, .symm _ _ h.2.2⟩

end VolumeConjecture.Expansion.SignedWord
