/-
Tests for pieces of an oriented manifold.
-/
import Canon.Bordism.Unoriented.Forget
import Canon.Lemmas.Bordism.RoundDisc
import Canon.Lemmas.Links2.Bordism.OrientedPiece
import Canon.Published2.Bordism.OrientedPiece
import Canon.Published2.Bordism.Piece

/-!
# Tests for pieces of an oriented manifold

* Every oriented bordism is a piece of its own manifold, and a piece of a piece is a piece.
* Once the orientations are forgotten, a piece is a piece in the unoriented sense.
* The closed unit disc is a piece of the plane, from the empty manifold to the unit circle.
* The embedding of a piece with points is none for the opposite orientation of the manifold.
* A piece of a manifold is determined by its points and its collars, and the embedding is determined
  up to a diffeomorphism of the piece by its range.
-/

namespace Published2.OrientedPieceSanity

open Bordism BordismB Function Set
open scoped Manifold ContDiff

variable {m : ℕ} {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {o : Manifold.Orientation I X} {A B C D : ClosedOrientedManifold m}

/-- Every oriented bordism is a piece of its own manifold. -/
theorem exists_incl_eq_id (W : BordismB A B) :
    ∃ P : OrientedPiece W.orientation A B, P.toBordismB = W ∧ range P.incl = univ :=
  ⟨.whole W, rfl, range_id⟩

/-- A piece of a piece of a manifold is a piece of the manifold. -/
noncomputable def trans [FiniteDimensional ℝ E] [T2Space X] (P : OrientedPiece o A B)
    (Q : OrientedPiece P.orientation C D) : OrientedPiece o C D :=
  .ofPreserves Q.toBordismB (P.incl ∘ Q.incl) (P.isDomain_incl.1.comp Q.isDomain_incl.1)
    (P.isDomain_incl.2.1.comp Q.isDomain_incl.2.1) fun x =>
      Manifold.Orientation.PreservesAt.comp (P.isDomain_incl.2.2.2 _) (Q.isDomain_incl.2.2.2 x)
        ((P.isDomain_incl.2.1 _).mdifferentiableAt (by simp))
        ((Q.isDomain_incl.2.1 x).mdifferentiableAt (by simp))

/-- A piece of an oriented manifold is a piece in the unoriented sense. -/
noncomputable def forget (P : OrientedPiece o A B) : Piece I X A.forget B.forget where
  toBordismB := P.toBordismB.forget
  incl := P.incl
  contMDiff_incl := P.isDomain_incl.2.1
  injective_incl := P.isDomain_incl.1
  bijective_mfderiv_incl := P.bijective_mfderiv_incl

/-- The embedding of a piece preserves orientation. -/
theorem preserves_incl (P : OrientedPiece o A B) : P.orientation.Preserves o P.incl :=
  P.isDomain_incl.2.2.2

/-- The embedding of a piece with points is no embedding of a piece for the opposite orientation of
the manifold. -/
theorem not_isDomain_neg (P : OrientedPiece o A B) [Nonempty P.carrier] :
    ¬ IsDomain (-o) P.toBordismB P.incl := fun h =>
  (P.isDomain_incl.2.2.2 (Classical.arbitrary P.carrier)).not_neg (h.2.2.2 _)

/-- Two pieces with the same points, whose collars agree, are equivalent as bordisms. -/
theorem equiv_of_range_eq (P Q : OrientedPiece o A B) (h : range P.incl = range Q.incl)
    (hin : P.incl ∘ P.inCollar = Q.incl ∘ Q.inCollar)
    (hout : P.incl ∘ P.outCollar = Q.incl ∘ Q.outCollar) : P.toBordismB.Equiv Q.toBordismB :=
  P.equiv_of_range_eq Q h ⟨1, one_pos, fun p _ => congrFun hin p⟩
    ⟨1, one_pos, fun p _ => congrFun hout p⟩

/-- The closed unit disc is a piece of the plane, from the empty manifold to the unit circle. -/
noncomputable def disc : OrientedPiece (Manifold.Orientation.euclidean 2)
    (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.sphere 1) :=
  .ofPreserves roundDisc roundDiscVal isSmoothDomain_roundDiscVal.injective
    isSmoothDomain_roundDiscVal.contMDiff preserves_roundDiscVal

/-- Its points are those of the closed unit disc. -/
theorem range_disc_incl : range disc.incl = Metric.closedBall 0 1 := range_roundDiscVal

/-- Its outgoing end is the unit circle. -/
theorem disc_incl_outCollar (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    disc.incl (disc.outCollar (Manifold.halfLineMk 0, z)) = z := by
  refine (roundDiscVal_outCollar _ z).trans ?_
  simp [Manifold.halfLineMk]

end Published2.OrientedPieceSanity
