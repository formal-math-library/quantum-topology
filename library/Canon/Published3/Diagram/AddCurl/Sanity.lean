/-
Tests for curls added to oriented link diagrams.
-/
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.Homfly.Examples
import Canon.Published2.CurlMove.Sanity
import Canon.Published3.Diagram.AddCurl

/-!
# Tests for curls added to oriented link diagrams

* The diagram with the curl differs from the old one by an oriented first Reidemeister move of the
  form given by the turning sense and the sign, and the writhe changes by the sign of the curl.
* The curl lies on the given arc or replaces the given component without crossings; the other
  components without crossings keep their directions.
* The diagrams of the unknot with two crossings that arise from the one with one crossing depend on
  the turning sense of the loop.
-/

namespace Published3.AddCurlSanity

open Diagram LinkPoly Published2.CurlMove

variable (X : Σ D : PD, D.Orientation)

/-! ### The first Reidemeister move -/

/-- The components without crossings other than the one that gets the curl stay, with their
directions. -/
theorem card_loopDir (l : Fin X.1.loops) (ccw positive b : Bool) :
    (Finset.univ.filter fun i =>
        (addOrientedCurl X (.inr l) ccw positive).2.loopDir i = b).card +
      (if X.2.loopDir l = b then 1 else 0) =
      (Finset.univ.filter fun i => X.2.loopDir i = b).card := by
  have key : ∀ {m : ℕ} (f : Fin m → Bool) (l : Fin m),
      (Finset.univ.filter fun j => f (((l.cast (Nat.sub_add_cancel l.pos).symm).succAbove j).cast
        (Nat.sub_add_cancel l.pos)) = b).card + (if f l = b then 1 else 0) =
        (Finset.univ.filter fun i => f i = b).card := by
    intro m f l
    cases m with
    | zero => exact l.elim0
    | succ m =>
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ l, add_comm]
      rfl
  exact key X.2.loopDir l

/-- The diagram with the curl differs from the diagram by an oriented first Reidemeister move that
adds the curl. -/
theorem isOrientedMove (place : X.1.Dart ⊕ Fin X.1.loops) (ccw positive : Bool) :
    PD.IsOrientedMove (.inl (ccw, ccw != positive)) X (addOrientedCurl X place ccw positive) ∧
      PD.LoopsAmong (addOrientedCurl X place ccw positive) X := by
  have h0 : (addOrientedCurl X place ccw positive).2.out (Fin.last X.1.numCrossings, 0) = ccw :=
    (directions_last 0).trans (by cases ccw <;> rfl)
  refine ⟨⟨(Fin.last X.1.numCrossings, 0), CurlMoveSanity.edge_add_last _ _ _, h0, ?_, Fin.castSucc,
    fun _ => 0, CurlMoveSanity.erasesVia_add _ _ _, fun x i => ?_⟩, fun b => ?_⟩
  · rw [h0]
    cases ccw
    · exact (CurlMoveSanity.isOver_add_last _ _ _ 1).trans (by cases positive <;> rfl)
    · exact (CurlMoveSanity.isOver_add_last _ _ _ 0).trans (by cases positive <;> rfl)
  · change directions X.2.out ccw (x.castSucc, i + 0) = _
    rw [add_zero]
    exact directions_liftDart (x, i)
  · cases place with
    | inl d => exact le_rfl
    | inr l => exact (Nat.le_add_right _ _).trans_eq (card_loopDir X l ccw positive b)

/-- The curl lies on the arc through the given dart. -/
theorem edge_fst (d : X.1.Dart) (ccw positive : Bool) :
    ((addOrientedCurl X (.inl d) ccw positive).1.edge (liftDart d)).1 = Fin.last X.1.numCrossings ∧
      ((addOrientedCurl X (.inl d) ccw positive).1.edge (liftDart (X.1.edge d))).1 =
        Fin.last X.1.numCrossings := by
  change (arcs X.1.edge _ (liftDart d)).1 = _ ∧ (arcs X.1.edge _ (liftDart (X.1.edge d))).1 = _
  beta_reduce
  split_ifs
  · rw [arcs_liftDart, arcs_liftDart, if_pos rfl, if_neg (X.1.edge_ne d), if_pos rfl]
    exact ⟨rfl, rfl⟩
  · rw [arcs_liftDart, arcs_liftDart, if_neg (X.1.edge_ne d).symm, X.1.edge_edge, if_pos rfl,
      if_pos rfl]
    exact ⟨rfl, rfl⟩

/-- The curl changes the writhe by its sign. -/
theorem writhe_addOrientedCurl (place : X.1.Dart ⊕ Fin X.1.loops) (ccw positive : Bool) :
    (addOrientedCurl X place ccw positive).1.writhe (addOrientedCurl X place ccw positive).2 =
      X.1.writhe X.2 + if positive then 1 else -1 := by
  have h := (isOrientedMove X place ccw positive).1.writhe_curl
  have e' : ∀ a b : Bool, (a != (a != b)) = b := by decide
  rwa [e'] at h

/-! ### Examples -/

/-- A negative curl on an arc of the diagram of the unknot with one positive crossing.  If its loop
is passed clockwise it lies outside the loop that is there, and the diagram is the one with two
crossings joined by a bigon, where one strand passes over at both; if it is passed counterclockwise
it lies inside, and the diagram is another one. -/
theorem addOrientedCurl_kinkPos :
    (addOrientedCurl ⟨HomflyExample.kinkPos, HomflyExample.kinkPosO⟩ (.inl (⟨0, by decide⟩, 0))
        false false).1.Iso HomflyExample.twoCrossingUnknot ∧
      ¬ (addOrientedCurl ⟨HomflyExample.kinkPos, HomflyExample.kinkPosO⟩ (.inl (⟨0, by decide⟩, 0))
        true false).1.Iso HomflyExample.twoCrossingUnknot := by
  decide +kernel

/-- The curl may be put on an arc named by the end at which its strand arrives: the turning sense is
that of the strand. -/
theorem isOrientedMove_hopf :
    HomflyExample.hopfPosO.out (⟨0, by decide⟩, 1) = false ∧
      PD.IsOrientedMove (.inl (true, false)) ⟨HomflyExample.hopf, HomflyExample.hopfPosO⟩
        (addOrientedCurl ⟨HomflyExample.hopf, HomflyExample.hopfPosO⟩ (.inl (⟨0, by decide⟩, 1))
          true true) := by
  decide +kernel

/-- The round circle with a curl is the diagram of the unknot with one crossing of the same sign.
The two turning senses give the same diagram. -/
theorem addOrientedCurl_loops : ∀ ccw : Bool,
    (addOrientedCurl ⟨HomflyExample.loops 1, HomflyExample.loopsO 1⟩ (.inr ⟨0, Nat.one_pos⟩) ccw
        true).1.IsoCarrying HomflyExample.kinkPos
      (addOrientedCurl ⟨HomflyExample.loops 1, HomflyExample.loopsO 1⟩ (.inr ⟨0, Nat.one_pos⟩) ccw
        true).2.out HomflyExample.kinkPosO.out := by
  decide +kernel

end Published3.AddCurlSanity
