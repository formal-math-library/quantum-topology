/-
Tests for closures of virtual tangle diagrams.
-/
import Canon.Published3.VirtualTangle.CloseUp
import Canon.Published3.VirtualTangle.Resolution
import Canon.Published3.Matching.Loops.Sanity
import Canon.Lemmas.BarNatan.SubstAssoc
import Canon.Lemmas.Links3.VirtualTangle.CloseUpPlane

/-!
# Tests for closures of virtual tangle diagrams

* A closure has the crossings of the diagram, with the same strands on top.
* The circles of a state of a closure are those that the arcs of the state of the diagram form with
  the outer arcs, and those that were there.  So the closures determine how many circles every
  matching of the ends closes up to.
* The numerator and the denominator of a plane tangle diagram with four ends are closures.
* Two arcs without crossings are closed up to two curves by one of the three pairings of the four
  ends, and to one curve by the other two.
-/

namespace Published3.VirtualTangleDiagram.CloseUpSanity

open BarNatan Published3.MatchingLoopsSanity

variable {k : ℕ} {b : Fin k → Fin k} (hb : ∀ q, b (b q) = q) (hb' : ∀ q, b q ≠ q)

/-- When a diagram without inputs is closed up along `b`, its arcs and the outer arcs form closed
curves, besides those that were there. -/
theorem loops_subst_outerArcs {κ : Type} [Fintype κ] [DecidableEq κ] [IsEmpty κ] {ls : κ → ℕ}
    (A : ArcDiagram κ ls k) :
    ((outerArcs b hb hb').subst fun _ => A).loops = A.loops + matchingLoops A.outerPair b := by
  let D := outerArcs b hb hb'
  let E : Fin 1 → ArcDiagram κ ls k := fun _ => A
  -- the place of a marked point
  let f : ArcDiagram.SubstEnd (Fin 1) (fun _ => k) 0 (fun _ => κ) (fun _ => ls) → Fin k :=
    Sum.elim (Sum.elim Fin.elim0 Sigma.snd) fun y => Sum.elim id (fun z => isEmptyElim z.1) y.2
  have hf : ∀ z, f (ArcDiagram.substSeam z) = f z := by
    rintro ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩)
    · exact q.elim0
    · rfl
    · rfl
    · exact isEmptyElim y.1
  have hA (i : Fin 1) (p : Fin k) : ArcDiagram.substArc D E (.inr ⟨i, .inl p⟩) =
      .inr ⟨i, .inl (A.outerPair p)⟩ :=
    congrArg (fun x => (.inr ⟨i, x⟩ : ArcDiagram.SubstEnd (Fin 1) (fun _ => k) 0 (fun _ => κ)
      fun _ => ls)) (A.inl_outerPair p).symm
  have hf' : ∀ z, f (ArcDiagram.substArc D E z) = A.outerPair (f z) ∨
      f (ArcDiagram.substArc D E z) = b (f z) := by
    rintro ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩)
    · exact q.elim0
    · exact .inr rfl
    · exact .inl (congrArg f (hA i p))
    · exact isEmptyElim y.1
  have hs : ∀ z : ArcDiagram.SubstEnd (Fin 1) (fun _ => k) 0 (fun _ => κ) (fun _ => ls),
      ArcDiagram.substSeam z ≠ z := by
    rintro ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩)
    · exact q.elim0
    · exact Sum.inr_ne_inl
    · exact Sum.inl_ne_inr
    · exact isEmptyElim y.1
  let R := curveSetoid (ArcDiagram.substArc_involutive D E) ArcDiagram.substSeam_involutive
  have hR (z z') : R z z' ↔ _ := curveSetoid_iff _ _ z z'
  have arc (z) : R z (ArcDiagram.substArc D E z) := (hR _ _).2 (.rel _ _ (.inr rfl))
  have seam (z) : R z (ArcDiagram.substSeam z) := (hR _ _).2 (.rel _ _ (.inl rfl))
  have h₁ (z z') (h : R z z') : StateCircles.circleSetoid A.outerPair b (f z) (f z') := by
    rw [hR] at h
    induction h with
    | rel z z' h =>
      rcases h with rfl | rfl
      · rw [hf]
      · exact .rel _ _ (hf' z)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  have h₂ (p p' : Fin k) (h : StateCircles.circleSetoid A.outerPair b p p') :
      R (.inl (.inr ⟨0, p⟩)) (.inl (.inr ⟨0, p'⟩)) := by
    induction h with
    | rel p p' h =>
      rcases h with rfl | rfl
      · exact R.trans (R.trans (seam _) (hA 0 p ▸ arc (.inr ⟨0, .inl p⟩))) (seam _)
      · exact arc (.inl (.inr ⟨0, p⟩))
    | refl => exact R.refl _
    | symm _ _ _ ih => exact R.symm ih
    | trans _ _ _ _ _ ih ih' => exact R.trans ih ih'
  have e : D.SubstLoop E ≃ Quotient (StateCircles.circleSetoid A.outerPair b) :=
    { toFun := fun c => Quotient.map f h₁ c.1
      invFun := Quotient.lift (fun p => ⟨Quotient.mk _ (.inl (.inr ⟨0, p⟩)), fun z _ => hs z⟩)
        fun p p' h => Subtype.ext (Quotient.sound (h₂ p p' h))
      left_inv := by
        rintro ⟨c, hc⟩
        induction c using Quotient.inductionOn with
        | h z =>
          refine Subtype.ext (Quotient.sound ?_)
          rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
          · exact q.elim0
          · obtain rfl : i = 0 := Subsingleton.elim _ _
            exact R.refl _
          · obtain rfl : i = 0 := Subsingleton.elim _ _
            exact seam _
          · exact isEmptyElim y.1
      right_inv := fun c => Quotient.inductionOn c fun _ => rfl }
  have h : Fintype.card (D.SubstLoop E) = matchingLoops A.outerPair b :=
    (Nat.card_eq_fintype_card).symm.trans (Nat.card_congr e)
  change 0 + ∑ _ : Fin 1, A.loops + Fintype.card (D.SubstLoop E) = _
  rw [Fin.sum_univ_one, zero_add]
  convert congrArg (A.loops + ·) h

/-- The crossings of a diagram, in its closure. -/
def crossing (D : VirtualTangleDiagram k) :
    Fin D.numCrossings ≃ Fin (closeUp b hb hb' D).numCrossings :=
  (Equiv.uniqueSigma fun _ : Fin 1 => Fin D.numCrossings).symm.trans finSigmaFinEquiv

/-- A closed diagram has the crossings of the diagram. -/
theorem numCrossings_closeUp (D : VirtualTangleDiagram k) :
    (closeUp b hb hb' D).numCrossings = D.numCrossings :=
  Fin.sum_univ_one fun _ => D.numCrossings

/-- The circles of a state of the closed diagram: those that the arcs of the state of the diagram
form with the outer arcs, and the closed curves that were there. -/
theorem loops_resolution_closeUp (D : VirtualTangleDiagram k)
    (s : Fin (closeUp b hb hb' D).numCrossings → Bool) :
    ((closeUp b hb hb' D).resolution s).loops =
      (D.resolution (s ∘ crossing hb hb' D)).loops +
        matchingLoops (D.stateMatching (s ∘ crossing hb hb' D)) b := by
  let e := finSigmaFinEquiv (n := fun _ : Fin 1 => D.numCrossings)
  let F (i : Fin 1) (j : Fin D.numCrossings) :=
    (crossingSmoothing (D.oddOver j) (s (e ⟨i, j⟩))).toArcDiagram
  have h1 := ArcDiagram.reindex_subst e ((outerArcs b hb hb').subst fun _ => D.arcs)
    fun p => F p.1 p.2
  have h2 := ArcDiagram.subst_assoc (outerArcs b hb hb') (fun _ => D.arcs) F
  have h3 : (fun c => (crossingSmoothing ((closeUp b hb hb' D).oddOver c) (s c)).toArcDiagram) =
      fun c => F (e.symm c).1 (e.symm c).2 := funext fun c =>
    congrArg (fun c' => (crossingSmoothing ((closeUp b hb hb' D).oddOver c) (s c')).toArcDiagram)
      (e.apply_symm_apply c).symm
  have h4 : (fun i => D.arcs.subst (F i)) = fun _ => D.resolution (s ∘ crossing hb hb' D) :=
    funext fun i => by rw [Subsingleton.elim i 0]; rfl
  have : IsEmpty (Σ _ : Fin D.numCrossings, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
  refine (congrArg (fun E => (ArcDiagram.subst (closeUp b hb hb' D).arcs E).loops) h3).trans
    ((congrArg ArcDiagram.loops h1).trans ((congrArg ArcDiagram.loops h2).trans ?_))
  rw [h4]
  exact loops_subst_outerArcs hb hb' _

/-- The strands on top stay the same. -/
theorem oddOver_closeUp (D : VirtualTangleDiagram k) (c : Fin D.numCrossings) :
    (closeUp b hb hb' D).oddOver (finSigmaFinEquiv (⟨0, c⟩ : Σ _ : Fin 1, Fin D.numCrossings)) =
      D.oddOver c :=
  congrArg (fun x : Σ _ : Fin 1, Fin D.numCrossings => D.oddOver x.2)
    (finSigmaFinEquiv.symm_apply_apply _)

/-- Without crossings, the arcs of a diagram and the outer arcs form closed curves, besides those
that were there. -/
theorem loops_closeUp (A : ArcDiagram (Fin 0) (fun _ => 4) k) :
    (closeUp b hb hb' ⟨0, A, Fin.elim0⟩).arcs.loops = A.loops + matchingLoops A.outerPair b :=
  loops_subst_outerArcs hb hb' A

/-- The numerator of a plane tangle diagram joins its ends in the pairs `0 1` and `2 3`. -/
theorem isIso_numerator (T : TangleB.PD 2 2) :
    (closeUp ![1, 0, 3, 2] (by decide) (by decide) (ofPlane T)).IsIso
      (ofPD (Diagram.numerator T)) :=
  Links.CloseUp.isIso_numerator T

/-- The denominator of a plane tangle diagram joins its ends in the pairs `0 3` and `1 2`. -/
theorem isIso_denominator (T : TangleB.PD 2 2) :
    (closeUp ![3, 2, 1, 0] (by decide) (by decide) (ofPlane T)).IsIso
      (ofPD (Diagram.denominator T)) :=
  Links.CloseUp.isIso_denominator T

/-- The diagram of two arcs, from the end `0` to the end `1` and from the end `2` to the end `3`. -/
def twoArcs : VirtualTangleDiagram 4 where
  numCrossings := 0
  arcs := ⟨Sum.map (fourPoints 0) id, by decide, by decide, 0⟩
  oddOver := Fin.elim0

/-- Its closure along the pairing `0 1 | 2 3` of the ends has two components, and the closures along
the two other pairings have one. -/
theorem loops_closeUp_twoArcs (i : Fin 3) :
    (closeUp (fourPoints i) (by decide +revert) (by decide +revert) twoArcs).arcs.loops =
      if i = 0 then 2 else 1 := by
  refine (loops_closeUp _ _ _).trans ((zero_add _).trans ?_)
  refine (matchingLoops_fourPoints 0 i).trans ?_
  simp only [eq_comm]

end Published3.VirtualTangleDiagram.CloseUpSanity
