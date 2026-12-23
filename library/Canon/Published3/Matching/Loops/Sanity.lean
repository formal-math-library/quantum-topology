/-
Tests for the number of loops of two perfect matchings.
-/
import Canon.Published3.Matching.Loops
import Canon.BarNatan.ArcDiagram
import Canon.Lemmas.Perm.InvolutionPair
import Canon.Lemmas.Tangle.ResolveSemantics

/-!
# Tests for the loops of two perfect matchings

* Two matchings of `2 n` points form at most `n` loops, and exactly `n` loops if and only if they
  are equal.  The number does not depend on the order of the two matchings.
* Of the three matchings of four points, two different ones form one loop.
* The number of circles `Diagram.PD.numCircles` of a smoothed link diagram is the number of loops of
  its edges and of its smoothing arcs.
* The composition `BarNatan.ArcDiagram.subst` of a wiring diagram without inputs and one without
  output points creates these loops.
-/

namespace Published3.MatchingLoopsSanity

open Equiv Diagram BarNatan

variable {X : Type*}

/-- The order of the two matchings does not matter. -/
theorem matchingLoops_comm (a b : X → X) : matchingLoops a b = matchingLoops b a := by
  have h : (fun x y => y = a x ∨ y = b x) = fun x y => y = b x ∨ y = a x := by
    funext x y
    exact propext or_comm
  unfold matchingLoops StateCircles.numCircles StateCircles.circleSetoid
  rw [h]

section Finite

variable [Fintype X] [DecidableEq X] {a b : Perm X} (ha : ∀ x, a (a x) = x) (ha' : ∀ x, a x ≠ x)
  (hb : ∀ x, b (b x) = x) (hb' : ∀ x, b x ≠ x)

include ha ha' hb hb'

/-- Going along the arcs of two matchings in turn runs through every loop twice, once in each
direction. -/
theorem two_mul_matchingLoops : 2 * matchingLoops a b = numCycles (b * a) :=
  (numCycles_mul_eq ha ha' hb hb').symm

/-- Two matchings of `2 n` points form at most `n` loops. -/
theorem two_mul_matchingLoops_le : 2 * matchingLoops a b ≤ Fintype.card X :=
  StateCircles.two_mul_numCircles_le ha ha' hb hb'

/-- Two matchings of `2 n` points form `n` loops if and only if they are equal. -/
theorem two_mul_matchingLoops_eq_iff : 2 * matchingLoops a b = Fintype.card X ↔ b = a :=
  StateCircles.two_mul_numCircles_eq_iff ha ha' hb hb'

end Finite

/-- The matchings of four points that join `0` to `1`, to `2` and to `3`. -/
def fourPoints : Fin 3 → Perm (Fin 4) :=
  ![swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2]

/-- Two of the three matchings of four points form two loops if they are equal, and one loop
otherwise. -/
theorem matchingLoops_fourPoints (i j : Fin 3) :
    matchingLoops (fourPoints i) (fourPoints j) = if i = j then 2 else 1 := by
  have h : ∀ i, (∀ x, fourPoints i (fourPoints i x) = x) ∧ ∀ x, fourPoints i x ≠ x := by decide
  have h' : ∀ i j, numCycles (fourPoints j * fourPoints i) = 2 * if i = j then 2 else 1 := by decide
  have := two_mul_matchingLoops (h i).1 (h i).2 (h j).1 (h j).2
  rw [h' i j] at this
  exact Nat.eq_of_mul_eq_mul_left two_pos this

/-- The circles of a state of a link diagram are the loops that the edges and the smoothing arcs
form, and the components without crossings. -/
theorem numCircles_eq_matchingLoops (D : PD) (s : D.State) :
    D.numCircles s = matchingLoops D.edge (D.smooth s) + D.loops :=
  D.numCircles_eq s

section Composition

variable {k : ℕ}

/-- A matching of the `k` ends of a disk, as a wiring diagram without inputs. -/
def inside (a : Fin k → Fin k) (ha : ∀ x, a (a x) = x) (ha' : ∀ x, a x ≠ x) :
    ArcDiagram (Fin 0) (fun i => i.elim0) k where
  pair := Sum.map a id
  pair_pair := by
    rintro (q | ⟨i, _⟩)
    · exact congrArg Sum.inl (ha q)
    · exact i.elim0
  pair_ne := by
    rintro (q | ⟨i, _⟩) h
    · exact ha' q (Sum.inl_injective h)
    · exact i.elim0
  loops := 0

/-- A matching of the `k` points of the only input of a wiring diagram without output points. -/
def outside (b : Fin k → Fin k) (hb : ∀ x, b (b x) = x) (hb' : ∀ x, b x ≠ x) :
    ArcDiagram (Fin 1) (fun _ => k) 0 where
  pair := Sum.map id (Sigma.map id fun _ => b)
  pair_pair := by
    rintro (q | ⟨i, p⟩)
    · exact q.elim0
    · exact congrArg (fun p => (Sum.inr ⟨i, p⟩ : ArcEnd (Fin 1) (fun _ => k) 0)) (hb p)
  pair_ne := by
    rintro (q | ⟨i, p⟩) h
    · exact q.elim0
    · exact hb' p (eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2)
  loops := 0

/-- The curves of two involutions are the classes of the equivalence relation that they generate. -/
theorem curveSetoid_iff {Z : Type*} {a b : Z → Z} (ha : Function.Involutive a)
    (hb : Function.Involutive b) (x y : Z) :
    curveSetoid ha hb x y ↔ Relation.EqvGen (fun x y => y = b x ∨ y = a x) x y :=
  ((Setoid.comm' _).trans (or_congr Perm.sameCycle_comm Perm.sameCycle_comm)).trans
    (InvolutionPair.circleRel_iff_eqvGen (e := hb.toPerm) (a := ha.toPerm) hb ha x y)

/-- The composition of wiring diagrams that fills the only input of one matching with the other
creates the loops of the two matchings. -/
theorem loops_subst (a b : Fin k → Fin k) (ha : ∀ x, a (a x) = x) (ha' : ∀ x, a x ≠ x)
    (hb : ∀ x, b (b x) = x) (hb' : ∀ x, b x ≠ x) :
    ((outside b hb hb').subst fun _ => inside a ha ha').loops = matchingLoops a b := by
  let D := outside b hb hb'
  let E : Fin 1 → ArcDiagram (Fin 0) (fun i => i.elim0) k := fun _ => inside a ha ha'
  -- the place of a marked point
  let f : ArcDiagram.SubstEnd (Fin 1) (fun _ => k) 0 (fun _ => Fin 0) (fun _ i => i.elim0) →
      Fin k := Sum.elim (Sum.elim Fin.elim0 Sigma.snd)
        fun y => Sum.elim id (fun z => z.1.elim0) y.2
  have hf : ∀ z, f (ArcDiagram.substSeam z) = f z := by
    rintro ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩)
    · exact q.elim0
    · rfl
    · rfl
    · exact y.1.elim0
  have hf' : ∀ z, f (ArcDiagram.substArc D E z) = a (f z) ∨
      f (ArcDiagram.substArc D E z) = b (f z) := by
    rintro ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩)
    · exact q.elim0
    · exact .inr rfl
    · exact .inl rfl
    · exact y.1.elim0
  have hs : ∀ z : ArcDiagram.SubstEnd (Fin 1) (fun _ => k) 0 (fun _ => Fin 0) (fun _ i => i.elim0),
      ArcDiagram.substSeam z ≠ z := by
    rintro ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩)
    · exact q.elim0
    · exact Sum.inr_ne_inl
    · exact Sum.inl_ne_inr
    · exact y.1.elim0
  let R := curveSetoid (ArcDiagram.substArc_involutive D E) ArcDiagram.substSeam_involutive
  have hR (z z') : R z z' ↔ _ := curveSetoid_iff _ _ z z'
  have arc (z) : R z (ArcDiagram.substArc D E z) := (hR _ _).2 (.rel _ _ (.inr rfl))
  have seam (z) : R z (ArcDiagram.substSeam z) := (hR _ _).2 (.rel _ _ (.inl rfl))
  have h₁ (z z') (h : R z z') : StateCircles.circleSetoid a b (f z) (f z') := by
    rw [hR] at h
    induction h with
    | rel z z' h =>
      rcases h with rfl | rfl
      · rw [hf]
      · exact .rel _ _ (hf' z)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  have h₂ (p p' : Fin k) (h : StateCircles.circleSetoid a b p p') :
      R (.inl (.inr ⟨0, p⟩)) (.inl (.inr ⟨0, p'⟩)) := by
    induction h with
    | rel p p' h =>
      rcases h with rfl | rfl
      · exact R.trans (R.trans (seam _) (arc _)) (seam _)
      · exact arc (.inl (.inr ⟨0, p⟩))
    | refl => exact R.refl _
    | symm _ _ _ ih => exact R.symm ih
    | trans _ _ _ _ _ ih ih' => exact R.trans ih ih'
  have e : D.SubstLoop E ≃ Quotient (StateCircles.circleSetoid a b) :=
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
          · exact y.1.elim0
      right_inv := fun c => Quotient.inductionOn c fun _ => rfl }
  have h : Fintype.card (D.SubstLoop E) = matchingLoops a b :=
    (Nat.card_eq_fintype_card).symm.trans (Nat.card_congr e)
  simpa [ArcDiagram.subst, D, E, outside, inside] using h

end Composition

end Published3.MatchingLoopsSanity
