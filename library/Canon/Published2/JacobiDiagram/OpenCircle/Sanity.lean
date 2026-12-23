import Canon.Published2.JacobiDiagram.OpenCircle
import Canon.Jacobi.LineClosure
import Canon.Lemmas.Jacobi.LineClosure
import Canon.Lemmas.Jacobi.StrandChords

/-!
# Tests for opening a circle of the skeleton

The map keeps every diagram and undoes the closing of an interval.  For a single circle its inverse
is the closing of the line of the library.  With a second interval in the skeleton there is no such
map: closing one of three strands identifies two diagrams that differ before.
-/

namespace Published2.JacobiDiagram.OpenCircleSanity

open Jacobi Jacobi.TangleDiagram Jacobi.TangleSpace Jacobi.SmallDiagram

section general

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {S : Type} [DecidableEq S]
  (κ : S → SiteKind) (x : S) (hx : κ x = SiteKind.circle)
  (hκ : ∀ t, t ≠ x → κ t = SiteKind.circle ∨ κ t = SiteKind.circledAsterisk)

/-- Opening a circle sends the class of a diagram to the class of the same diagram. -/
theorem openCircle_of (D : TangleDiagram S) :
    openCircle k κ x hx hκ (of k κ D) = of k (Function.update κ x SiteKind.interval) D :=
  cutCircle_of hx (Function.update_self x _ κ) hκ (fun _ ht => Function.update_of_ne ht _ κ) D

/-- The inverse closes the interval and keeps the diagram, too. -/
theorem openCircle_symm_of (D : TangleDiagram S) :
    (openCircle k κ x hx hκ).symm (of k (Function.update κ x SiteKind.interval) D) =
      of k κ D := by
  rw [LinearEquiv.symm_apply_eq, openCircle_of]

/-- The inverse is the map that closes the interval into a circle. -/
theorem openCircle_symm_eq (y : TangleSpace k (Function.update κ x SiteKind.interval))
    (h : ∀ t, κ t = Function.update κ x SiteKind.interval t ∨
      (Function.update κ x SiteKind.interval t = SiteKind.interval ∧ κ t = SiteKind.circle)) :
    (openCircle k κ x hx hκ).symm y = closeStrands k _ κ h y := rfl

end general

variable (k : Type*) [CommRing k]

/-- For one circle the inverse is the closing of the line. -/
theorem openCircle_lineClosure [Invertible (2 : k)] (y : LineSpace k) :
    openCircle k (fun _ : Unit => SiteKind.circle) () rfl (fun _ ht => absurd rfl ht)
      (lineClosure k y) = y := by
  induction y using TangleSpace.induction_on with
  | h0 =>
    rw [map_zero, map_zero]
    rfl
  | hof D =>
    rw [lineClosure_of]
    exact openCircle_of k (fun _ : Unit => SiteKind.circle) () rfl _ D
  | hadd a b ha hb =>
    rw [map_add, map_add, ha, hb]
    rfl
  | hsmul r a ha =>
    rw [map_smul, map_smul, ha]
    rfl

/-- The connected sum of the closures of two diagrams on a line is opened into the two diagrams, one
after the other. -/
theorem openCircle_lineClosure_mul [Invertible (2 : k)] (x y : LineSpace k) :
    openCircle k (fun _ : Unit => SiteKind.circle) () rfl (fun _ ht => absurd rfl ht)
      (lineClosure k x * lineClosure k y) = x * y := by
  rw [← lineClosure_mul]
  exact openCircle_lineClosure k (x * y)

/-- Two chords side by side and two nested chords agree on a circle, hence on the line. -/
theorem of_nestedChords [Invertible (2 : k)] :
    of k (Function.update (fun _ : Unit => SiteKind.circle) () SiteKind.interval) nestedChords =
      of k (Function.update (fun _ : Unit => SiteKind.circle) () SiteKind.interval)
        parallelChords := by
  rw [← openCircle_of k (fun _ : Unit => SiteKind.circle) () rfl (fun _ ht => absurd rfl ht),
    ← openCircle_of k (fun _ : Unit => SiteKind.circle) () rfl (fun _ ht => absurd rfl ht)]
  refine congrArg _ ?_
  rw [← lineClosure_of, ← lineClosure_of]
  exact lineClosure_of_nestedChords k

/-- The other components must not be intervals: of three strands the middle one is closed.  The
chord `0 — 1` followed by the chord `1 — 2` and the same chords in the other order have different
classes before, and one class after. -/
theorem not_injective_closeStrands [Nontrivial k]
    (h : ∀ t, ![SiteKind.interval, SiteKind.circle, SiteKind.interval] t = SiteKind.interval ∨
      (SiteKind.interval = SiteKind.interval ∧
        ![SiteKind.interval, SiteKind.circle, SiteKind.interval] t = SiteKind.circle)) :
    ¬ Function.Injective (closeStrands k (fun _ : Fin 3 => SiteKind.interval)
      ![SiteKind.interval, SiteKind.circle, SiteKind.interval] h) := by
  intro hinj
  refine of_stack_chord01_chord12_ne k (hinj ?_)
  rw [closeStrands_of, closeStrands_of]
  refine (of_iso ⟨Equiv.sumComm Empty Empty, Equiv.sumComm (Fin 2) (Fin 2), ?_, fun s => ?_⟩).symm
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v | v, i⟩ | l
    · exact v.elim
    · exact v.elim
    · rcases l with l | l <;> fin_cases l <;> rfl
  · fin_cases s
    · exact rfl
    · exact ⟨1, rfl⟩
    · exact rfl

end Published2.JacobiDiagram.OpenCircleSanity
