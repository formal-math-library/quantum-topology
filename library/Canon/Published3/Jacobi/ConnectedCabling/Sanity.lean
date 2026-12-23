import Canon.Lemmas.Jacobi.Cabling.Basic
import Canon.Published3.Jacobi.ConnectedCabling
import Canon.Published3.Jacobi.SheetLift.Sanity

/-!
# Tests for the connected cabling operation

The operation sends the class of a diagram to the sum of its liftings. With one sheet it is the
identity. On one circle it is the operation of the library, hence multiplies the average over the
ways to place `m` legs on the circle by `n ^ m`, and the double cover of two parallel chords has
the value of the source.
-/

namespace Published3

namespace ConnectedCablingTest

open Jacobi Jacobi.TangleSpace Jacobi.SmallDiagram

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S] {κ : S → SiteKind} {s : S}

/-- The value on the class of a diagram: the sum of its liftings. -/
theorem connectedCabling_of (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (n : ℕ)
    [NeZero n] (D : TangleDiagram S) :
    connectedCabling k κ s hs n (of k κ D) = sheetLiftSum k κ s n D :=
  lift_of _ _ _ _ _ _ D

/-- The cover with one sheet. -/
theorem connectedCabling_one (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) :
    connectedCabling k κ s hs 1 = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hof D => rw [connectedCabling_of, SheetLiftTest.sheetLiftSum_one, LinearMap.id_apply]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]

/-- Diagrams without legs at the component are kept. -/
theorem connectedCabling_of_legs_eq_nil (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (n : ℕ) [NeZero n] (D : TangleDiagram S) (h : D.legs s = []) :
    connectedCabling k κ s hs n (of k κ D) = of k κ D :=
  (connectedCabling_of hs n D).trans (SheetLiftTest.sheetLiftSum_of_legs_eq_nil κ D h)

/-- The double cover of two parallel chords on a circle. -/
theorem connectedCabling_parallelChords :
    connectedCabling k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl) 2
        (of k _ parallelChords) =
      12 • of k _ parallelChords + 4 • of k _ crossedChords :=
  (connectedCabling_of _ 2 _).trans SheetLiftTest.sheetLiftSum_parallelChords

/-- On one circle, the operation is the one of the library. -/
theorem connectedCabling_eq_cabling (n : ℕ) [NeZero n] :
    connectedCabling k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl) n = cabling k n := by
  refine LinearMap.ext fun x => ?_
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    have h : sheetChoices D () n = Finset.univ := Finset.filter_true_of_mem fun f _ l hl => by
      obtain ⟨s, hs⟩ := D.legs_cover l
      exact absurd hs hl
    rw [connectedCabling_of, cabling_of, sheetLiftSum, h]
    rfl
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]

/-- Bar-Natan, Le and Thurston, Lemma 3.7: the average over all ways to place the `m` legs of an
open diagram on the circle is multiplied by `n ^ m`. -/
theorem connectedCabling_symmetrizationAt {k : Type*} [Field k] [CharZero k] (n : ℕ) [NeZero n]
    (D : TangleDiagram Unit) :
    connectedCabling k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl) n
        (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
          (of k _ D)) =
      (n : k) ^ D.numLegs () •
        symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
          (of k _ D) := by
  rw [connectedCabling_eq_cabling]
  exact cabling_symmetrizationAt_of k n D

end ConnectedCablingTest

end Published3
