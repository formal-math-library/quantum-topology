import Canon.Lemmas.Diagram.Pieces
import Canon.Lemmas.Homfly.Examples
import Canon.Published3.ColoredJones.RotationNumber
import Mathlib.Data.ZMod.Basic

/-!
# Tests of the rotation number of a component

* The number does not depend on the dart at which one starts, and it changes its sign with the
  direction.
* Values: the closed braid of the trefoil, the two circles of the Hopf link, and a circle in the
  form of the figure eight.
-/

namespace Published3.DownwardDiagram

open Diagram LinkPoly

variable (X : DownwardDiagram)

/-- Property. The number is the same for all darts at which the component leaves a crossing. -/
theorem rotationNumber_opp_edge (d : X.toPD.Dart) :
    X.rotationNumber (X.toPD.opp (X.toPD.edge d)) = X.rotationNumber d :=
  Finset.sum_congr (Finset.filter_congr fun _ _ => Equiv.Perm.sameCycle_apply_left) fun _ _ => rfl

/-- Property. In the opposite direction the number has the opposite sign. -/
theorem rotationNumber_edge (d : X.toPD.Dart) :
    X.rotationNumber (X.toPD.edge d) = -X.rotationNumber d := by
  have hσ : ∀ a b : X.toPD.Dart, (X.toPD.oppPerm * X.toPD.edgePerm).SameCycle a b →
      (X.toPD.oppPerm * X.toPD.edgePerm).SameCycle (X.toPD.edge a) (X.toPD.edge b) :=
    fun _ _ => X.toPD.sameCycle_strand_edge
  have h := Finset.sum_equiv (s := Finset.univ.filter fun e =>
      (X.toPD.oppPerm * X.toPD.edgePerm).SameCycle (X.toPD.edge d) e)
    (t := Finset.univ.filter fun e => (X.toPD.oppPerm * X.toPD.edgePerm).SameCycle d e)
    (f := X.turns) (g := fun e => -X.turns e) X.toPD.edgePerm (fun e => ?_) fun e _ => ?_
  · rw [rotationNumber, h, Finset.sum_neg_distrib, rotationNumber]
  · rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
      ⟨fun h => ?_, fun h => ?_⟩
    · have := hσ _ _ h
      rwa [X.toPD.edge_edge] at this
    · have := hσ _ _ h
      rwa [PD.edgePerm_apply, X.toPD.edge_edge] at this
  · rw [PD.edgePerm_apply, X.turns_edge, neg_neg]

/-- Value. The closed braid of the trefoil, with two strands, turns twice. -/
theorem rotationNumber_trefoil (X : DownwardDiagram) (hX : X =
      { toPD := HomflyExample.trefoilRight
        orientation := HomflyExample.trefoilRightO
        turns := fun d : Fin 3 × ZMod 4 =>
          if d = (1, 2) ∨ d = (1, 3) then 1 else if d = (0, 0) ∨ d = (0, 1) then -1 else 0
        turns_edge := by decide
        regionTurns_eq := by decide }) (d : X.toPD.Dart) :
    X.rotationNumber d = if X.orientation.out d then 2 else -2 := by
  subst hX
  revert d
  decide +kernel

/-- Value. Each of the two circles of the Hopf link turns once. -/
theorem rotationNumber_hopf (X : DownwardDiagram) (hX : X =
      { toPD := HomflyExample.hopf
        orientation := HomflyExample.hopfNegO
        turns := fun d : Fin 2 × ZMod 4 =>
          if d = (0, 0) ∨ d = (0, 1) then 1 else if d = (1, 2) ∨ d = (1, 3) then -1 else 0
        turns_edge := by decide
        regionTurns_eq := by decide }) (d : X.toPD.Dart) :
    X.rotationNumber d = if X.orientation.out d then 1 else -1 := by
  subst hX
  revert d
  decide +kernel

/-- Value. A circle in the form of the figure eight turns zero times. -/
theorem rotationNumber_kink (X : DownwardDiagram) (hX : X =
      { toPD := HomflyExample.kinkPos
        orientation := HomflyExample.kinkPosO
        turns := fun d : Fin 1 × ZMod 4 => if d.2 = 0 ∨ d.2 = 2 then 1 else -1
        turns_edge := by decide
        regionTurns_eq := by decide }) (d : X.toPD.Dart) :
    X.rotationNumber d = 0 := by
  subst hX
  revert d
  decide +kernel

end Published3.DownwardDiagram
