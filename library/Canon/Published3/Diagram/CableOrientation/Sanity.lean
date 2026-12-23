/-
Tests for the parallel orientation of a blackboard cable.
-/
import Canon.Published3.Diagram.CableOrientation
import Canon.Diagram.Cable.Sanity
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.CableWrithe

namespace Published3

namespace CableOrientationSanity

open Diagram Diagram.Example

variable {P : PD} (o : P.Orientation) (m : P.Component → ℕ)

/-! ### Directions of the strands -/

/-- The cable of the left-handed trefoil with one copy is the trefoil, directed as before: at every
crossing the strands leave at the darts `2` and `3`. -/
theorem out_trefoil_one :
    (List.finRange 3).map (fun c : Fin 3 =>
        (List.finRange 4).map fun i : Fin 4 =>
          (cableOrientation trefoilLeftOrientation fun _ => 1).out (c, (i : ZMod 4))) =
      List.replicate 3 [false, false, true, true] := by
  decide +kernel

/-- The component of the Hopf link with the first multiplicity is doubled.  Both copies run in the
same direction: at both crossings with the other component, which have the sign `1`, and there are
no crossings of the copies with each other. -/
theorem sign_hopf_two_one :
    (List.finRange 4).map ((hopf.cable (PD.CableSanity.hopfMult 2 1)).sign
      (cableOrientation hopfOrientation (PD.CableSanity.hopfMult 2 1))) = [1, 1, 1, 1] := by
  decide +kernel

/-- A crossing of the cable has the sign of the crossing of the diagram that it replaces. -/
theorem sign_cableOrientation (c : (P.cable m).Crossing) :
    (P.cable m).sign (cableOrientation o m) c = P.sign o (P.cableTriple m c).1 :=
  rfl

/-- The writhe of the cable with `k` copies of every component is `k ^ 2` times the writhe of the
diagram. -/
theorem writhe_cableOrientation (k : ℕ) :
    (P.cable fun _ => k).writhe (cableOrientation o fun _ => k) = (k : ℤ) ^ 2 * P.writhe o :=
  P.writhe_cable_const o k _ fun _ => rfl

/-- When the diagram is directed the other way, so are all strands of the cable. -/
theorem out_cableOrientation_of_reverse (o' : P.Orientation) (h : ∀ d, o'.out d = !o.out d)
    (x : (P.cable m).Dart) :
    (cableOrientation o' m).out x = !(cableOrientation o m).out x :=
  h _

/-! ### Circles without crossings -/

/-- Among the circles without crossings of the cable those with the direction `false` are the
copies of the circles of the diagram with this direction. -/
theorem card_loopDir_false :
    (Finset.univ.filter fun l => (cableOrientation o m).loopDir l = false).card =
      ∑ k, if o.loopDir k then 0 else m (P.loopComponent k) := by
  have hsum : ∀ F : P.Component → ℕ, ∑ k, F (P.loopComponent k) ≤ ∑ i, F i := fun F =>
    (Nat.le_add_left _ _).trans_eq (Fintype.sum_sum_type F).symm
  have hle : (∑ k, if o.loopDir k then 0 else m (P.loopComponent k)) ≤ (P.cable m).loops := by
    refine (Finset.sum_le_sum fun k _ => ?_).trans (hsum fun i =>
      if ∀ d : P.Dart, P.componentOf d = i → ¬ P.InCable m d.1 then m i else 0)
    have hk : ∀ d : P.Dart, P.componentOf d = P.loopComponent k → ¬ P.InCable m d.1 :=
      fun d hd => absurd hd Sum.inl_ne_inr
    rw [if_pos hk]
    split_ifs
    · exact Nat.zero_le _
    · exact le_rfl
  have h : ∀ l : Fin (P.cable m).loops, (cableOrientation o m).loopDir l = false ↔
      (l : ℕ) < ∑ k, if o.loopDir k then 0 else m (P.loopComponent k) := fun l => by
    simp [cableOrientation]
  simp only [h]
  rw [Fin.card_filter_val_lt, min_eq_right hle]

/-- Three copies of two circles with opposite directions. -/
theorem loopDir_unlink :
    (List.finRange 6).map (cableOrientation (unlinkOrientation 2 fun k => k == 0)
      fun _ => 3).loopDir = [false, false, false, true, true, true] := by
  decide +kernel

end CableOrientationSanity

end Published3
