/-
Tests for the weight of a state of a virtual tangle diagram.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.KhovanovLoops
import Canon.Lemmas.Diagram.CircleCard
import Canon.LinkPoly.KauffmanBracket
import Canon.Published3.VirtualTangle.Resolution.Sanity
import Canon.Published3.VirtualTangle.StateWeight

/-!
# Tests for the weight of a state

* Examples: the two states of a crossing with four ends have the weights `u` and `v`, and those of
  the virtual Hopf link the weights `u * δ` and `v * δ`.
* A curl in a strand multiplies the state sum of the Kauffman bracket by `-A ^ 3` or by `-A ^ (-3)`.
* The weights of the states of a link diagram add up to its Kauffman bracket.
* Two records of one diagram have the same weights at corresponding states.
-/

namespace Published3.VirtualTangleDiagram.StateWeightSanity

open BarNatan BarNatan.TangleDiagram

/-! ### Examples -/

/-- The weight of a state of a diagram with one crossing. -/
theorem stateWeight_one {R : Type*} [CommRing R] {k : ℕ} (arcs : ArcDiagram (Fin 1) (fun _ => 4) k)
    (o : Fin 1 → Bool) (u v δ : R) (b : Bool) :
    stateWeight ⟨1, arcs, o⟩ u v δ (fun _ => b) =
      (if b then v else u) * δ ^ (resolution ⟨1, arcs, o⟩ fun _ => b).loops := by
  unfold stateWeight
  cases b <;> simp

/-- No closed curve arises from a crossing with four ends, so its two states have the weights of the
two smoothings. -/
theorem stateWeight_crossing (o b : Bool) (u v δ : ℤ) :
    stateWeight ⟨1, ArcDiagram.radial 4, fun _ => o⟩ u v δ (fun _ => b) = if b then v else u := by
  have h : (resolution ⟨1, ArcDiagram.radial 4, fun _ => o⟩ fun _ => b).loops = 0 := by
    decide +kernel +revert
  rw [stateWeight_one, h, pow_zero, mul_one]

/-- Both states of the virtual Hopf link are one closed curve. -/
theorem stateWeight_virtualHopfLink (b : Bool) (u v δ : ℤ) :
    stateWeight Sanity.virtualHopfLink u v δ (fun _ => b) = (if b then v else u) * δ := by
  refine (stateWeight_one _ _ u v δ b).trans ?_
  exact congrArg (fun n => (if b then v else u) * δ ^ n)
    (Sanity.loops_resolution_virtualHopfLink fun _ => b) |>.trans (by rw [pow_one])

/-- The arcs of a strand from the end `0` to the end `1` that crosses itself once. -/
def curlArcs : ArcDiagram (Fin 1) (fun _ => 4) 2 :=
  tableArcs 2 1 ![2, 5, 0, 4, 3, 1] (by decide) (by decide)

/-- In the Kauffman bracket a curl in a strand counts as the factor `-A ^ 3` or as its inverse. -/
theorem sum_stateWeight_curl (R : Type) [CommRing R] (A : Rˣ) (o : Bool) :
    ∑ b : Bool, stateWeight ⟨1, curlArcs, fun _ => o⟩ (A : R) (↑A⁻¹ : R)
      (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) (fun _ => b) = -(if o then (↑A⁻¹ : R) else A) ^ 3 := by
  have h : ∀ b : Bool, (resolution ⟨1, curlArcs, fun _ => o⟩ fun _ => b).loops =
      if o = b then 1 else 0 := by
    decide +kernel +revert
  have hA : (A : R) * ↑A⁻¹ = 1 := A.mul_inv
  rw [Fintype.sum_bool, stateWeight_one, stateWeight_one, h, h]
  cases o
  · simp
    linear_combination (-(↑A⁻¹ : R)) * hA
  · simp
    linear_combination (-(A : R)) * hA

/-! ### The Kauffman bracket -/

/-- For a link diagram the weights of all states add up to the Kauffman bracket. -/
theorem sum_stateWeight_ofPD {R : Type*} [CommRing R] (A : Rˣ) (Q : Diagram.PD) :
    ∑ s, stateWeight ⟨Q.numCrossings, ArcDiagram.ofPD Q, Q.oddOver⟩ (A : R) (↑A⁻¹ : R)
      (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) s = LinkPoly.bracketAt A Q := by
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : (resolution ⟨Q.numCrossings, ArcDiagram.ofPD Q, Q.oddOver⟩ s).loops =
      Q.numCircles s := by
    rw [Sanity.loops_resolution]
    exact (Fintype.card_congr (ArcDiagram.circleLoopEquiv Q s)).symm.trans (Q.card_circle s)
  unfold stateWeight
  rw [h]

/-! ### Two records of one diagram -/

/-- Two records of one diagram have the same weights at corresponding states. -/
theorem exists_stateWeight_eq_of_isIso {k : ℕ} {D D' : VirtualTangleDiagram k} (h : IsIso D D') :
    ∃ e : Fin D.numCrossings ≃ Fin D'.numCrossings, ∀ (u v δ : ℤ) (s : Fin D'.numCrossings → Bool),
      stateWeight D' u v δ s = stateWeight D u v δ (s ∘ e) := by
  obtain ⟨e, he⟩ := Sanity.exists_stateMatching_eq_of_isIso h
  have key : ∀ (s : Fin D'.numCrossings → Bool) (b : Bool),
      (Finset.univ.filter fun c => s c = b).card =
        (Finset.univ.filter fun c => (s ∘ e) c = b).card := fun s b =>
    (Finset.card_equiv e fun c => by simp).symm
  refine ⟨e, fun u v δ s => ?_⟩
  unfold stateWeight
  rw [(he s).2, key, key]

end Published3.VirtualTangleDiagram.StateWeightSanity
