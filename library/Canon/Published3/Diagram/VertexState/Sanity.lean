import Canon.Published3.Diagram.VertexState
import Canon.Lemmas.Homfly.Examples

/-!
# Tests of the states of the vertex model

* At each crossing the charges of the two strands are unchanged, or the strands exchange them.
* The directions of an oriented link diagram are a state, and so are the opposite directions of
  a state.
* The numbers of states of a kink, the Hopf link and the trefoil.
* Directions of the arcs of the Hopf link that let all charge flow from one crossing to the other
  are no state.
-/

namespace Published3

open Diagram LinkPoly.HomflyExample

/-- Property. Directions of the arcs are a state when at each crossing both strands keep their
charges, or both exchange them: each strand then has one direction at its two ends, into the
crossing or out of it, and the other strand has the other one. -/
theorem isVertexState_iff (D : PD) (σ : D.Dart → Bool) :
    IsVertexState D σ ↔ (∀ d, σ (D.edge d) = !σ d) ∧
      ∀ c, (∀ i, σ (c, i + 2) = !σ (c, i)) ∨
        ∀ i, σ (c, i + 2) = σ (c, i) ∧ σ (c, i + 1) = !σ (c, i) := by
  have h : ∀ f : ZMod 4 → Bool, (Finset.univ.filter fun i => f i).card = 2 ↔
      (∀ i, f (i + 2) = !f i) ∨ ∀ i, f (i + 2) = f i ∧ f (i + 1) = !f i := by decide
  exact and_congr_right fun _ => forall_congr' fun c => h fun i => σ (c, i)

/-- Example. The directions of the strands of an oriented link diagram are a state. -/
theorem isVertexState_out (D : PD) (o : D.Orientation) : IsVertexState D o.out :=
  (isVertexState_iff D _).2 ⟨o.out_edge, fun c => Or.inl fun i => o.out_opp (c, i)⟩

/-- Property. The opposite directions of a state are a state. -/
theorem isVertexState_not {D : PD} {σ : D.Dart → Bool} (h : IsVertexState D σ) :
    IsVertexState D fun d => !σ d := by
  rw [isVertexState_iff] at h ⊢
  exact ⟨fun d => congrArg _ (h.1 d), fun c => (h.2 c).imp (fun h i => congrArg _ (h i)) fun h i =>
    ⟨congrArg _ (h i).1, congrArg _ (h i).2⟩⟩

/-- Value. A diagram with one crossing has four states: each of its two loops has two directions. -/
theorem card_isVertexState_kink :
    Fintype.card {σ : kinkPos.Dart → Bool // IsVertexState kinkPos σ} = 4 := by
  decide +kernel

/-- Value. The Hopf link has six states, four of which are orientations of the link. -/
theorem card_isVertexState_hopf :
    Fintype.card {σ : hopf.Dart → Bool // IsVertexState hopf σ} = 6 := by
  decide +kernel

/-- Value. The trefoil has ten states, two of which are orientations of the knot. -/
theorem card_isVertexState_trefoil :
    Fintype.card {σ : trefoilLeft.Dart → Bool // IsVertexState trefoilLeft σ} = 10 := by
  decide +kernel

/-- Non-example. If all four arcs of the Hopf link lead from the first crossing to the second one,
charge is made at the first crossing. -/
theorem not_isVertexState_hopf :
    (∀ d : hopf.Dart, decide ((hopf.edge d).1.val = 0) = !decide (d.1.val = 0)) ∧
      ¬ IsVertexState hopf fun d => decide (d.1.val = 0) := by
  decide +kernel

end Published3
