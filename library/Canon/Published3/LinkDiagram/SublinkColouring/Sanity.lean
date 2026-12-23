import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.Component
import Canon.Published3.LinkDiagram.SublinkColouring

/-!
# Tests for the checkerboard colourings of sublinks

For the set of all components these are the checkerboard colourings of the diagram, and for the
empty set they do not change along a piece of the diagram. Every sublink of a diagram on the sphere
has a colouring, and colourings of two sublinks add up to one of their symmetric difference.
-/

namespace Published3.LinkDiagram.SublinkColouringSanity

open CombinatorialMapB Diagram

open scoped symmDiff

variable {D : PD} {S T : Set D.Component} {χ ψ : D.Dart → Bool}

/-- Property. The checkerboard colourings of all the components are those of the diagram. -/
theorem univ_iff : IsSublinkColouring D Set.univ χ ↔ D.IsCheckerboardColouring χ := by
  simp only [IsSublinkColouring, PD.IsCheckerboardColouring, Set.mem_univ, iff_true,
    Bool.eq_not_iff]

/-- Property. When all components are erased, one region is left: a colouring has one colour on each
piece of the diagram. -/
theorem empty_iff : IsSublinkColouring D ∅ χ ↔
    (∀ d, χ (D.rot d) = χ d) ∧ ∀ d, χ (D.edge d) = χ d := by
  have h1 : ∀ d, D.nextCorner d = D.rot (D.edge d) := fun _ => rfl
  simp only [IsSublinkColouring, Set.mem_empty_iff_false, iff_false, not_not, h1]
  refine and_congr_left fun h => ⟨fun h2 d => ?_, fun h2 d => (h2 _).trans (h d)⟩
  have h3 := h2 (D.edge d)
  rw [D.edge_edge] at h3
  exact h3.trans (h d)

/-- Property. A colouring shows which of the components with crossings belong to the sublink. -/
theorem mem_iff_mem (hS : IsSublinkColouring D S χ) (hT : IsSublinkColouring D T χ) (d : D.Dart) :
    D.componentOf d ∈ S ↔ D.componentOf d ∈ T :=
  (hS.2 d).symm.trans (hT.2 d)

/-- Property. The colours of two colourings, added modulo two, give a colouring of the components
that belong to exactly one of the two sublinks. -/
theorem xor_symmDiff (hχ : IsSublinkColouring D S χ) (hψ : IsSublinkColouring D T ψ) :
    IsSublinkColouring D (S ∆ T) fun d => χ d ^^ ψ d := by
  refine ⟨fun d => congrArg₂ _ (hχ.1 d) (hψ.1 d), fun d => ?_⟩
  rw [Set.mem_symmDiff, ← hχ.2 d, ← hψ.2 d]
  beta_reduce
  cases χ (D.edge d) <;> cases χ d <;> cases ψ (D.edge d) <;> cases ψ d <;> decide

/-- Property. Every sublink has a checkerboard colouring: the four corners at a crossing are
separated by an even number of its strands, and the diagram is drawn on a sphere. -/
theorem exists_isSublinkColouring (S : Set D.Component) : ∃ χ, IsSublinkColouring D S χ := by
  classical
  have hrange : Module.finrank (ZMod 2) (edgeCycles D.rotPerm D.edgePerm) ≤
      Module.finrank (ZMod 2) (LinearMap.range (coboundary D.rotPerm D.edgePerm)) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (coboundary D.rotPerm D.edgePerm)
    have h2 := finrank_ker_coboundary_le (σ := D.rotPerm) (α := D.edgePerm) D.edge_edge
    have h3 := finrank_edgeCycles_le (σ := D.rotPerm) (α := D.edgePerm) D.edge_edge D.edge_ne
    have h4 := finrank_invariants ({D.rotPerm * D.edgePerm} : Set (Equiv.Perm D.Dart))
    have h5 := D.numFaces_eq
    rw [PD.numFaces, numCycles_eq_numOrbits] at h5
    rw [D.numOrbits_rotPerm_edgePerm] at h2 h3
    rw [D.numOrbits_rotPerm, D.numOrbits_edgePerm] at h3
    omega
  have hS : (fun d => if D.componentOf d ∈ S then 1 else 0 : D.Dart → ZMod 2) ∈
      LinearMap.range (coboundary D.rotPerm D.edgePerm) := by
    rw [Submodule.eq_of_le_of_finrank_le
      (range_coboundary_le (σ := D.rotPerm) (α := D.edgePerm) D.edge_edge) hrange]
    refine ⟨?_, fun u hu => ?_⟩
    · rintro _ rfl d
      exact congrArg (fun i => if i ∈ S then 1 else 0) (D.componentOf_edge d)
    · refine Finset.sum_involution (fun d _ => D.opp d) (fun d _ => ?_) (fun d _ _ => D.opp_ne d)
        (fun d _ => Finset.mem_univ _) fun d _ => D.opp_opp d
      have h := (hu D.rotPerm rfl (D.rot d)).trans (hu D.rotPerm rfl d)
      beta_reduce
      rw [D.componentOf_opp, show u (D.opp d) = u d by rw [← D.rot_rot]; exact h]
      exact CharTwo.add_self_eq_zero _
  obtain ⟨χ, hχ⟩ := hS
  refine ⟨fun d => decide (χ.1 d = 1), fun d => ?_, fun d => ?_⟩
  · have := χ.2 _ rfl d
    exact congrArg (fun x => decide (x = 1)) this
  · have h : χ.1 d + χ.1 (D.edge d) = if D.componentOf d ∈ S then 1 else 0 := congrFun hχ d
    have h2 : ∀ a b : ZMod 2, decide (b = 1) ≠ decide (a = 1) ↔ a + b = 1 := by decide
    rw [h2, h]
    split_ifs with h3 <;> simp [h3]

end Published3.LinkDiagram.SublinkColouringSanity
