import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Retracts

A retract of a simply connected space is simply connected, and a retract has no more homotopy
than the space.

## Main results

* `Canon.simplyConnectedSpace_of_retraction`
* `Canon.subsingleton_homotopyGroup_of_retraction`
-/

noncomputable section

open Set
open scoped Topology.Homotopy

namespace Canon

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (i : C(A, B)) (r : C(B, A))

/-- A retract of a simply connected space is simply connected. -/
theorem simplyConnectedSpace_of_retraction [SimplyConnectedSpace B] (h : ∀ a, r (i a) = a) :
    SimplyConnectedSpace A := by
  have hr : Function.Surjective r := fun a => ⟨i a, h a⟩
  refine simply_connected_iff_loops_nullhomotopic.2
    ⟨hr.pathConnectedSpace r.continuous, fun a γ => ?_⟩
  have hh := ((SimplyConnectedSpace.paths_homotopic (γ.map i.continuous) (Path.refl _)).map
    r).pathCast (h a).symm (h a).symm
  convert hh using 1
  · ext t
    exact (h (γ t)).symm
  · ext t
    exact (h a).symm

/-- A retract has a trivial homotopy group where the space has one. -/
theorem subsingleton_homotopyGroup_of_retraction {N : Type*} (h : ∀ a, r (i a) = a) (a : A)
    [Subsingleton (HomotopyGroup N B (i a))] : Subsingleton (HomotopyGroup N A a) := by
  refine ⟨fun f g => Quotient.inductionOn₂ f g fun f g => Quotient.sound ?_⟩
  let push : GenLoop N A a → GenLoop N B (i a) := fun f =>
    ⟨i.comp f.1, fun y hy => congrArg i (f.2 y hy)⟩
  obtain ⟨H⟩ : GenLoop.Homotopic (push f) (push g) :=
    Quotient.exact (Subsingleton.elim (α := HomotopyGroup N B (i a)) _ _)
  have hid : ∀ f : GenLoop N A a, r.comp (push f).1 = f.1 := fun f =>
    ContinuousMap.ext fun y => h (f y)
  have h2 : (r.comp (push f).1).HomotopicRel (r.comp (push g).1) (Cube.boundary N) :=
    ⟨H.compContinuousMap _⟩
  rw [hid, hid] at h2
  exact h2

end Canon

end
