/-
Loops around a given puncture of a punctured surface.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Basic

/-!
# Loops around a given puncture

A surface of finite type is a closed surface `X` from which a finite set `V` of points, the
punctures, has been removed.  A small loop going once around a given puncture `v` is a simple
closed curve of the punctured surface which cuts off a disc of `X` with `v` in its interior and
with no other puncture.

In this file the closed surface, its set of punctures and the puncture are the data and the
curve is a subset of `X`.  The loops of the punctured surface that go around some unnamed
puncture are the peripheral loops of `Surface.IsPeripheralLoop`.

## Main definitions

* `Surface.IsPeripheralLoopAround V v C`: the subset `C` of `X` is a small loop going once around
  the puncture `v`.
-/

open Topology

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- The subset `C` of the space `X` is a *small loop going once around the puncture* `v`, for a
set `V` of punctures: `v` is a puncture, and `C` is the boundary circle of an embedded closed
disc of `X` which has `v` in its interior and contains no other puncture.  The disc is the image
of a topological embedding of the closed unit disc of `ℂ`, its interior that of the open disc,
and `C` the image of the unit circle; so `C` is a simple closed curve which avoids all the
punctures.

The puncture is an argument because invariants of a representation are attached to each puncture,
and it need not be recoverable from the curve: a curve on a sphere bounds two discs, so the
equator of the twice-punctured sphere goes once around each of the two punctures.

See more: bonahon-wong-representations-I p.13
See more: takenov-small-surfaces p.2
See more: frohman-kb-structure p.13
Convention: `Pₖ` for the puncture `v = k` of `S = X ∖ V`, before it is given a framing; small means that it bounds a disc of the completion `X` whose only puncture is `v`; `X` and `V` are arbitrary, the loop an unparametrised subset, topologically embedded. -/
def IsPeripheralLoopAround (V : Set X) (v : X) (C : Set X) : Prop :=
  v ∈ V ∧ ∃ f : ↥(Metric.closedBall (0 : ℂ) 1) → X,
    IsEmbedding f ∧ f '' {z | ‖(z : ℂ)‖ = 1} = C ∧ v ∈ f '' {z | ‖(z : ℂ)‖ < 1} ∧
      Set.range f ∩ V ⊆ {v}

/-- A loop goes once around the puncture `v` exactly when it misses `v` and bounds an embedded
closed disc which meets the punctures in `v` alone. -/
theorem isPeripheralLoopAround_iff {V : Set X} {v : X} {C : Set X} :
    IsPeripheralLoopAround V v C ↔ v ∉ C ∧ ∃ f : ↥(Metric.closedBall (0 : ℂ) 1) → X,
      IsEmbedding f ∧ f '' {z | ‖(z : ℂ)‖ = 1} = C ∧ Set.range f ∩ V = {v} := by
  constructor
  · rintro ⟨hv, f, hf, rfl, ⟨z, hz, rfl⟩, hsub⟩
    refine ⟨?_, f, hf, rfl, hsub.antisymm ?_⟩
    · rintro ⟨w, hw, hwz⟩
      simp only [Set.mem_ofPred_eq] at hw hz
      rw [hf.injective hwz] at hw
      exact hz.ne hw
    · rintro _ rfl
      exact ⟨⟨z, rfl⟩, hv⟩
  · rintro ⟨hvC, f, hf, rfl, hV⟩
    obtain ⟨⟨z, rfl⟩, hv⟩ : v ∈ Set.range f ∩ V := hV ▸ Set.mem_singleton v
    refine ⟨hv, f, hf, rfl, ⟨z, ?_, rfl⟩, hV.le⟩
    exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h => hvC ⟨z, h, rfl⟩

end Surface
