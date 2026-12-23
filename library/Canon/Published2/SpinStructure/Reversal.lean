/-
The spin structure of a manifold with the opposite orientation.
-/
import Canon.Lemmas.Manifold.SpinReverse

/-!
# Spin structures and the opposite orientation

Negating one vector of a positively oriented frame gives a positively oriented frame for the
opposite orientation.  So a spin structure of an oriented manifold gives one of the manifold with
the opposite orientation.

## Main definitions

* `Published2.SpinStructure.negateVector k`: the map of frame bundles that negates the `k`-th
  vector.
* `Published2.SpinStructure.opposite k σ`: the spin structure for the opposite orientation.
-/

open scoped Manifold
open Manifold Module

noncomputable section

namespace Published2.SpinStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M}

/-- The map from the frames of the opposite orientation `-o` to the frames of the orientation `o`
that negates the `k`-th vector of a frame. -/
def negateVector (k : Fin (finrank ℝ E)) : C(OrientedFrameBundle (-o), OrientedFrameBundle o) :=
  OrientedFrameBundle.negSingle (fun x => (neg_neg (o.toFun x)).symm) k

/-- The spin structure that a spin structure `σ` of a connected oriented manifold gives for the
**opposite orientation**.  Its value on a loop of frames for the opposite orientation is the value
of `σ` on the loop of frames in which the `k`-th vector of every frame is negated.

See more: standard textbooks
Convention: any one vector may be negated, the last one for instance, and the result is the same; a spin structure is given by its values on the loops based at one frame. -/
def opposite [ConnectedSpace M] (k : Fin (finrank ℝ E)) {p₀ : OrientedFrameBundle (-o)}
    (σ : SpinStructureB o (negateVector k p₀)) : SpinStructureB (-o) p₀ :=
  ⟨σ.1.comp (FundamentalGroup.map (negateVector k) p₀),
    (SpinStructureB.pullNeg (fun x => (neg_neg (o.toFun x)).symm) k σ).2⟩

end Published2.SpinStructure
