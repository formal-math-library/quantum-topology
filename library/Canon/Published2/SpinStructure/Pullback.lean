/-
Pull-back of spin structures along orientation preserving maps, with restriction to open subsets as
a special case.
-/
import Canon.Lemmas.Links2.OrientedFrames.Restrict
import Canon.Manifold.GeneralisedSpinStructure
import Canon.Published2.ManifoldOrientation.Induced
import Canon.Published2.OrientedFrames.Differential

/-!
# Spin structures under maps and on open subsets

A spin structure on a connected oriented manifold attaches a sign to every loop of frames.  The
differential of an orientation preserving map between manifolds of equal dimension carries loops of
frames to loops of frames, so a spin structure of the target yields one of the source: the sign of a
loop is that of its image.

## Main definitions

* `Published2.SpinStructure.pullback hg hg₁ hd s`: the spin structure of the source obtained from
  the spin structure `s` of the target.
* `Published2.SpinStructure.restrict S s`: the spin structure that `s` induces on the open subset
  `S`.
* `Published2.SpinStructure.IsSpinPreservingOn s t g A`: the statement that `g` matches the spin
  structure `s` with the spin structure `t` over the open set `A`.
-/

open scoped Manifold
open Manifold
open Module
open Published2.OrientedFrames

noncomputable section

namespace Published2.SpinStructure

section Pullback

variable {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {B : Type*}
  [TopologicalSpace B] {J : ModelWithCorners ℝ V B}

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace B X] [IsManifold J 1 X]
  [ConnectedSpace X]

variable {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {D : Type*}
  [TopologicalSpace D] {L : ModelWithCorners ℝ W D}

variable {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace D Y] [IsManifold L 1 Y]
  [ConnectedSpace Y]

variable {oX : Manifold.Orientation J X}
  {oY : Manifold.Orientation L Y}
  {g : X → Y}

/-- Let `g` be a continuously differentiable, orientation preserving map from `M = X` to `M' = Y`,
two connected oriented manifolds of equal dimension, and let `s` be a spin structure of `Y`.  The
**pull-back** of `s` along `g` is the spin structure of `X` whose value on a loop of frames is the
value of `s` on the image of that loop under the differential of `g`.

See more: standard textbooks
Convention: a spin structure is given by its values on the loops based at one frame; the base frame of `M'` is the image of that of `M`. -/
def pullback (hg : oX.Preserves oY g)
    (hg₁ : ContMDiff J L 1 g)
    (hd : finrank ℝ V = finrank ℝ W)
    {q : OrientedFrameBundle oX}
    (s : SpinStructureB oY (differential hg hg₁ hd q)) : SpinStructureB oX q :=
  ⟨s.1.comp <| FundamentalGroup.map (differential hg hg₁ hd) q,
    (SpinStructureB.pullMap hg hg₁ hd s).2⟩

end Pullback

section Restrict

universe u v

variable {V B : Type u}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace B]
  {J : ModelWithCorners ℝ V B}

variable {X : Type v} [TopologicalSpace X]
  [ChartedSpace B X] [IsManifold J 1 X]
  [ConnectedSpace X] {oX : Manifold.Orientation J X}

variable (S : TopologicalSpace.Opens X) [ConnectedSpace S]

/-- Let `U = S` be a connected open subset of a connected oriented manifold `X`, with the
orientation it has as a part of `X`.  The **restriction** to `S` of a spin structure `s` of `X` is
the pull-back of `s` along the inclusion of `S` in `X`.  Thus a loop of frames of `S` keeps the sign
it has as a loop of frames of `X`.

See more: standard textbooks
Convention: a spin structure is given by its values on the loops based at one frame; the base frame lies over a point of `U`. -/
def restrict
    {q : OrientedFrameBundle (ManifoldOrientation.restrict oX S)}
    (s : SpinStructureB oX
      (differential (ManifoldOrientation.preserves_restrict oX S)
        contMDiff_subtype_val rfl q)) :
    SpinStructureB (ManifoldOrientation.restrict oX S) q :=
  pullback (ManifoldOrientation.preserves_restrict oX S)
    contMDiff_subtype_val rfl s

end Restrict

section PreservingOn

variable {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {B : Type*}
  [TopologicalSpace B] {J : ModelWithCorners ℝ V B}

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace B X] [IsManifold J 1 X]
  [ConnectedSpace X]

variable {D : Type*} [TopologicalSpace D]
  {L : ModelWithCorners ℝ V D}

variable {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace D Y] [IsManifold L 1 Y]
  [ConnectedSpace Y]

variable {oX : Manifold.Orientation J X}
  {oY : Manifold.Orientation L Y}
  {q : OrientedFrameBundle oX}
  {r : OrientedFrameBundle oY}

/-- Let `X` and `Y` be connected oriented manifolds with spin structures `s` and `t`, and let `A` be
a subset of `X`, in practice an open one.  A map `g : X → Y` **preserves the spin structures** on
`A` if each closed curve `k` of frames lying over `A` has as its image under the differential of `g`
a closed curve `l` of frames of `Y`, and the value of `s` on `k` equals that of `t` on `l`.  In
particular `g` preserves the orientation at every point of `A`; nothing is asked of `g` outside `A`.
Taking for `A` the complement of a set expresses that two spin structures agree away from that set.

See more: standard textbooks -/
def IsSpinPreservingOn (s : SpinStructureB oX q)
    (t : SpinStructureB oY r) (g : X → Y)
    (A : Set X) : Prop :=
  ∀ k : C(Circle, OrientedFrameBundle oX),
    (∀ z, projection oX (k z) ∈ A) →
      ∃ l : C(Circle, OrientedFrameBundle oY),
        OrientedFrameBundle.IsImageLoop g k l ∧
          ∀ x y, FundamentalGroup.RepresentsLoop x k →
            FundamentalGroup.RepresentsLoop y l → s.1 x = t.1 y

end PreservingOn

end Published2.SpinStructure
