/-
The spin structure that an oriented hypersurface inherits from the ambient manifold.
-/
import Canon.Manifold.SpinStructure
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Spin structures on hypersurfaces

Let `M` be an oriented hypersurface of an oriented manifold `W`.  A positive frame of `M` and a
vector that is normal to `M`, on the side given by the two orientations, together form a positive
frame of `W`.  Along this map of frame bundles a spin structure of `W` pulls back to one of `M`.

## Main definitions

* `Published2.SpinHypersurface.IsFrameCompletion j k F`: the map `F` of frame bundles completes the
  frames of the hypersurface by a vector in the `k`-th place.
* `Published2.SpinHypersurface.IsRestriction σ j τ`: the spin structure `σ` of the hypersurface is
  the restriction of the spin structure `τ` of the ambient manifold.
-/

open scoped Manifold
open Module

namespace Published2.SpinHypersurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W]
  {oM : Manifold.Orientation I M} {oW : Manifold.Orientation J W}

/-- The continuous map `F` of oriented frame bundles is a **completion of the frames** of the
hypersurface `j : M → W`: it sends a positive frame `(e_1, …, e_n)` of `M` at `x` to a positive
frame of `W` at `j x` that consists of the vectors `dj e_1, …, dj e_n`, in this order, and one more
vector in the `k`-th place.

This vector is then not tangent to the hypersurface, and it lies on the side that the orientations
of `M` and `W` give.  A normal field of the hypersurface on that side has such a map `F`.

See more: klug-arf-proper-link p.22
See more: bbc-spin-modular-categories p.7
Convention: places are counted from zero, so `k = 0` puts the normal vector first and `k = Fin.last _` last; frames are positive bases, not orthonormal ones; the hypersurface may be immersed; dimensions are `finrank`. -/
def IsFrameCompletion (j : M → W) (k : Fin (finrank ℝ E + 1))
    (F : C(Manifold.OrientedFrameBundle oM, Manifold.OrientedFrameBundle oW)) : Prop :=
  ∃ h : finrank ℝ E + 1 = finrank ℝ E', ∀ p : Manifold.OrientedFrameBundle oM,
    (F p).1.1 = j p.1.1 ∧
      ∀ i : Fin (finrank ℝ E), (F p).1.2 (Fin.cast h (k.succAbove i)) = tangentMap I J j (p.1.2 i)

/-- The spin structure `σ` of the oriented hypersurface `j : M → W` is the **restriction** of the
spin structure `τ` of `W`: for a completion `F` of the frames of `M` by a normal vector, the value
of `σ` on a loop of frames of `M` is the value of `τ` on the loop of the completed frames.

See more: klug-arf-proper-link p.22
See more: bbc-spin-modular-categories p.7
Convention: spin structures of connected manifolds, given by their values on loops of frames; the normal vector and its place do not matter, nor do the base frames `p₀` and `q₀`. -/
def IsRestriction [ConnectedSpace M] [ConnectedSpace W] {p₀ : Manifold.OrientedFrameBundle oM}
    {q₀ : Manifold.OrientedFrameBundle oW} (σ : Manifold.SpinStructureB oM p₀) (j : M → W)
    (τ : Manifold.SpinStructureB oW q₀) : Prop :=
  ∃ (k : Fin (finrank ℝ E + 1))
    (F : C(Manifold.OrientedFrameBundle oM, Manifold.OrientedFrameBundle oW)),
    IsFrameCompletion j k F ∧
      ∀ (γ : C(Circle, Manifold.OrientedFrameBundle oM))
        (g : FundamentalGroup (Manifold.OrientedFrameBundle oM) p₀)
        (g' : FundamentalGroup (Manifold.OrientedFrameBundle oW) q₀),
        FundamentalGroup.RepresentsLoop g γ → FundamentalGroup.RepresentsLoop g' (F.comp γ) →
          σ.1 g = τ.1 g'

end Published2.SpinHypersurface
