/-
The standard closed oriented surfaces, as objects of the oriented bordism category.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.StandardSurface

/-!
# The standard closed oriented surface of genus `g`

The standard smooth handlebody of genus `g` is a compact domain of `ℝ³`.  Its boundary, with the
boundary orientation, is the closed oriented surface on which a topological quantum field theory
is evaluated when the surface is only named by its genus.

## Main definition

* `Published2.standardSurface g`: the boundary of the standard handlebody of genus `g`.
-/

noncomputable section

namespace Published2

/-- The **standard closed oriented surface** `Σ_g` of genus `g`: the boundary of the standard
smooth handlebody of genus `g` (`Manifold3.smoothHandlebody`), a compact domain of `ℝ³`, as a
closed oriented manifold of dimension two.  It is the smooth surface `Surface.standard g`, and a
pair `(v, w)` of tangent vectors is positive when `(n, v, w)` is a positive frame of `ℝ³`, for a
vector `n` which points out of the handlebody.

See more: gilmer-masbaum-integral-lattices-tqft p.12
Convention: the handlebody is the standard smooth one of `ℝ³`, with the orientation of `ℝ³`, and its boundary is oriented with the outward normal first. -/
def standardSurface (g : ℕ) : BordismB.ClosedOrientedManifold 2 :=
  haveI : CompactSpace (Surface.standard g) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
  { carrier := Surface.standard g
    orientation := Surface.standardOrientation g }

end Published2
