/-
The identity elements of the skein modules of the cylinder.
-/
import Canon.Lemmas.Hecke.VerticalGraph

/-!
# Identities in the skein modules of the cylinder

* `Homfly.HeckeCategory.id`: the class of the vertical ribbon graph over a framed set of points,
  which exists for every framed set.
-/

noncomputable section

namespace Homfly

open SpecialRibbonGraph

variable {k : Type*} [Field k] (x : kˣ) (N : ℕ)

/-- The identity of the object `ℓ` of the Hecke category, in the skein module of the cylinder:
the class of a vertical graph over `ℓ`, one band straight up over each point with the direction
and the sign of the point. Every framed set has such a graph, and any two are isotopic, so the
class does not depend on the one chosen.

See more: andersen-ueno-rt-from-cft p.10
See more: andersen-ueno-rt-from-cft p.10 -/
def HeckeCategory.id (ℓ : FramedPoints) : skeinModule x N ℓ ℓ :=
  skeinClass x (exists_isVertical N ℓ).choose

end Homfly

end
