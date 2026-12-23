import Canon.Published2.LocalCoefficients.LocalSystem
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.RepresentationTheory.Basic

/-!
# The monodromy of a system of local coefficients

The fundamental group of a space at a point `x` acts on the fibre over `x` of every system of local
coefficients, by the transport around the loops.

## Main definition

* `Published2.LocalCoefficients.monodromy L x`: the monodromy representation of `L` at `x`.
-/

universe u v w

open CategoryTheory

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

/-- The **monodromy representation** of a system of local coefficients `L` on `X` at the point `x`:
the representation of the fundamental group of `X` at `x` on the fibre of `L` over `x`, in which the
class of a loop acts by the transport around the loop.

See more: simpson-1992-higgs-local-systems p.26
Convention: a representation for Mathlib's product of classes of loops, which runs its right factor first. -/
noncomputable def monodromy (L : LocalSystem.{u, v, w} R X) (x : X) :
    Representation R (FundamentalGroup X x) (L.obj ⟨x⟩) where
  toFun γ := (L.map γ).hom
  map_one' := congrArg ModuleCat.Hom.hom (L.map_id ⟨x⟩)
  map_mul' γ δ := congrArg ModuleCat.Hom.hom (L.map_comp δ γ)

end Published2.LocalCoefficients
