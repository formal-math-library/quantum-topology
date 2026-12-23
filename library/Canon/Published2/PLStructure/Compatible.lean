import Canon.PL.Map
import Mathlib.Analysis.Convex.SimplicialComplex.Basic

/-!
# Compatible triangulations

A piecewise linear structure on a space `M` is given by triangulations of `M`, or of open parts of
`M`, whose transition maps are piecewise linear.

## Main definitions

* `Published2.PLStructure.IsCompatibleOver K f L g U`: over the set `U` the transition map from the
  triangulation `f : |K| → M` to the triangulation `g : |L| → M` is piecewise linear.
-/

open scoped Manifold

namespace Published2.PLStructure

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Let two triangulations of a space `M`, or of parts of it, be given by simplicial complexes `K`
and `L` and injective maps `f : |K| → M` and `g : |L| → M` of their polyhedra. They are
**compatible over** a subset `U` of `M` if over `U` the transition map `g⁻¹ ∘ f` is piecewise
linear: there is a piecewise linear map `h` from `f⁻¹(U) ⊆ |K|` to `|L|` with `g (h x) = f x` for
every point `x` of `f⁻¹(U)`.

In particular the part of the image of `f` that lies in `U` is contained in the image of `g`. For
`U = M` and homeomorphisms `f` and `g` the two triangulations define the same piecewise linear
structure on `M`.

See more: standard textbooks -/
def IsCompatibleOver (K : Geometry.SimplicialComplex ℝ E) (f : K.space → M)
    (L : Geometry.SimplicialComplex ℝ F) (g : L.space → M) (U : Set M) : Prop :=
  ∃ h : {x : E | ∃ hx : x ∈ K.space, f ⟨x, hx⟩ ∈ U} → F, PL.IsPLMap 𝓘(ℝ, F) h ∧
    ∀ x, ∃ hx : h x ∈ L.space, g ⟨h x, hx⟩ = f ⟨x, x.2.fst⟩

end Published2.PLStructure
