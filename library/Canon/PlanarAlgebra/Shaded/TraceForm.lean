/-
The trace form of a shaded planar ∗-algebra, after V. F. R. Jones, S. Morrison and N. Snyder.
-/
import Canon.PlanarAlgebra.Shaded.Subfactor

/-!
# The trace form

## Main definitions

* `ShadedPlanar.Operations.traceForm`: the form `(x, y) ↦ tr (y* x)` on the space of a colour.
-/

namespace ShadedPlanar.Operations

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]

/-- The sesquilinear form `⟨x, y⟩ = tr (y* x)` on the space of colour `(s, n)`: the closed diagram
in which the adjoint of `y` is stacked on `x` and the strands are joined around the right, as a
multiple of the empty diagram. For a planar ∗-algebra it is linear in `x` and conjugate-linear in
`y`.

See more: jones-morrison-snyder-index-5 p.12
Convention: linear in the first argument, as `⟨x, y⟩ = tr (y* x)` on p.6 of the source, so the form drawn on p.12 is this one with the arguments exchanged; the trace is not normalised. -/
noncomputable def traceForm (O : Operations P) {s : Bool} {n : ℕ} (x y : P (s, n)) : ℂ :=
  O.rightTrace (O.mul (O.star y) x)

end ShadedPlanar.Operations
