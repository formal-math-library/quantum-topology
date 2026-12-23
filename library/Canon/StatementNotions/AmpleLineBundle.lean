/-
Ample line bundles on a scheme.
-/
import Canon.AlgebraicGeometry.GIT.Stability
import Canon.ClassicalLanglands.VectorBundle

/-!
# Ample line bundles

A line bundle on a quasi-compact scheme is ample when the affine open sets on which a section of
one of its positive powers has no zero cover the scheme.

## Main definitions

* `StatementNotions.IsAmple L`: the module `L` is an ample line bundle.
-/

universe u

open AlgebraicGeometry Scheme.Modules

namespace StatementNotions

/-- A sheaf of modules `L` on a scheme `X` is an *ample invertible sheaf*: `L` is invertible, `X`
is quasi-compact, and for every point of `X` there are `n > 0` and a global section `s` of the
tensor power `L^n` such that the open set `X_s` where `s` has no zero is affine and contains the
point.

See more: Stacks Project, Tag 01PS -/
def IsAmple {X : Scheme.{u}} (L : X.Modules) : Prop :=
  L.IsInvertible ∧ CompactSpace X ∧ ∀ x : X, ∃ (n : ℕ) (s : Γ(tensorPower L n, ⊤)),
    0 < n ∧ x ∈ nonvanishingLocus _ s ∧ IsAffineOpen (nonvanishingLocus _ s)

end StatementNotions
