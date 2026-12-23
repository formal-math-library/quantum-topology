/-
The domain of a class of Whitney triangles.
-/
import Canon.FloerAnalysis.Triangle

/-!
# Domains of Whitney triangles

Let `a`, `b`, `c` be three families of `d` curves on a Riemann surface `S`.  A class of Whitney
triangles between their tori in the symmetric product has a multiplicity at every point of the
surface off the curves.  These multiplicities are the coefficients of the domain of the class, a
combination of the regions, the components of the complement of the curves.

## Main definition

* `Published2.TriangleDomain.IsTriangleDomain a b c ψ f`: the function `f` is the domain of the
  class `ψ` of Whitney triangles.
-/

open FloerAnalysis HeegaardFloer

namespace Published2.TriangleDomain

/-- The function `f` on the surface `S` is the *domain* of the class `ψ` of Whitney triangles, for
the families `a`, `b`, `c` of curves: at every point `p` off the curves `f p` is the one
multiplicity of `ψ` at `p`, the coefficient of the region of `p`.

See more: ozsvath-szabo-holomorphic-disks p.61 ; ozsvath-szabo-holomorphic-disks p.12
Convention: a combination of regions is given by the function of its coefficients on the points off the curves; the values of `f` on the curves are arbitrary. -/
def IsTriangleDomain {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (a b c : Fin d → Set S) {x y v : SymmetricProductSpace S d}
    (ψ : TriangleClass (torus a) (torus b) (torus c) x y v) (f : S → ℤ) : Prop :=
  ∀ p ∉ ⋃ k, a k ∪ b k ∪ c k, ∀ n, IsTriangleMultiplicity p ψ n ↔ n = f p

end Published2.TriangleDomain
