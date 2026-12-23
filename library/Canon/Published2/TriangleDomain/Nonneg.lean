import Canon.Published2.TriangleDomain

/-!
# Classes of Whitney triangles with a non-negative domain

A class of Whitney triangles with a holomorphic representative has no negative multiplicity. So only
the classes whose domain has non-negative coefficients count for the maps of Heegaard Floer
homology.

## Main definition

* `Published2.TriangleDomain.IsNonneg a b c ψ`: the domain of the class `ψ` is non-negative.
-/

open FloerAnalysis HeegaardFloer

namespace Published2.TriangleDomain

/-- The domain of the class `ψ` of Whitney triangles, for the families `a`, `b`, `c` of curves on
the surface `S`, is *non-negative*: no region has a negative coefficient. The source writes
`𝒟(ψ) ≥ 0`.

See more: ozsvath-szabo-holomorphic-disks p.12
See more: ozsvath-szabo-holomorphic-disks p.87 -/
def IsNonneg {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (a b c : Fin d → Set S) {x y v : SymmetricProductSpace S d}
    (ψ : TriangleClass (torus a) (torus b) (torus c) x y v) : Prop :=
  ∃ f : S → ℤ, 0 ≤ f ∧ IsTriangleDomain a b c ψ f

end Published2.TriangleDomain
