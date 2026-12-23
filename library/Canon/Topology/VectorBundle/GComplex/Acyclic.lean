import Canon.Topology.VectorBundle.GComplex

/-!
# Acyclic complexes of `G`-vector bundles and the support of a complex

A complex of `G`-vector bundles on `X` gives, over each point `x` of `X`, a complex of vector
spaces, formed by the fibres over `x`. The complex of bundles is acyclic if all these complexes of
vector spaces are exact, and its support is the set of the points over which they are not.
-/

open Bundle

namespace Topology

namespace GComplex

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The complex of vector spaces `E^•_x` formed by the fibres of `E^•` over the point `x` is
exact: in each degree the kernel of `d` on the fibre `E^{i+1}_x`, which is the set of the points
of `E^{i+1}` over `x` that `d` sends to zero, is the image under `d` of the fibre `E^i_x`. -/
def IsExactAt (E : GComplex.{u, v, w} G X) (x : X) : Prop :=
  ∀ i : ℤ, {z : TotalSpace ℂ (E.obj (i + 1)).Fiber |
      z.proj = x ∧ (E.d (i + 1)).toFun z = ⟨z.proj, 0⟩} = (E.d i).toFun '' {y | y.proj = x}

/-- A complex `E^•` of `G`-vector bundles on `X` is acyclic, or exact, if for every point `x` of
`X` the complex of vector spaces `E^•_x` formed by its fibres over `x` is exact: the kernel of
`d : E^i_x → E^{i+1}_x` is the image of `d : E^{i-1}_x → E^i_x`, for every integer `i`.

See more: segal-equivariant-k-theory p.11 -/
def IsAcyclic (E : GComplex.{u, v, w} G X) : Prop :=
  ∀ x, E.IsExactAt x

/-- The support of a complex `E^•` of `G`-vector bundles on `X`: the set of the points `x` of `X`
for which the complex of vector spaces `E^•_x` formed by the fibres over `x` is not exact, that
is, for which in some degree `i` the kernel of `d : E^i_x → E^{i+1}_x` is not the image of
`d : E^{i-1}_x → E^i_x`.

See more: segal-equivariant-k-theory p.11 -/
def support (E : GComplex.{u, v, w} G X) : Set X :=
  {x | ¬ E.IsExactAt x}

end GComplex

end Topology
