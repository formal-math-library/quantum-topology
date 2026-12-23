import Canon.Topology.VectorBundle.GVectorBundle

/-!
# Complexes of `G`-vector bundles

For a topological group `G` acting continuously on a space `X`, this file defines the
homomorphisms of `G`-vector bundles on `X`, the complexes of `G`-vector bundles on `X` and the
morphisms of such complexes.
-/

open Bundle

namespace Topology

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

namespace GVectorBundle

/-- A homomorphism `E → F` of `G`-vector bundles on `X`: a continuous map of the total spaces
that commutes with the action of `G` and maps each fibre `E_x` to the fibre `F_x` by a complex
linear map.

See more: segal-equivariant-k-theory p.3 -/
structure Hom (E F : GVectorBundle.{u, v, w} G X) where
  /-- The map of total spaces. -/
  toFun : TotalSpace ℂ E.Fiber → TotalSpace ℂ F.Fiber
  /-- The map of total spaces is continuous. -/
  continuous_toFun : Continuous toFun
  /-- The map of total spaces is a `G`-map. -/
  toFun_smul (g : G) (z : TotalSpace ℂ E.Fiber) : toFun (g • z) = g • toFun z
  /-- The fibre over `x` is mapped to the fibre over `x` by a complex linear map. -/
  exists_linearMap_mk (x : X) : ∃ L : E.Fiber x →ₗ[ℂ] F.Fiber x,
    ∀ v : E.Fiber x, toFun ⟨x, v⟩ = ⟨x, L v⟩

end GVectorBundle

variable (G X) in
/-- A complex `E^•` of `G`-vector bundles on a `G`-space `X`, for a topological group `G` acting
continuously on `X`.

It consists of `G`-vector bundles `E^i = obj i` on `X`, one for each integer `i`, of which all but
finitely many are zero (every fibre is the zero space), and of homomorphisms of `G`-vector bundles
`d : E^i → E^{i+1}`, one for each integer `i`, such that the composite of two consecutive ones,
`d ∘ d : E^i → E^{i+2}`, is zero: it sends every point of `E^i` over `x` to the zero vector of the
fibre of `E^{i+2}` over `x`.

See more: segal-equivariant-k-theory p.11 -/
structure GComplex where
  /-- The `G`-vector bundle `E^i`. -/
  obj : ℤ → GVectorBundle.{u, v, w} G X
  /-- The differential `d : E^i → E^{i+1}`. -/
  d (i : ℤ) : (obj i).Hom (obj (i + 1))
  /-- The composite `d ∘ d : E^i → E^{i+2}` is zero. -/
  d_comp_d (i : ℤ) (z : TotalSpace ℂ (obj i).Fiber) :
    (d (i + 1)).toFun ((d i).toFun z) = ⟨z.proj, 0⟩
  /-- All but finitely many of the bundles `E^i` are zero. -/
  finite_nontrivial : {i : ℤ | ∃ x, Nontrivial ((obj i).Fiber x)}.Finite

namespace GComplex

/-- A morphism `f : E^• → F^•` of complexes of `G`-vector bundles on `X`, also called a chain map:
homomorphisms of `G`-vector bundles `f : E^i → F^i`, one for each integer `i`, that commute with
the differentials, `f ∘ d = d ∘ f : E^i → F^{i+1}`.

See more: segal-equivariant-k-theory p.11 -/
structure Hom (E F : GComplex.{u, v, w} G X) where
  /-- The homomorphism `f : E^i → F^i`. -/
  f (i : ℤ) : (E.obj i).Hom (F.obj i)
  /-- The maps `f` commute with the differentials: `f ∘ d = d ∘ f`. -/
  comm (i : ℤ) (z : TotalSpace ℂ (E.obj i).Fiber) :
    (f (i + 1)).toFun ((E.d i).toFun z) = (F.d i).toFun ((f i).toFun z)

end GComplex

end Topology
