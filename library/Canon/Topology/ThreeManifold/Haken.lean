/-
Irreducible 3-manifolds, incompressible and boundary-incompressible surfaces, sufficiently large
3-manifolds and Haken manifolds.
-/
import Canon.Manifold.Orientation
import Canon.Manifold3.Incompressible
import Canon.Manifold3.TwoSided
import Canon.TopManifold.Submanifold
import Canon.Topology.ThreeManifold.Incompressible

/-!
# Irreducible 3-manifolds, incompressible surfaces and Haken manifolds

A 3-manifold `M`, possibly with boundary, is a space with an atlas of charts in the closed
half-space `EuclideanHalfSpace 3`; its boundary is `(𝓡∂ 3).boundary M`.  A surface in `M` is a
continuous map `f : C(F, M)` from a space `F` with an atlas of charts in the closed half-plane
`EuclideanHalfSpace 2`, whose boundary is `(𝓡∂ 2).boundary F`; for a subset of `M` the map is the
inclusion.

The standard 2-sphere and 3-ball are the unit sphere and the closed unit ball of
`EuclideanSpace ℝ (Fin 3)`, and the standard disc is the closed unit disc of `ℂ`.

## Main definitions

* `IsIrreducibleThreeManifold M`: every embedded 2-sphere of `M` is the boundary of an embedded
  3-ball.
* `IsLoopIncompressibleSurface f`: the surface `f` is incompressible: a simple closed curve on
  it that bounds a disc in its complement bounds a disc on it.
* `IsBoundaryIncompressibleSurface f`: the surface `f` is boundary-incompressible: an arc on it
  that can be moved into the boundary of `M` can be moved into the boundary of the surface.
* `IsSufficientlyLargeThreeManifold M`: `M` is orientable and irreducible and contains a surface
  that is incompressible and boundary-incompressible.
* `IsHakenManifold M`: `M` is a Haken manifold.
-/

open Set Topology Metric
open scoped Manifold

noncomputable section

/-- The 3-manifold `M` is *irreducible*: every embedded 2-sphere in `M` is the boundary of an
embedded 3-ball.  In detail, every topological embedding `e` of the unit sphere of `ℝ³` in `M`
that has a bicollar, an embedding of `S² × [-1, 1]` in `M` restricting to `e` on `S² × {0}`,
extends to a topological embedding of the closed unit ball of `ℝ³`.

See more: thurston-gt3m-notes p.10
See more: thurston-gt3m-notes p.82
Convention: the 2-spheres tested are the bicollared ones (those that extend to an embedding of S² × [-1,1]), as a smoothly embedded 2-sphere in the interior of M is; wild spheres are not tested. The charts of M are not assumed smoothly compatible. -/
def IsIrreducibleThreeManifold (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] : Prop :=
  ∀ e : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, M), IsEmbedding e →
    (∃ C : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (-1 : ℝ) 1, M),
      IsEmbedding C ∧ ∀ x, C (x, ⟨0, by norm_num, by norm_num⟩) = e x) →
    ∃ B : C(closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, M), IsEmbedding B ∧
      ∀ x, B (inclusion sphere_subset_closedBall x) = e x

variable {F M : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The surface `f : F → M` in the 3-manifold `M` is *incompressible*.  The map `f` is a
topological embedding that carries the boundary of `F` into the boundary of `M`; no component of
`F` is a 2-sphere, a projective plane or a disc that can be pushed into the boundary of `M`; and
every simple closed curve on the surface `f(F)` that bounds a disc in `M` whose interior misses
the surface bounds a disc in the surface.

Here the projective plane is the quotient of the unit sphere of `ℝ³` by the antipodal map.  A
component `C` can be pushed into the boundary of `M` if there is a continuous family `H (·, t)`,
`0 ≤ t ≤ 1`, of topological embeddings of `C` in `M` that starts at the restriction of `f`, ends
at an embedding with image in the boundary of `M`, and keeps the boundary points of `F` that lie
on `C` in the boundary of `M`.  The condition on curves is
`Manifold3.IsLoopIncompressible (range f)`: whenever an embedded closed disc of `M` meets `f(F)`
exactly in its boundary circle, that circle is the boundary circle of an embedded closed disc of
`f(F)`.

See more: thurston-gt3m-notes p.82
Convention: false for maps that are not embeddings or do not carry ∂F into ∂M, and for surfaces with a component of a kind that the source sets aside (2-spheres, projective planes, discs that can be pushed into ∂M). F need not be connected or compact; the empty surface is incompressible. Discs are topologically embedded. -/
structure IsLoopIncompressibleSurface (f : C(F, M)) : Prop where
  isEmbedding : IsEmbedding f
  map_boundary : ∀ x ∈ (𝓡∂ 2).boundary F, f x ∈ (𝓡∂ 3).boundary M
  not_sphere : ∀ x : F, IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  not_projectivePlane : ∀ x : F,
    ¬∃ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → connectedComponent x,
      IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w
  not_pushed_into_boundary : ∀ x : F, Nonempty (connectedComponent x ≃ₜ closedBall (0 : ℂ) 1) →
    ¬∃ H : C(connectedComponent x × unitInterval, M), (∀ y, H (y, 0) = f y) ∧
      (∀ t, IsEmbedding fun y => H (y, t)) ∧ (∀ y, H (y, 1) ∈ (𝓡∂ 3).boundary M) ∧
      ∀ y : connectedComponent x, (y : F) ∈ (𝓡∂ 2).boundary F →
        ∀ t, H (y, t) ∈ (𝓡∂ 3).boundary M
  bounds_disc : Manifold3.IsLoopIncompressible (range f)

/-- The surface `f : F → M` in the 3-manifold `M` is *boundary-incompressible*
(`∂`-incompressible): every simple arc `α` on `F` with both end points on the boundary of `F`
that can be moved in `M` into the boundary of `M`, its end points staying in the boundary of
`M`, can be moved in `F` into the boundary of `F`, its end points staying in the boundary of
`F`.

The arc is an injective path `α : [0, 1] → F`.  Moving `f ∘ α` into the boundary of `M` is a
homotopy `H : [0, 1] × [0, 1] → M` with `H (0, s) = f (α s)`, with `H (1, s)` in the boundary of
`M` for all `s`, and with `H (t, 0)` and `H (t, 1)` in the boundary of `M` for all `t`; moving
`α` into the boundary of `F` is such a homotopy in `F`.

See more: thurston-gt3m-notes p.82
Convention: f is any continuous map of a surface F to M; the conditions that it is an embedding and that it carries ∂F into ∂M are left to the user. If ∂F or ∂M is empty the condition holds vacuously. Arcs may touch ∂F between their end points; the arcs during a homotopy need not be simple. -/
def IsBoundaryIncompressibleSurface (f : C(F, M)) : Prop :=
  ∀ α : C(unitInterval, F), Function.Injective α →
    α 0 ∈ (𝓡∂ 2).boundary F → α 1 ∈ (𝓡∂ 2).boundary F →
    (∃ H : C(unitInterval × unitInterval, M), (∀ s, H (0, s) = f (α s)) ∧
      (∀ s, H (1, s) ∈ (𝓡∂ 3).boundary M) ∧
      ∀ t, H (t, 0) ∈ (𝓡∂ 3).boundary M ∧ H (t, 1) ∈ (𝓡∂ 3).boundary M) →
    ∃ G : C(unitInterval × unitInterval, F), (∀ s, G (0, s) = α s) ∧
      (∀ s, G (1, s) ∈ (𝓡∂ 2).boundary F) ∧
      ∀ t, G (t, 0) ∈ (𝓡∂ 2).boundary F ∧ G (t, 1) ∈ (𝓡∂ 2).boundary F

/-- The subset `S` of the 3-manifold `M` is a surface of the kind whose presence makes `M`
sufficiently large: `S` is compact and connected, it is a properly embedded surface (a proper
2-dimensional submanifold of `M`, so that its boundary is the part of `S` in the boundary of
`M`), it is two-sided, and, for an atlas of charts of `S` in the closed half-plane, the inclusion
of `S` in `M` is incompressible and boundary-incompressible. -/
def IsSufficientlyLargeThreeManifold.IsWitness (S : Set M) : Prop :=
  IsCompact S ∧ IsConnected S ∧ TopManifold.IsProperSubmanifold 3 2 S ∧ Manifold3.IsTwoSided S ∧
    ∃ _ : ChartedSpace (EuclideanHalfSpace 2) S,
      IsLoopIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) ∧
        IsBoundaryIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M))

/-- The 3-manifold `M` is *sufficiently large*: it is orientable and irreducible, and it contains
a surface that is incompressible and boundary-incompressible.  The surface is a compact,
connected, two-sided, properly embedded surface `S ⊂ M`
(`IsSufficientlyLargeThreeManifold.IsWitness S`); being incompressible, it is not a 2-sphere, not
a projective plane and not a disc that can be pushed into the boundary of `M`.

See more: thurston-gt3m-notes p.82
Convention: M is a Hausdorff, second countable C¹ 3-manifold with boundary, not necessarily connected or compact; an oriented M is read as an orientable one; false if M is not orientable or not irreducible. S is a locally flat (proper) submanifold with a bicollar meeting ∂M in ∂S × [-1,1]. -/
structure IsSufficientlyLargeThreeManifold (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M] [SecondCountableTopology M]
    [IsManifold (𝓡∂ 3) 1 M] : Prop where
  isOrientable : Manifold.IsOrientableB (𝓡∂ 3) M
  isIrreducible : IsIrreducibleThreeManifold M
  exists_isWitness : ∃ S : Set M, IsSufficientlyLargeThreeManifold.IsWitness S

/-- The 3-manifold `M` is a *Haken manifold*: it is connected, compact, orientable and
irreducible, and it is sufficiently large, that is, it contains a surface that is incompressible
and boundary-incompressible.  The surface is a compact, connected, two-sided, properly embedded
surface `S ⊂ M` (`IsSufficientlyLargeThreeManifold.IsWitness S`); being incompressible, it is not
a 2-sphere, not a projective plane and not a disc that can be pushed into the boundary of `M`.

See more: thurston-gt3m-notes p.82
See more: afw-3-manifold-groups p.33
Convention: M is a Hausdorff, second countable C¹ 3-manifold with boundary; an oriented M is read as an orientable one, being Haken not depending on the orientation. S is required two-sided, which in an orientable M means orientable, and is a locally flat (proper) submanifold. -/
structure IsHakenManifold (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M] [SecondCountableTopology M]
    [IsManifold (𝓡∂ 3) 1 M] : Prop where
  connectedSpace : ConnectedSpace M
  compactSpace : CompactSpace M
  isOrientable : Manifold.IsOrientableB (𝓡∂ 3) M
  isIrreducible : IsIrreducibleThreeManifold M
  exists_isWitness : ∃ S : Set M, IsSufficientlyLargeThreeManifold.IsWitness S
