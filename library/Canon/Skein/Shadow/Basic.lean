import Canon.Topology.ThreeManifold.Shadow.Basic
import Canon.LinearAlgebra.Matrix.TraceIdentity
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Topology.Knot.LinkingNumber
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.Polynomial.Chebyshev
import Canon.Skein.CharacterVariety.Trace
import Canon.Skein.MultiCurve.DehnThurston
import Canon.Skein.Curves
import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Canon.Skein.Graph.SkeinAlgebra
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Canon.Topology.Knot.ConnectedSum
import Mathlib.Topology.Compactification.OnePoint.Basic

noncomputable section

open Set Topology SimplePolyhedron

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A fake surface: a Hausdorff space each point of which lies in the source of a partial
homeomorphism onto an open subset of a local model, here the compact cone from the centre `0`
over the six edges `tetVertex i`–`tetVertex j`, with its base: the points
`α • tetVertex i + β • tetVertex j`, `i ≠ j`, `0 ≤ α`, `0 ≤ β`, `α + β ≤ 1`. The base gives
boundary points (the source's shadow surfaces with boundary, "cap off ∂", Figure 22, p. 536);
boundary points are allowed, not required. Two readings are ours: "singular surface" is read
as a Hausdorff space, and the local model as the cone over the 1-skeleton of a tetrahedron.
Compactness and second countability are not imposed; the empty space qualifies.
`IsFakeSurface` (charts into the open cone, without base) is a special case.
See more: ohtsuki-problems-invariants, §12.4, unnumbered (p. 535).
Catalogue: qt-def-fake-surface. -/
def IsFakeSurfaceWithBoundary (X : Type*) [TopologicalSpace X] : Prop :=
  T2Space X ∧ ∀ x : X, ∃ e : OpenPartialHomeomorph X ↥(⋃ (i) (j) (_ : i ≠ j),
    {y : Fin 3 → ℝ | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧ y = α • tetVertex i + β • tetVertex j}),
    x ∈ e.source

/-- Auxiliary: a fake surface without boundary points, the special case of
`IsFakeSurfaceWithBoundary` meant for closed shadow surfaces: a Hausdorff space each point of which
lies in the source of a partial homeomorphism onto an open subset of the vertex local model, the
cone on the 1-skeleton of a tetrahedron (no boundary points).
Two readings are ours: "singular surface" is read as a Hausdorff space, and the source's local
model as the open cone, without its base, on the tetrahedron's 1-skeleton; so a fake surface
here has no boundary points (compactness is not imposed), and the source's shadow surfaces with
boundary are not covered.
See more: ohtsuki-problems-invariants, §12.4, unnumbered (p. 535) (auxiliary; the printed notion is
`IsFakeSurfaceWithBoundary`).
Catalogue: qt-def-fake-surface. -/
def IsFakeSurface (X : Type*) [TopologicalSpace X] : Prop :=
  T2Space X ∧ ∀ x : X, ∃ e : OpenPartialHomeomorph X LocalModel.vertex.carrier, x ∈ e.source

/-- The spine `P` of a shadow `S` is locally flat in its 4-manifold `W`: each point `x` of `P` has
a chart `e` of `W` into `ℝ³ × ℝ`, onto any open target, and a model cone `m` of a simple polyhedron,
such that `P ∩ e.source` is the preimage of `m.carrier × {0}`: `e` carries `P ∩ e.source` onto an
open piece of the model cone inside `ℝ³ × {0}`; `x` need not go to the apex. `W` is not asked to be oriented, wider than the print: `RP² × S¹` gets shadow number `0` (not proved here). Intended, not proved: `W` is then a thickening of `P`.
Meant for `L = ∅`: at a point of `P ∩ ∂W` no such chart exists. Not claimed: that `W` is oriented,
or that the gleams are determined.
See more: ohtsuki-problems-invariants, §12.4, unnumbered (p. 535).
Catalogue: qt-def-shadow-number. -/
def LinkShadow.IsLocallyFlat {N : Type} [TopologicalSpace N] {L : Set N} (S : LinkShadow N L) :
    Prop :=
  ∀ x ∈ S.P, ∃ m : LocalModel, ∃ e : OpenPartialHomeomorph S.W ((Fin 3 → ℝ) × ℝ),
    x ∈ e.source ∧ ∀ y ∈ e.source, (y ∈ S.P ↔ (e y).2 = 0 ∧ (e y).1 ∈ m.carrier)

/-- The shadow number of `M`: the least number of vertices of a closed shadow of `M` (a shadow of
the empty link, a simple polyhedron without boundary onto which a compact 4-manifold `W` with
`∂W ≅ M` collapses, coded as the open collar `W ∖ P ≃ₜ ∂W × [0, 1)`) whose spine is locally flat in
`W` (`LinkShadow.IsLocallyFlat`); `⊤` if `M` has no such shadow. Gleams are not carried (see the
header).
`W` is not asked to be oriented, wider than the print: `RP² × S¹` gets `0` (not proved here).
See more: ohtsuki-problems-invariants, §12.4, unnumbered (p. 535).
Catalogue: qt-def-shadow-number. -/
def shadowNumber (M : Type) [TopologicalSpace M] : ℕ∞ :=
  ⨅ S : {S : LinkShadow M (∅ : Set M) // S.IsLocallyFlat}, (pointsOf S.1.P .vertex).encard

namespace ParametrizedKnot

/-- `k` is a connected sum `K_n` of `n` copies of `K`: an unknot for `n = 0`; for `n + 1`, `k` is
ambient isotopic to a knot `k'` that is a connected sum `k₁ # k₂` (`IsConnectedSum`) whose left
summand `k₁` is a `K_n` and whose right summand `k₂` is ambient isotopic to `K`.
See more: sikora-character-varieties, §11 (proof continuation), unnumbered, p.21.
Catalogue: qt-con-the-spatial-graph-k-n-g-and-3-manifold-m-n-g. -/
def IsConnectedSumPow (K : ParametrizedKnot) : ℕ → ParametrizedKnot → Prop
  | 0, k => k.IsUnknot
  | n + 1, k => ∃ k₁ k₂ k' : ParametrizedKnot, IsConnectedSumPow K n k₁ ∧ k₂.AmbientIsotopic K ∧
      k'.AmbientIsotopic k ∧ k₁.IsConnectedSum k₂ k'

end ParametrizedKnot

/-- `Γ ⊆ ℝ³` is a spatial graph `K_{n,g}`: `g` unlinked copies `k i` of `K_n`, `k i` in the slab
`2i < x₀ < 2i + 1`, joined by `g - 1` trivial tunnels in normal form: the `i`-th tunnel is the
straight segment from a point `p i` of `k i` where `x₀` is maximal on `k i` to a point `q i` of
`k (i + 1)` where `x₀` is minimal on `k (i + 1)`. Its interior lies strictly between the two
copies in `x₀` and in no other slab, so it meets the knots only at its ends.
See more: sikora-character-varieties, §11 (proof continuation), unnumbered, p.21.
Catalogue: qt-con-the-spatial-graph-k-n-g-and-3-manifold-m-n-g. -/
def IsKnotGraph (K : ParametrizedKnot) (n g : ℕ) (Γ : Set ℝ³) : Prop :=
  ∃ (k : ℕ → ParametrizedKnot) (p q : ℕ → ℝ³),
    (∀ i < g, ParametrizedKnot.IsConnectedSumPow K n (k i) ∧
      ∀ z, k i z 0 ∈ Ioo (2 * i : ℝ) (2 * i + 1)) ∧
    (∀ i, i + 1 < g → p i ∈ range (k i) ∧ (∀ z, k i z 0 ≤ p i 0) ∧
      q i ∈ range (k (i + 1)) ∧ ∀ z, q i 0 ≤ k (i + 1) z 0) ∧
    Γ = (⋃ i < g, range (k i)) ∪ ⋃ i, ⋃ (_ : i + 1 < g), segment ℝ (p i) (q i)

/-- `ε` is a tubular radius of a spatial graph `Γ ⊆ ℝ³`: `0 < ε`, and for every `0 < δ ≤ ε` the
complement in `S³ = ℝ³ ∪ {∞}` of the open `δ`-neighbourhood `Metric.thickening δ Γ` is
homeomorphic to the one at `ε`, and its interior to the open complement `S³ ∖ Γ`. This is our
stand-in for the source's ⸤open tabular neighborhood⸥. Not claimed: that the neighbourhood is a
regular neighbourhood, or that every `K_{n,g}` has a tubular radius.
See more: sikora-character-varieties, §11 (proof continuation), unnumbered, p.21.
Catalogue: qt-con-the-spatial-graph-k-n-g-and-3-manifold-m-n-g. -/
def IsTubularRadius (ε : ℝ) (Γ : Set ℝ³) : Prop :=
  0 < ε ∧ ∀ δ ∈ Ioc 0 ε,
    Nonempty (↥(((↑) '' Metric.thickening δ Γ : Set (OnePoint ℝ³))ᶜ) ≃ₜ
      ↥(((↑) '' Metric.thickening ε Γ : Set (OnePoint ℝ³))ᶜ)) ∧
    Nonempty (↥(interior (((↑) '' Metric.thickening δ Γ : Set (OnePoint ℝ³))ᶜ)) ≃ₜ
      ↥(((↑) '' Γ : Set (OnePoint ℝ³))ᶜ))

/-- The exterior `M_{n,g}` of a spatial graph `Γ ⊆ ℝ³` at a tubular radius `ε`
(`IsTubularRadius ε Γ`), as a subspace of `S³ = ℝ³ ∪ {∞}`: the complement of the open
`ε`-neighbourhood `Metric.thickening ε Γ`, a closed and hence compact subset of `S³`. For a
`K_{n,g}` this is our reading of the source's `M_{n,g}`, the complement of an open tubular
neighbourhood. Not claimed: that its boundary is a closed surface of genus `g`.
See more: sikora-character-varieties, §11 (proof continuation), unnumbered, p.21.
Catalogue: qt-con-the-spatial-graph-k-n-g-and-3-manifold-m-n-g. -/
def spatialGraphExterior (ε : ℝ) (Γ : Set ℝ³) (_ : IsTubularRadius ε Γ) : Set (OnePoint ℝ³) :=
  ((↑) '' Metric.thickening ε Γ)ᶜ

/-- The open complement `S³ ∖ Γ` of a spatial graph `Γ ⊆ ℝ³` in `S³ = ℝ³ ∪ {∞}`. For a `K_{n,g}` it
is homeomorphic to the interior of `M_{n,g}` (`spatialGraphExterior`), with the same `π₁`, which is
how the source uses `M_{n,g}`.
See more: sikora-character-varieties, §11 (proof continuation), unnumbered, p.21.
Catalogue: qt-con-the-spatial-graph-k-n-g-and-3-manifold-m-n-g. -/
def spatialGraphComplement (Γ : Set ℝ³) : Set (OnePoint ℝ³) :=
  ((↑) '' Γ)ᶜ
