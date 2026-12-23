import Canon.Skein.Stated.Basic

/-!
# The image of a stated diagram

An embedding of marked surfaces carries the diagram of a stated tangle to a diagram. On which side
of an end the next one lies in height is not part of the image and is prescribed separately, edge by
edge.

## Main definitions

* `ComplementaryLemmas.StatedDiagram.IsOrderedOn`: the heights of the ends over an edge go up along it, or
  against it.
* `ComplementaryLemmas.StatedDiagram.IsImage`: the image of a diagram under an embedding.
-/

noncomputable section

open Set ArcMarkedSurface
open scoped Manifold

namespace ComplementaryLemmas.StatedDiagram

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H F']
  {S : ArcMarkedSurface 𝓝 F} {S' : ArcMarkedSurface 𝓝 F'} [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F'] [SecondCountableTopology F']

/-- The heights of the ends of `L` over the edge `b` go up along `b`: in the direction of the
boundary orientation of `o` if `d = 1`, and against it if `d = -1`. In particular no two of these
ends lie over one point of `b`. Holding for every edge with `d = 1`, this is the positive order
(`ArcMarkedSurface.Tangle.IsPositivelyOrdered`), and it is read off edge charts in the same way.
See more: costantino-le-stated-skein, §2.4, pp. 11-12. -/
def IsOrderedOn (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) (b : S.Edge) (d : ℤˣ)
    (L : S.Tangle) : Prop :=
  ∀ x ∈ L.ends, ∀ y ∈ L.ends, x.1 ∈ range (S.edge b) → y.1 ∈ range (S.edge b) → (x.2 : ℝ) < y.2 →
    ∃ T, S.IsEdgeChart o b T ∧ ∃ p q : SkeinCube, p.1.2.1 = -1 ∧ q.1.2.1 = -1 ∧
      ((d : ℤ) : ℝ) * p.1.1 < ((d : ℤ) : ℝ) * q.1.1 ∧ x.1 = (T p).1 ∧ y.1 = (T q).1

/-- The diagram of `L'` is the image under `f` of the diagram of `L`, with the same states: `L'` is
the image of `L` with its heights changed so that over each point of the surface the strands keep
their order. Nothing is said on the height order of ends over different points of an edge. -/
def IsImage {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}
    {o' : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F' × Icc (-1 : ℝ) 1)} (f : S.Embedding S' o o')
    (L : S.StatedTangle) (L' : S'.StatedTangle) : Prop :=
  ∃ φ : F' × Icc (-1 : ℝ) 1 ≃ₜ F' × Icc (-1 : ℝ) 1,
    (∀ x, (φ x).1 = x.1) ∧ (∀ x y, x.1 = y.1 → (x.2 : ℝ) < y.2 → ((φ x).2 : ℝ) < (φ y).2) ∧
    L'.ribbon = (fun x => φ (f.toFun x.1, x.2)) '' L.ribbon ∧
    range L'.core = (fun x => φ (f.toFun x.1, x.2)) '' range L.core ∧
    ∀ y v, L'.HasState y v ↔ ∃ x, L.HasState x v ∧ φ (f.toFun x.1, x.2) = y

end ComplementaryLemmas.StatedDiagram
