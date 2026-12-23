import Canon.Skein.Stated.Reduced
import Canon.Skein.Algebra.CrossingFiltration

noncomputable section

open Set unitInterval
open scoped Manifold ContDiff

local notation "½" =>
  (⟨1 / 2, by norm_num,
    by norm_num⟩ : I)

variable {V K : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace K] {J : ModelWithCorners ℝ V K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M]

variable {V' K' : Type*}
  [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [TopologicalSpace K'] {J' : ModelWithCorners ℝ V' K'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace K' M']

namespace ArcMarkedSurface

/-- The punctures of `Σ`: the connected components of `∂Σ \ A`.
See more: karuo-korinman-semi-weight, Definition 2.1(2).
See more: korinman-stated-skein-survey, §2.1, prose.
Catalogue: qt-def-puncture-and-inner-puncture-of-a-marked-surface. -/
def punctures (X : ArcMarkedSurface J M) : Set (Set M) :=
  {C | ∃ z ∈ J.boundary M \ ⋃ i, range (X.edge i),
    C = connectedComponentIn (J.boundary M \ ⋃ i, range (X.edge i)) z}

/-- `P̊`: the inner punctures, the punctures homeomorphic to a circle.
See more: karuo-korinman-semi-weight, Definition 2.1(2).
See more: korinman-stated-skein-survey, §2.1, prose.
Catalogue: qt-def-puncture-and-inner-puncture-of-a-marked-surface. -/
def innerPunctures (X : ArcMarkedSurface J M) : Set (Set M) :=
  {C ∈ X.punctures | Nonempty (C ≃ₜ Circle)}

/-- `P^∂`: the boundary punctures, the punctures homeomorphic to an open interval.
See more: karuo-korinman-semi-weight, Definition 2.1(2).
See more: korinman-stated-skein-survey, §2.1, prose.
Catalogue: qt-def-puncture-and-inner-puncture-of-a-marked-surface. -/
def boundaryPunctures (X : ArcMarkedSurface J M) : Set (Set M) :=
  {C ∈ X.punctures | Nonempty (C ≃ₜ Ioo (0 : ℝ) 1)}

/-- `Γ^∂`: the boundary components of `Σ` meeting `A`.
See more: karuo-korinman-semi-weight, Definition 2.1(2).
See more: korinman-stated-skein-survey, §2.1, prose.
Catalogue: qt-def-puncture-and-inner-puncture-of-a-marked-surface. -/
def markedBoundaryComponents (X : ArcMarkedSurface J M) : Set (Set M) :=
  {C | ∃ z ∈ J.boundary M,
    C = connectedComponentIn (J.boundary M) z ∧ ∃ i t, X.edge i t ∈ C}

/-- `π : Σ₁ ⊔ Σ₂ → Σ'` exhibits `Σ' = Σ₁ ∪_{a₁#a₂} Σ₂`: the gluing of `Σ₁ ⊔ Σ₂` (orientation
`o₁ ⊔ o₂`) identifying exactly `ϕ_{a₁}(1 - t) ~ ϕ_{a₂}(t)`, with edges `(A₁ ∪ A₂) \ {a₁, a₂}`.
See more: karuo-korinman-semi-weight, Definition 2.1(3).
Catalogue: qt-con-gluing-of-surfaces-along-boundary-arcs. -/
def IsSumEdgeGluing {X : ArcMarkedSurface J M}
    {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
    (Y : ArcMarkedSurface J N) (a : X.Edge) (b : Y.Edge)
    (Z : ArcMarkedSurface J' M')
    [FiniteDimensional ℝ V]
    [IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ V = 2)]
    [IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) N] [SecondCountableTopology N]
    [FiniteDimensional ℝ V']
    [IsManifold J' ((⊤ : ℕ∞) : WithTop ℕ∞) M'] [SecondCountableTopology M']
    [Fact (Module.finrank ℝ V' = 2)]
    (oX : ManifoldOrientation (J.prod (𝓡∂ 1)) (M × Icc (-1 : ℝ) 1))
    (oY : ManifoldOrientation (J.prod (𝓡∂ 1)) (N × Icc (-1 : ℝ) 1))
    (oZ : ManifoldOrientation (J'.prod (𝓡∂ 1)) (M' × Icc (-1 : ℝ) 1))
    (g : C(M ⊕ N, M')) : Prop :=
  (X.sum Y).IsGluing
    (fun _ : Unit => (Sum.inl a, Sum.inr b))
    Z (oX.sum oY) oZ g

/-- `Σ` is the punctured bigon `D₁ = (Σ_{0,2}, {a_L, a_R})`: `D(1)`, two edges on its outer circle.
See more: karuo-korinman-semi-weight, §4, unnumbered (introduction of D1).
Catalogue: qt-con-punctured-bigon-marked-surface. -/
abbrev IsPuncturedBigon (X : ArcMarkedSurface J M) : Prop :=
  X.IsPuncturedPolygon 2 1

/-- `x <_{o₊} y` on the edge `b`: the order `o` induces on `b`. In an edge chart `T` of `o` at `b`
(along which `b` runs in the direction `+x` of `o₊`), `x = T(s', -1, ·)`, `y = T(t', -1, ·)` with
`s' < t'`, as in `IsConsecutiveEndpoints`.
See more: karuo-korinman-semi-weight, Definition 2.9(1).
See more: korinman-unicity-reduced-stated, §2.1, unnumbered (prose, p.4).
Catalogue: qt-def-o-increasing-state. -/
def EdgeLT (X : ArcMarkedSurface J M) [FiniteDimensional ℝ V]
    [IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ V = 2)]
    (oX : ManifoldOrientation (J.prod (𝓡∂ 1)) (M × Icc (-1 : ℝ) 1))
    (a : X.Edge) (x₀ x₁ : M) : Prop :=
  ∃ T, X.IsEdgeChart oX a T ∧
    ∃ c₀ c₁ : SkeinCube, c₀.1.2.1 = -1 ∧ c₁.1.2.1 = -1 ∧ c₀.1.1 < c₁.1.1 ∧
      x₀ = (T c₀).1 ∧ x₁ = (T c₁).1

section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : ArcMarkedSurface 𝓝 F}

/-- The tangent line, at a point `x` of the core of `L`, of the projection of `L` to `Σ`: the image
of the differential at `x` of the projected core, as a subspace of the model space of `Σ`. It is
`⊥` at the points where the projection is not an immersion. -/
def _root_.ComplementaryLemmas.diagramTangent (L : S.Tangle) :
    L.κ × I ⊕ L.link.ι × Circle → Submodule ℝ E :=
  Sum.elim (fun x => (mfderiv (𝓡∂ 1) 𝓝 (L.arcDiagram x.1) x.2).range)
    fun x => (mfderiv (𝓡 1) 𝓝 (L.link.coreProjection x.1) x.2).range

/-- `L` is in standard position, so that its projection to `Σ` is a diagram:
* the framing is vertical and points upwards: every framing segment lies over one point of `Σ` and
  is run through with increasing height;
* the projection of the core is smooth and an immersion;
* its only multiple points are transversal double points over the interior of `Σ`: two points of
  the core with the same image lie over the interior, the two tangent lines of the diagram there
  meet in `0` alone, and no third point of the core has that image.

See more: karuo-korinman-semi-weight, Definition 2.2(2).
See more: karuo-korinman-semi-weight, Definition 2.2(3).
Catalogue: qt-def-arc-and-loop-diagram-components. -/
def Tangle.IsStandard (L : S.Tangle) : Prop :=
  (∀ k θ, (∀ s, (L.link.ribbonMap (k, θ, s)).1 = L.link.coreProjection k θ) ∧
    StrictMono fun s => (L.link.ribbonMap (k, θ, s)).2) ∧
  (∀ k t, (∀ s, (L.arc k (FramedLink.band s, t, ½)).1 = L.arcDiagram k t) ∧
    StrictMono fun s => (L.arc k (FramedLink.band s, t, ½)).2) ∧
  (∀ k, ContMDiff (𝓡 1) 𝓝 ∞ (L.link.coreProjection k)) ∧
  (∀ k, ContMDiff (𝓡∂ 1) 𝓝 ∞ (L.arcDiagram k)) ∧
  (∀ x, ComplementaryLemmas.diagramTangent L x ≠ ⊥) ∧
  ∀ x y, x ≠ y → (L.core x).1 = (L.core y).1 → (L.core x).1 ∈ 𝓝.interior F ∧
    Disjoint (ComplementaryLemmas.diagramTangent L x) (ComplementaryLemmas.diagramTangent L y) ∧
    ∀ z, (L.core z).1 = (L.core x).1 → z = x ∨ z = y

end

/-- An arc: a diagram with one component, open, and no double point.
See more: karuo-korinman-semi-weight, Definition 2.2(3).
Catalogue: qt-def-arc-and-loop-diagram-components. -/
def Tangle.IsArcDiagram {X : ArcMarkedSurface J M} (α : X.Tangle) : Prop :=
  α.IsStandard ∧
    IsEmpty α.link.ι ∧
    Nat.card α.κ = 1 ∧
    InjOn Prod.fst (range α.core)

/-- A loop: a diagram with one component, closed, and no double point.
See more: karuo-korinman-semi-weight, Definition 2.2(3).
Catalogue: qt-def-arc-and-loop-diagram-components. -/
def Tangle.IsLoopDiagram {X : ArcMarkedSurface J M} (α : X.Tangle) : Prop :=
  α.IsStandard ∧
    IsEmpty α.κ ∧
    Nat.card α.link.ι = 1 ∧
    InjOn Prod.fst (range α.core)

end ArcMarkedSurface
