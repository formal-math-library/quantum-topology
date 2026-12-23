import Canon.Skein.Spider.Presentation


open Set Metric
open scoped Manifold ContDiff TensorProduct

namespace LabeledManifoldGraph.WithCrossings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {Λ : Type*} {τ : Λ → Λ}

def IsB2CrossWeb (B : Set M) (β : M → ℕ) (D : WithCrossings I M (id : ℕ → ℕ)) : Prop :=
  D.V ∩ I.boundary M = B ∧ (∀ c b, D.label c b = 1 ∨ D.label c b = 2) ∧
    (∀ p, D.endPt p ∈ B → D.label (.inl p.1) p.2 = β (D.endPt p)) ∧
    (∀ p, D.endPt p ∈ D.X → D.label (.inl p.1) p.2 = 1) ∧
    ∀ v ∈ D.V \ I.boundary M, v ∈ D.X ∨ IsB2Vertex D v

end LabeledManifoldGraph.WithCrossings

namespace Kuperberg

open LabeledManifoldGraph LabeledManifoldGraph.WithCrossings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] (R : Type*)

section A2

variable [Ring R] (t : Rˣ) (o : ManifoldOrientation I M) (B : Set M) (ε : M → SignType)

def a2CrossingCoeff (s : SignType) : R × R :=
  (↑(t ^ (-2 * (s : ℤ))), ↑(t ^ (s : ℤ)))

def a2CrossingRelations : Set (Subtype (IsA2Web (I := I) B ε) →₀ R) :=
  {x | ∃ (φ : ℂ → M) (D D₁ D₂ : Subtype (IsA2Web (I := I) B ε)) (s : SignType),
    IsOrientedEmbeddedDisc o φ ∧ AgreeOffDisc φ D.1 D₁.1 ∧ AgreeOffDisc φ D.1 D₂.1 ∧ IsBlob φ D.1 1 1 4 ∧
    CrossingSign φ D.1 s ∧ IsArcs φ D₁.1 ∧ IsBlob φ D₂.1 2 0 4 ∧
    x = .single D 1 - .single D₁ (a2CrossingCoeff R t s).1 - .single D₂ (a2CrossingCoeff R t s).2}

end A2

section T6

variable [Ring R]

def b2SquareRelationsOn [Fact (Module.finrank ℝ E = 2)]
    (P : WithCrossings I M (id : ℕ → ℕ) → Prop) : Set (Subtype P →₀ R) :=
  {x | ∃ (φ : ℂ → M) (W₀ W₁ A₀ A₁ : Subtype P),
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ ∧
    AgreeOffDisc φ W₀.1 W₁.1 ∧ AgreeOffDisc φ W₀.1 A₀.1 ∧ AgreeOffDisc φ W₀.1 A₁.1 ∧
    IsBlob φ W₀.1 2 0 4 ∧ IsBlob φ W₁.1 2 0 4 ∧ LabelOn (φ '' sphere 0 1) W₀.1 1 ∧ IsArcs φ A₀.1 ∧
    IsArcs φ A₁.1 ∧ (∀ y ∈ φ '' sphere 0 1, ∀ z ∈ φ '' sphere 0 1,
      (W₀.1.VertexPaired φ y z ↔ A₀.1.RimJoined φ y z) ∧
        (W₁.1.VertexPaired φ y z ↔ A₁.1.RimJoined φ y z)) ∧
    (∃ y ∈ φ '' sphere 0 1, ∃ z ∈ φ '' sphere 0 1,
      W₀.1.VertexPaired φ y z ∧ ¬ W₁.1.VertexPaired φ y z) ∧
    x = .single W₀ 1 - .single W₁ 1 - .single A₀ 1 + .single A₁ 1}

end T6

section B2

variable [CommRing R] (t : Rˣ) (h : IsUnit ((t : R) + ↑t⁻¹)) (o : ManifoldOrientation I M)

noncomputable def b2CrossingCoeff : R × R × R :=
  (-↑t, -(↑t⁻¹ ^ 2 * ↑h.unit⁻¹), -↑h.unit⁻¹)

def b2CrossingRelations (P : WithCrossings I M (id : ℕ → ℕ) → Prop) : Set (Subtype P →₀ R) :=
  {x | ∃ (φ : ℂ → M) (D S₀ S₁ W : Subtype P), IsOrientedEmbeddedDisc o φ ∧ AgreeOffDisc φ D.1 S₀.1 ∧
    AgreeOffDisc φ D.1 S₁.1 ∧ AgreeOffDisc φ D.1 W.1 ∧ IsBlob φ D.1 1 1 4 ∧
    LabelOn (φ '' closedBall 0 1) D.1 1 ∧ IsSmoothing φ D.1 S₀.1 (-1) ∧
    IsSmoothing φ D.1 S₁.1 1 ∧ IsBlob φ W.1 2 0 4 ∧ LabelOn (φ '' sphere 0 1) W.1 1 ∧
    (∀ v ∈ W.1.V ∩ φ '' closedBall 0 1, IsB2Vertex W.1 v) ∧ (∀ y ∈ φ '' sphere 0 1,
      ∀ z ∈ φ '' sphere 0 1, y ≠ z → (W.1.VertexPaired φ y z ↔ S₁.1.RimJoined φ y z)) ∧
    x = .single D 1 - .single S₀ (b2CrossingCoeff R t h).1 -
      .single S₁ (b2CrossingCoeff R t h).2.1 - .single W (b2CrossingCoeff R t h).2.2}

abbrev B2CrossWebSpace [Fact (Module.finrank ℝ E = 2)] (B : Set M) (β : M → ℕ) : Type _ :=
  WebQuotient R (IsB2CrossWeb (I := I) B β)
    (b2Relations I R (t ^ 2) (IsB2CrossWeb (I := I) B β) ∪
      b2SquareRelationsOn I R (IsB2CrossWeb (I := I) B β) ∪
      b2CrossingRelations I R t h o (IsB2CrossWeb (I := I) B β))

end B2

end Kuperberg
