import Canon.Skein.Stated.Groupoid

noncomputable section

open Set unitInterval CategoryTheory
open scoped Manifold Kronecker

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace ArcMarkedSurface

variable (S : ArcMarkedSurface 𝓝 F)

variable {S}

/-- Tangle representatives of `G`: arc diagrams (vertical framing over an injective projected core,
the two ends at any heights, so a loop `s(β_i) = t(β_i)` can be represented) lifting the `β_i` (ends
slid along the edges), pairwise disjoint in projection, each with its type.
See more: korinman-stated-skein-survey, §2.8, prose, unnumbered.
Catalogue: qt-def-stated-arc-ij-associated-to-a-path-in-a-presentation. -/
structure GroupoidGenerators.ArcRepresentatives (G : S.GroupoidGenerators)
    [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) where
  /-- The tangle representative of `β_i`. -/
  lift : G.ι → S.Tangle
  /-- Its type. -/
  liftType : G.ι → ArcLiftType
  /-- The representative of `β_i` is one arc from `s(β_i)` to `t(β_i)`. -/
  isArc : ∀ i, (lift i).IsArc (G.src i) (G.tgt i)
  /-- It is an arc diagram: vertical framing, injective projected core, no height condition. -/
  isArcDiagram : ∀ i, (lift i).IsArcDiagram
  isOfLiftType : ∀ i, (lift i).IsOfLiftType o (liftType i)
  disjoint : ∀ i i', i ≠ i' → ∀ k k' t t',
    ((lift i).arc k (½, t, ½)).1 ≠ ((lift i').arc k' (½, t', ½)).1
  represents : ∀ i k, ∃ (p : Path (S.basepoint (G.src i)) ((lift i).arc k (½, 0, ½)).1)
    (q : Path ((lift i).arc k (½, 1, ½)).1 (S.basepoint (G.tgt i))),
    (∀ t, p t ∈ range (S.edge (G.src i))) ∧ (∀ t, q t ∈ range (S.edge (G.tgt i))) ∧
    ((p.trans ⟨⟨fun t => ((lift i).arc k (½, t, ½)).1, by fun_prop⟩, rfl, rfl⟩).trans q).Homotopic
      (G.path i)

end ArcMarkedSurface

namespace Kauffman

variable {S : ArcMarkedSurface 𝓝 F} [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) (R : Type*)
  [CommRing R] (ω : Rˣ) {B : Type*} [Ring B] [Algebra R B]

variable {o} in
/-- The stated arc `β_{ij} ∈ S_A(Σ)` of `β_i ∈ G` for chosen tangle representatives.
See more: korinman-stated-skein-survey, §2.8, prose, unnumbered.
Catalogue: qt-def-stated-arc-ij-associated-to-a-path-in-a-presentation. -/
def statedArc {G : S.GroupoidGenerators} (X : G.ArcRepresentatives o) (i : G.ι) (a b : ℤˣ) :
    StatedSkeinAlgebra S o R ω :=
  StatedSkeinAlgebra.arcClass S o R ω (X.lift i) a b

end Kauffman
