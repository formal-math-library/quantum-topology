import Canon.Skein.Web.Kuperberg
import Canon.Skein.Spider.Presentation


open Set Metric
open scoped Manifold ContDiff Real

namespace LabeledManifoldGraph.WithCrossings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]


def IsB2CrossingWeb (B : Set M) (β : M → ℕ) (D : WithCrossings I M (id : ℕ → ℕ)) : Prop :=
  D.V ∩ I.boundary M = B ∧ (∀ c b, D.label c b = 1 ∨ D.label c b = 2) ∧
    (∀ p, D.endPt p ∈ B → D.label (.inl p.1) p.2 = β (D.endPt p)) ∧
    ∀ v ∈ D.V \ I.boundary M, v ∈ D.X ∨ IsB2Vertex D v

def IsB2SingleEdgeWeb (B : Set M) (β : M → ℕ) (D : WithCrossings I M (id : ℕ → ℕ)) : Prop :=
  IsB2ExtWeb B β D ∧ ∀ i b, D.label (.inl i) b = 1

end LabeledManifoldGraph.WithCrossings

namespace Kuperberg

open LabeledManifoldGraph LabeledManifoldGraph.WithCrossings

section G2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] (R : Type*) [Ring R] (q : Rˣ) (B : Set M) (β : M → ℕ)

/-- The G2-web space of a surface, which need not be orientable: combinations of G2-webs up to
isotopy and the relations `Kuperberg.g2Relations`. One of these is not in the source's list: it gives
a value to a face with two sides on a double strand. -/
abbrev G2WebSpace [Fact (Module.finrank ℝ E = 2)] (h₁ : IsUnit ((q : R) ^ 2 - 1 + ↑q⁻¹ ^ 2))
    (h₂ : IsUnit ((q : R) + 1 + ↑q⁻¹)) : Type _ :=
  WebQuotient R (IsG2Web (I := I) B β) (g2Relations I R q B β h₁ h₂)

end G2

section A2Annulus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

def IsPositiveAnnulus (o : ManifoldOrientation I M) (ψ : ℂ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℂ) I ∞ ψ ∧ Function.Periodic ψ ⟨0, 2 * π⟩ ∧
    InjOn ψ {z | |z.re| < 1 ∧ z.im ∈ Ico 0 (2 * π)} ∧
    ∀ z, ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E, b.orientation = o.toFun (ψ z) ∧
      ∀ i, b i = if (i : ℕ) = 0 then (mfderiv 𝓘(ℝ, ℂ) I ψ z (1 : ℂ) : E)
        else (mfderiv 𝓘(ℝ, ℂ) I ψ z (Complex.I : ℂ) : E)

def IsCoreCirclePair (ψ : ℂ → M) (D : WithCrossings I M (Neg.neg : SignType → SignType))
    (s : SignType) : Prop :=
  D.support ∩ ψ '' {z | |z.re| < 1} = ψ '' {z | |z.re| = 1 / 2} ∧ ∃ j₁ j₂,
    D.loop j₁ = (fun t : ℝ => ψ ⟨-1 / 2, 2 * π * t⟩) ∧
    D.loop j₂ = (fun t : ℝ => ψ ⟨1 / 2, 2 * π * t⟩) ∧
    D.label (.inr j₁) true = s ∧ D.label (.inr j₂) true = -s

def A2AnnulusRule (o : ManifoldOrientation I M)
    (D D' : WithCrossings I M (Neg.neg : SignType → SignType)) : Prop :=
  ∃ ψ : ℂ → M, IsPositiveAnnulus o ψ ∧ AgreesOff (ψ '' {z | |z.re| < 1}) D.1 D'.1 ∧
    AgreesOff (ψ '' {z | |z.re| < 1}) D'.1 D.1 ∧ D.X = D'.X ∧
    (∀ x ∈ D.X, D.overRays x = D'.overRays x) ∧ IsCoreCirclePair ψ D 1 ∧ IsCoreCirclePair ψ D' (-1)

end A2Annulus

end Kuperberg
