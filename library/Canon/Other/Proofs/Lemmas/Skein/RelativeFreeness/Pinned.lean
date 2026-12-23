import Canon.Other.Proofs.Lemmas.Skein.FramedLink.PinnedStep
import Canon.Other.Proofs.Skein.SkeinModule

/-!
# Pinned links

Relative links of a region are closed up outside an open set `U` of the surface by fixed arcs. The
links so obtained are the links pinned outside `U`: over the complement of `U` they consist of a
given set of framed points. Pinned isotopy leaves these points alone, and a pinned invariant has
the two skein relations in balls over `U`.

## Main definitions

* `Canon.FramedLink.IsPinnedSkeinInvariant`: invariance and the two relations.
-/

noncomputable section

open Set Filter Bundle Topology
open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {G : Type*} {p : M → G} {U : Set G} {L : FramedLink J M}

/-- Of a link that agrees with a model in a ball over `U`, the part outside `U` is that of the
fixed rest. -/
theorem isPinned_iff_of_agreesWith {K K' : Set (TangentBundle J M)}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hφ : range φ ⊆ p ⁻¹' U) (h : Skein.AgreesWith φ K' S L) :
    L.IsPinned p U K ↔ {a ∈ K' | p a.proj ∉ U} = K := by
  have e : {a ∈ L.support | p a.proj ∉ U} = {a ∈ K' | p a.proj ∉ U} := by
    rw [h.2]
    ext a
    refine ⟨?_, fun ha => ⟨.inl ha.1, ha.2⟩⟩
    rintro ⟨ha | ⟨q, -, rfl⟩, hn⟩
    exacts [⟨ha, hn⟩, absurd (hφ ⟨q, rfl⟩) hn]
  rw [IsPinned, e]

variable {V : Type*} [AddCommGroup V] {R : Type*} [CommRing R] [Module R V] [FiniteDimensional ℝ E]

/-- A function of pinned links does not change in pinned steps and has the two skein relations in
balls over `U`. -/
structure IsPinnedSkeinInvariant (o : ManifoldOrientation J M) (p : M → G) (U : Set G)
    (K : Set (TangentBundle J M)) (A : Rˣ) (g : FramedLink J M → V) : Prop where
  step : ∀ L L', L.IsPinned p U K → IsPinnedStep p U L L' → g L = g L'
  triple : ∀ (φ : EuclideanSpace ℝ (Fin 3) → M) (K' : Set (TangentBundle J M))
    (L LA LB : FramedLink J M), Skein.IsPositiveEmbedding o φ → range φ ⊆ p ⁻¹' U →
    Skein.AgreesWith φ K' Skein.crossingModel L → Skein.AgreesWith φ K' Skein.smoothingModelA LA →
    Skein.AgreesWith φ K' Skein.smoothingModelB LB → L.IsPinned p U K →
    g L = (A : R) • g LA + (↑A⁻¹ : R) • g LB
  circle : ∀ (φ : EuclideanSpace ℝ (Fin 3) → M) (L L' : FramedLink J M),
    Skein.IsPositiveEmbedding o φ → range φ ⊆ p ⁻¹' U →
    Skein.AgreesWith φ L.support Skein.unknotModel L' → L.IsPinned p U K →
    g L' = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • g L

end Canon.FramedLink
