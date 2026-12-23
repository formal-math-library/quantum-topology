import Canon.Topology.ManifoldGraph.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Logic.Relation


universe u v w

namespace LabeledManifoldGraph

open Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H H' : Type*} [TopologicalSpace H]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E H'} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] {Λ : Type*}
  {τ : Λ → Λ} {A : Set M} {β : M → Λ} {B' : Set N} {β' : N → Λ}

structure WithBoundary.IsContraction (ι : M → N) (Γ : WithBoundary I M τ A β)
    (Γ' Γ'' : WithBoundary J N τ B' β') : Prop where
  isSmoothEmbedding : Manifold.IsSmoothEmbedding I J ∞ ι
  support_inter_range : Γ'.support ∩ range ι = ι '' A
  glued_mem : ∀ x ∈ A, ι x ∈ Γ'.V ∧ Γ'.valence (ι x) = 1
  support_eq : Γ''.support = ι '' Γ.support ∪ Γ'.support
  V_eq : Γ''.V = (ι '' Γ.V ∪ Γ'.V) \ ι '' A
  map_cell : ∀ c, ∃ c'' r, ∃ φ : ℝ → ℝ,
    (if r then StrictAntiOn φ (Γ.dom c) else StrictMonoOn φ (Γ.dom c)) ∧
      MapsTo φ (Γ.dom c) (Γ''.dom c'') ∧ (∀ t ∈ Γ.dom c, ι (Γ.path c t) = Γ''.path c'' (φ t)) ∧
      ∀ b, Γ''.label c'' (b ^^ r) = Γ.label c b
  map_cell' : ∀ c, ∃ c'' r, ∃ φ : ℝ → ℝ,
    (if r then StrictAntiOn φ (Γ'.dom c) else StrictMonoOn φ (Γ'.dom c)) ∧
      MapsTo φ (Γ'.dom c) (Γ''.dom c'') ∧ (∀ t ∈ Γ'.dom c, Γ'.path c t = Γ''.path c'' (φ t)) ∧
      ∀ b, Γ''.label c'' (b ^^ r) = Γ'.label c b

def IsLinearContraction {R : Type*} [AddCommMonoid R] (ι : M → N)
    (Γ : LinearManifoldGraph I M τ R A β) (Γ' : WithBoundary J N τ B' β')
    (Y : LinearManifoldGraph J N τ R B' β') : Prop :=
  ∃ ρ : (Quot fun T T' : WithBoundary I M τ A β ↦ T.Isotopic T'.toLabeledManifoldGraph) →
      Quot fun T T' : WithBoundary J N τ B' β' ↦ T.Isotopic T'.toLabeledManifoldGraph,
    (∀ c ∈ Γ.support, ∃ (T : WithBoundary I M τ A β) (T' T'' : WithBoundary J N τ B' β'),
      Quot.mk _ T = c ∧ Quot.mk _ T'' = ρ c ∧
        (∃ h : Γ'.Isotopy T'.toManifoldGraph, (∀ t, ∀ x ∈ range ι, h.toFun t x = x) ∧
          ∀ e b, T'.label (h.σ e) (b ^^ h.rev e) = Γ'.label e b) ∧
        T.IsContraction ι T' T'') ∧
    Y = Finsupp.mapDomain ρ Γ

end LabeledManifoldGraph
