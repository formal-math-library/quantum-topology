import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Published.Geometry.EmbeddingIsotopy
import Canon.Published2.FramedConfiguration
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Adding a point to a configuration

The configuration spaces of an open manifold are connected by stabilization maps: the points of a
configuration are pushed away from an end of the manifold, which makes room for a new point there.

## Main definitions

* `Published2.FramedConfiguration.IsPush I e`: the map `e` is an embedding of the manifold in itself
  that is isotopic to the identity.
* `Published2.FramedConfiguration.stabilize he hp hv`: the stabilization map of framed
  configurations that pushes the points by `e` and adds the framed point `p`.
-/

open Published.Geometry
open scoped ContDiff Manifold

namespace Published2.FramedConfiguration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]

/-- The map `e` from the manifold `M` to itself is an embedding that is **isotopic to the identity**:
a smooth family of smooth embeddings of `M` in itself, for the times from `0` to `1`, leads from the
identity to `e`.  The embeddings need not be onto, so that they can push an open manifold away from
its ends.

See more: standard notion (Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Section 7.1) -/
def IsPush {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    (e : M → M) : Prop :=
  ∃ σ : M × unitInterval → M, IsEmbeddingIsotopy I I σ ∧ (∀ x, σ (x, 0) = x) ∧ ∀ x, σ (x, 1) = e x

variable [ChartedSpace E M] {e : M → M}

private theorem IsPush.isSmoothEmbedding (he : IsPush 𝓘(ℝ, E) e) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e := by
  obtain ⟨σ, hσ, -, h1⟩ := he
  exact funext h1 ▸ hσ.isSmoothEmbedding 1

variable [IsManifold 𝓘(ℝ, E) ∞ M] {n : ℕ} {p : TangentBundle 𝓘(ℝ, E) M}

private theorem snoc_mem_space (he : IsPush 𝓘(ℝ, E) e) (hp : p.proj ∉ Set.range e) (hv : p.snd ≠ 0)
    (x : space 𝓘(ℝ, E) M (Fin n)) :
    Fin.snoc (fun i => tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) e (x.1 i)) p ∈
      space 𝓘(ℝ, E) M (Fin (n + 1)) := by
  constructor
  · have h : (fun i => (Fin.snoc (α := fun _ => TangentBundle 𝓘(ℝ, E) M)
        (fun i => tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) e (x.1 i)) p i).proj) =
        Fin.snoc (α := fun _ => M) (fun i => e (x.1 i).proj) p.proj := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    rw [h]
    exact Fin.snoc_injective_iff.2 ⟨he.isSmoothEmbedding.isEmbedding.injective.comp x.2.1,
      fun ⟨i, hi⟩ => hp ⟨_, hi⟩⟩
  · refine Fin.lastCases ?_ fun i => ?_
    · rwa [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      exact fun h => x.2.2 i (he.isSmoothEmbedding.isImmersion.injective_mfderiv (by simp) _
        (h.trans (map_zero _).symm))

/-- The **stabilization map** of configuration spaces of framed points, from the configurations of
`n` points of a manifold `M` without boundary to those of `n + 1` points.  Let `e` be an embedding
of `M` in itself that is isotopic to the identity, and let `p` be a framed point outside its image:
`e` has pushed `M` away from an end, which makes room for `p` there.  The map sends `(x₁, …, xₙ)` to
`(e x₁, …, e xₙ, p)`, and the derivative of `e` takes the framings along.

See more: standard notion (McDuff, Configuration spaces of positive and negative particles)
Convention: ordered configurations with framings, where the source has unordered ones without; when both are forgotten it is the map of the source, which sends the set `c` of points to `e(c) ∪ {p}`. -/
noncomputable def stabilize (he : IsPush 𝓘(ℝ, E) e) (hp : p.proj ∉ Set.range e) (hv : p.snd ≠ 0) :
    C(space 𝓘(ℝ, E) M (Fin n), space 𝓘(ℝ, E) M (Fin (n + 1))) where
  toFun x := ⟨Fin.snoc (fun i => tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) e (x.1 i)) p,
    snoc_mem_space he hp hv x⟩
  continuous_toFun := Continuous.subtype_mk (Continuous.finSnoc (continuous_pi fun i =>
    (he.isSmoothEmbedding.contMDiff.continuous_tangentMap (by simp)).comp
      ((continuous_apply i).comp continuous_subtype_val)) continuous_const) _

end Published2.FramedConfiguration
