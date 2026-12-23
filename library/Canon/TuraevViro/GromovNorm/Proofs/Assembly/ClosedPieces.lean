/-
The closed atoroidal manifolds among the pieces of the decomposition.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Riemannian.Geometrisation.HyperbolicQuotient
import Canon.Manifold.ModelChangeEuclidean
import Canon.Manifold3.Atoroidal
import Canon.Riemannian.ConstantCurvature
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.Irreducible
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.FillingHolonomy

/-!
# Closed atoroidal manifolds

A closed orientable irreducible atoroidal manifold is Seifert fibred or hyperbolic, if closed
manifolds with infinite fundamental group are hyperbolic, Seifert fibred or have an injective
torus, and those with finite fundamental group are Seifert fibred.

## Main results

* `TuraevViro.Assembly.seifert_or_hyperbolic_of_closed`: the closed case of the decomposition.
-/

noncomputable section

open Set Function Topology TopManifold
open scoped Manifold ContDiff

namespace TuraevViro.Assembly

/-- **The closed case of the decomposition.** -/
theorem seifert_or_hyperbolic_of_closed
    (hgeo : ∀ {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N], Manifold.IsOrientableB (𝓡 3) N → Manifold3.IsIrreducible N →
      ∀ x : N, Infinite (FundamentalGroup N x) →
        (∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun p : N => TangentSpace (𝓡 3) p),
          Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1)) ∨
        Nonempty (Manifold3.SeifertFibration N) ∨
        ∃ c : (Circle × Circle) × ℝ → N, IsOpenEmbedding c ∧
          Manifold3.IsPi1Injective (range fun p => c (p, 0)))
    (hfinite : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N], Manifold.IsOrientableB (𝓡 3) N →
      ∀ x : N, Finite (FundamentalGroup N x) → Nonempty (Manifold3.SeifertFibration N))
    (N : Type) [TopologicalSpace N] (h : IsToralManifold N) (hconn : ConnectedSpace N)
    (hb : TopManifold.boundary 3 N = ∅) (hirr : Manifold3.IsIrreducible N)
    (ha : Manifold3.IsAtoroidal N) :
    Nonempty (Manifold3.SeifertFibration N) ∨
      ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 N)ᶜ, S.volume ≠ ⊤ := by
  have := h.compactSpace
  have := h.t2Space
  have := h.manifold.1
  obtain ⟨cs, hcs⟩ := Manifold3.exists_smoothStructure_halfSpace h.manifold
  let := cs
  have : IsManifold (𝓡∂ 3) ∞ N := hcs
  have : IsManifold (𝓡∂ 3) 1 N := .of_le (n := ∞) (by simp)
  obtain ⟨μ⟩ := h.oriented
  have hM := isOrientableB_of_rOrientation μ
  have hb' : (𝓡∂ 3).boundary N = ∅ := by rw [← boundary_eq_modelBoundary, hb]
  have : BoundarylessManifold (𝓡∂ 3) N := ModelWithCorners.Boundaryless.of_boundary_eq_empty hb'
  let e : N ≃ₜ Manifold.OverEuclidean 3 N :=
    (Manifold.OverEuclidean.diffeomorph 3 N ∞).toHomeomorph
  have : CompactSpace (Manifold.OverEuclidean 3 N) := e.compactSpace
  have : T2Space (Manifold.OverEuclidean 3 N) := e.t2Space
  have : SecondCountableTopology (Manifold.OverEuclidean 3 N) :=
    e.symm.secondCountableTopology
  have : ConnectedSpace (Manifold.OverEuclidean 3 N) := e.surjective.connectedSpace e.continuous
  have hor : Manifold.IsOrientableB (𝓡 3) (Manifold.OverEuclidean 3 N) :=
    hM.map fun o => Manifold.OverEuclidean.orientation 3 o
  obtain ⟨x⟩ := (inferInstance : Nonempty (Manifold.OverEuclidean 3 N))
  rcases finite_or_infinite (FundamentalGroup (Manifold.OverEuclidean 3 N) x) with hf | hinf
  · exact Or.inl ((hfinite _ hor x hf).map fun F => F.map e.symm)
  rcases hgeo hor (Manifold3.IsIrreducible.of_isOpenEmbedding_of_isClosed_range hirr
      e.symm.isOpenEmbedding (by simp [e.symm.surjective.range_eq])) x hinf with
    ⟨g, hgc, hgk⟩ | hS | ⟨c, hc, hinj⟩
  · obtain ⟨S, -⟩ := Hyperbolic.CompleteStructure.exists_smooth_of_hasConstantCurvature g hgc hgk
    have : CompactSpace ↥(TopManifold.boundary 3 N)ᶜ :=
      isCompact_iff_compactSpace.1 (by simpa [hb] using isCompact_univ)
    exact Or.inr ⟨_, VolumeConjecture.Expansion.volume_ne_top_of_compactSpace
      (S.transport ((Homeomorph.setCongr (by rw [hb, compl_empty])).trans
        ((Homeomorph.Set.univ N).trans e)))⟩
  · exact Or.inl (hS.map fun F => F.map e.symm)
  · -- an injective torus cannot be carried into the empty boundary
    exfalso
    let k : Circle × Circle → Manifold.OverEuclidean 3 N := fun p => c (p, 0)
    let K : Circle × Circle ≃ₜ range k :=
      (hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)).toHomeomorph
    let f : C(Circle × Circle, N) := ((e.symm : C(_, N)).comp
      ⟨Subtype.val, continuous_subtype_val⟩).comp (K : C(Circle × Circle, range k))
    obtain ⟨g, -, hg⟩ := ha f fun p => by
      intro a b hab
      simp only [f, FundamentalGroup.map_comp_apply] at hab
      exact (FundamentalGroup.map_homeomorph_bijective K p).1
        (hinj (K p) ((FundamentalGroup.map_homeomorph_bijective e.symm _).1 hab))
    exact (hb.subset (hg (1, 1))).elim

end TuraevViro.Assembly

end
