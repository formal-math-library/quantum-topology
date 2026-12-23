/-
Tests for cusped hyperbolic 3-manifolds.
-/
import Canon.Lemmas.FundamentalGroup.CircleProduct
import Canon.Lemmas.Hyperbolic.BoundarylessModel
import Canon.Lemmas.Hyperbolic.CentralCovolume
import Canon.Lemmas.Hyperbolic.PicardCuspBasis
import Canon.Lemmas.Links2.Cusp.SmoothTruncation
import Canon.Lemmas.Manifold3.BoundaryTori
import Canon.Manifold3.Models.SolidTorus
import Canon.Published2.Cusp.Manifold

/-!
# Tests for cusped hyperbolic 3-manifolds

* Examples: the truncation of an oriented hyperbolic 3-manifold along the horospherical tori of its
  cusps, and such a manifold with six boundary tori.
* Non-examples: a hyperbolic 3-manifold with cusps, taken as a manifold with empty boundary; the
  solid torus, whose interior has infinite volume.
* Properties: the interior is connected, and the number of cusps is determined by the manifold.
-/

namespace Published2.Cusp.Sanity

open Hyperbolic Manifold3 Set Topology
open scoped Manifold ContDiff

/-- The interior, a hyperbolic manifold, is connected. -/
theorem connectedSpace_interior {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ} {t : Fin k → Circle × Circle → M}
    (ht : HasTorusCusps t) : ConnectedSpace ((𝓡∂ 3).interior M) := by
  obtain ⟨S, -⟩ := ht.exists_completeStructure
  exact S.proj_surj.connectedSpace S.proj_isQuotientCoveringMap.isCoveringMap.continuous

/-- The number of cusps is determined by the manifold. -/
theorem eq_of_hasTorusCusps {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {k l : ℕ} {t : Fin k → Circle × Circle → M}
    {s : Fin l → Circle × Circle → M} (ht : HasTorusCusps t) (hs : HasTorusCusps s) : k = l := by
  have := ht.t2Space
  obtain ⟨T, -⟩ := ht.exists_boundaryTori
  obtain ⟨R, -⟩ := hs.exists_boundaryTori
  exact eq_of_iUnion_range_eq (fun i => (T.isEmbedding i).continuous)
    (fun j => (R.isEmbedding j).continuous) T.disjoint R.disjoint
    (T.iUnion_range.trans R.iUnion_range.symm)

/-- Example. The truncation of an oriented hyperbolic 3-manifold along the horospherical tori of its
`k` cusps has torus cusps at these tori. It is an orientable smooth manifold. -/
theorem exists_hasTorusCusps_truncation {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    {k : ℕ} {B : S.CuspBasis k} {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hS : S.IsOriented) (hg : B.IsHoroballSystem g) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) (S.truncation hg))
      (_ : IsManifold (𝓡∂ 3) ∞ (S.truncation hg))
      (t : Fin k → Circle × Circle → S.truncation hg),
      HasTorusCusps t ∧ Manifold.IsOrientableB (𝓡∂ 3) (S.truncation hg) ∧
        ∀ i, Subtype.val '' range (t i) = S.horotorus hg i := by
  obtain ⟨_, hm, T, hor, ht, h2, hc, hv⟩ := exists_boundaryTori_truncation hS hg
  exact ⟨_, hm, T.torus, ⟨h2, hc, ⟨T, rfl⟩, hv⟩, hor, ht⟩

/-- Example. The orbit space of a congruence subgroup of the Picard group gives an orientable
manifold with six torus cusps. -/
theorem exists_hasTorusCusps_six :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (t : Fin 6 → Circle × Circle → M),
      HasTorusCusps t ∧ Manifold.IsOrientableB (𝓡∂ 3) M := by
  obtain ⟨hS, B, g, hg⟩ := exists_isHoroballSystem_picardModel
  obtain ⟨h, h', t, ht, ho, -⟩ := exists_hasTorusCusps_truncation hS hg
  exact ⟨_, _, h, h', t, ht, ho⟩

/-- Non-example. The same orbit space, taken as a manifold with empty boundary, does not have torus
cusps: the tori at its cusps are missing. -/
theorem not_hasTorusCusps_boundaryless {k : ℕ}
    (t : Fin k → Circle × Circle → picardModel.Boundaryless) : ¬ HasTorusCusps t := by
  intro h
  obtain ⟨-, B, g, hg⟩ := exists_isHoroballSystem_picardModel
  obtain ⟨chart, -, -⟩ := hg.exists_charts_forall
  have : CompactSpace (MulAction.orbitRel.Quotient Picard.isomGamma UpperHalfSpace) :=
    h.compactSpace
  have : CompactSpace (Circle × Circle × Ici (1 : ℝ)) := (chart 0).isClosedEmbedding.compactSpace
  have hc := isCompact_range (f := fun q : Circle × Circle × Ici (1 : ℝ) => (q.2.2 : ℝ))
    (by fun_prop)
  refine not_bddAbove_Ici (1 : ℝ) (hc.bddAbove.mono fun s hs => ?_)
  exact ⟨(1, 1, ⟨s, hs⟩), rfl⟩

/-- The interior of the solid torus is the product of the circle and an open disc. -/
private theorem nonempty_homeomorph_interior_solidTorus :
    Nonempty ((𝓡∂ 3).interior SolidTorus ≃ₜ Circle × Metric.ball (0 : ℂ) 1) := by
  have h (p : SolidTorus) : p ∈ (𝓡∂ 3).interior SolidTorus ↔
      ((SolidTorus.toComplexModel p).1 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [SolidTorus.interior_eq, mem_ball_zero_iff, SolidTorus.norm_toComplexModel_fst]
    rfl
  refine ⟨{ toFun := fun p => ((SolidTorus.toComplexModel p.1).2, ⟨_, (h p).1 p.2⟩)
            invFun := fun q => ⟨SolidTorus.toComplexModel.symm
              (⟨q.2, Metric.ball_subset_closedBall q.2.2⟩, q.1), (h _).2 (by simp)⟩
            left_inv := fun p => by simp
            right_inv := fun q => by simp
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }⟩

/-- Non-example. The solid torus is compact and bounded by a torus, but every complete hyperbolic
structure on its interior has infinite volume. -/
theorem not_hasTorusCusps_solidTorus {k : ℕ} (t : Fin k → Circle × Circle → SolidTorus) :
    ¬ HasTorusCusps t := by
  rintro ⟨-, -, -, S, hS⟩
  obtain ⟨e⟩ := nonempty_homeomorph_interior_solidTorus
  have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball 0 1).contractibleSpace ⟨0, Metric.mem_ball_self one_pos⟩
  -- the group of the structure is infinite cyclic
  let f := (FundamentalGroup.homeoCircleProdEquiv e _).symm.trans
    (S.proj_isQuotientCoveringMap.fundamentalGroupEquiv ⟨UpperHalfSpace.mk 0 1 one_pos, rfl⟩)
  have hf : f (.ofAdd 1) ≠ 1 := f.map_eq_one_iff.not.2 (by decide)
  refine hS.ne (S.volume_eq_top_of_central (f (.ofAdd 1)).unop (f (.ofAdd 1)).unop.2
    (fun h => hf (MulOpposite.unop_injective (Subtype.ext h))) fun γ hγ => ?_)
  have h : f (.ofAdd 1) * .op ⟨γ, hγ⟩ = .op ⟨γ, hγ⟩ * f (.ofAdd 1) := by
    rw [← f.apply_symm_apply (.op ⟨γ, hγ⟩), ← map_mul, ← map_mul, mul_comm]
  exact congrArg (fun x => (x.unop : UpperHalfSpace ≃ᵢ UpperHalfSpace)) h

end Published2.Cusp.Sanity
