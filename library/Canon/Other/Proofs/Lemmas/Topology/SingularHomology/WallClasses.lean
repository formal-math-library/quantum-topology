import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ManifoldLocal

/-!
# Classes at the wall of a half-space

A cycle of the dimension on a manifold with boundary is null at all points near a given one as soon
as it is at that one. Every cycle of the wall of a half-space that is not null at a point is, away
from it, the boundary of a chain of the half-space that is not null at the points nearby.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.eventually_isRelNull_iff`
* `Canon.exists_wallLift`
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {m : ℕ}

/-- Near a point at which it is a cycle a chain of the dimension is null either everywhere or
nowhere. -/
theorem IsTopologicalManifoldWithBoundary.eventually_isRelNull_iff
    (hX : IsTopologicalManifoldWithBoundary (m + 2) X) {x : X} {c : TwistedChains X R (m + 2)}
    (hc : IsRelCycle (manifoldBoundary (m + 2) X) {x} c) :
    ∀ᶠ y in 𝓝 x, IsRelNull (manifoldBoundary (m + 2) X) {y} c ↔
      IsRelNull (manifoldBoundary (m + 2) X) {x} c := by
  have := hX.t2Space
  obtain ⟨N, hN, g, -, hg⟩ := hX.exists_nhds_isLocalGenerator x
  have hgR := fun y hy ↦ hX.mapCoeffs_isLocalGenerator (R := R) (hg y hy)
  obtain ⟨a, ha⟩ := (hgR x (mem_of_mem_nhds hN)).exists_smul c hc
  obtain ⟨U, hU, hxU, haU⟩ := ha.exists_isOpen
  have key : ∀ y ∈ U ∩ N, IsRelNull (manifoldBoundary (m + 2) X) {y} c ↔ a = 0 := fun y hy ↦ by
    have h := haU.mono (singleton_subset_iff.2 hy.1)
    refine ⟨fun hcy ↦ (hgR y hy.2).eq_zero a (by simpa using hcy.sub h), fun h0 ↦ ?_⟩
    simpa [h0] using h
  filter_upwards [inter_mem (hU.mem_nhds (singleton_subset_iff.1 hxU)) hN] with y hy
  exact (key y hy).trans (key x ⟨singleton_subset_iff.1 hxU, mem_of_mem_nhds hN⟩).symm

variable {x : EuclideanHalfSpace (m + 2)}

/-- A cycle of the wall bounds, away from its point, a chain of the half-space, which is null at no
point near it when the cycle is not null. -/
theorem exists_wallLift (hx : x.1 0 = 0)
    {z : TwistedChains (EuclideanSpace ℝ (Fin (m + 1))) R (m + 1)}
    (hz : IsRelCycle ∅ {wallProj m x} z) (hz0 : ¬ IsRelNull ∅ {wallProj m x} z) :
    ∃ G : TwistedChains (EuclideanHalfSpace (m + 2)) R (m + 2),
      pushTwisted R (wallIncl m) (m + 1) z - chainBoundary _ R (m + 1) G ∈
          twistedWithin R {x}ᶜ (m + 1) ∧
        ∀ᶠ y in 𝓝 x,
          ¬ IsRelNull (manifoldBoundary (m + 2) (EuclideanHalfSpace (m + 2))) {y} G := by
  set B := manifoldBoundary (m + 2) (EuclideanHalfSpace (m + 2))
  have hjB : pushTwisted R (wallIncl m) (m + 1) z ∈ twistedWithin R B (m + 1) :=
    pushTwisted_mem_within _ (A := univ) (fun w _ ↦ wallIncl_mem_boundary w)
      (by rw [twistedWithin_univ]; trivial)
  have hdj := pushTwisted_mem_within (wallIncl m) mapsTo_wallIncl (R := R)
    (c := chainBoundary (EuclideanSpace ℝ (Fin (m + 1))) R m z)
    (by simpa [IsRelCycle, awayChains_empty_left] using hz)
  rw [chainBoundary_pushTwisted] at hdj
  obtain ⟨G, -, hG⟩ := (isRelAcyclic_compl_of_eq_zero hx).succ m _
    (by rw [twistedWithin_univ]; trivial) hdj
  have hGc : IsRelCycle B {x} G := by
    rw [IsRelCycle, awayChains, sup_comm]
    simpa using Submodule.add_mem_sup hjB (neg_mem hG)
  have : SecondCountableTopology (EuclideanHalfSpace (m + 2)) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  refine ⟨G, hG, ((isTopologicalManifoldWithBoundary_of_chartedSpace
    (M := EuclideanHalfSpace (m + 2))).eventually_isRelNull_iff hGc).mono fun y hy hnull ↦ hz0 ?_⟩
  obtain ⟨w, hw⟩ := hy.1 hnull
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hw
  refine ⟨pushTwisted R (wallProj m) (m + 2) b, ?_⟩
  rw [awayChains_empty_left, ← chainBoundary_pushTwisted]
  have hπ : pushTwisted R (wallProj m) (m + 1) (pushTwisted R (wallIncl m) (m + 1) z) = z := by
    rw [pushTwisted_pushTwisted]
    refine (Finsupp.mapDomain_congr fun σ _ ↦ ?_).trans Finsupp.mapDomain_id
    exact ContinuousMap.ext fun t ↦ PiLp.ext fun i ↦ by simp [wallProj, wallIncl]
  have hwall : pushTwisted R (wallIncl m) (m + 1) z - chainBoundary _ R (m + 1) b ∈
      twistedWithin R (B ∩ {x}ᶜ) (m + 1) := by
    rw [twistedWithin_inter]
    refine ⟨sub_mem hjB ((EdgeTwist.trivial _ R).boundary_mem_within hb), ?_⟩
    have h := add_mem hG ((EdgeTwist.trivial _ R).boundary_mem_within ha)
    have e := congrArg (chainBoundary _ R (m + 1)) hab
    rw [map_add, map_sub, EdgeTwist.boundary_boundary, sub_zero] at e
    rw [← eq_sub_iff_add_eq] at e
    rw [show (EdgeTwist.trivial _ R).boundary (m + 1) a = _ from e] at h
    simpa using h
  have := pushTwisted_mem_within (wallProj m) (B := {wallProj m x}ᶜ) (fun p hp h ↦ hp.2 (by
    rw [mem_singleton_iff] at h ⊢
    rw [← wallIncl_wallProj (mem_manifoldBoundary_halfSpace_iff.1 hp.1), h,
      wallIncl_wallProj hx])) hwall
  rwa [map_sub, hπ] at this

end Canon
