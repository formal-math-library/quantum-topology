import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LocalDegree
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalGenerator
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.PairTransfer
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TrivialTwist

/-!
# Local generators of Euclidean space

The integral singular chains modulo those missing a set are the chains of a pair with empty
second member, for the trivial twist. So at a point of Euclidean space the classes vanish outside
the dimension, and a closed ball carries one chain that generates freely at all of its points.

## Main results

* `Canon.isRelNull_zero_of_contractible`
* `Canon.isRelAcyclicAbove_euclidean`
* `Canon.exists_forall_isLocalGenerator_closedBall`
-/

noncomputable section

open Finsupp Set Metric Module

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n k : ℕ} {A : Set X}

lemma ofTwistedInt_scalarChain (c : singularChains X k) :
    ofTwistedInt k (scalarChain ℤ k c) = c :=
  DFunLike.congr_fun (singularChains_addHom_ext (f := (ofTwistedInt k).comp (scalarChain ℤ k))
    (g := AddMonoidHom.id _) fun σ ↦ by simp [scalarChain, ofTwistedInt_single]) c

lemma scalarChain_pushChain (f : C(X, Y)) (c : singularChains X k) :
    scalarChain ℤ k (pushChain f k c) = pushTwisted ℤ f k (scalarChain ℤ k c) :=
  DFunLike.congr_fun (singularChains_addHom_ext
    (f := (scalarChain ℤ k).comp (pushChain f k))
    (g := (pushTwisted ℤ f k).toAddMonoidHom.comp (scalarChain ℤ k))
    fun σ ↦ by simp [scalarChain]) c

/-- The two kinds of chains within a set agree. -/
lemma scalarChain_mem_within_iff {c : singularChains X k} :
    scalarChain ℤ k c ∈ twistedWithin ℤ A k ↔ c ∈ chainsWithin A k := by
  refine ⟨fun h ↦ ?_, scalarChain_mem_within⟩
  rw [← ofTwistedInt_scalarChain c, ← sum_single (scalarChain ℤ k c), map_finsuppSum, Finsupp.sum]
  refine sum_mem fun σ hσ ↦ ?_
  rw [ofTwistedInt_single]
  exact zsmul_mem (toChain_mem_chainsOf (h hσ)) _

lemma awayChains_empty_left {R : Type} [CommRing R] :
    awayChains R (∅ : Set X) A k = twistedWithin R Aᶜ k := by
  rw [awayChains, twistedWithin_empty, sup_bot_eq]

/-- Cycles modulo the chains missing a set are cycles of the pair with empty second member. -/
lemma isRelCycle_scalarChain {z : singularChains X (n + 1)} :
    IsRelCycle ∅ A (scalarChain ℤ (n + 1) z) ↔ IsCycleAway A z := by
  rw [IsRelCycle, awayChains_empty_left, isCycleAway_succ, chainBoundary, boundary_scalarChain,
    scalarChain_mem_within_iff]

/-- Null chains modulo the chains missing a set are the null ones of that pair. -/
lemma isRelNull_scalarChain {z : singularChains X k} :
    IsRelNull ∅ A (scalarChain ℤ k z) ↔ IsNullAway A z := by
  rw [IsRelNull, IsNullAway, awayChains_empty_left]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨ofTwistedInt (k + 1) w, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨scalarChain ℤ (k + 1) w, ?_⟩⟩
  · rw [← scalarChain_mem_within_iff, map_sub, singularBoundary_ofTwistedInt,
      scalarChain_ofTwistedInt]
    exact hw
  · rw [chainBoundary, boundary_scalarChain, ← map_sub, scalarChain_mem_within_iff]
    exact hw

/-- In a contractible space with a point besides `x` the chains of degree zero are null at
`x`. -/
theorem isRelNull_zero_of_contractible {R : Type} [CommRing R] [ContractibleSpace X] {B : Set X}
    {x q : X} (hq : q ≠ x) (c : TwistedChains X R 0) : IsRelNull B {x} c := by
  obtain ⟨w, -, hw⟩ := (isPointAcyclic_of_contractible (R := R) q).zero c
    (by rw [twistedWithin_univ]; trivial)
  exact ⟨w, Submodule.mem_sup_left (twistedWithin_mono (singleton_subset_iff.2 hq) hw)⟩

section Euclidean

variable {m : ℕ}

/-- Outside the dimension the integral classes at a point of Euclidean space vanish. -/
theorem isRelAcyclicAbove_euclidean (x : EuclideanSpace ℝ (Fin (m + 1))) {i : ℕ} (hi : i ≠ m) :
    IsRelAcyclicAbove ℤ ∅ {x} i := fun c hc ↦ by
  rw [← scalarChain_ofTwistedInt c, isRelCycle_scalarChain] at hc
  rw [← scalarChain_ofTwistedInt c, isRelNull_scalarChain]
  exact isNullAway_singleton_of_ne (by simp) (by simp [hi]) hc

/-- A closed ball of Euclidean space carries a chain that is a local generator at each of its
points. -/
theorem exists_forall_isLocalGenerator_closedBall (a : EuclideanSpace ℝ (Fin (m + 1))) {r : ℝ}
    (hr : 0 ≤ r) : ∃ g : TwistedChains (EuclideanSpace ℝ (Fin (m + 1))) ℤ (m + 1),
      IsRelCycle ∅ (closedBall a r) g ∧ ∀ y ∈ closedBall a r, IsLocalGenerator ∅ y g := by
  obtain ⟨g, hg, hgen⟩ := exists_generator_of_convex finrank_euclideanSpace_fin
    (convex_closedBall a r) (isCompact_closedBall a r) (mem_closedBall_self hr)
  refine ⟨_, isRelCycle_scalarChain.2 hg, fun y hy ↦ ?_⟩
  have hgy := (isRelCycle_scalarChain.2 hg).mono (singleton_subset_iff.2 hy)
  refine ⟨hgy, fun z hz ↦ ?_, fun i hi ↦ ?_⟩
  · rw [← scalarChain_ofTwistedInt z, isRelCycle_scalarChain] at hz
    obtain ⟨l, hl⟩ := hgen y hy _ hz
    exact ⟨l, by simpa [map_zsmul, scalarChain_ofTwistedInt] using isRelNull_scalarChain.2 hl⟩
  rw [← map_zsmul, isRelNull_scalarChain] at hi
  let e : (Fin (m + 1) → ℝ) ≃ₜ EuclideanSpace ℝ (Fin (m + 1)) :=
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.toHomeomorph.trans (Homeomorph.addRight y)
  have he : e 0 = y := by simp [e]
  have hmap : MapsTo e ({0}ᶜ : Set (Fin (m + 1) → ℝ)) {y}ᶜ := fun p hp h ↦
    hp (e.injective (h.trans he.symm))
  have hmap' : MapsTo e.symm ({y}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))) {0}ᶜ := fun p hp h ↦
    hp (by
      rw [mem_singleton_iff] at h ⊢
      rw [← e.apply_symm_apply p, h, he])
  set s := (offsetSimplex (m + 1)).toChain
  have hs : IsCycleAway {0} s := by
    have hcube : IsRelCycle ∅ {0} (scalarChain ℤ (m + 1)
        (pushChain (subtypeInclusion (ball (0 : Fin (m + 1) → ℝ) 1)) (m + 1)
          (shrunkCubeSimplex (m + 1)).toChain)) :=
      isRelCycle_scalarChain.2 ((isCycleAway_shrunkCubeSimplex (m + 1)).pushChain _
        fun p hp h ↦ hp (Subtype.ext h))
    exact isRelCycle_scalarChain.1 (hcube.of_isRelNull_sub (by
      rw [← map_sub]
      exact isRelNull_scalarChain.2 (isNullAway_shrunkCubeSimplex_sub_offsetSimplex (m + 1))))
  obtain ⟨l, hl⟩ := hgen y hy _ (hs.pushChain (e : C(_, _)) hmap)
  have h := (hl.zsmul i).add (hi.zsmul l)
  rw [zsmul_sub, smul_comm l, sub_add_cancel, ← map_zsmul] at h
  have h' := h.pushChain (e.symm : C(EuclideanSpace ℝ (Fin (m + 1)), Fin (m + 1) → ℝ))
    (B := {0}) hmap'
  rw [← pushChain_comp, show (e.symm : C(EuclideanSpace ℝ (Fin (m + 1)), Fin (m + 1) → ℝ)).comp
      (e : C(Fin (m + 1) → ℝ, EuclideanSpace ℝ (Fin (m + 1)))) =
    ContinuousMap.id _ from ContinuousMap.ext e.symm_apply_apply, pushChain_id] at h'
  exact eq_zero_of_isNullAway_offsetSimplex (m + 1) i h'

end Euclidean

end Canon
