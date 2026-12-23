/-
Sides cut into balls by slabs are smooth handlebodies.
-/
import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.MiddleSurface
import Canon.Trisection.Proofs.Standard.SideSystems

/-!
# Sides cut into balls by slabs

A closed side with a collar which slabs over a maximal cut system of the surface cut into balls
has a cutting map along the system, as has the standard side of the sphere of that genus.  So the
two are homeomorphic, surface to surface, and the side is a smooth handlebody.

## Main results

* `HandleCalculus.Standard.isSmoothHandlebody_of_slabs`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Standard

open Canon Manifold3

/-- A closed side cut into balls by slabs over a maximal cut system of its surface is a smooth
handlebody of the genus of the system. -/
theorem isSmoothHandlebody_of_slabs {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier] {C : S.carrier × ℝ → M} {U : Set M}
    (hC : IsSideCollar C U) {g : ℕ} (x : CutVertex g S.carrier)
    {e : Fin g → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 → M}
    (he : SlabsInBody e (closure U) (range fun p => C (p, 0)))
    (hrim : ∀ i, e i '' {w | ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (w.2 : ℝ) = 0} =
      (fun p => C (p, 0)) '' (x.curve i).range)
    (hball : ∀ z ∈ slabComplement e (closure U),
      Nonempty (connectedComponentIn (slabComplement e (closure U)) z ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsSmoothHandlebody g (closure U) := by
  set ι : S.carrier → M := fun p => C (p, 0)
  have hι : Injective ι := fun p q h => congrArg Prod.fst (hC.injective h)
  have hιc : Continuous ι :=
    hC.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨p₀⟩ : Nonempty S.carrier := inferInstance
  have hmid : ∀ p, ι p ∈ closure U := fun p =>
    frontier_subset_closure (hC.frontier_eq.ge ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩)
  have hconn : IsPreconnected (range ι \ ⋃ i, ι '' (x.curve i).range) := by
    rw [← image_iUnion, ← image_univ, ← image_sdiff hι, ← compl_eq_univ_sdiff]
    exact x.isCutSystem.2.isPreconnected.image _ hιc.continuousOn
  obtain ⟨P⟩ := he.nonempty_cuttingMap ⟨_, hmid p₀⟩ hball hconn hrim
  -- the standard side
  obtain ⟨T, m, hm, ⟨e₀⟩⟩ := exists_sphereSide g
  obtain ⟨B⟩ := m.nonempty_saddleBands
  obtain ⟨P'⟩ := B.nonempty_cuttingMap e₀
  have := m.connectedSpace
  obtain ⟨φ, -, hφ⟩ := CutVertex.exists_diffeomorph_image_eq (B.cutVertex e₀) x
  set j : m.surface.carrier → SphereThree := fun p => m.collar (p, 0)
  have hj : Injective j := fun p q h => congrArg Prod.fst (m.injective h)
  have hjc : Continuous j :=
    m.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hlev : m.collar '' (univ ×ˢ {0}) = range j := by
    ext y
    exact ⟨fun ⟨⟨p, t⟩, ⟨_, (ht : t = 0)⟩, e'⟩ => ⟨p, by rw [← e', ht]⟩,
      fun ⟨p, e'⟩ => ⟨(p, 0), ⟨mem_univ _, rfl⟩, e'⟩⟩
  rw [hlev] at P'
  have hje : IsClosedEmbedding j := hjc.isClosedEmbedding hj
  have : Nonempty m.surface.carrier := inferInstance
  set f : SphereThree → M := fun y => ι (φ (invFun j y))
  have hfj : ∀ p, f (j p) = ι (φ p) := fun p => by
    show ι (φ (invFun j (j p))) = _
    rw [leftInverse_invFun hj p]
  have hf : ContinuousOn f (range j) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hje.toIsEmbedding.toHomeomorph.comp_continuous_iff').1 ?_
    exact (hιc.comp φ.continuous).congr fun p => (hfj p).symm
  have hbij : BijOn f (range j) (range ι) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      exact ⟨_, (hfj p).symm⟩
    · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
      rw [hfj, hfj] at h
      rw [φ.injective (hι h)]
    · rintro _ ⟨p, rfl⟩
      exact ⟨_, mem_range_self (φ.symm p), by rw [hfj, φ.apply_symm_apply]⟩
  obtain ⟨Ψ, hΨc, hΨb, hΨe⟩ := P.exists_extend P'
    (isCompact_range hιc).isClosed hje.isClosed_range hf hbij fun i => by
      show f '' (j '' (B.core (e₀ i)).range) = ι '' (x.curve i).range
      rw [← hφ i, image_image, image_image]
      exact image_congr fun p _ => hfj p
  -- the homeomorphism with the handlebody
  have : CompactSpace (closure m.lowSide) :=
    isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  let r : closure m.lowSide ≃ₜ closure U :=
    Continuous.homeoOfEquivCompactToT2 (f := hΨb.equiv) (hΨc.domRestrict.subtype_mk _)
  obtain ⟨η, hη⟩ := Bridge.exists_homeomorph_of_isSmoothHandlebody hm
  have hfr := frontier_eq_range hC rfl
  have hfr' := frontier_eq_range m.isSideCollar rfl
  have hu : Bridge.IsSideBicollar (closure U) C :=
    ⟨isClosed_closure, hC.isLocalDiffeomorph, hC.injective,
      fun p t => by rw [← not_lt, ← hC.mem_compl_closure_iff p t, mem_compl_iff, not_not], hfr⟩
  refine Bridge.isSmoothHandlebody_of_isSideBicollar hu (r.symm.trans η) fun y => ?_
  obtain ⟨z, rfl⟩ := r.surjective y
  rw [Homeomorph.trans_apply, r.symm_apply_apply, ← hη, hfr, hfr']
  show Ψ z.1 ∈ range ι ↔ z.1 ∈ range j
  refine ⟨fun hz => ?_, fun hz => hΨe hz ▸ hbij.mapsTo hz⟩
  obtain ⟨w, hw, e'⟩ := hbij.surjOn hz
  have hwU : w ∈ closure m.lowSide :=
    (isClosed_closure (s := m.lowSide)).frontier_subset (hfr'.ge hw)
  exact hΨb.injOn hwU z.2 ((hΨe hw).trans e') ▸ hw

end HandleCalculus.Standard

end
