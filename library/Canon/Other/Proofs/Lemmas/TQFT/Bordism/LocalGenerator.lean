import Canon.Other.Proofs.Lemmas.Manifold.Collar.ModelManifold
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.InteriorNonzero
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.FundamentalChain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapTheoryPoint
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FiniteFirstHomology

/-!
# Fundamental chains of bordisms generate at interior points

With coefficients in a field of characteristic zero a relative fundamental chain of a bordism of
surfaces is a local generator at every interior point, so capping with it is acyclic.
-/

noncomputable section

open Finsupp Set Module
open scoped Manifold ContDiff

namespace Canon

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {B B' : Set X} {x : X} {n : ℕ}

lemma awayChains_congr_of_notMem (h : x ∉ B) (h' : x ∉ B') :
    awayChains R B {x} n = awayChains R B' {x} n := by
  rw [awayChains, awayChains, sup_eq_left.2 (twistedWithin_mono (subset_compl_singleton_iff.2 h)),
    sup_eq_left.2 (twistedWithin_mono (subset_compl_singleton_iff.2 h'))]

/-- At a point outside both sets the local generators of the two pairs are the same. -/
lemma IsLocalGenerator.congr_of_notMem (h : x ∉ B) (h' : x ∉ B') {g : TwistedChains X R (n + 1)}
    (hg : IsLocalGenerator B x g) : IsLocalGenerator B' x g := by
  refine ⟨?_, fun z hz ↦ ?_, fun a ha ↦ hg.eq_zero a ?_⟩
  · rw [IsRelCycle, ← awayChains_congr_of_notMem h h']
    exact hg.isRelCycle
  · rw [IsRelCycle, ← awayChains_congr_of_notMem h h'] at hz
    simp only [IsRelNull, ← awayChains_congr_of_notMem (R := R) (n := n + 1) h h']
    exact hg.exists_smul z hz
  · simp only [IsRelNull, awayChains_congr_of_notMem (R := R) (n := n + 1) h h']
    exact ha

/-- A unit multiple of a local generator is a local generator. -/
lemma IsLocalGenerator.smul_of_isUnit {g : TwistedChains X R (n + 1)} (hg : IsLocalGenerator B x g)
    {a : R} (ha : IsUnit a) : IsLocalGenerator B x (a • g) := by
  obtain ⟨a, rfl⟩ := ha
  refine ⟨?_, fun z hz ↦ ?_, fun b hb ↦ ?_⟩
  · rw [IsRelCycle, map_smul]
    exact Submodule.smul_mem _ _ hg.isRelCycle
  · obtain ⟨b, hb⟩ := hg.exists_smul z hz
    exact ⟨b * ↑a⁻¹, by rwa [smul_smul, Units.inv_mul_cancel_right]⟩
  · exact (Units.mul_left_eq_zero a).1 (hg.eq_zero _ (by rwa [← smul_smul]))

/-- An integral chain with scalars is its integral form with coefficients mapped. -/
lemma mapCoeffs_scalarChain (c : singularChains X n) :
    mapCoeffs (Int.castRingHom R) n (scalarChain ℤ n c) = scalarChain R n c :=
  DFunLike.congr_fun (singularChains_addHom_ext
    (f := (mapCoeffs (Int.castRingHom R) n).toAddMonoidHom.comp (scalarChain ℤ n))
    (g := scalarChain R n) fun σ ↦ by simp [mapCoeffs_single]) c

namespace Bordism

variable {X Y : ClosedOrientedManifold 2} (W : Bordism X Y)

/-- The carrier of a bordism of surfaces is second countable. -/
theorem secondCountableTopology : SecondCountableTopology W.carrier :=
  have : SecondCountableTopology (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) :=
    have : SecondCountableTopology (EuclideanHalfSpace 1) :=
      inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
    inferInstanceAs (SecondCountableTopology (EuclideanSpace ℝ (Fin 2) × EuclideanHalfSpace 1))
  ChartedSpace.secondCountable_of_sigmaCompact
    (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W.carrier

/-- A relative fundamental chain of a bordism of surfaces with real coefficients is a local
generator at every interior point. -/
theorem isLocalGenerator_scalarChain {c : singularChains W.carrier 3}
    (hc : IsFundamentalCycle W.orientation c) {x : W.carrier}
    (hx : (collarModel 2).IsInteriorPoint x) :
    IsLocalGenerator (manifoldBoundary 3 W.carrier) x (scalarChain ℝ 3 c) := by
  have := W.secondCountableTopology
  have hW : IsTopologicalManifoldWithBoundary (1 + 2) W.carrier :=
    isTopologicalManifoldWithBoundary_of_collarModel
  have hxB : x ∉ manifoldBoundary 3 W.carrier := notMem_manifoldBoundary_of_isInteriorPoint hx
  obtain ⟨σ, s, b, hσ, hb⟩ := hc.2 x hx
  obtain ⟨N, hN, g, -, hgen⟩ := hW.exists_nhds_isLocalGenerator x
  have hg := hgen x (mem_of_mem_nhds hN)
  have hgR : IsLocalGenerator (manifoldBoundary 3 W.carrier) x
      (mapCoeffs (Int.castRingHom ℝ) 3 g) := hW.mapCoeffs_isLocalGenerator hg
  have hnull : ∀ {z : singularChains W.carrier 3},
      IsRelNull (manifoldBoundary 3 W.carrier) {x} (scalarChain ℤ 3 z) ↔ IsNullAway {x} z := by
    intro z
    rw [← isRelNull_scalarChain]
    simp only [IsRelNull, awayChains_congr_of_notMem (R := ℤ) (n := 3) hxB (notMem_empty x)]
  have hcyc : IsRelCycle (manifoldBoundary 3 W.carrier) {x} (scalarChain ℤ 3 c) := by
    rw [IsRelCycle, awayChains_congr_of_notMem hxB (notMem_empty x)]
    refine isRelCycle_scalarChain.2 ?_
    refine chainsWithin_mono ?_ hc.1
    exact subset_compl_singleton_iff.2
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx)
  obtain ⟨a, ha⟩ := hg.exists_smul _ hcyc
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_smul, sub_zero, hnull] at ha
    have hs : IsNullAway {x} (s • σ.toChain) := by
      have := ha.sub ⟨b, hb⟩
      rwa [sub_sub_cancel] at this
    refine one_ne_zero (α := ℤ) ?_
    have hs2 : s * s = 1 := by
      obtain ⟨_, _, _, _, _, h⟩ := hσ
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
    have h1 := hs.zsmul s
    rw [smul_smul, hs2] at h1
    exact hσ.eq_zero_of_isNullAway_zsmul (by simp) hx h1
  have hR : IsRelNull (manifoldBoundary 3 W.carrier) {x}
      (scalarChain ℝ 3 c - (a : ℝ) • mapCoeffs (Int.castRingHom ℝ) 3 g) := by
    obtain ⟨w, hw⟩ := ha
    refine ⟨mapCoeffs (Int.castRingHom ℝ) 4 w, ?_⟩
    have := mapCoeffs_mem_awayChains (R := ℝ) hw
    rwa [map_sub, map_sub, mapCoeffs_chainBoundary, map_smulₛₗ, mapCoeffs_scalarChain] at this
  refine (hgR.smul_of_isUnit (Int.cast_ne_zero.2 ha0).isUnit).of_isRelNull_sub ?_
  simpa using hR.smul (-1)

/-- Capping with some relative fundamental chain of a bordism of surfaces is acyclic. -/
theorem exists_isAcyclicOn_capTheory :
    ∃ (zX : singularChains X.carrier 2) (zY : singularChains Y.carrier 2)
      (c : singularChains W.carrier 3) (hI : IsOpen ((collarModel 2).interior W.carrier))
      (hμ : (EdgeTwist.trivial W.carrier ℝ).boundary 2 (scalarChain ℝ 3 c) ∈
        twistedWithin ℝ ((collarModel 2).boundary W.carrier) 2),
      IsFundamentalCycle X.orientation zX ∧ IsFundamentalCycle Y.orientation zY ∧
      singularBoundary W.carrier 2 c = pushChain (FiniteGauge.outInclusion W) 2 zY -
        pushChain (FiniteGauge.inInclusion W) 2 zX ∧
      ((EdgeTwist.trivial ((collarModel 2).interior W.carrier) ℝ).capTheory
        (scalarChain ℝ 3 c) hI hμ).IsAcyclicOn Set.univ := by
  obtain ⟨zX, hX⟩ := exists_isFundamentalCycle (m := 1) X.orientation
  obtain ⟨zY, hY⟩ := exists_isFundamentalCycle (m := 1) Y.orientation
  obtain ⟨c, hc, hcb⟩ := W.exists_isFundamentalCycle_boundary_eq hX hY
  have := W.secondCountableTopology
  have hW : IsTopologicalManifoldWithBoundary (1 + 2) W.carrier :=
    isTopologicalManifoldWithBoundary_of_collarModel
  have hI : IsOpen ((collarModel 2).interior W.carrier) :=
    ModelWithCorners.isOpen_interior (n := ∞) (by simp)
  have hμ : (EdgeTwist.trivial W.carrier ℝ).boundary 2 (scalarChain ℝ 3 c) ∈
      twistedWithin ℝ ((collarModel 2).boundary W.carrier) 2 := by
    rw [boundary_scalarChain]
    exact scalarChain_mem_within hc.1
  refine ⟨zX, zY, c, hI, hμ, hX, hY, hcb, ?_⟩
  refine EdgeTwist.capTheory_isAcyclicOn _ hI hμ
    (exists_coordinates_of_modelWithCorners (collarModel 2)) (fun x hx ↦ ?_) isCompact_univ
  have hxb : x ∉ (collarModel 2).boundary W.carrier :=
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
  have hxB : x ∉ manifoldBoundary 3 W.carrier := notMem_manifoldBoundary_of_isInteriorPoint hx
  refine EdgeTwist.isAcyclicOn_singleton_of_isLocalGenerator _ hI hμ hW.hasConvexNhds hx
    (hW.not_isOpen_singleton x) (fun k hk z hz ↦ ?_)
    ((W.isLocalGenerator_scalarChain hc hx).congr_of_notMem hxB hxb)
  rw [IsRelCycle, awayChains_congr_of_notMem hxb hxB] at hz
  simpa only [IsRelNull, awayChains_congr_of_notMem (R := ℝ) hxb hxB] using
    hW.isRelAcyclicAbove_singleton x hk z hz

end Bordism

end Canon

end
