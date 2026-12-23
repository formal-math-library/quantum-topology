import Canon.Other.Proofs.Lemmas.Manifold.PL.Approximation
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FiniteGeneration
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EuclideanLocal
import Mathlib.GroupTheory.Finiteness

/-!
# The first homology of a compact manifold is finitely generated

A compact Hausdorff space with small convex neighbourhoods, such as a compact manifold, has a
finitely generated first singular homology: in a convex piece every cycle bounds up to a constant
simplex, and the Mayer–Vietoris argument spreads this to the whole space.
-/

noncomputable section

open Finsupp Set Topology

namespace Canon

open scoped _root_.Manifold

section Charts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- The coordinates of a chart of a finite-dimensional manifold in `ℝⁿ`, continuous and injective
on its source. -/
theorem exists_coordinates_of_modelWithCorners (I : ModelWithCorners ℝ E H) (x : M) :
    ∃ U ∈ 𝓝 x, ∃ (m : ℕ) (f : M → Fin m → ℝ), ContinuousOn f U ∧ InjOn f U := by
  let L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  refine ⟨(extChartAt I x).source, extChartAt_source_mem_nhds x, _, L ∘ extChartAt I x,
    L.continuous.comp_continuousOn (continuousOn_extChartAt x), ?_⟩
  exact L.injective.comp_injOn (extChartAt I x).injOn

/-- A finite-dimensional manifold, with or without boundary, has small convex neighbourhoods. -/
theorem hasConvexNhds_of_modelWithCorners (I : ModelWithCorners ℝ E H) : HasConvexNhds M := by
  intro x U hU
  obtain ⟨V, hV, hxV, hVU, e, -, hVe, hconv⟩ := exists_convex_chart_nhds (I := I) x hU
  let L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have he : IsEmbedding (fun y : V ↦ L (e.extend I y)) :=
    L.toHomeomorph.isEmbedding.comp (I.isClosedEmbedding.isEmbedding.comp
      (e.isOpenEmbedding_restrict.isEmbedding.comp (IsEmbedding.inclusion hVe)))
  refine ⟨V, hVU, hV, hxV, _, L '' (e.extend I '' V),
    hconv.linear_image L.toLinearEquiv.toLinearMap, ⟨?_⟩⟩
  refine he.toHomeomorph.trans (Homeomorph.setCongr ?_)
  rw [image_image]
  exact (image_eq_range (fun y ↦ L (e.extend I y)) V).symm

end Charts

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

/-- In a convex piece the cycles are, up to boundaries in it, multiples of one constant simplex. -/
theorem isFiniteImage_of_isConvexPiece {A : Set X} (hA : IsConvexPiece A) (k : ℕ) :
    (EdgeTwist.trivial X R).IsFiniteImage A A k := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact EdgeTwist.isFiniteImage_empty _
  have := hA.contractibleSpace hne
  obtain ⟨z, hz⟩ := hne
  have h := isRelAcyclic_singleton_of_isPointAcyclic
    (isPointAcyclic_of_contractible (R := R) (⟨z, hz⟩ : A))
  refine ⟨R ∙ single (ContinuousMap.const _ z) (1 : R), Submodule.fg_span_singleton _,
    fun c hc ↦ ?_⟩
  have key : ∀ {d : TwistedChains X R k}, d ∈ twistedWithin R {z} k →
      d ∈ R ∙ single (ContinuousMap.const _ z) (1 : R) := fun hd ↦ by
    obtain ⟨a, rfl⟩ := eq_smul_const_of_mem_within_singleton hd
    exact Submodule.mem_span_singleton.2 ⟨a, smul_single_one _ a⟩
  obtain ⟨w, hw, hcw⟩ : ∃ w ∈ twistedWithin R A (k + 1),
      c - (EdgeTwist.trivial X R).boundary k w ∈ twistedWithin R {z} k := by
    cases k with
    | zero => exact h.zero c hc
    | succ k => exact h.succ k c hc.1 (by rw [LinearMap.mem_ker.1 hc.2]; exact zero_mem _)
  exact Submodule.mem_sup.2 ⟨_, key hcw, _, ⟨w, hw, rfl⟩, sub_add_cancel c _⟩

/-- The first homology of a compact Hausdorff space with small convex neighbourhoods is finitely
generated. -/
theorem addGroup_fg_singularHomology_one [T2Space X] [CompactSpace X] (hX : HasConvexNhds X) :
    AddGroup.FG (singularHomology 1 X) := by
  classical
  obtain ⟨F, hF, hle⟩ := EdgeTwist.exists_fg_cyclesIn_le (θ := EdgeTwist.trivial X ℤ)
    (i := id) continuous_id (fun k y V hV hy ↦ by
      obtain ⟨V', hV'V, hV', hyV', hconv⟩ := hX y V (hV.mem_nhds hy)
      exact ⟨V', hV', hyV', hV'V, (isFiniteImage_of_isConvexPiece hconv k).mono subset_rfl hV'V⟩)
    1
  have := isNoetherian_of_fg_of_noetherian F hF
  obtain ⟨s, hs⟩ := Submodule.FG.of_le_of_isNoetherian (T := F)
    (inf_le_left : F ⊓ (EdgeTwist.trivial X ℤ).cyclesIn univ 1 ≤ F)
  have hcyc : ∀ g ∈ F ⊓ (EdgeTwist.trivial X ℤ).cyclesIn univ 1,
      ofTwistedInt 1 g ∈ singularCycles X 0 := fun g hg ↦ by
    show singularBoundary X 0 _ = 0
    rw [singularBoundary_ofTwistedInt, LinearMap.mem_ker.1 hg.2.2, map_zero]
  let cls : (F ⊓ (EdgeTwist.trivial X ℤ).cyclesIn univ 1 : Submodule ℤ _) →+
      singularHomology 1 X :=
    (cycleClass X 0).comp (((ofTwistedInt 1).comp (AddSubgroupClass.subtype _)).codRestrict _
      fun g ↦ hcyc g.1 g.2)
  have hfg : AddGroup.FG (F ⊓ (EdgeTwist.trivial X ℤ).cyclesIn univ 1 : Submodule ℤ _) :=
    Module.Finite.iff_addGroup_fg.1 (Module.Finite.iff_fg.2 ⟨s, hs⟩)
  refine AddGroup.fg_of_surjective (f := cls) fun x ↦ ?_
  obtain ⟨z, rfl⟩ := cycleClass_surjective x
  have hz : scalarChain ℤ 1 z.1 ∈ (EdgeTwist.trivial X ℤ).cyclesIn univ 1 := by
    refine ⟨by rw [twistedWithin_univ]; trivial, ?_⟩
    show (EdgeTwist.trivial X ℤ).boundary 0 _ = 0
    rw [boundary_scalarChain, show singularBoundary X 0 z.1 = 0 from z.2, map_zero]
  obtain ⟨f, hf, e, ⟨w, hw, rfl⟩, hfe⟩ := Submodule.mem_sup.1 (hle hz)
  have hf' : f ∈ (EdgeTwist.trivial X ℤ).cyclesIn univ 1 := by
    refine ⟨by rw [twistedWithin_univ]; trivial, ?_⟩
    show (EdgeTwist.trivial X ℤ).boundary 0 f = 0
    rw [show f = scalarChain ℤ 1 z.1 - (EdgeTwist.trivial X ℤ).boundary 1 w from
      eq_sub_of_add_eq hfe, map_sub, LinearMap.mem_ker.1 hz.2, EdgeTwist.boundary_boundary,
      sub_zero]
  refine ⟨⟨f, hf, hf'⟩, ?_⟩
  rw [← sub_eq_zero]
  show cycleClass X 0 _ - cycleClass X 0 z = 0
  rw [← map_sub, cycleClass_eq_zero_iff]
  refine ⟨-ofTwistedInt 2 w, ?_⟩
  rw [map_neg, singularBoundary_ofTwistedInt]
  show _ = ofTwistedInt 1 f - z.1
  have e := congrArg (ofTwistedInt 1) hfe
  rw [map_add, ofTwistedInt_scalarChain] at e
  rw [← e]
  abel

end Canon

end
