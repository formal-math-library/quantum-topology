/-
Tests for submanifolds of a piecewise-linear manifold.
-/
import Canon.PL.Map.Sanity
import Canon.Published2.PiecewiseLinear.Chart.Sanity
import Canon.Published2.Polyhedra.Ball.Sanity
import Canon.Published2.Polyhedra.Embedding.Sanity
import Canon.Published2.Polyhedra.Submanifold

/-!
# Tests for piecewise-linear submanifolds

The submanifolds of a vector space are its subsets that are piecewise-linear manifolds, for instance
the boundary of a cube; two crossing lines are none. The image of a manifold under a
piecewise-linear embedding is a submanifold.
-/

namespace Published2.PolyhedraSubmanifoldTests

open Set Topology Polyhedra PLBlob _root_.Published2.PiecewiseLinear
open scoped Manifold

variable {E H M V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] (I : ModelWithCorners ℝ E H)
  [HasGroupoid M (PL.plGroupoid I)] {P : Set V} {k : ℕ}

/-- The image of a manifold under a piecewise-linear embedding is a submanifold. -/
theorem isSubmanifold_range (hP : IsManifold k P) {g : P → M} (hg : Polyhedra.IsEmbedding I g) :
    IsSubmanifold I k (range g) := by
  rintro _ ⟨p, rfl⟩
  obtain ⟨B, hBP, hB, ⟨e⟩⟩ := ChartSanity.isManifold_iff_isLocallyCube.1 hP p p.2
  let f : PLHomeo (ball k) B :=
    (boxToCube fun _ => by norm_num [Pi.neg_apply]).trans e.symm
  refine ⟨fun z => g ⟨f z, hBP (f z).2⟩, ⟨PL.MapSanity.isPLMap_comp f.isPL _ hg.1, ?_⟩, ?_, ?_⟩
  · exact hg.2.comp ((IsEmbedding.inclusion hBP).comp f.toHomeomorph.isEmbedding)
  · rintro _ ⟨z, rfl⟩
    exact mem_range_self _
  · rw [← hg.2.map_nhds_eq p]
    refine Filter.mem_map.2 (Filter.mem_of_superset (preimage_coe_mem_nhds_subtype.2 hB)
      fun q hq => ⟨f.symm ⟨q, hq⟩, ?_⟩)
    simp

/-- A piecewise-linear embedding of a cube in a vector space is a piecewise-linear homeomorphism
onto its image. -/
theorem exists_plHomeo [FiniteDimensional ℝ W] {g : ball k → W}
    (hg : Polyhedra.IsEmbedding 𝓘(ℝ, W) g) :
    ∃ e : PLHomeo (ball k) (range g), ∀ z, (e z : W) = g z := by
  classical
  let L : W ≃L[ℝ] (Fin (Module.finrank ℝ W) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let ℓ := (L : W →ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ)).toAffineMap
  obtain ⟨F, hF⟩ := PLTopology.exists_extension fun x => (⟨g x, mem_univ _⟩ : (univ : Set W))
  have hFP := PLTopology.isPLOn_of_isCompact isCompact_Icc ((PLTopology.isPL_iff_isPLOn hF).1 hg.1)
  obtain ⟨A, hA⟩ := hFP.2
  obtain ⟨B, hB⟩ := _root_.PiecewiseLinear.exists_inverse_selection (κ := Unit)
    (C := fun _ => ball k) (fun _ => convex_Icc _ _) (iUnion_const _).symm (f := fun x => L (F x))
    (L.continuous.comp_continuousOn hFP.1) (fun x hx y hy h => congrArg Subtype.val <|
      hg.2.injective <| (hF ⟨x, hx⟩).symm.trans ((L.injective h).trans (hF ⟨y, hy⟩)))
    ⟨A.image ℓ.comp, fun x hx => by
      obtain ⟨a, ha, h⟩ := hA x hx
      exact ⟨_, Finset.mem_image_of_mem _ ha, congrArg L h⟩⟩
  let h := hg.2.toHomeomorph
  have hi : IsPL h.symm := by
    refine isPL_iff.2 ⟨h.symm.continuous, fun y =>
      ⟨univ, Filter.univ_mem, B.image fun b => b.comp ℓ, ?_⟩⟩
    rintro ⟨_, x, rfl⟩ -
    obtain ⟨b, hb, hbx⟩ := hB x x.2
    refine ⟨_, Finset.mem_image_of_mem _ hb, ?_⟩
    rw [hF] at hbx
    exact (congrArg Subtype.val (h.symm_apply_apply x)).trans hbx.symm
  exact ⟨{ h with isPL_toFun := hg.1, isPL_invFun := hi }, fun _ => rfl⟩

/-- The submanifolds of a vector space are its subsets that are piecewise-linear manifolds. -/
theorem isSubmanifold_iff [FiniteDimensional ℝ W] {F : Set W} :
    IsSubmanifold 𝓘(ℝ, W) k F ↔ IsManifold k F := by
  refine ⟨fun h => ChartSanity.isManifold_iff_isLocallyCube.2 fun x hx => ?_, fun h => ?_⟩
  · obtain ⟨g, hg, hgF, hgx⟩ := h x hx
    obtain ⟨e, -⟩ := exists_plHomeo hg
    exact ⟨range g, hgF, hgx, ⟨e.symm.trans (boxToCube fun _ => by norm_num [Pi.neg_apply])⟩⟩
  · have := isSubmanifold_range 𝓘(ℝ, W) h
      (PolyhedraEmbeddingTests.isEmbedding_plHomeo (PLHomeo.refl F))
    simpa using this

/-- The boundary of a cube is a submanifold, for the cube in space a surface. -/
theorem isSubmanifold_sphere (k : ℕ) : IsSubmanifold 𝓘(ℝ, Fin (k + 1) → ℝ) k (sphere k) := by
  have hab : ∀ i : Fin (k + 1), (-1 : Fin (k + 1) → ℝ) i < (1 : Fin (k + 1) → ℝ) i := fun _ => by
    norm_num [Pi.neg_apply]
  have h := ChartSanity.isManifold_boundary (ChartSanity.isManifold_Icc hab)
  rw [ChartSanity.boundary_Icc hab] at h
  rw [isSubmanifold_iff]
  convert h using 1
  ext x
  rw [PolyhedraBallTests.mem_sphere_iff, ← PolyhedraBallTests.mem_ball_iff]
  refine and_congr_right fun _ => exists_congr fun i => ?_
  rw [abs_eq zero_le_one, or_comm]
  rfl

/-- A manifold without boundary is a submanifold of itself, of the same dimension. -/
theorem isSubmanifold_univ {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [HasGroupoid M (PL.plGroupoid 𝓘(ℝ, Fin n → ℝ))] :
    IsSubmanifold 𝓘(ℝ, Fin n → ℝ) n (univ : Set M) := by
  intro x _
  let e := chartAt (Fin n → ℝ) x
  have he : Polyhedra.IsEmbedding 𝓘(ℝ, Fin n → ℝ) fun q : e.target => e.symm q := by
    have hc : IsEmbedding fun q : e.target => e.symm q :=
      IsEmbedding.subtypeVal.comp e.toHomeomorphSourceTarget.symm.isEmbedding
    exact ⟨PL.MapSanity.isPLMap_of_exists_chart hc.continuous fun q => ⟨e,
      StructureGroupoid.subset_maximalAtlas _ (chart_mem_atlas _ x), e.map_target q.2,
      PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.id ℝ _)
        (.of_forall fun q => e.right_inv q.2)⟩, hc⟩
  have hx : x ∈ e.source := mem_chart_source _ x
  obtain ⟨g, hg, hgs, hgx⟩ := isSubmanifold_range 𝓘(ℝ, Fin n → ℝ)
    (ChartSanity.isManifold_of_isOpen e.open_target) he x ⟨⟨e x, e.map_source hx⟩, e.left_inv hx⟩
  have hr : range (fun q : e.target => e.symm q) = e.source :=
    (image_eq_range e.symm e.target).symm.trans e.symm.image_source_eq_target
  rw [hr, nhdsWithin_eq_nhds.2 (e.open_source.mem_nhds hx)] at hgx
  exact ⟨g, hg, subset_univ _, nhdsWithin_univ x ▸ hgx⟩

/-- Two crossing lines are no curve. -/
theorem not_isSubmanifold_cross :
    ¬ IsSubmanifold 𝓘(ℝ, ℝ × ℝ) 1 {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0} := fun h =>
  ChartSanity.not_isManifold_cross (isSubmanifold_iff.1 h)

/-- A point is no curve. -/
theorem not_isSubmanifold_point : ¬ IsSubmanifold 𝓘(ℝ, ℝ × ℝ) 1 {(0 : ℝ × ℝ)} := by
  intro h
  obtain ⟨g, hg, hg0, -⟩ := h 0 rfl
  have h1 : g ⟨0, by norm_num [ball, Pi.le_def]⟩ = g ⟨1, by norm_num [ball, Pi.le_def]⟩ :=
    (hg0 (mem_range_self _)).trans (hg0 (mem_range_self _)).symm
  exact zero_ne_one (congrFun (congrArg Subtype.val (hg.2.injective h1)) 0)

end Published2.PolyhedraSubmanifoldTests
