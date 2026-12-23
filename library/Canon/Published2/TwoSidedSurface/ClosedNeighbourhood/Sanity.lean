/-
Tests for the closed product neighbourhood of a two-sided surface.
-/
import Canon.Published2.TwoSidedSurface.ClosedNeighbourhood
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Tests for the closed product neighbourhood of a two-sided surface

* It is homeomorphic to `F × [-1, 1]`, its interior is `F × (-1, 1)`, and for a compact surface in a
  Hausdorff space it is compact with the boundary `F × {-1, 1}`.
* It is where the collapse of the manifold onto the circle may differ from `1`.
* The round sphere has a spherical shell as a closed product neighbourhood.
-/

namespace Published2.TwoSidedSurface.ClosedNeighbourhoodTests

open Set Metric Topology

variable {F M : Type*} [TopologicalSpace F] [TopologicalSpace M] {f : C(F, M)}

/-- The closed product neighbourhood is a copy of the product with the interval. -/
theorem nonempty_homeomorph (C : f.Bicollar) :
    Nonempty (F × Icc (-1 : ℝ) 1 ≃ₜ ↥(closedNeighbourhood C)) := by
  have he : IsEmbedding fun p : F × Icc (-1 : ℝ) 1 => C.toFun (p.1, p.2) :=
    C.isOpenEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  refine ⟨he.toHomeomorph.trans (Homeomorph.setCongr ?_)⟩
  ext y
  exact ⟨fun ⟨p, hp⟩ => ⟨(p.1, p.2), ⟨mem_univ _, p.2.2⟩, hp⟩,
    fun ⟨p, hp, hy⟩ => ⟨(p.1, ⟨p.2, hp.2⟩), hy⟩⟩

/-- The interior of the closed product neighbourhood is the open one. -/
theorem interior_closedNeighbourhood (C : f.Bicollar) :
    interior (closedNeighbourhood C) = C.toFun '' (univ ×ˢ Ioo (-1 : ℝ) 1) := by
  rw [← interior_Icc, ← interior_univ, ← interior_prod_eq]
  refine subset_antisymm (fun y hy => ?_) (C.isOpenEmbedding.isOpenMap.image_interior_subset _)
  obtain ⟨p, -, rfl⟩ := interior_subset hy
  refine mem_image_of_mem _ (mem_interior.2 ⟨C.toFun ⁻¹' interior (closedNeighbourhood C),
    fun q hq => ?_, isOpen_interior.preimage C.toFun.continuous, hy⟩)
  obtain ⟨q', hq', h⟩ := interior_subset hq
  exact C.isOpenEmbedding.injective h ▸ hq'

/-- It is a neighbourhood of the surface. -/
theorem closedNeighbourhood_mem_nhds (C : f.Bicollar) (x : F) :
    closedNeighbourhood C ∈ 𝓝 (f x) := by
  rw [← mem_interior_iff_mem_nhds, interior_closedNeighbourhood, ← C.zero]
  exact mem_image_of_mem _ ⟨mem_univ _, by norm_num⟩

/-- Of a compact surface in a Hausdorff space it is compact, with the two parallel copies of the
surface as boundary. -/
theorem isCompact_closedNeighbourhood [CompactSpace F] [T2Space M] (C : f.Bicollar) :
    IsCompact (closedNeighbourhood C) ∧
      frontier (closedNeighbourhood C) = C.toFun '' (univ ×ˢ {-1, 1}) := by
  have h : IsCompact (closedNeighbourhood C) :=
    (isCompact_univ.prod isCompact_Icc).image C.toFun.continuous
  refine ⟨h, ?_⟩
  rw [h.isClosed.frontier_eq, interior_closedNeighbourhood, closedNeighbourhood,
    ← image_sdiff C.isOpenEmbedding.injective, prod_sdiff_prod, sdiff_self, empty_prod,
    union_empty, Icc_sdiff_Ioo_same (by norm_num)]

/-- Example: a point of the line has a closed product neighbourhood that is a closed subset of the
line, with the point in its interior. -/
theorem closedNeighbourhood_point (C : (ContinuousMap.const Unit (0 : ℝ)).Bicollar) :
    IsClosed (closedNeighbourhood C) ∧ closedNeighbourhood C ∈ 𝓝 0 :=
  ⟨(isCompact_closedNeighbourhood C).1.isClosed, closedNeighbourhood_mem_nhds C ()⟩

/-- The collapse of the manifold onto the circle is constant off the neighbourhood. -/
theorem isCollapse_eq_one {C : f.Bicollar} {u : C(M, Circle)} (h : C.IsCollapse u) :
    ∀ y ∉ closedNeighbourhood C, u y = 1 :=
  h.2

/-- The bicollar of the round sphere by the concentric spheres. -/
noncomputable def sphereBicollar : (⟨Subtype.val, continuous_subtype_val⟩ :
    C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 3))).Bicollar where
  toFun := ⟨fun p => Real.exp p.2 • (p.1 : EuclideanSpace ℝ (Fin 3)), by fun_prop⟩
  isOpenEmbedding := (isOpen_compl_singleton.isOpenEmbedding_subtypeVal).comp
    (((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph).trans
      (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm).isOpenEmbedding
  zero x := by simp

/-- Example: the closed product neighbourhood of the round sphere is a spherical shell. -/
theorem closedNeighbourhood_sphereBicollar : closedNeighbourhood sphereBicollar =
    {x : EuclideanSpace ℝ (Fin 3) | Real.exp (-1) ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp 1} := by
  ext x
  constructor
  · rintro ⟨⟨u, t⟩, ⟨-, h1, h2⟩, rfl⟩
    have : ‖Real.exp t • (u : EuclideanSpace ℝ (Fin 3))‖ = Real.exp t := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos t).le]
    change Real.exp (-1) ≤ ‖Real.exp t • (u : EuclideanSpace ℝ (Fin 3))‖ ∧
      ‖Real.exp t • (u : EuclideanSpace ℝ (Fin 3))‖ ≤ Real.exp 1
    rw [this]
    exact ⟨Real.exp_le_exp.2 h1, Real.exp_le_exp.2 h2⟩
  · rintro ⟨h1, h2⟩
    have h0 : 0 < ‖x‖ := (Real.exp_pos _).trans_le h1
    refine ⟨(⟨‖x‖⁻¹ • x, ?_⟩, Real.log ‖x‖), ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    · exact (Real.le_log_iff_exp_le h0).2 h1
    · exact (Real.log_le_iff_le_exp h0).2 h2
    · change Real.exp (Real.log ‖x‖) • ‖x‖⁻¹ • x = x
      rw [Real.exp_log h0, smul_inv_smul₀ h0.ne']

end Published2.TwoSidedSurface.ClosedNeighbourhoodTests
