/-
Compact oriented 3-manifolds bounded by tori: cuts, components and homeomorphic copies.
-/
import Canon.Manifold3.BoundaryTori
import Canon.Manifold3.GromovNorm.Proofs.Tori.Pieces
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.Inputs

/-!
# Manifolds bounded by tori

Compact oriented 3-manifolds bounded by tori are preserved by homeomorphisms, by cutting along
tori and by passing to a component, and include the manifolds with boundary tori of the
statement.

## Main results

* `TuraevViro.Assembly.IsToralManifold.of_homeomorph`, `TuraevViro.Assembly.IsToralManifold.cut`,
  `TuraevViro.Assembly.IsToralManifold.cutPiece`, `TuraevViro.Assembly.IsToralManifold.component`.
* `TuraevViro.Assembly.IsToralManifold.of_boundaryTori`: the setting of the statement.
-/

noncomputable section

open Set Topology TopManifold
open scoped Manifold

namespace TuraevViro.Assembly.IsToralManifold

variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']

/-- A manifold bounded by tori is Hausdorff. -/
theorem t2Space (h : IsToralManifold M) : T2Space M := h.manifold.2.1

/-- A homeomorphic copy is bounded by tori. -/
theorem of_homeomorph (h : IsToralManifold M) (e : M ≃ₜ M') : IsToralManifold M' where
  compactSpace := have := h.compactSpace; e.compactSpace
  manifold := h.manifold.of_homeomorph e
  tori := by
    obtain ⟨k, ⟨f⟩⟩ := h.tori
    exact ⟨k, ⟨((e.image _).trans (Homeomorph.setCongr (image_boundary e))).symm.trans f⟩⟩
  oriented := by
    obtain ⟨μ⟩ := h.oriented
    have := h.t2Space
    have := h.compactSpace
    let g : ↥(TopManifold.boundary 3 M')ᶜ → ↥(TopManifold.boundary 3 M)ᶜ := fun y =>
      ⟨e.symm y, fun hy => y.2 ((e.apply_symm_apply (y : M')) ▸
        (mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding _).2 hy)⟩
    have hg : IsOpenEmbedding g := by
      refine ⟨(e.symm.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _
        fun y => (g y).2, ?_⟩
      rw [show range g = univ from eq_univ_of_forall fun x =>
        ⟨⟨e x, fun hx => x.2 ((mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding _).1 hx)⟩,
          Subtype.ext (e.symm_apply_apply (x : M))⟩]
      exact isOpen_univ
    obtain ⟨ν, -⟩ := ROrientation.exists_map_eq g hg μ
    exact ⟨ν⟩

variable {S N : Set M} {k : ℕ}

/-- What is left on cutting along tori is bounded by tori. -/
theorem cut (h : IsToralManifold M) (eS : S ≃ₜ Fin k × (Circle × Circle))
    (hN : Manifold3.IsCutAlong S N) : IsToralManifold ↥N := by
  have := h.compactSpace
  have := h.t2Space
  obtain ⟨hNc, hNm, hNb, U, hU, hUN, hint⟩ :=
    Manifold3.GromovThurston.cut_isManifold h.manifold h.tori eS hN
  have : CompactSpace ↥N := isCompact_iff_compactSpace.1 hNc.isCompact
  refine ⟨inferInstance, hNm, hNb, ?_⟩
  obtain ⟨μ⟩ := h.oriented
  let g : ↥(TopManifold.boundary 3 ↥N)ᶜ → ↥(TopManifold.boundary 3 M)ᶜ :=
    fun y => ⟨((y : ↥N) : M), (hint _ y.2).2⟩
  have hg : IsOpenEmbedding g := by
    refine ⟨(IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict _
      fun y => (hint _ y.2).2, ?_⟩
    have hr : range g = Subtype.val ⁻¹' U := by
      ext y
      refine ⟨fun ⟨w, hw⟩ => hw ▸ (hint _ w.2).1, fun hy => ⟨⟨⟨y, hUN hy⟩, fun hb => y.2 ?_⟩,
        rfl⟩⟩
      rw [show (⟨(y : M), hUN hy⟩ : ↥N) = Set.inclusion hUN ⟨y, hy⟩ from rfl,
        mem_boundary_iff_of_isOpenEmbedding (f := Set.inclusion hUN) ⟨IsEmbedding.inclusion _,
          by rw [range_inclusion]; exact hU.preimage continuous_subtype_val⟩,
        ← mem_boundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal] at hb
      exact hb
    rw [hr]
    exact hU.preimage continuous_subtype_val
  obtain ⟨ν, -⟩ := ROrientation.exists_map_eq g hg μ
  exact ⟨ν⟩

/-- A piece of a cut along tori is bounded by tori. -/
theorem cutPiece (h : IsToralManifold M) (eS : S ≃ₜ Fin k × (Circle × Circle))
    (hN : Manifold3.IsCutAlong S N) {x : M} (hx : x ∈ N) :
    IsToralManifold ↥(connectedComponentIn N x) := by
  have := h.compactSpace
  have := h.t2Space
  obtain ⟨hc, hm, hb, hor⟩ := (Manifold3.GromovThurston.cutPieces_of_isCutAlong h.manifold h.tori
    eS hN).2 _ ⟨x, hx, rfl⟩
  exact ⟨hc, hm, hb, hor h.oriented⟩

/-- A component is bounded by tori. -/
theorem component (h : IsToralManifold M) (x : M) : IsToralManifold ↥(connectedComponent x) := by
  have hN : Manifold3.IsCutAlong (∅ : Set M) univ := by
    refine ⟨fun p => p.1.1, ?_, fun s => rfl, ?_, ?_⟩
    · exact IsOpenEmbedding.of_isEmpty _
    · simp [image_eq_empty.2 (eq_empty_of_isEmpty _)]
    · simp [image_eq_empty.2 (eq_empty_of_isEmpty _)]
  have h' := h.cutPiece (k := 0) (Homeomorph.empty) hN (mem_univ x)
  rw [connectedComponentIn_univ] at h'
  exact h'

/-- The manifolds with boundary tori and an orientation of their interior. -/
theorem of_boundaryTori [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    (B : Manifold3.BoundaryTori M k) (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ) :
    IsToralManifold M := by
  refine ⟨inferInstance, isTopologicalManifold_of_compactSpace fun x => ?_, ⟨k, ⟨?_⟩⟩, ⟨μ⟩⟩
  · exact ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  · have hr : TopManifold.boundary 3 M = ⋃ i, range (B.torus i) := by
      rw [boundary_eq_modelBoundary, B.iUnion_range]
    let φ : Fin k × (Circle × Circle) → ↥(TopManifold.boundary 3 M) := fun p =>
      ⟨B.torus p.1 p.2, hr ▸ mem_iUnion.2 ⟨p.1, mem_range_self p.2⟩⟩
    have hφc : Continuous φ := (continuous_prod_of_discrete_left.2 fun i =>
      (B.isEmbedding i).continuous).subtype_mk _
    have hφ : Function.Bijective φ := by
      refine ⟨fun p q hpq => ?_, fun y => ?_⟩
      · have h' : B.torus p.1 p.2 = B.torus q.1 q.2 := congrArg Subtype.val hpq
        by_cases hij : p.1 = q.1
        · rw [hij] at h'
          exact Prod.ext hij ((B.isEmbedding _).injective h')
        · exact absurd (h' ▸ mem_range_self q.2 : B.torus p.1 p.2 ∈ range (B.torus q.1))
            fun hm => disjoint_left.1 (B.disjoint hij) (mem_range_self _) hm
      · obtain ⟨i, u, hu⟩ := mem_iUnion.1 ((Set.ext_iff.1 hr _).1 y.2)
        exact ⟨(i, u), Subtype.ext hu⟩
    exact (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ) hφc).symm

end TuraevViro.Assembly.IsToralManifold
