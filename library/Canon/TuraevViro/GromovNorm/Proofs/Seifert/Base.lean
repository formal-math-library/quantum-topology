/-
The space of fibres of a compact Seifert fibred manifold as a surface with boundary.
-/
import Canon.Lemmas.Manifold3.SeifertVolume.BoundaryCircles
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.TopManifold.OpenEmbedding
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.Bundle

/-!
# The space of fibres as a surface

In a local model the space of fibres is an open piece of the closed disc.  So for a compact
manifold it is a surface, whose boundary is the image of the boundary of the manifold; this
boundary is finitely many circles, and they have a collar.

## Main results

* `Manifold3.SeifertFibration.isTopologicalManifold_fibreSpace`
* `Manifold3.SeifertFibration.boundary_fibreSpace`
* `Manifold3.SeifertFibration.exists_fibreSpace_collar`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold unitInterval

namespace Manifold3

variable {M : Type} [TopologicalSpace M] (S : SeifertFibration M)

/-- Near every point the space of fibres is an open piece of the closed disc, whose circle is the
image of the boundary. -/
theorem SeifertFibration.exists_fibreSpace_chart [CompactSpace M] (b : Quotient S.fibres) :
    ∃ (O : Set (Quotient S.fibres)) (χ : O → closedBall (0 : ℂ) 1), b ∈ O ∧ IsOpen O ∧
      IsOpenEmbedding χ ∧ ∀ (x : M) (hx : S.fibreMk x ∈ O),
        (x ∈ TopManifold.boundary 3 M ↔ ‖(χ ⟨_, hx⟩ : ℂ)‖ = 1) := by
  have := S.t2Space_fibreSpace
  obtain ⟨x₀, rfl⟩ := S.fibreMk_surjective b
  obtain ⟨N, p, q, e, hN, hsat, hpq, hq, he⟩ := S.exists_nhds_nat x₀
  obtain ⟨U, hU, hcU, hUN⟩ := mem_nhdsSet_iff_exists.1 hN
  set O : Set (Quotient S.fibres) := (S.fibreMk '' Uᶜ)ᶜ
  have hO : IsOpen O :=
    (hU.isClosed_compl.isCompact.image S.continuous_fibreMk).isClosed.isOpen_compl
  have hxU : ∀ x, S.fibreMk x ∈ O → x ∈ U := fun x hx => by
    by_contra h
    exact hx ⟨x, h, rfl⟩
  have hb1 : ∀ y : N, modelProj p q e y ∈ closedBall (0 : ℂ) 1 := fun y => by
    rw [mem_closedBall_zero_iff, norm_modelProj]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 (e y).1.2)
  let f : ↥(S.fibreMk ⁻¹' O) → closedBall (0 : ℂ) 1 := fun x =>
    ⟨modelProj p q e ⟨x, hUN (hxU x x.2)⟩, hb1 _⟩
  have hfc : Continuous f :=
    (continuous_modelProj.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have hfo : IsOpenMap f := by
    have hT : IsOpenMap fun a : closedBall (0 : ℂ) 1 × Circle =>
        (⟨tubeProj p q ((a.1 : ℂ), a.2), by
          rw [mem_closedBall_zero_iff, norm_tubeProj]
          exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 a.1.2)⟩ :
          closedBall (0 : ℂ) 1) := by
      intro V hV
      obtain ⟨W, hW, hWV⟩ := ((IsEmbedding.subtypeVal (p := (· ∈ closedBall (0 : ℂ) 1))).prodMap
        (IsEmbedding.id (X := Circle))).isInducing.isOpen_iff.1 hV
      convert (isOpenMap_tubeProj (p := p) hq W hW).preimage continuous_subtype_val using 1
      ext v
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨_, (Set.ext_iff.1 hWV a).2 ha, rfl⟩
      · rintro ⟨⟨z, w⟩, ha, hv⟩
        have hz : z ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff]
          have h1 := mem_closedBall_zero_iff.1 v.2
          rw [← hv, norm_tubeProj] at h1
          exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hq).1 h1
        exact ⟨(⟨z, hz⟩, w), (Set.ext_iff.1 hWV _).1 ha, Subtype.ext hv⟩
    have hι : IsOpenEmbedding
        fun x : ↥(S.fibreMk ⁻¹' O) => (⟨x, hUN (hxU x x.2)⟩ : N) := by
      refine ⟨IsEmbedding.inclusion (s := S.fibreMk ⁻¹' O) fun x hx => hUN (hxU x hx), ?_⟩
      rw [show range (fun x : ↥(S.fibreMk ⁻¹' O) => (⟨x, hUN (hxU x x.2)⟩ : N)) = _ from
        range_inclusion fun x hx => hUN (hxU x hx)]
      exact (hO.preimage S.continuous_fibreMk).preimage continuous_subtype_val
    exact (hT.comp e.isOpenMap).comp hι.isOpenMap
  let π : ↥(S.fibreMk ⁻¹' O) → O := O.restrictPreimage S.fibreMk
  have hπ : IsOpenMap π := S.isOpenMap_fibreMk.restrictPreimage O
  have hπs : Surjective π := fun c => by
    obtain ⟨x, hx⟩ := S.fibreMk_surjective c
    exact ⟨⟨x, by rw [mem_preimage, hx]; exact c.2⟩, Subtype.ext hx⟩
  have hπc : Continuous π := S.continuous_fibreMk.restrictPreimage
  have hker : ∀ a b, π a = π b ↔ f a = f b := fun a b => by
    simp only [π, f, Subtype.ext_iff, Set.restrictPreimage_coe, modelProj_eq_iff hpq hq he]
  choose s hs using hπs
  refine ⟨O, f ∘ s, fun ⟨y, hy, hyx⟩ => hy (hcU (S.fibreMk_eq_iff.1 hyx)), hO, ?_,
    fun x hx => ?_⟩
  · have hcomp : (f ∘ s) ∘ π = f := funext fun a => (hker _ _).1 (hs (π a))
    refine .of_continuous_injective_isOpenMap ?_ (fun c d h => ?_) fun V hV => ?_
    · exact ((hπ.isQuotientMap hπc fun c => ⟨s c, hs c⟩).continuous_iff).2 (by rw [hcomp]; exact hfc)
    · rw [← hs c, ← hs d]
      exact (hker _ _).2 h
    · rw [show (f ∘ s) '' V = f '' (π ⁻¹' V) by
        conv_rhs => rw [← hcomp, image_comp, image_preimage_eq _ fun c => ⟨s c, hs c⟩]]
      exact hfo _ (hV.preimage hπc)
  · have hfx : f (s ⟨_, hx⟩) = f ⟨x, hx⟩ := (hker _ _).1 (hs ⟨_, hx⟩)
    rw [Function.comp_apply, hfx, mem_boundary_iff_norm_fst (e := e) hU hUN
      (y := ⟨x, hUN (hxU x hx)⟩) (hxU x hx), norm_modelProj]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq).symm

/-- The space of fibres of a compact manifold is a surface. -/
theorem SeifertFibration.isTopologicalManifold_fibreSpace [CompactSpace M] :
    TopManifold.IsTopologicalManifold 2 (Quotient S.fibres) := by
  have := S.t2Space_fibreSpace
  have := S.secondCountableTopology_fibreSpace
  refine TopManifold.isTopologicalManifold_of_forall_exists_chart fun b => ?_
  obtain ⟨O, χ, hb, hO, hχ, -⟩ := S.exists_fibreSpace_chart b
  exact TopManifold.IsTopologicalManifold.exists_halfSpace_chart_apply
    (TopManifold.isTopologicalManifold_complexClosedBall.of_isOpenEmbedding hχ)
    hO.isOpenEmbedding_subtypeVal ⟨b, hb⟩

/-- The boundary of the space of fibres lies under the boundary of the manifold. -/
theorem SeifertFibration.boundary_fibreSpace [CompactSpace M] :
    TopManifold.boundary 2 (Quotient S.fibres) = S.fibreMk '' TopManifold.boundary 3 M := by
  have key : ∀ x, S.fibreMk x ∈ TopManifold.boundary 2 (Quotient S.fibres) ↔
      x ∈ TopManifold.boundary 3 M := by
    intro x
    obtain ⟨O, χ, hb, hO, hχ, hbd⟩ := S.exists_fibreSpace_chart (S.fibreMk x)
    refine (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 2)
      hO.isOpenEmbedding_subtypeVal ⟨_, hb⟩).trans (Iff.trans ?_ (hbd x hb).symm)
    rw [← TopManifold.mem_boundary_iff_of_isOpenEmbedding hχ,
      TopManifold.boundary_complexClosedBall]
    rfl
  refine Subset.antisymm (fun b hb => ?_) ?_
  · obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
    exact ⟨x, (key x).1 hb, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (key x).2 hx

/-- The boundary of the space of fibres is finitely many circles. -/
theorem SeifertFibration.nonempty_homeomorph_boundary_fibreSpace [CompactSpace M] :
    ∃ r : ℕ, Nonempty (↥(TopManifold.boundary 2 (Quotient S.fibres)) ≃ₜ Fin r × Circle) := by
  have := S.t2Space_fibreSpace
  have : CompactSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.compactSpace S.continuous_fibreMk
  set B := TopManifold.boundary 2 (Quotient S.fibres)
  have : CompactSpace ↥B := isCompact_iff_compactSpace.1
    (TopManifold.isClosed_boundary_of_forall_exists_chart
      fun x => S.isTopologicalManifold_fibreSpace.exists_halfSpace_chart x).isCompact
  have hB : S.fibreMk ⁻¹' B = TopManifold.boundary 3 M := by
    rw [show B = _ from S.boundary_fibreSpace]
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro y ⟨z, hz, hzy⟩
    exact S.mem_boundary_of_rel hz (S.fibreMk_eq_iff.1 hzy.symm)
  choose g Θ hg hgb _ _ _ using S.exists_boundary_arc hB
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun b => range (g b))
    (fun b => (hg b).isOpen_range) fun b _ => mem_iUnion.2 ⟨b, hgb b⟩
  obtain ⟨𝒞, h𝒞fin, h𝒞dis, h𝒞un, h𝒞⟩ := OpenArc.exists_finite_pairwiseDisjoint_of_finite
    (t.finite_toSet.image g) (by rintro _ ⟨b, -, rfl⟩; exact hg b)
  have hcov : ⋃₀ 𝒞 = univ := by
    rw [h𝒞un]
    refine eq_univ_of_forall fun b => ?_
    obtain ⟨b', hb', hbb'⟩ := mem_iUnion₂.1 (ht (mem_univ b))
    exact mem_iUnion₂.2 ⟨g b', mem_image_of_mem g hb', hbb'⟩
  have hcircle : ∀ C ∈ 𝒞, ∃ γ : Circle → ↥B, IsEmbedding γ ∧ range γ = C := by
    intro C hC
    refine (h𝒞 C hC).2.resolve_left fun ⟨χ, hχ, hχr⟩ => ?_
    have hCc : IsClosed C := by
      rw [← isOpen_compl_iff]
      have hCeq : Cᶜ = ⋃₀ (𝒞 \ {C}) := by
        ext y
        refine ⟨fun hy => ?_, fun ⟨C', hC', hy⟩ hy' =>
          disjoint_left.1 (h𝒞dis hC'.1 hC hC'.2) hy hy'⟩
        obtain ⟨C', hC', hy'⟩ := mem_sUnion.1 (hcov.symm ▸ mem_univ y)
        exact ⟨C', ⟨hC', fun h => hy (h ▸ hy')⟩, hy'⟩
      rw [hCeq]
      exact isOpen_sUnion fun C' hC' => (h𝒞 C' hC'.1).1
    refine noncompact_univ ℝ (hχ.isEmbedding.isCompact_iff.2 ?_)
    rw [image_univ, hχr]
    exact hCc.isCompact
  choose γ hγ hγr using fun C : h𝒞fin.toFinset => hcircle C.1 (h𝒞fin.mem_toFinset.1 C.2)
  let ι := h𝒞fin.toFinset.equivFin.symm
  refine ⟨_, ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun a : Fin h𝒞fin.toFinset.card × Circle => γ (ι a.1) a.2) ⟨?_, fun y => ?_⟩)
    (continuous_prod_of_discrete_left.2 fun i => (hγ (ι i)).continuous)).symm⟩⟩
  · rintro ⟨i, u⟩ ⟨j, v⟩ h
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (h𝒞dis (h𝒞fin.mem_toFinset.1 (ι i).2)
        (h𝒞fin.mem_toFinset.1 (ι j).2) fun hh => hij (ι.injective (Subtype.ext hh)))
        ((hγr (ι i)).le ⟨u, rfl⟩) ((hγr (ι j)).le ⟨v, h.symm⟩)
    exact Prod.ext rfl ((hγ _).injective h)
  · obtain ⟨C, hC, hyC⟩ := mem_sUnion.1 (hcov.symm ▸ mem_univ y)
    obtain ⟨v, hv⟩ := (hγr ⟨C, h𝒞fin.mem_toFinset.2 hC⟩).ge hyC
    exact ⟨(ι.symm ⟨C, h𝒞fin.mem_toFinset.2 hC⟩, v),
      by simp only [Equiv.apply_symm_apply]; exact hv⟩

/-- The boundary circles of the space of fibres have a collar. -/
theorem SeifertFibration.exists_fibreSpace_collar [CompactSpace M] :
    ∃ (r : ℕ) (κ : (Fin r × Circle) × I → Quotient S.fibres), IsClosedEmbedding κ ∧
      (range fun a => κ (a, 0)) = S.fibreMk '' TopManifold.boundary 3 M ∧
      (∀ a t, κ (a, t) ∈ S.fibreMk '' TopManifold.boundary 3 M → t = 0) ∧
      IsOpen (κ '' {a | (a.2 : ℝ) < 1}) := by
  have := S.t2Space_fibreSpace
  have : CompactSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.compactSpace S.continuous_fibreMk
  obtain ⟨r, ⟨e⟩⟩ := S.nonempty_homeomorph_boundary_fibreSpace
  obtain ⟨k, hk, hk0, hk1, hko⟩ :=
    TopManifold.exists_boundaryCollar S.isTopologicalManifold_fibreSpace
  let E := e.symm.prodCongr (Homeomorph.refl I)
  refine ⟨r, k ∘ E, hk.comp E.isClosedEmbedding, ?_, fun a t h => ?_, ?_⟩
  · rw [← S.boundary_fibreSpace]
    ext b
    refine ⟨fun ⟨a, ha⟩ => ?_, fun hb => ⟨e ⟨b, hb⟩, ?_⟩⟩
    · rw [← ha]
      show k (e.symm a, 0) ∈ _
      rw [hk0]
      exact (e.symm a).2
    · show k (e.symm (e ⟨b, hb⟩), 0) = b
      rw [hk0, e.symm_apply_apply]
  · rw [← S.boundary_fibreSpace] at h
    exact hk1 _ _ h
  · rw [image_comp]
    convert hko using 2
    ext a
    exact ⟨fun ⟨c, hc, h⟩ => h ▸ hc, fun h => ⟨(e a.1, a.2), h, by simp [E]⟩⟩

end Manifold3

end
