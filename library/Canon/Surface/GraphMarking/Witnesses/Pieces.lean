/-
The pieces of a surface with a marking.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ImageMarking
import Canon.Lemmas.BordismPresentation.Markings.Connected.PieceModel
import Canon.Lemmas.BordismPresentation.Markings.PiecePush
import Canon.Lemmas.FurtherTheory.GraphMarking.Star
import Canon.Lemmas.Skein.DiscHolesType
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.PlanarPieces
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.TopManifold.CoverPush
import Canon.Surface.Basic.Witnesses.TypeUnique
import Canon.Surface.ESurfaceCutSystem

/-!
# The pieces of a marked surface

A piece with a chart by a disc with holes is a sphere with one puncture for each boundary circle of
the disc.  So the cuts of a marking form a cut system, and the number of edges in a piece is the
number of its boundary circles.

## Main results

* `FurtherTheory.Marking.isOfType_image`: the type of a piece.
* `FurtherTheory.Marking.isCutSystem`: the cuts of a marking form a cut system.
* `FurtherTheory.Marking.ncard_seamsIn`: the number of edges in a piece.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar Topology

noncomputable section

namespace FurtherTheory.Marking

/-- The inside of a disc with holes is its topological interior. -/
theorem interior_holedDisc {R : ℝ} (hR : 0 < R) (a : Finset ℂ) :
    interior (holedDisc R a) = openHoledDisc R a := by
  rw [holedDisc, sdiff_eq, interior_inter, interior_compl, interior_closedBall _ hR.ne',
    a.closure_biUnion]
  simp only [closure_ball _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  rfl

/-- A disc with `k` separated holes inside it is a sphere with `k + 1` holes. -/
theorem isOfType_holedDisc {R : ℝ} {a : Finset ℂ} (hR : 0 < R)
    (hin : ∀ z ∈ a, ‖z‖ + 1 / 2 < R) (hdisj : (a : Set ℂ).Pairwise fun z w => 1 < dist z w) :
    IsOfType (holedDisc R a) 0 (a.card + 1) 0 := by
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (R : ℂ) hR0
  let c : Fin a.card → ℂ := fun i => (a.equivFin.symm i : ℂ) / R
  have hc : ∀ i, e (c i) = a.equivFin.symm i := fun i => mul_div_cancel₀ _ hR0
  have hdist : ∀ z w, dist (e z) (e w) = R * dist z w := fun z w => by
    simp [e, dist_eq_norm, ← mul_sub, abs_of_pos hR]
  have hcfg : Skein.IsHoleConfiguration c fun _ => 1 / (2 * R) := by
    refine ⟨fun i => ⟨by positivity, closedBall_subset_ball' ?_⟩, fun i j hij =>
      closedBall_disjoint_closedBall ?_⟩
    · have h := hin _ (a.equivFin.symm i).2
      rw [← hc i, ← dist_zero_right, show (0 : ℂ) = e 0 by simp [e], hdist] at h
      rw [← mul_lt_mul_iff_right₀ hR]
      calc R * (1 / (2 * R) + dist (c i) 0) = R * dist (c i) 0 + 1 / 2 := by field_simp; ring
        _ < R * 1 := by linarith
    · have h := hdisj (a.equivFin.symm i).2 (a.equivFin.symm j).2
        fun e => hij (a.equivFin.symm.injective (Subtype.ext e))
      rw [← hc i, ← hc j, hdist] at h
      rw [← mul_lt_mul_iff_right₀ hR]
      calc R * (1 / (2 * R) + 1 / (2 * R)) = 1 := by field_simp; norm_num
        _ < R * dist (c i) (c j) := h
  have himg : e '' Skein.discWithHoles c (fun _ => 1 / (2 * R)) = holedDisc R a := by
    ext z
    obtain ⟨w, rfl⟩ := e.surjective z
    have h1 : w ∈ closedBall (0 : ℂ) 1 ↔ e w ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall, mem_closedBall, show (0 : ℂ) = e 0 by simp [e], hdist]
      simp [e, mul_le_iff_le_one_right hR]
    have h2 : ∀ i, w ∈ ball (c i) (1 / (2 * R)) ↔ e w ∈ ball (a.equivFin.symm i : ℂ) (1 / 2) :=
      fun i => by
        rw [mem_ball, mem_ball, ← hc i, hdist, ← mul_lt_mul_iff_right₀ hR]
        rw [show R * (1 / (2 * R)) = 1 / 2 by field_simp]
    rw [e.injective.mem_set_image, Skein.discWithHoles, holedDisc, mem_sdiff, mem_sdiff, h1]
    simp only [mem_iUnion, h2, exists_prop]
    refine and_congr_right fun _ => not_congr ⟨fun ⟨i, hi⟩ => ⟨_, (a.equivFin.symm i).2, hi⟩,
      fun ⟨x, hx, hz⟩ => ⟨a.equivFin ⟨x, hx⟩, by rwa [Equiv.symm_apply_apply]⟩⟩
  exact (Skein.isOfType_discWithHoles hcfg).of_homeomorph
    ((e.image _).trans (Homeomorph.setCongr himg))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {C : Set (Set S)} {V : Set S} {R : ℝ} {a : Finset ℂ} {φ : ℂ → S} {g n : ℕ}

/-- A chart of a piece is an open embedding of the inside of the disc with holes. -/
theorem isOpenEmbedding_chart (hφ : IsPieceChart X C V R a φ) :
    IsOpenEmbedding ((openHoledDisc R a).domRestrict φ) := by
  have := X.t2Space
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [X.finrank_eq_two]; norm_num)
  have hc := hφ.1.mono (BordismPresentation.openHoledDisc_subset R a)
  refine .of_continuous_injective_isOpenMap hc.domRestrict hφ.2.1.injective fun U hU => ?_
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
  rw [image_domRestrict]
  exact BordismPresentation.Markings.isOpen_image_planeMap I X.finrank_eq_two
    (hW.inter (BordismPresentation.isOpen_openHoledDisc R a)) (hc.mono inter_subset_right)
    (hφ.2.1.mono inter_subset_right)

/-- A piece with a chart is a sphere, punctured once for each boundary circle of the disc. -/
theorem isOfType_image (hR : 0 < R) (hin : ∀ z ∈ a, ‖z‖ + 1 / 2 < R)
    (hdisj : (a : Set ℂ).Pairwise fun z w => 1 < dist z w) (hφ : IsPieceChart X C V R a φ) :
    IsOfType (φ '' openHoledDisc R a) 0 0 (a.card + 1) := by
  have e₁ : openHoledDisc R a ≃ₜ φ '' openHoledDisc R a :=
    (isOpenEmbedding_chart hφ).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (range_domRestrict _ _))
  have e₂ : {x : holedDisc R a | IsPlanarAt x} ≃ₜ openHoledDisc R a :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr
      ((image_isPlanarAt_eq_interior fun x _ => isPlanarAt_complex x).trans
        (interior_holedDisc hR a)))
  simpa using (isOfType_holedDisc hR hin hdisj).setOf_isPlanarAt.of_homeomorph (e₂.trans e₁)

/-- A piece of a marked surface embeds in the sphere. -/
theorem exists_isEmbedding_piece {𝒢 : GraphFamily} (M : Marking X 𝒢) {x : S}
    (hx : x ∈ (I.boundary S ∪ ⋃₀ M.curves)ᶜ) :
    ∃ f : connectedComponentIn (I.boundary S ∪ ⋃₀ M.curves)ᶜ x →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f := by
  rcases M.exists_chart x hx with ⟨R, a, G, D, φ, -, hφ, hxφ, -⟩ | ⟨h, -⟩
  · obtain ⟨f, hf⟩ := exists_isEmbedding_complex_sphere
    obtain ⟨y, -, e⟩ := hφ.2.2.1
    rw [← connectedComponentIn_eq (e ▸ hxφ), ← e]
    exact ⟨_, hf.comp (IsEmbedding.subtypeVal.comp
      ((isOpenEmbedding_chart hφ).isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr (range_domRestrict _ _))).symm.isEmbedding)⟩
  · exact h.exists_isEmbedding_sphere

/-- **The cuts of a marking form a cut system**: they leave pieces of genus zero. -/
theorem isCutSystem (hS : IsOfType S g n 0) {𝒢 : GraphFamily} (M : Marking X 𝒢) :
    X.IsCutSystem M.curves := by
  have := X.t2Space
  have := X.compactSpace
  refine ⟨M.finite_curves, M.isSimpleClosedCurve, M.disjoint_boundary, M.pairwise_disjoint,
    fun x hx => ?_⟩
  have hbd : TopManifold.boundary 2 S = I.boundary S := by
    rw [hS.topManifold_boundary_eq_setOf_not_isPlanarAt,
      boundary_eq_setOf_not_isPlanarAt I X.finrank_eq_two]
  -- push the surface off its boundary, keeping the cuts fixed
  obtain ⟨G, -, hG, -, hinj, hfix⟩ := TopManifold.exists_push_fixing hS.isTopologicalManifold
    (M.finite_curves.isCompact_sUnion fun c hc => (M.isSimpleClosedCurve c hc).isCompact)
    (hbd ▸ disjoint_sUnion_left.2 M.disjoint_boundary)
  have hemb : IsEmbedding fun y => G (y, 1) :=
    (Continuous.isClosedEmbedding (by fun_prop) (hinj 1)).isEmbedding
  have hreg : ∀ y ∈ (⋃₀ M.curves)ᶜ, G (y, 1) ∈ (I.boundary S ∪ ⋃₀ M.curves)ᶜ := fun y hy h =>
    h.elim (hbd ▸ hG y) fun h => hy (hinj 1 (hfix _ h 1).symm ▸ h)
  have hmem : ∀ y : connectedComponentIn (⋃₀ M.curves)ᶜ x,
      G (y, 1) ∈ connectedComponentIn (I.boundary S ∪ ⋃₀ M.curves)ᶜ (G (x, 1)) := fun y =>
    (isPreconnected_connectedComponentIn.image _ hemb.continuous.continuousOn)
      |>.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hx))
        (by rintro _ ⟨z, hz, rfl⟩; exact hreg z (connectedComponentIn_subset _ _ hz))
        (mem_image_of_mem _ y.2)
  obtain ⟨f, hf⟩ := M.exists_isEmbedding_piece (hreg x hx)
  exact ⟨_, hf.comp ((hemb.comp IsEmbedding.subtypeVal).codRestrict _ hmem)⟩

/-- The images of different legs of a star under a chart are different. -/
theorem injOn_image_chart {G D : Set (Set ℂ)} (hG : IsStandardGraph R a G D)
    (hφ : IsPieceChart X C V R a φ) : InjOn (fun A => φ '' A) G := by
  obtain ⟨ha, -, v, hv, hv', rfl, rfl⟩ := hG
  have hR := half_lt_of_vertex hv hv'
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
  have hpo := (vertex_bounds ha hR hp).2.2
  -- the inner points of the first leg lie on the second
  have hsub : openSegment ℝ v p ⊆ segment ℝ v q := fun z hz => by
    have hz' := openSegment_subset_segment ℝ v p hz
    have hzo : z ∈ openHoledDisc R a := segment_sdiff_subset ha hv hv' hp ⟨hz', fun e =>
      hpo (right_mem_openSegment_iff.1 (e ▸ hz) ▸ vertex_mem ha hv hv')⟩
    obtain ⟨w, hw, e⟩ := h.subset (mem_image_of_mem φ hz')
    exact hφ.2.1 (BordismPresentation.Markings.mem_open_of_apply_mem hφ
      (segment_subset_holedDisc ha hv hv' hq hw) (e ▸ mem_image_of_mem φ hzo)) hzo e ▸ hw
  have hpq : p ∈ segment ℝ v q := by
    have hcl : IsClosed (segment ℝ v q) := by
      rw [segment_eq_image_lineMap]
      exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
    exact closure_minimal hsub hcl
      ((closure_openSegment (𝕜 := ℝ) v p).symm ▸ right_mem_segment ℝ v p)
  by_contra hne
  exact hpo (segment_sdiff_subset ha hv hv' hq ⟨hpq, fun e => hne (e ▸ rfl)⟩)

/-- **The free ends.**  Each edge of a marking meets the boundary and the cuts in one marked
point. -/
theorem exists_inter_eq_singleton (M : Marking X) {A : Set S} (hA : A ∈ M.edges) :
    ∃ p ∈ M.points ∪ X.markedPoints, A ∩ (I.boundary S ∪ ⋃₀ M.curves) = {p} := by
  obtain ⟨x, hxA, hx⟩ := M.edge_meets A hA
  rcases M.exists_chart x hx with ⟨R, a, _, _, φ, ⟨ha, -, v, hv, hv', rfl, rfl⟩, hφ, hxφ, he, -⟩ |
    ⟨-, he⟩
  · obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := he.subset ⟨hA, x, hxA, hxφ⟩
    have hp' := hφ.2.2.2.2.2 hp
    refine ⟨φ p, hp', subset_antisymm ?_ (singleton_subset_iff.2
      ⟨mem_image_of_mem φ (right_mem_segment ℝ v p), hp'.symm.imp (X.markedPoints_subset ·)
        (M.points_subset ·)⟩)⟩
    rintro _ ⟨⟨z, hz, rfl⟩, hzb⟩
    by_contra hne
    obtain ⟨y, -, e⟩ := hφ.2.2.1
    have h : φ z ∈ (I.boundary S ∪ ⋃₀ M.curves)ᶜ := connectedComponentIn_subset _ y
      (e ▸ mem_image_of_mem φ
        (segment_sdiff_subset ha hv hv' hp ⟨hz, fun h => hne (congrArg φ h)⟩))
    exact h hzb
  · exact absurd (he.subset ⟨hA, x, hxA, mem_connectedComponentIn hx⟩) (notMem_empty _)

/-- **The number of edges.**  In a piece with `k` boundary circles, a sphere with `k` punctures, a
marking has `k` edges, and one of them is distinguished unless `k = 0`. -/
theorem ncard_seamsIn (M : Marking X) {x : S} (hx : x ∈ (I.boundary S ∪ ⋃₀ M.curves)ᶜ) {k : ℕ}
    (hk : IsOfType (connectedComponentIn (I.boundary S ∪ ⋃₀ M.curves)ᶜ x) 0 0 k) :
    (seamsIn M.edges (connectedComponentIn (I.boundary S ∪ ⋃₀ M.curves)ᶜ x)).ncard = k ∧
      (seamsIn M.distinguished (connectedComponentIn (I.boundary S ∪ ⋃₀ M.curves)ᶜ x)).ncard =
        min k 1 := by
  rcases M.exists_chart x hx with ⟨R, a, G, D, φ, hG, hφ, hxφ, he, hd⟩ | ⟨h, he⟩
  · obtain ⟨y, -, e⟩ := hφ.2.2.1
    rw [← connectedComponentIn_eq (e ▸ hxφ), ← e] at hk ⊢
    obtain ⟨ha, hdisj, v, hv, hv', -⟩ := id hG
    have hR := half_lt_of_vertex hv hv'
    obtain ⟨hcard, hD1, hD⟩ := hG.ncard_eq
    have h := hk.type_unique (isOfType_image (by linarith) (fun z hz => (ha z hz).2) hdisj hφ)
    have hinj := injOn_image_chart hG hφ
    rw [he, hd, hinj.ncard_image, (hinj.mono hD).ncard_image, hcard, hD1, h.2.2]
    simp
  · obtain rfl : k = 0 := (hk.type_unique h).2.2
    refine ⟨by rw [he, ncard_empty], ?_⟩
    have hsub := fun A (hA : A ∈ seamsIn M.distinguished _) => he.subset
      ⟨M.distinguished_subset hA.1, hA.2⟩
    rw [eq_empty_of_subset_empty hsub, ncard_empty, zero_min]

end FurtherTheory.Marking
