/-
Tests of the ideal triangulations by truncated Euclidean tetrahedra.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Boundary
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Cone
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.GluePerm
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Octants
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.PartiallyIdeal
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Presentation
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.ReversedEdge
import Canon.Lemmas.FurtherTheory.Ptolemy.TruncatedManifold
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Topology.TetrahedralGluing.MoveSequences
import Canon.Ptolemy.ToManifold
import Canon.Surface.ProjectivePlane.Sanity
import Canon.Topology.ThreeManifold.IdealTriangulation
import Canon.TuraevViro.IdealTriangulation.Euclidean
import Canon.TuraevViro.IdealTriangulation.Euclidean.Witnesses.Corners
import Canon.TuraevViro.IdealTriangulation.Euclidean.Witnesses.Edges
import Canon.TuraevViro.IdealTriangulation.Euclidean.Witnesses.LibraryForm
import Canon.TuraevViro.IdealTriangulation.Sanity
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Tests of the ideal triangulations by truncated Euclidean tetrahedra

Truncated tetrahedra first: they are the convex hulls of twelve points, two on each edge of a
tetrahedron; their surface consists of four hexagons and four triangles; every tetrahedron can be
truncated; the Archimedean truncated tetrahedron is one, and the octahedron that is left when a
tetrahedron is cut at the midpoints of its edges is none.

Then ideal triangulations.  The manifold is compact, and it is the quotient space of the truncated
tetrahedra; their hexagonal faces are glued in pairs, each time by a bijection of the vertices, and
the triangles at the corners make up the boundary.  All of them come from ideal triangulations by
glued tetrahedra, and conversely; the same holds for partially ideal triangulations that truncate
every vertex, and the interior of the manifold then has an ideal triangulation in the sense of
Thurston, by tetrahedra without their vertices.  The complement of the figure-eight knot, its sister
and the Gieseking manifold are among the examples, with the numbers of their tetrahedra and edges,
and so is the round 3-sphere with eight balls removed; the 3-sphere, the half-space and a
tetrahedron with an edge folded in the middle have none.
-/

namespace ComparisonTheorems.IdealTriangulation.EuclideanSanity

open Set Topology TuraevViro TuraevViro.GluedTetrahedraSanity TuraevViro.IdealTriangulationSanity
open scoped Manifold

variable {v : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))} {P : Set (EuclideanSpace ℝ (Fin 3))}

/-- Unfolding the notion. -/
theorem exists_isCut (h : IsTruncatedTetrahedron v P) : ∃ cut, IsCut v cut ∧ P = solid v cut := by
  obtain ⟨cut, h1, h2, h3⟩ := h
  exact ⟨cut, ⟨h1, h2⟩, h3⟩

/-- Property. A set is a truncated tetrahedron exactly when it is the convex hull of twelve points,
two on each edge of the tetrahedron: on the edge from `a` to `b` first the one that belongs to the
corner at `a`, at the part `t a b` of the edge, then the one that belongs to the corner at `b`. -/
theorem isTruncatedTetrahedron_iff :
    IsTruncatedTetrahedron v P ↔ ∃ t : Fin 4 → Fin 4 → ℝ,
      (∀ a b, a ≠ b → 0 < t a b ∧ t a b + t b a < 1) ∧
        P = convexHull ℝ {x | ∃ a b, a ≠ b ∧ x = AffineMap.lineMap (v a) (v b) (t a b)} := by
  constructor
  · rintro ⟨cut, h1, h2, rfl⟩
    have hP : IsCut v cut := ⟨h1, h2⟩
    refine ⟨fun a b => cut a (v a) / (cut a (v a) - cut a (v b)), fun a b h => ?_,
      hP.solid_eq_convexHull⟩
    have hu := h1 a
    have hv := hP.vertex_pos h
    have hu' := h1 b
    have hv' := hP.vertex_pos h.symm
    refine ⟨div_pos_of_neg_of_neg hu (by linarith), ?_⟩
    have h3 := hP.2 a b h _ (hP.corner_mem_solid h).1 ((hP.eq_corner_iff h).1 rfl).2.le
    rw [corner, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring'] at h3
    have h4 : cut b (v b) / (cut b (v b) - cut b (v a)) =
        1 - cut b (v a) / (cut b (v a) - cut b (v b)) := by
      have h5 : cut b (v b) - cut b (v a) ≠ 0 := by linarith
      have h6 : cut b (v a) - cut b (v b) ≠ 0 := by linarith
      field_simp
      ring
    beta_reduce
    rw [h4]
    have h5 : cut a (v a) / (cut a (v a) - cut a (v b)) <
        cut b (v a) / (cut b (v a) - cut b (v b)) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    linarith
  · rintro ⟨t, ht, rfl⟩
    have hP : IsCut v (planeThrough v t) := isCut_planeThrough ht
    refine ⟨planeThrough v t, hP.1, hP.2, ?_⟩
    have h := hP.solid_eq_convexHull
    unfold solid at h
    rw [h]
    congr 1
    ext x
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      exact ⟨a, b, hab, (corner_planeThrough hab (ht a b hab).1).symm⟩
    · rintro ⟨a, b, hab, rfl⟩
      exact ⟨a, b, hab, corner_planeThrough hab (ht a b hab).1⟩

/-- Property. A truncated tetrahedron is a solid body in the tetrahedron, with its surface, and none
of the four vertices belongs to it. -/
theorem isCompact_of_isTruncatedTetrahedron (h : IsTruncatedTetrahedron v P) :
    P ⊆ convexHull ℝ (range v) ∧ IsCompact P ∧ (interior P).Nonempty ∧ ∀ a, v a ∉ P := by
  obtain ⟨cut, hP, rfl⟩ := exists_isCut h
  exact ⟨fun x hx => hx.1, IsCut.isCompact_solid, hP.interior_solid_nonempty,
    fun a ha => absurd (hP.1 a) (not_lt.2 (ha.2 a))⟩

/-- Property. A truncated tetrahedron has twelve corners, and six of them on what is left of each
face of the tetrahedron, which is therefore a hexagon. -/
theorem ncard_extremePoints (h : IsTruncatedTetrahedron v P) :
    (P.extremePoints ℝ).ncard = 12 ∧
      ∀ c, ({x | x ∈ P ∧ v.coord c x = 0}.extremePoints ℝ).ncard = 6 := by
  obtain ⟨cut, hP, rfl⟩ := exists_isCut h
  refine ⟨?_, fun c => ?_⟩
  · rw [hP.ncard_eq_card (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 ≠ p.2) (by simp)
      (fun x => by rw [hP.mem_extremePoints_iff]; simp)]
    decide
  · rw [hP.ncard_eq_card (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 ≠ p.2 ∧ c ≠ p.1 ∧ c ≠ p.2)
      (by simp +contextual) (fun x => ?_)]
    · clear hP; revert c; decide
    · rw [(isExtreme_of_nonneg (S := solid v cut) (v.coord c) fun x hx =>
        (mem_solid_iff.1 hx).1 c).extremePoints_eq, mem_inter_iff, hP.mem_extremePoints_iff]
      constructor
      · rintro ⟨hx, a, b, hab, rfl⟩
        refine ⟨(a, b), ?_, rfl⟩
        have h1 := hP.coord_corner_pos hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hab, by rintro rfl; exact h1.1.ne' hx.2, by rintro rfl; exact h1.2.ne' hx.2⟩
      · rintro ⟨⟨a, b⟩, hab, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
        exact ⟨⟨hP.corner_mem_solid hab.1, ((hP.eq_corner_iff hab.1).1 rfl).1 c hab.2.1 hab.2.2⟩,
          a, b, hab.1, rfl⟩

/-- Property. The surface of a truncated tetrahedron consists of the four hexagons that are left of
the faces of the tetrahedron and of four triangles `T a`, one in the place of each vertex `a`: the
corners of `T a` are points `p a b` between the ends of the three edges at `a`. -/
theorem exists_frontier_eq (h : IsTruncatedTetrahedron v P) :
    ∃ (T : Fin 4 → Set (EuclideanSpace ℝ (Fin 3))) (p : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 3)),
      frontier P = (⋃ a, {x | x ∈ P ∧ v.coord a x = 0}) ∪ ⋃ a, T a ∧
      (∀ a, T a = convexHull ℝ (p a '' {b | b ≠ a})) ∧
      (∀ a b, b ≠ a → p a b ∈ openSegment ℝ (v a) (v b)) ∧
      ∀ a b, a ≠ b → Disjoint (T a) (T b) := by
  obtain ⟨cut, hP, rfl⟩ := exists_isCut h
  refine ⟨fun a => {x | x ∈ solid v cut ∧ cut a x = 0}, corner v cut, hP.frontier_solid,
    fun a => ?_, fun a b hab => ?_, fun a b hab => ?_⟩
  · beta_reduce
    rw [hP.triangle_eq_convexHull]
    congr 1
    ext x
    simp only [mem_ofPred_eq, mem_image, ne_comm, eq_comm]
  · exact hP.corner_mem_openSegment hab.symm
  · rw [Set.disjoint_left]
    rintro x ⟨hx, hxa⟩ ⟨-, hxb⟩
    exact (hP.2 a b hab x hx.1 hxa.le).ne' hxb

/-- Every tetrahedron can be truncated, and the corners cut off can be as small as one likes. -/
theorem exists_isTruncatedTetrahedron (v : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P, IsTruncatedTetrahedron v P ∧
      ∀ x ∈ convexHull ℝ (range v), x ∉ P → ∃ a, dist x (v a) < ε := by
  obtain ⟨D, hD, hdist⟩ : ∃ D : ℝ, 0 < D ∧ ∀ a b, ‖v b - v a‖ ≤ D := by
    obtain ⟨D, hD⟩ := (finite_range fun p : Fin 4 × Fin 4 => ‖v p.2 - v p.1‖).bddAbove
    exact ⟨max D 1, by positivity, fun a b => (hD ⟨(a, b), rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨δ, hδ, hδ1, hδD⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ δ * D ≤ ε :=
    ⟨min (1 / 3) (ε / D), by positivity, (min_le_left _ _).trans_lt (by norm_num), by
      calc min (1 / 3) (ε / D) * D ≤ ε / D * D := by gcongr; exact min_le_right _ _
        _ = ε := div_mul_cancel₀ _ hD.ne'⟩
  have hP : IsCut v (planeThrough v fun _ _ => δ) :=
    isCut_planeThrough fun _ _ _ => ⟨hδ, by linarith⟩
  refine ⟨solid v (planeThrough v fun _ _ => δ), ⟨_, hP.1, hP.2, rfl⟩, fun x hx hxP => ?_⟩
  have hx' := hx
  rw [v.convexHull_eq_nonneg_coord] at hx'
  obtain ⟨a, ha⟩ : ∃ a, planeThrough v (fun _ _ => δ) a x < 0 := by
    by_contra hall
    push Not at hall
    exact hxP ⟨hx, hall⟩
  refine ⟨a, ?_⟩
  have hsum := v.sum_coord_apply_eq_one x
  have hself := v.linear_combination_coord_eq_self x
  rw [affine_apply_eq_sum v, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at ha
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hsum
  have hne : ∀ b ∈ Finset.univ.erase a,
      v.coord b x * planeThrough v (fun _ _ => δ) a (v b) = v.coord b x * (δ⁻¹ - 1) := by
    intro b hb
    rw [planeThrough, affineOf_vertex, if_neg (Finset.ne_of_mem_erase hb)]
  rw [Finset.sum_congr rfl hne, ← Finset.sum_mul, planeThrough, affineOf_vertex, if_pos rfl] at ha
  have hr : ∑ b ∈ Finset.univ.erase a, v.coord b x < δ := by
    have h1 : (∑ b ∈ Finset.univ.erase a, v.coord b x) * δ⁻¹ < 1 := by linarith
    rwa [← div_eq_mul_inv, div_lt_one hδ] at h1
  have hx_sub : x - v a = ∑ b ∈ Finset.univ.erase a, v.coord b x • (v b - v a) := by
    have h1 : ∑ b, v.coord b x • (v b - v a) = x - v a := by
      simp only [smul_sub, Finset.sum_sub_distrib, hself, ← Finset.sum_smul,
        v.sum_coord_apply_eq_one x, one_smul]
    rw [← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), sub_self, smul_zero, zero_add]
  calc dist x (v a) = ‖∑ b ∈ Finset.univ.erase a, v.coord b x • (v b - v a)‖ := by
        rw [dist_eq_norm, hx_sub]
    _ ≤ ∑ b ∈ Finset.univ.erase a, v.coord b x * D := norm_sum_le_of_le _ fun b _ => by
        rw [norm_smul, Real.norm_of_nonneg (hx' b)]
        exact mul_le_mul_of_nonneg_left (hdist a b) (hx' b)
    _ = (∑ b ∈ Finset.univ.erase a, v.coord b x) * D := (Finset.sum_mul _ _ _).symm
    _ < δ * D := mul_lt_mul_of_pos_right hr hD
    _ ≤ ε := hδD

/-- Non-example. A tetrahedron with its corners is not a truncated tetrahedron. -/
theorem not_isTruncatedTetrahedron_convexHull
    (v : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsTruncatedTetrahedron v (convexHull ℝ (range v)) := by
  rintro ⟨cut, h1, -, h3⟩
  have h : v 0 ∈ convexHull ℝ (range v) := subset_convexHull _ _ (mem_range_self 0)
  rw [h3] at h
  exact absurd (h1 0) (not_lt.2 (h.2 0))

/-- Non-example. If the tetrahedron is cut at the midpoints of its edges, an octahedron is left, and
no truncated tetrahedron. -/
theorem not_isTruncatedTetrahedron_octahedron
    (v : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsTruncatedTetrahedron v
      {x | x ∈ convexHull ℝ (range v) ∧ ∀ a, v.coord a x ≤ 1 / 2} := by
  intro h
  obtain ⟨cut, hP, h⟩ := exists_isCut h
  -- the two corners on an edge would both be its midpoint
  have key : ∀ a b, a ≠ b → ∀ c, v.coord c (corner v cut a b) =
      if c = a ∨ c = b then 1 / 2 else 0 := by
    intro a b hab c
    have h1 := hP.corner_mem_solid hab
    rw [← h] at h1
    have h2 := ((hP.eq_corner_iff hab).1 rfl).1
    have h3 := v.sum_coord_apply_eq_one (corner v cut a b)
    rw [Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) hab
      fun c _ hc => h2 c hc.1 hc.2] at h3
    have h4 := h1.2 a
    have h5 := h1.2 b
    split_ifs with h6
    · rcases h6 with rfl | rfl <;> linarith
    · rw [not_or] at h6
      exact h2 c h6.1 h6.2
  refine absurd (hP.corner_injective (a := 0) (b := 1) (a' := 1) (b' := 0) (by decide) (by decide)
    (v.ext_elem fun c => ?_)).1 (by decide)
  rw [key 0 1 (by decide), key 1 0 (by decide)]
  simp only [or_comm]

/-- The vertices of a regular tetrahedron. -/
noncomputable def regularVertex : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[3, 3, 3], !₂[3, -3, -3], !₂[-3, 3, -3], !₂[-3, -3, 3]]

/-- The four points are not in one plane. -/
theorem affineIndependent_regularVertex : AffineIndependent ℝ regularVertex := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw h
  rw [Finset.univ.weightedVSub_eq_linear_combination hw] at h
  have h0 := congrArg (fun x : E3 => x 0) h
  have h1 := congrArg (fun x : E3 => x 1) h
  have h2 := congrArg (fun x : E3 => x 2) h
  simp [Fin.sum_univ_four, regularVertex] at h0 h1 h2 hw
  intro i
  fin_cases i <;> simp <;> linarith

/-- A regular tetrahedron. -/
noncomputable def regularTetrahedron : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)) where
  toFun := regularVertex
  ind' := affineIndependent_regularVertex
  tot' := affineIndependent_regularVertex.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)

/-- The point at a third of an edge of the regular tetrahedron. -/
theorem lineMap_regularTetrahedron (a b : Fin 4) :
    AffineMap.lineMap (regularTetrahedron a) (regularTetrahedron b) (1 / 3 : ℝ) =
      (1 / 3 : ℝ) • ((2 : ℝ) • regularVertex a + regularVertex b) := by
  rw [AffineMap.lineMap_apply_module]
  change (1 - 1 / 3 : ℝ) • regularVertex a + (1 / 3 : ℝ) • regularVertex b = _
  module

/-- The twelve points at a third of an edge of the regular tetrahedron. -/
theorem exists_eq_third {p q r : ℝ} (h : 0 < p * q * r)
    (h' : |p| = 3 ∧ |q| = 1 ∧ |r| = 1 ∨ |p| = 1 ∧ |q| = 3 ∧ |r| = 1 ∨ |p| = 1 ∧ |q| = 1 ∧ |r| = 3) :
    ∃ a b, a ≠ b ∧
      (!₂[p, q, r] : E3) = (1 / 3 : ℝ) • ((2 : ℝ) • regularVertex a + regularVertex b) := by
  have key : ∀ a b : Fin 4, a ≠ b → 3 * p = 2 * regularVertex a 0 + regularVertex b 0 →
      3 * q = 2 * regularVertex a 1 + regularVertex b 1 →
      3 * r = 2 * regularVertex a 2 + regularVertex b 2 → ∃ a b, a ≠ b ∧
        (!₂[p, q, r] : E3) = (1 / 3 : ℝ) • ((2 : ℝ) • regularVertex a + regularVertex b) := by
    intro a b hab h0 h1 h2
    refine ⟨a, b, hab, ?_⟩
    ext k
    fin_cases k <;> simp <;> linarith
  simp only [abs_eq (zero_le_three (α := ℝ)), abs_eq (zero_le_one (α := ℝ))] at h'
  simp only [regularVertex] at key
  rcases h' with ⟨hp | hp, hq | hq, hr | hr⟩ | ⟨hp | hp, hq | hq, hr | hr⟩ |
    ⟨hp | hp, hq | hq, hr | hr⟩ <;> subst hp hq hr <;> first | (norm_num at h; done) | skip
  · exact key 0 1 (by decide) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  · exact key 1 0 (by decide) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  · exact key 2 3 (by decide) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  · exact key 3 2 (by decide) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  · exact key 0 2 (by decide) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  · exact key 1 3 (by decide) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  · exact key 2 0 (by decide) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  · exact key 3 1 (by decide) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  · exact key 0 3 (by decide) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  · exact key 1 2 (by decide) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  · exact key 2 1 (by decide) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  · exact key 3 0 (by decide) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)

/-- Example. The Archimedean truncated tetrahedron: the convex hull of the twelve points whose
coordinates are `±1`, `±1`, `±3` in any order, with an even number of minus signs.  All its edges
have the same length; the corners of a regular tetrahedron are cut off at a third of its edges. -/
theorem isTruncatedTetrahedron_archimedean :
    IsTruncatedTetrahedron regularTetrahedron
      (convexHull ℝ {x | 0 < x 0 * x 1 * x 2 ∧ ∃ i, |x i| = 3 ∧ ∀ j ≠ i, |x j| = 1}) := by
  rw [isTruncatedTetrahedron_iff]
  refine ⟨fun _ _ => 1 / 3, fun _ _ _ => by norm_num, ?_⟩
  congr 1
  ext x
  simp only [lineMap_regularTetrahedron, mem_ofPred_eq]
  constructor
  · rintro ⟨h, i, hi, hj⟩
    have hx : x = !₂[x 0, x 1, x 2] := by ext k; fin_cases k <;> rfl
    rw [hx]
    refine exists_eq_third h ?_
    fin_cases i
    · exact .inl ⟨hi, hj 1 (by decide), hj 2 (by decide)⟩
    · exact .inr (.inl ⟨hj 0 (by decide), hi, hj 2 (by decide)⟩)
    · exact .inr (.inr ⟨hj 0 (by decide), hj 1 (by decide), hi⟩)
  · rintro ⟨a, b, hab, rfl⟩
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl hab
      | refine ⟨by simp [regularVertex]; norm_num, ?_⟩
    all_goals
      simp only [Fin.exists_fin_succ, Fin.forall_fin_succ]
      simp [regularVertex]
      norm_num

/-! ### Ideal triangulations -/

section IdealTriangulation

variable {M : Type*} [TopologicalSpace M]

/-- Property. A manifold with an ideal triangulation is compact. -/
theorem compactSpace (S : IdealTriangulation M) : CompactSpace M := by
  have := S.finite_tet
  have (t : S.Tet) : CompactSpace (S.piece t) :=
    isCompact_iff_compactSpace.1
      (isCompact_of_isTruncatedTetrahedron (S.isTruncatedTetrahedron t)).2.1
  exact Function.Surjective.compactSpace S.isQuotientMap_proj.continuous
    S.isQuotientMap_proj.surjective

/-- Property. Every tetrahedron has four hexagonal faces, and they are glued in pairs. -/
theorem two_mul_card_pair (S : IdealTriangulation M) :
    2 * Nat.card S.Pair = 4 * Nat.card S.Tet := by
  have := S.finite_tet
  have : Finite (S.Pair ⊕ S.Pair) := Finite.of_injective _ S.bijective_face.1
  have : Finite S.Pair := Finite.of_injective (Sum.inl : S.Pair → S.Pair ⊕ S.Pair) Sum.inl_injective
  have h := Nat.card_eq_of_bijective _ S.bijective_face
  rw [Nat.card_sum, Nat.card_prod, Nat.card_fin] at h
  omega

/-- Property. The manifold is the quotient space of the disjoint union of the truncated tetrahedra
by the gluings of their hexagonal faces. -/
theorem exists_homeomorph_quot (S : IdealTriangulation M) :
    ∃ e : Quot (Glued S.glue) ≃ₜ M, ∀ x, e (Quot.mk _ x) = S.proj x := by
  let g : Quot (Glued S.glue) → M :=
    Quot.lift S.proj fun x y h => (S.proj_eq_proj_iff x y).2 (.rel _ _ h)
  have hinj : Function.Injective g := by
    rintro ⟨x⟩ ⟨y⟩ h
    exact Quot.eqvGen_sound ((S.proj_eq_proj_iff x y).1 h)
  have hq : IsQuotientMap g := IsQuotientMap.of_comp (f := Quot.mk _) continuous_quot_mk
    (continuous_quot_lift _ S.isQuotientMap_proj.continuous) S.isQuotientMap_proj
  exact ⟨(Equiv.ofBijective g ⟨hinj, hq.surjective⟩).toHomeomorph fun _ => hq.isOpen_preimage,
    fun _ => rfl⟩

/-- Property. The affine homeomorphism of two hexagonal faces is given by a bijection `σ` of the
vertices of the two tetrahedra: it takes the point with the barycentric coordinates `x b` to the
point with these coordinates at the vertices `σ b`. -/
theorem exists_perm_coord (S : IdealTriangulation M) (i : S.Pair) :
    ∃ σ : Equiv.Perm (Fin 4), σ (S.first i).2 = (S.second i).2 ∧ ∀ x b,
      (S.vertex (S.second i).1).coord (σ b) (S.glue i x) = (S.vertex (S.first i).1).coord b x :=
  exists_perm_coord_glue S i

/-- Property. A point of a truncated tetrahedron that lies on none of its hexagonal faces is glued
to no other point. -/
theorem eq_of_proj_eq (S : IdealTriangulation M) {t : S.Tet} {x : S.piece t}
    (hx : ∀ a, (S.vertex t).coord a x ≠ 0) {y : Σ t, S.piece t} (h : S.proj y = S.proj ⟨t, x⟩) :
    y = ⟨t, x⟩ := by
  have key : ∀ y z, Relation.EqvGen (Glued S.glue) y z → (y = ⟨t, x⟩ ↔ z = ⟨t, x⟩) := by
    intro y z hyz
    induction hyz with
    | rel y z h =>
      obtain ⟨i, u, rfl, rfl⟩ := h
      constructor <;> intro h <;> cases h
      · exact absurd u.2.2 (hx _)
      · exact absurd (S.glue i u).2.2 (hx _)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (key _ _ ((S.proj_eq_proj_iff _ _).1 h)).2 rfl

/-- The edges of an ideal triangulation: the images in the manifold of the edges of the tetrahedra.
The sides of the triangles at the corners do not count. -/
def edges (S : IdealTriangulation M) : Set (Set M) :=
  {E | ∃ t b c, b ≠ c ∧ E = {p | ∃ y : S.piece t,
    (∀ a, a ≠ b → a ≠ c → (S.vertex t).coord a y = 0) ∧ S.proj ⟨t, y⟩ = p}}

/-- If the edges of the tetrahedra have the same images in `M`, there are as many edges. -/
theorem ncard_edges (S : IdealTriangulation M) {T : GluedTetrahedra M} (e : T.Tet ≃ S.Tet)
    (h : ∀ t p b c, (∃ z, HasCoordinates T t z p ∧ ∀ a, a ≠ b → a ≠ c → z a = 0) ↔
      ∃ y : S.piece (e t), (∀ a, a ≠ b → a ≠ c → (S.vertex (e t)).coord a y = 0) ∧
        S.proj ⟨e t, y⟩ = p) :
    (edges S).ncard = Nat.card T.Edge := by
  have key : ∀ (t : T.Tet) (s : TetEdge) (b c : Fin 4), s.1 = {b, c} →
      edgeImage T (t, s) = {p | ∃ y : S.piece (e t),
        (∀ a, a ≠ b → a ≠ c → (S.vertex (e t)).coord a y = 0) ∧ S.proj ⟨e t, y⟩ = p} := by
    intro t s b c hs
    ext p
    refine Iff.trans ?_ (h t p b c)
    simp [edgeImage, hs]
  rw [← ncard_range_edgeImage]
  congr 1
  ext E
  constructor
  · rintro ⟨t, b, c, hbc, rfl⟩
    obtain ⟨t, rfl⟩ := e.surjective t
    exact ⟨(t, ⟨{b, c}, Finset.card_pair hbc⟩), key t _ b c rfl⟩
  · rintro ⟨⟨t, s⟩, rfl⟩
    obtain ⟨b, c, hbc, hs⟩ := Finset.card_eq_two.1 s.2
    exact ⟨e t, b, c, hbc, key t s b c hs⟩

/-- Examples. A triangulation by glued tetrahedra that is ideal gives an ideal triangulation with as
many tetrahedra and edges. -/
theorem exists_of_isIdeal (T : GluedTetrahedra M) (h : T.IsIdeal) :
    ∃ S : IdealTriangulation M, Nat.card S.Tet = Nat.card T.Tet ∧
      (edges S).ncard = Nat.card T.Edge := by
  obtain ⟨S, e, he⟩ := exists_idealTriangulation h.1
    (isTopologicalManifold_of_forall_not_eqvGen T h.1 fun t b c hbc h' => h.2 ⟨t, b, c, hbc, h'⟩)
    fun hM => by
      obtain ⟨⟨t, -⟩, -⟩ := (T.homeo.surjective.comp Quot.mk_surjective) hM.some
      have : Nonempty T.Tet := ⟨t⟩
      exact nonempty_boundary T h.1
  refine ⟨S, (Nat.card_congr e).symm, ncard_edges S e fun t p b c => ⟨?_, ?_⟩⟩
  · rintro ⟨z, hz, h0⟩
    obtain ⟨y, hy, hp⟩ := (he t z p).1 hz
    exact ⟨y, fun a hb hc => (hy a).trans (h0 a hb hc), hp⟩
  · rintro ⟨y, hy, hp⟩
    exact ⟨fun a => (S.vertex (e t)).coord a y, (he t _ p).2 ⟨y, fun _ => rfl, hp⟩, hy⟩

/-- Examples. The complement of the figure-eight knot has an ideal triangulation with two tetrahedra
and two edges, and so have its sister and the complement of the unknot; the manifold of least volume
with geodesic boundary of genus two has one with two tetrahedra and one edge, and the Gieseking
manifold has one with a single tetrahedron and a single edge. -/
theorem exists_examples :
    (∃ S : IdealTriangulation (GluedSpace figureEight.side figureEight.perm figureEight.ideal),
      Nat.card S.Tet = 2 ∧ (edges S).ncard = 2) ∧
    (∃ S : IdealTriangulation
        (GluedSpace figureEightSister.side figureEightSister.perm figureEightSister.ideal),
      Nat.card S.Tet = 2 ∧ (edges S).ncard = 2) ∧
    (∃ S : IdealTriangulation
        (GluedSpace unknotComplement.side unknotComplement.perm unknotComplement.ideal),
      Nat.card S.Tet = 2 ∧ (edges S).ncard = 2) ∧
    (∃ S : IdealTriangulation (GluedSpace oneEdge.side oneEdge.perm oneEdge.ideal),
      Nat.card S.Tet = 2 ∧ (edges S).ncard = 1) ∧
    ∃ S : IdealTriangulation (GluedSpace gieseking.side gieseking.perm gieseking.ideal),
      Nat.card S.Tet = 1 ∧ (edges S).ncard = 1 := by
  obtain ⟨S₁, h₁, h₁'⟩ := exists_of_isIdeal figureEight isIdeal_figureEight.1
  obtain ⟨S₂, h₂, h₂'⟩ := exists_of_isIdeal figureEightSister isIdeal_figureEightSister.1
  obtain ⟨S₃, h₃, h₃'⟩ := exists_of_isIdeal unknotComplement isIdeal_unknotComplement.1
  obtain ⟨S₄, h₄, h₄'⟩ := exists_of_isIdeal oneEdge isIdeal_oneEdge.1
  obtain ⟨S₅, h₅, h₅'⟩ := exists_of_isIdeal gieseking isIdeal_gieseking.1
  exact ⟨⟨S₁, h₁.trans (by simp), h₁'.trans isIdeal_figureEight.2⟩,
    ⟨S₂, h₂.trans (by simp), h₂'.trans isIdeal_figureEightSister.2.1⟩,
    ⟨S₃, h₃.trans (by simp), h₃'.trans isIdeal_unknotComplement.2.1⟩,
    ⟨S₄, h₄.trans (by simp), h₄'.trans isIdeal_oneEdge.2.2.1⟩,
    S₅, h₅.trans (by simp), h₅'.trans card_edge_gieseking⟩

/-- Example. Remove from the unit sphere of `ℝ⁴` eight open balls of the same size around the points
`± e i`.  What is left has an ideal triangulation by its sixteen octants. -/
theorem exists_sphere_diff_balls :
    ∃ S : IdealTriangulation {y : EuclideanSpace ℝ (Fin 4) // ‖y‖ = 1 ∧ ∀ i, y i ^ 2 ≤ 2 / 3},
      Nat.card S.Tet = 16 ∧ (edges S).ncard = 24 := by
  obtain ⟨T, hT, h, -, h'⟩ := exists_gluedTetrahedra_octants
  obtain ⟨S, hS, hS'⟩ := exists_of_isIdeal T hT
  exact ⟨S, hS.trans (by rw [Nat.card_eq_fintype_card, h]), hS'.trans h'⟩

/-- Non-examples. The 3-sphere and Euclidean space have no ideal triangulation, since they have no
boundary, and the half-space has none, since it is not compact. -/
theorem isEmpty_sphere_euclideanSpace_halfSpace :
    IsEmpty (IdealTriangulation (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
      IsEmpty (IdealTriangulation (EuclideanSpace ℝ (Fin 3))) ∧
        IsEmpty (IdealTriangulation (EuclideanHalfSpace 3)) := by
  refine ⟨⟨fun S => ?_⟩, ⟨fun S => ?_⟩, ⟨fun S => ?_⟩⟩
  · have h := S.boundary_nonempty (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    rw [TopManifold.boundary_eq_empty_of_forall_exists_chart fun x =>
      ⟨chartAt (EuclideanSpace ℝ (Fin 3)) x, mem_chart_source _ _⟩] at h
    exact not_nonempty_empty h
  · exact not_nonempty_empty
      (TopManifold.boundary_euclideanSpace (n := 3) ▸ S.boundary_nonempty ⟨0⟩)
  · have := compactSpace S
    have hc : Continuous fun x : EuclideanHalfSpace 3 => x.1 0 := by fun_prop
    obtain ⟨C, hC⟩ := (isCompact_range hc).bddAbove
    have := hC ⟨⟨EuclideanSpace.single 0 (|C| + 1), by simp; positivity⟩, rfl⟩
    simp only [PiLp.single_apply, if_true] at this
    linarith [le_abs_self C]

/-- If tetrahedra with all vertices cut off are glued to a space in which every point has a chart
with values in the half-space, then no edge is glued to itself with its ends exchanged. -/
theorem not_hasReversedEdge (T : GluedTetrahedra M) (hI : ∀ t a, T.ideal t a)
    (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), p ∈ Φ.source) :
    ¬ T.HasReversedEdge := by
  rintro ⟨t, b, c, hbc, h⟩
  let x : Fin 4 → ℝ := fun a => if a = b ∨ a = c then 1 / 2 else 0
  have hx : x ∈ TuraevViro.truncatedTetrahedron (T.ideal t) := by
    refine ⟨⟨fun a => ?_, ?_⟩, fun a _ => ?_⟩
    · dsimp only [x]
      split_ifs <;> norm_num
    · rw [Fintype.sum_eq_add b c hbc fun a ha => if_neg (not_or.2 ha)]
      simp only [true_or, or_true, if_true]
      norm_num
    · dsimp only [x]
      split_ifs <;> norm_num
  obtain ⟨f, -, hf, ho, h⟩ := exists_antipodal_map_of_eqvGen T hI hbc h ⟨x, hx⟩ (by simp [x])
    (by simp [x])
  obtain ⟨V, -, hV, _, e, he⟩ := exists_isOpen_homeomorph_openCone
    Surface.ProjectivePlaneSanity.isProjectivePlane_model (by norm_num) hf ho h Filter.univ_mem
  obtain ⟨Φ, hΦ⟩ := hM (f 0)
  exact notMem_source_of_homeomorph_openCone
    Surface.ProjectivePlaneSanity.isProjectivePlane_model hV e he (by norm_num) Φ hΦ

/-- Non-examples. If tetrahedra with all vertices cut off are glued so that an edge is glued to
itself with its ends exchanged, then the space has no ideal triangulation at all: it is not a
manifold. -/
theorem isEmpty_of_hasReversedEdge (T : GluedTetrahedra M) (hI : ∀ t a, T.ideal t a)
    (h : T.HasReversedEdge) : IsEmpty (IdealTriangulation M) :=
  ⟨fun S => not_hasReversedEdge T hI S.isManifold.exists_halfSpace_chart h⟩

/-- Property. Every ideal triangulation by truncated Euclidean tetrahedra comes from a triangulation
by glued tetrahedra that is ideal: there is one with as many tetrahedra and edges. -/
theorem exists_isIdeal (S : IdealTriangulation M) :
    ∃ T : GluedTetrahedra M, T.IsIdeal ∧ Nat.card T.Tet = Nat.card S.Tet ∧
      Nat.card T.Edge = (edges S).ncard := by
  choose cut hcut hP using fun t => exists_isCut (S.isTruncatedTetrahedron t)
  obtain ⟨T, e, φ, hI, hφ⟩ := exists_gluedTetrahedra S hcut hP
  refine ⟨T, ⟨hI, fun h => (isEmpty_of_hasReversedEdge T hI h).false S⟩, (Nat.card_congr e).symm,
    (ncard_edges S e.symm fun t p b c => ?_).symm⟩
  obtain ⟨t, rfl⟩ := e.surjective t
  rw [e.symm_apply_apply]
  constructor
  · rintro ⟨z, ⟨hz, rfl⟩, h0⟩
    obtain ⟨y, hy⟩ := (φ t).surjective ⟨z, hz⟩
    exact ⟨y, fun a hb hc => ((hφ t y).2 a).1.1 (by rw [hy]; exact h0 a hb hc),
      by rw [← (hφ t y).1, hy]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨φ t y, ⟨(φ t y).2, (hφ t y).1⟩, fun a hb hc => ((hφ t y).2 a).1.2 (hy a hb hc)⟩

/-- Property. In a 3-manifold these ideal triangulations are the partially ideal triangulations of
the library that truncate every vertex: the one exists with `n` tetrahedra exactly when the other
does. -/
theorem exists_card_tet_eq_iff [ChartedSpace (EuclideanHalfSpace 3) M] (n : ℕ) :
    (∃ S : IdealTriangulation M, Nat.card S.Tet = n) ↔
      ∃ P : PartiallyIdealTriangulation M, (∀ t a, P.gluing.truncated t a) ∧
        Nat.card P.gluing.ι = n := by
  constructor
  · rintro ⟨S, rfl⟩
    obtain ⟨T, hT, hc, -⟩ := exists_isIdeal S
    obtain ⟨P, hP, h⟩ := exists_partiallyIdealTriangulation hT
    exact ⟨P, hP, h.trans hc⟩
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨T, hI, h⟩ := exists_gluedTetrahedra_of_truncated P.gluing P.homeo
    obtain ⟨S, hS, -⟩ := exists_of_isIdeal T ⟨hI hP, not_hasReversedEdge T (hI hP) fun p =>
      ⟨chartAt (EuclideanHalfSpace 3) p, mem_chart_source _ p⟩⟩
    exact ⟨S, hS.trans h⟩

/-- Property. An ideal triangulation of a 3-manifold gives one of its interior in the sense of
Thurston, with as many tetrahedra: the interior is glued from whole tetrahedra without their
vertices. -/
theorem exists_idealTetrahedralDecomposition [ChartedSpace (EuclideanHalfSpace 3) M]
    (S : IdealTriangulation M) :
    ∃ (U : TopologicalSpace.Opens M) (D : IdealTetrahedralDecomposition U),
      (U : Set M) = (TopManifold.boundary 3 M)ᶜ ∧ D.n = Nat.card S.Tet := by
  obtain ⟨P, hP, hc⟩ := (exists_card_tet_eq_iff _).1 ⟨S, rfl⟩
  have := P.gluing.finite
  let g := P.gluing.toTetrahedralGluing
  obtain ⟨h, hv, -⟩ := FurtherTheory.exists_isotopy_complementMap P hP
  let e : ↥(g.idealVerticesᶜ) ≃ₜ ↥((𝓡∂ 3).boundary M)ᶜ :=
    (g.complementHomeo h hv).trans (Homeomorph.setCongr (by rw [(𝓡∂ 3).compl_boundary]))
  obtain ⟨φ, hφ⟩ := (g.isIso_reindex (Finite.equivFin _)).exists_homeomorph
  have hb : IsOpen ((𝓡∂ 3).boundary M)ᶜ := by
    rw [← BoundaryCollapse.preimage_conePoints]
    exact BoundaryCollapse.isOpen_compl_conePoints.preimage continuous_quot_mk
  have hφ' : ((g.reindex (Finite.equivFin _)).idealVertices)ᶜ = φ.symm ⁻¹' g.idealVerticesᶜ := by
    rw [preimage_compl, φ.preimage_symm]
    exact congrArg compl hφ.symm
  exact ⟨⟨_, hb⟩, ⟨_, _, (φ.symm.sets hφ').trans e⟩,
    congrArg compl TopManifold.boundary_eq_modelBoundary.symm, hc⟩

/-- Property. The triangles in the place of the vertices make up the boundary of the manifold.  Here
`T t a` is the triangle that replaces the vertex `a` of the tetrahedron `t`: its corners are points
between the ends of the three edges at `a`. -/
theorem exists_boundary_eq (S : IdealTriangulation M) :
    ∃ (T : S.Tet → Fin 4 → Set (EuclideanSpace ℝ (Fin 3)))
      (p : S.Tet → Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 3)),
      (∀ t, frontier (S.piece t) = (⋃ a, hexagon S.vertex S.piece (t, a)) ∪ ⋃ a, T t a) ∧
      (∀ t a, T t a = convexHull ℝ (p t a '' {b | b ≠ a})) ∧
      (∀ t a b, b ≠ a → p t a b ∈ openSegment ℝ (S.vertex t a) (S.vertex t b)) ∧
      TopManifold.boundary 3 M = {q | ∃ t a, ∃ x : S.piece t, ↑x ∈ T t a ∧ S.proj ⟨t, x⟩ = q} := by
  choose cut hcut hP using fun t => exists_isCut (S.isTruncatedTetrahedron t)
  obtain ⟨T, e, φ, hI, hφ⟩ := exists_gluedTetrahedra S hcut hP
  refine ⟨fun t a => {x | x ∈ S.piece t ∧ cut t a x = 0}, fun t => corner (S.vertex t) (cut t),
    fun t => ?_, fun t a => ?_, fun t a b hab => (hcut t).corner_mem_openSegment hab.symm, ?_⟩
  · unfold hexagon
    simp only [hP]
    exact (hcut t).frontier_solid
  · simp only [hP]
    rw [(hcut t).triangle_eq_convexHull]
    congr 1
    ext x
    simp only [mem_ofPred_eq, mem_image, ne_comm, eq_comm]
  · ext q
    obtain ⟨⟨t, x⟩, rfl⟩ := S.isQuotientMap_proj.surjective q
    have key : ∀ t x, S.proj ⟨t, x⟩ ∈ TopManifold.boundary 3 M ↔ ∃ a, cut t a x = 0 := fun t x => by
      rw [← (hφ t x).1, mem_boundary_iff_of_forall_not_eqvGen T hI fun t b c hbc h =>
        (isEmpty_of_hasReversedEdge T hI ⟨t, b, c, hbc, h⟩).false S]
      exact exists_congr fun a => ((hφ t x).2 a).2
    constructor
    · intro h
      obtain ⟨a, ha⟩ := (key t x).1 h
      exact ⟨t, a, x, ⟨x.2, ha⟩, rfl⟩
    · rintro ⟨t', a, y, hy, h⟩
      exact h ▸ (key t' y).2 ⟨a, hy.2⟩

end IdealTriangulation

end ComparisonTheorems.IdealTriangulation.EuclideanSanity
