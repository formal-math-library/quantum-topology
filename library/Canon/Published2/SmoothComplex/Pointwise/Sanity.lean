/-
Tests for nondegeneracy at a point.
-/
import Canon.Published2.SmoothComplex.Basic.Sanity
import Canon.Published2.SmoothComplex.Pointwise

/-!
# Tests for nondegenerate points

* Link: a map is nondegenerate exactly when it is nondegenerate at every point.
* Only the values near the point matter.
* Examples on the line, with the integers as vertices: the square is degenerate at the origin only;
  a kink at a vertex is allowed, a kink inside an edge is not, and it matters at this point only.
-/

namespace Published2.SmoothComplex.PointwiseSanity

open Set Filter Topology Geometry
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [NormedAddCommGroup G]
  [NormedSpace ℝ G] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ G H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {r : WithTop ℕ∞} [IsManifold I r M]
  {K : SimplicialComplex ℝ E} {f g : E → M}

/-- Link. A map is nondegenerate exactly when it is nondegenerate at every point. -/
theorem isNondegenerate_iff :
    IsNondegenerate I r K f ↔ ∀ x : K.space, IsNondegenerateAt I r K f x := by
  constructor
  · intro h x
    obtain ⟨t, ht, hx⟩ := SimplicialComplex.mem_space_iff.1 x.2
    exact ⟨(h t ht).1, fun s hs hxs =>
      ⟨⟨univ, univ_mem, (h s hs).2.1.mono inter_subset_left⟩, (h s hs).2.2 x.1 hxs⟩⟩
  · intro h s hs
    have hK := K.convexHull_subset_space hs
    obtain ⟨y, hy⟩ := (K.nonempty_of_mem_faces hs).to_set.convexHull (𝕜 := ℝ)
    refine ⟨(h ⟨y, hK hy⟩).1, fun x hx => ?_, fun x hx => ((h ⟨x, hK hx⟩).2 s hs hx).2⟩
    obtain ⟨U, hU, hf⟩ := ((h ⟨x, hK hx⟩).2 s hs hx).1
    exact (hf x ⟨hx, mem_of_mem_nhds hU⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ hU)

/-- Only the values near the point matter. -/
theorem isNondegenerateAt_congr {x : K.space} (hfg : f =ᶠ[𝓝[K.space] x.1] g)
    (h : IsNondegenerateAt I r K f x) : IsNondegenerateAt I r K g x := by
  obtain ⟨V, hVfg, hV, hxV⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hfg)
  refine ⟨h.1, fun s hs hxs => ?_⟩
  obtain ⟨⟨U, hU, hf⟩, hL⟩ := h.2 s hs hxs
  have hK := K.convexHull_subset_space hs
  refine ⟨⟨U ∩ V, inter_mem hU (hV.mem_nhds hxV), ?_⟩, fun L hLg => hL L ?_⟩
  · exact (hf.mono (inter_subset_inter_right _ inter_subset_left)).congr fun y hy =>
      (hVfg y hy.2.2 (hK hy.1)).symm
  · exact hLg.congr_of_eventuallyEq (nhdsWithin_mono _ hK hfg) (hVfg x.1 hxV x.2)

/-- A function on the line that is analytic near a point, with a nonzero derivative there. -/
private theorem isNondegenerateAt_of_deriv {x : SimplicialComplex.intLine.space} {φ : ℝ → ℝ} {c : ℝ}
    {U : Set ℝ} (hU : U ∈ 𝓝 x.1) (hφ : ContDiffOn ℝ ω φ U) (hd : HasDerivAt φ c x.1) (hc : c ≠ 0) :
    IsNondegenerateAt 𝓘(ℝ, ℝ) ω SimplicialComplex.intLine φ x := by
  refine ⟨by simp, fun s hs hxs => ⟨⟨U, hU, (hφ.mono inter_subset_right).contMDiffOn⟩,
    fun L hL v hv hv0 => ?_⟩⟩
  have h := Sanity.eq_of_hasMFDerivWithinAt (convex_convexHull ℝ _) hxs hL
    (hasMFDerivAt_iff_hasFDerivAt.2 hd.hasFDerivAt).hasMFDerivWithinAt
    (vectorSpan_mono ℝ (subset_convexHull ℝ _) hv)
  have h1 : (show ℝ from v) * c = 0 := h.symm.trans hv0
  exact (mul_eq_zero.1 h1).resolve_right hc

/-- The square is degenerate at the origin, and only there. -/
theorem isNondegenerateAt_square_iff (x : SimplicialComplex.intLine.space) :
    IsNondegenerateAt 𝓘(ℝ, ℝ) ω SimplicialComplex.intLine (fun y : ℝ => y ^ 2) x ↔ x.1 ≠ 0 := by
  constructor
  · intro h h0
    have hs := SimplicialComplex.pair_mem_faces_intLine 0
    have h1 := (h.2 _ hs (by rw [SimplicialComplex.convexHull_pair_intLine, h0]; simp)).2
      (0 : ℝ →L[ℝ] ℝ) ?_ 1 ?_ rfl
    · exact one_ne_zero h1
    · have := (hasDerivAt_pow 2 x.1).hasFDerivAt.hasFDerivWithinAt
        (s := convexHull ℝ (({((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ) + 1} : Finset ℝ) : Set ℝ))
      rw [h0] at this ⊢
      simpa using this.hasMFDerivWithinAt
    · simpa using vsub_mem_vectorSpan ℝ (s := (({((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ) + 1} : Finset ℝ) :
        Set ℝ)) (p₁ := 1) (p₂ := 0) (by simp) (by simp)
  · intro hx
    refine isNondegenerateAt_of_deriv univ_mem (by fun_prop) (hasDerivAt_pow 2 x.1) ?_
    simpa using hx

/-- A kink at a vertex is allowed. -/
theorem isNondegenerateAt_abs (x : SimplicialComplex.intLine.space) :
    IsNondegenerateAt 𝓘(ℝ, ℝ) ω SimplicialComplex.intLine (fun y : ℝ => |y|) x :=
  isNondegenerate_iff.1 Sanity.not_isImmersion_abs.1 x

/-- A kink inside an edge is not allowed, but it matters at this point only. -/
theorem isNondegenerateAt_abs_sub_iff (x : SimplicialComplex.intLine.space) :
    IsNondegenerateAt 𝓘(ℝ, ℝ) ω SimplicialComplex.intLine (fun y : ℝ => |y - 1 / 2|) x ↔
      x.1 ≠ 1 / 2 := by
  constructor
  · intro h h0
    have hs := SimplicialComplex.pair_mem_faces_intLine 0
    have hC := SimplicialComplex.convexHull_pair_intLine 0
    obtain ⟨U, hU, hf⟩ := (h.2 _ hs (by rw [hC, h0]; norm_num)).1
    rw [h0] at hU
    rw [hC] at hf
    have h1 := (hf.contDiffOn.contDiffAt (x := 1 / 2) (inter_mem (Icc_mem_nhds (by norm_num)
      (by norm_num)) hU)).differentiableAt (by simp)
    refine not_differentiableAt_abs_zero ?_
    have h2 : DifferentiableAt ℝ (fun y : ℝ => |y + 1 / 2 - 1 / 2|) 0 :=
      DifferentiableAt.comp (g := fun y : ℝ => |y - 1 / 2|) (0 : ℝ) (by simpa using h1)
        (differentiableAt_id.add_const (1 / 2))
    simpa using h2
  · intro hx
    rcases hx.lt_or_gt with hx | hx
    · have hU := Iio_mem_nhds hx
      have heq : EqOn (fun y : ℝ => |y - 1 / 2|) (fun y => 1 / 2 - y) (Iio (1 / 2)) := fun y hy =>
        (abs_of_neg (sub_neg.2 (mem_Iio.1 hy))).trans (neg_sub _ _)
      exact isNondegenerateAt_of_deriv hU (ContDiffOn.congr (by fun_prop) heq)
        (((hasDerivAt_id' x.1).const_sub (1 / 2)).congr_of_eventuallyEq
          (heq.eventuallyEq_of_mem hU)) (by norm_num)
    · have hU := Ioi_mem_nhds hx
      have heq : EqOn (fun y : ℝ => |y - 1 / 2|) (fun y => y - 1 / 2) (Ioi (1 / 2)) := fun y hy =>
        abs_of_pos (sub_pos.2 (mem_Ioi.1 hy))
      exact isNondegenerateAt_of_deriv hU (ContDiffOn.congr (by fun_prop) heq)
        (((hasDerivAt_id' x.1).sub_const (1 / 2)).congr_of_eventuallyEq
          (heq.eventuallyEq_of_mem hU)) one_ne_zero

end Published2.SmoothComplex.PointwiseSanity
