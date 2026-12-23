/-
Tests of gleams.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Gleam
import Canon.Lemmas.FurtherTheory.LineFieldParity.Nonsingular
import Canon.Lemmas.FurtherTheory.RegionGleam.GleamIndependence
import Canon.Lemmas.FurtherTheory.RegionGleam.GleamParity
import Canon.Lemmas.FurtherTheory.RegionGleam.MobiusIndependence
import Canon.Lemmas.Topology.PiecewiseLinear.SkeletonShadow
import Canon.Lemmas.Topology.PiecewiseLinear.GleamIndexUnique
import Canon.Lemmas.Topology.PiecewiseLinear.GleamIntegral
import Canon.Lemmas.Topology.PiecewiseLinear.GleamReverse
import Canon.Lemmas.Topology.PiecewiseLinear.HalfTurnGleam
import Canon.Lemmas.Topology.PiecewiseLinear.HalfTurnTriangle
import Canon.Lemmas.Topology.PiecewiseLinear.TetrahedralSphere
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Tests of gleams

* An inner triangle of the 2-skeleton of the 4-simplex in a hyperplane, a region with three true
  vertices, has a line field with one marked point of index `0`; its gleam is `0` and its boundary
  is no Möbius circle.
* Pairs on the sheet, pairs on one side of it, at a free edge pairs off the polyhedron and, away
  from the boundary, pairs in it or of equal points are no push-offs, and a region off the
  manifold has no line field.
* With two sheets on one side that side is not connected; far points do not matter.
* Möbius circles depend on short pushes over the boundary only, and without singular points their
  number is even.
* For the opposite orientation the gleam changes sign: gleams `-1/2` occur as well as `1/2`.
* The pairs determine the indices: in whatever chart and on whatever circles they are read, no
  other numbers are indices, so neither they nor the gleam depend on choices.
* Lines that turn by half a turn round a point have index `1/2` there.  A triangle whose sides
  carry a Möbius band is a region with gleam `1/2` and one Möbius circle, so `gl - z/2` is `0`.
* **The gleam is no choice**: on every region of a simple polyhedron flat in an oriented 4-manifold
  any two line fields, on whatever cut-open surfaces, have the same gleam; on that triangle it is
  `1/2`.  Nor is the number `z` of Möbius circles, and the gleam is congruent to `z/2` modulo the
  integers.
* An index is the turning of a line: round a singular point the product of the two normal
  coordinates is that of two opposite vectors `±v` of a line whose angle turns by `2 π` times it.
  Conversely, where the pushes are opposite, along a line, the index is the turning of that line.
* A closed region, a sphere in a box, has a nowhere singular line field, no Möbius circle and
  gleam `0`, the Euler number of its trivial normal bundle.
-/

namespace GleamSanity

open Set Topology Filter Geometry Geometry.SimplicialComplex GleamModel OctahedronShadow Orientation
  SkeletonShadow

/-- The example is a simple polyhedron without boundary, the open triangle one of its regions. -/
theorem shadow_example :
    IsClosedPLSimplePolyhedron polyhedron ∧ regionAt polyhedron (sheet centre) = openSheet :=
  ⟨isClosedPLSimplePolyhedron_polyhedron,
    regionAt_polyhedron (mem_image_of_mem _ centre_mem)⟩

/-- At the sides of the triangle either side of its plane is connected. -/
theorem isTwoSided_across {x : Fin 3 → ℝ} (hx : x ∈ (triangle.boundary 2).space) :
    IsTwoSided polyhedron fun p => sheet x + p :=
  eventually_isPreconnected_sides hx

/-- With two sheets below the plane the lower side is not connected. -/
theorem not_isTwoSided_twoBelow : ¬IsTwoSided twoBelow fun p => p := by
  intro h
  obtain ⟨δ, ⟨-, hpre⟩, hδ⟩ := (h.and (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ)).exists
  have hn : ∀ a : ℝ, |a| ≤ δ → ‖(![0, a, -δ, 0] : Fin 4 → ℝ)‖ ≤ δ := fun a ha =>
    (pi_norm_le_iff_of_nonneg hδ.le).2 fun l => by
      fin_cases l <;> simp [hδ.le, abs_of_pos hδ, ha]
  obtain ⟨q, ⟨-, ⟨-, hq⟩, hq2⟩, h0⟩ :=
    hpre.intermediate_value (a := ![0, -δ, -δ, 0]) (b := ![0, 0, -δ, 0])
      (f := fun q : Fin 4 → ℝ => q 1 - q 2 / 2)
      ⟨hn _ (by simp [abs_of_pos hδ]), ⟨by simp, Or.inr (Or.inr ⟨by simpa using hδ, by simp⟩)⟩,
        by simpa using hδ⟩
      ⟨hn 0 (by simp [hδ.le]), ⟨by simp, Or.inr (Or.inl (by simp))⟩, by simpa using hδ⟩
      (by fun_prop) (show (0 : ℝ) ∈ Icc _ _ by constructor <;> simp <;> linarith)
  simp only at h0
  rcases hq with hq | hq | ⟨-, hq⟩ <;> linarith

/-- With two sheets above the plane the upper side is not connected. -/
theorem not_isTwoSided_twoAbove : ¬IsTwoSided twoBelow fun p => -p := by
  intro h
  obtain ⟨δ, ⟨hpre, -⟩, hδ⟩ := (h.and (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ)).exists
  have hn : ∀ a : ℝ, |a| ≤ δ → ‖(![0, a, δ, 0] : Fin 4 → ℝ)‖ ≤ δ := fun a ha =>
    (pi_norm_le_iff_of_nonneg hδ.le).2 fun l => by
      fin_cases l <;> simp [hδ.le, abs_of_pos hδ, ha]
  obtain ⟨q, ⟨-, ⟨-, hq⟩, hq2⟩, h0⟩ :=
    hpre.intermediate_value (a := ![0, 0, δ, 0]) (b := ![0, δ, δ, 0])
      (f := fun q : Fin 4 → ℝ => q 1 - q 2 / 2)
      ⟨hn 0 (by simp [hδ.le]), ⟨by simp, Or.inr (Or.inl (by simp))⟩, by simpa using hδ⟩
      ⟨hn _ (by simp [abs_of_pos hδ]), ⟨by simp, Or.inr (Or.inr ⟨by simpa using hδ, by simp⟩)⟩,
        by simpa using hδ⟩
      (by fun_prop) (show (0 : ℝ) ∈ Icc _ _ by constructor <;> simp <;> linarith)
  simp only [Pi.neg_apply, neg_eq_zero, neg_inj] at hq h0
  rcases hq with hq | hq | ⟨-, hq⟩ <;> linarith

/-- Only the polyhedron near the centre counts: two far points leave the sides connected. -/
theorem isTwoSided_planesAndPoints : IsTwoSided planesAndPoints fun p => p := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 5 by norm_num)] with δ hδ
  have hmem : ∀ q : Fin 4 → ℝ, ‖q‖ ≤ δ → q ∈ planesAndPoints → q 2 ≠ 0 → q 3 = 0 ∧ q 1 = 0 := by
    intro q hq hX h2
    rcases hX with ⟨h3, h⟩ | rfl | rfl
    · exact ⟨h3, h.resolve_left h2⟩
    all_goals
      have := hδ.2
      have := (norm_le_pi_norm _ (1 : Fin 4)).trans hq
      simp at this
      linarith
  refine ⟨isPreconnected_wing (δ := δ) (σ := 1) fun q => ?_,
    isPreconnected_wing (δ := δ) (σ := -1) fun q => ?_⟩
  · simp only [mem_ofPred_eq, one_mul]
    exact ⟨fun ⟨hn, hX, h2⟩ => ⟨hn, hmem q hn hX h2.ne', h2⟩,
      fun ⟨hn, h, h2⟩ => ⟨hn, Or.inl ⟨h.1, Or.inr h.2⟩, h2⟩⟩
  · simp only [mem_ofPred_eq, neg_one_mul, neg_pos]
    exact ⟨fun ⟨hn, hX, h2⟩ => ⟨hn, hmem q hn hX h2.ne, h2⟩,
      fun ⟨hn, h, h2⟩ => ⟨hn, Or.inl ⟨h.1, Or.inr h.2⟩, h2⟩⟩

/-- The pairs towards the other two sheets are push-offs. -/
theorem isPushOffAt_across {W : Set (Fin 4 → ℝ)} (hW : W = box) {x : Fin 3 → ℝ}
    (hx : x ∈ triangle.space) :
    IsPushOffAt W polyhedron triangle.space (triangle.boundary 2).space sheet
      (fun y s => s(push up y s, push down y s)) x := by
  subst hW
  let N := {y | y ∈ triangle.space ∧ ∀ l, |y l - x l| ≤ 1 / 4}
  refine ⟨fun p => sheet x + p, N, 1 / 4,
    fun y s => push up y s - sheet x, fun y s => push down y s - sheet x,
    ⟨isPLEmbeddingOn_translate _, ?_, ?_, add_zero _, fun y hy => hy.1, ?_,
      injOn_sheet.mono fun y hy => hy.1, fun y hy => ⟨sheet y - sheet x, ?_, ?_, by simp⟩, ?_⟩,
    isTwoSided_across, by norm_num, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact sheet_add_mem_box hx hp
  · exact mem_nhdsWithin_of_mem_nhds (image_translate_mem_nhds _)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds x (show (0 : ℝ) < 1 / 4 by norm_num))] with y hy hd
    rw [Metric.mem_closedBall, dist_eq_norm] at hd
    exact ⟨hy, fun l => (norm_le_pi_norm (y - x) l).trans hd⟩
  · simpa using sheet_sub_mem_cube hx hy.1 (t := 0) (by simp)
  · simp [normalCoord, sheet_apply, Complex.ext_iff]
  · rintro q hq hX
    have h3 := (polyhedron_subset_slab hX).1
    simpa [sheet] using h3
  · exact (((continuous_push up).sub continuous_const).prodMk
      ((continuous_push down).sub continuous_const)).continuousOn
  · intro y hy
    have h := push_sub_mem_cube hy.1 hy.2 (s := 0) ⟨le_rfl, by norm_num⟩
    exact ⟨h.1, h.2, by simp [push], by simp [push]⟩
  · intro y hy s hs
    obtain ⟨ha, hb⟩ := push_sub_mem_cube hy.1 hy.2 (s := s) ⟨hs.1.le, hs.2⟩
    refine ⟨ha, hb, by simp, ?_, ?_, fun hB => ?_, fun hB => ?_⟩
    · simp [normalCoord, push_up, sheet_apply, Complex.ext_iff, hs.1.ne']
    · simp [normalCoord, push_down, sheet_apply, Complex.ext_iff, hs.1.ne']
    obtain ⟨-, k, hk⟩ := mem_boundary.1 hB
    have hp := push_mem_polyhedron hy.1 hk (s := s) ⟨hs.1.le, hs.2.trans (by norm_num)⟩
    refine ⟨by simpa using hp.1, by simpa using hp.2, ?_⟩
    simp [push_up, push_down, sheet_apply]
    exact hs.1.ne'
    have hp := push_notMem_polyhedron hy.1 hB (s := s) ⟨hs.1, by linarith [hs.2]⟩
    refine ⟨by simpa using hp.1, by simpa using hp.2, fun e => ?_⟩
    have h2 := congrFun e 2
    simp [push_up, push_down, sheet_apply] at h2
    linarith [hs.1]

/-- The same pairs have index `0` at the centre. -/
theorem hasIndexAt_across (W : SimplicialComplex ℝ (Fin 4 → ℝ)) (hWf : W.faces.Finite)
    (hW : W.space = box) :
    HasIndexAt (euclideanOrientation W) polyhedron triangle.space (triangle.boundary 2).space sheet
      (fun y s => s(push up y s, push down y s)) {centre} centre 0 := by
  have hc := centre_mem.1
  have hbd : (triangle.boundary 2).space ⊆ {y | ∃ k, y k = 0} := fun y hy =>
    exists_eq_zero_of_mem_boundary hy
  refine ⟨fun p => sheet centre + p, {y | y ∈ triangle.space ∧ ∀ k, 0 < y k}, 1 / 8,
    ⟨isPLEmbeddingOn_translate _, ?_, ?_, add_zero _, fun y hy => hy.1, ?_,
      injOn_sheet.mono fun y hy => hy.1, fun y hy => ⟨sheet y - sheet centre, ?_, ?_, by simp⟩, ?_⟩,
    isPositiveCube_translate _ hWf _ ?_, ⟨by norm_num, by norm_num⟩,
    fun y hy => ⟨fun hB => (hbd hB).elim fun k hk => (hy.2 k).ne' hk, Finset.mem_singleton.1⟩,
    ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact hW ▸ sheet_add_mem_box hc hp
  · exact mem_nhdsWithin_of_mem_nhds (image_translate_mem_nhds _)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds centre (show (0 : ℝ) < 1 / 4 by norm_num))] with y hy hd
    rw [Metric.mem_closedBall, dist_eq_norm] at hd
    exact ⟨hy, fun k => by
      have := (abs_le.1 ((norm_le_pi_norm (y - centre) k).trans hd)).1
      simp [centre] at this
      linarith⟩
  · simpa using sheet_sub_mem_cube hc hy.1 (t := 0) (by simp)
  · simp [normalCoord, sheet_apply, Complex.ext_iff]
  · rintro q hq hX
    have h3 := (polyhedron_subset_slab hX).1
    simpa [sheet] using h3
  · rintro _ ⟨p, hp, rfl⟩; exact hW ▸ sheet_add_mem_box hc hp
  · intro q hq
    rw [Metric.mem_closedBall, dist_zero_right] at hq
    have hre := abs_le.1 ((Complex.abs_re_le_norm q).trans hq)
    have him := abs_le.1 ((Complex.abs_im_le_norm q).trans hq)
    refine ⟨![1 / 3 + q.re, 1 / 3 + q.im, 1 / 3 - q.re - q.im],
      ⟨mem_triangle.2 ⟨?_, ?_⟩, fun k => by fin_cases k <;> simp <;> linarith⟩, ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; ring
    · funext l; simp only [sheet_apply, Pi.add_apply]; fin_cases l <;> simp [centre]
  · intro r hr
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with s hs
    let u : ℝ → Fin 3 → ℝ := fun t => ![1 / 3 + r * Real.cos (2 * Real.pi * t),
      1 / 3 + r * Real.sin (2 * Real.pi * t),
      1 / 3 - r * Real.cos (2 * Real.pi * t) - r * Real.sin (2 * Real.pi * t)]
    have hu : Continuous u := by
      refine continuous_pi fun l => ?_
      fin_cases l <;> simp [u] <;> fun_prop
    have hut : ∀ t, u t ∈ triangle.space ∧ ∀ l, |u t l - centre l| ≤ 1 / 4 := fun t => by
      have := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * t))
      have := abs_le.1 (Real.abs_sin_le_one (2 * Real.pi * t))
      obtain ⟨hr0, hr8⟩ := hr
      refine ⟨mem_triangle.2 ⟨fun i => ?_, ?_⟩, fun l => ?_⟩
      · fin_cases i <;> simp [u] <;> nlinarith
      · simp [u, Fin.sum_univ_three]; ring
      · refine abs_le.2 ?_
        fin_cases l <;> simp [u, centre] <;> constructor <;> nlinarith
    have hp : ∀ c, Continuous fun t => push c (u t) s - sheet centre := fun c =>
      ((continuous_push c).comp (hu.prodMk continuous_const)).sub continuous_const
    refine ⟨u, fun t => push up (u t) s - sheet centre,
      fun t => push down (u t) s - sheet centre, fun _ => Real.pi,
      (hp up).continuousOn, (hp down).continuousOn,
      continuousOn_const, by simp, fun t _ => ⟨⟨(hut t).1, fun k => by
        have := (abs_le.1 ((hut t).2 k)).1; simp [centre] at this; linarith⟩, ?_,
        (push_sub_mem_cube (hut t).1 (hut t).2 ⟨hs.1.le, hs.2⟩).1,
        (push_sub_mem_cube (hut t).1 (hut t).2 ⟨hs.1.le, hs.2⟩).2, by simp, ?_, ?_⟩⟩
    · funext l; simp only [sheet_apply, Pi.add_apply]; fin_cases l <;> simp [u, centre]
    · simp [normalCoord, push_up, push_down, sheet_apply, Complex.ext_iff, hs.1.ne']
    · have e : normalCoord (push up (u t) s - sheet centre) *
          normalCoord (push down (u t) s - sheet centre) = -((s ^ 2 : ℝ) : ℂ) := by
        simp [normalCoord, push_up, push_down, sheet_apply, Complex.ext_iff, sq]
      rw [e, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg s), Complex.exp_pi_mul_I,
        mul_neg_one]

/-- The region has a line field with one marked point, no Möbius circle and gleam `0`. -/
theorem exists_lineField (W : SimplicialComplex ℝ (Fin 4 → ℝ)) (hWf : W.faces.Finite)
    (hW : W.space = box) :
    ∃ L : RegionLineField (euclideanOrientation W) polyhedron
        (regionAt polyhedron (sheet centre)),
      L.singular.Nonempty ∧ (∀ y, L.index y = 0) ∧ (L.surface.boundary 2).space.Nonempty ∧
        (∀ K, ¬L.IsMobiusOn K) ∧ L.gleam = 0 ∧ L.mobiusCount = 0 := by
  rw [shadow_example.2]
  have hno : ∀ K : Set (Fin 3 → ℝ), ∃ ε > (0 : ℝ), ∃ a : (Fin 3 → ℝ) × ℝ → Fin 4 → ℝ,
      ContinuousOn a (K ×ˢ Ioc 0 ε) ∧ ∀ y ∈ K, ∀ s ∈ Ioc (0 : ℝ) ε,
        a (y, s) ∈ s(push up y s, push down y s) := fun K =>
    ⟨1, one_pos, fun z => push up z.1 z.2, (continuous_push up).continuousOn,
      fun _ _ _ _ => Sym2.mem_mk_left _ _⟩
  refine ⟨⟨3, triangle, sheet, {centre},
    fun y s => s(push up y s, push down y s), fun _ => 0,
    isCombinatorialManifoldWithBoundary_triangle, isPLMap_sheet,
    fun y _ => ⟨triangle.space, self_mem_nhdsWithin, injOn_sheet⟩,
    (injOn_sheet.mono sdiff_subset).bijOn_image,
    fun y hy => ⟨sheet_mem_polyhedron (mem_boundary.1 hy).1, notMem_discPoints_side hy⟩,
    fun y hy => (Finset.mem_singleton.1 hy) ▸ centre_mem,
    fun y hy _ => isPushOffAt_across hW hy,
    fun y hy => by rw [Finset.mem_singleton.1 hy]; exact hasIndexAt_across W hWf hW⟩,
    ⟨centre, Finset.mem_singleton_self _⟩, fun _ => rfl, boundary_nonempty, fun K h => h (hno K),
    Finset.sum_eq_zero fun _ _ => rfl, ?_⟩
  refine (congrArg Set.ncard (eq_empty_iff_forall_notMem.2 ?_)).trans (ncard_empty _)
  rintro K ⟨-, h⟩
  exact h (hno K)

/-- The boundary of the triangle has a point, and the pairs are push-offs there. -/
theorem exists_boundary_pushOff : ∃ x ∈ (triangle.boundary 2).space,
    IsPushOffAt box polyhedron triangle.space (triangle.boundary 2).space sheet
      (fun y s => s(push up y s, push down y s)) x := by
  obtain ⟨x, hx⟩ := boundary_nonempty
  exact ⟨x, hx, isPushOffAt_across rfl (mem_boundary.1 hx).1⟩

/-- Pairs on the sheet are no push-offs. -/
theorem not_isPushOffAt_on_sheet {x : Fin 3 → ℝ} (hx : x ∈ triangle.space) :
    ¬IsPushOffAt box polyhedron triangle.space (triangle.boundary 2).space sheet
      (fun y _ => s(sheet y, sheet y)) x := by
  rintro ⟨g, N, ε, a, b, ⟨hg, -, -, -, -, hN, -, hplane, -⟩, -, hε, -, -, hab⟩
  have hxN := mem_of_mem_nhdsWithin hx hN
  obtain ⟨ha, -, hP, hn, -, -⟩ := hab x hxN ε ⟨hε, le_rfl⟩
  obtain ⟨q, hq, hq0, hgq⟩ := hplane x hxN
  have hga : g (a x ε) = sheet x := by
    rcases Sym2.eq_iff.1 hP with ⟨h, -⟩ | ⟨-, h⟩ <;> exact h.symm
  exact hn (hg.1 ha hq (hga.trans hgq.symm) ▸ hq0)

/-- Pairs on one side, equal on the boundary and distinct elsewhere, are no push-offs at the
boundary. -/
theorem not_isPushOffAt_one_side {x : Fin 3 → ℝ} (hx : x ∈ (triangle.boundary 2).space) :
    ¬IsPushOffAt box polyhedron triangle.space (triangle.boundary 2).space sheet
      (fun y s => s(push up y s, push up y (s * (1 - y 0 * y 1 * y 2 / 2)))) x := by
  rintro ⟨g, N, ε, a, b, ⟨hg, -, -, -, -, hN, -, -, -⟩, -, hε, -, -, hab⟩
  obtain ⟨ha, hb, hP, -, -, hB, -⟩ :=
    hab x (mem_of_mem_nhdsWithin (mem_boundary.1 hx).1 hN) ε ⟨hε, le_rfl⟩
  obtain ⟨-, k, hk⟩ := mem_boundary.1 hx
  have h0 : x 0 * x 1 * x 2 = 0 := by fin_cases k <;> simp_all
  simp only [h0, zero_div, sub_zero, mul_one] at hP
  obtain ⟨-, -, hneg⟩ := hB hx
  have hga : g (a x ε) = g (b x ε) := by
    rcases Sym2.eq_iff.1 hP with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [← h, ← h']
  rw [hg.1 ha hb hga] at hneg
  exact absurd hneg (not_lt.2 (mul_self_nonneg _))

/-- Where the sheet has a free edge the line across it is not determined, and indeed no pairs are
push-offs there: the two points would have to lie on other sheets. -/
theorem not_isPushOffAt_free_edge {x : Fin 3 → ℝ} (hx : x ∈ (triangle.boundary 2).space) :
    ¬IsPushOffAt box (sheet '' triangle.space) triangle.space (triangle.boundary 2).space sheet
      (fun y s => s(push up y s, push down y s)) x := by
  rintro ⟨g, N, ε, a, b, ⟨-, -, -, -, -, hN, -, -, -⟩, -, hε, -, -, hab⟩
  obtain ⟨-, -, hP, -, -, hB, -⟩ :=
    hab x (mem_of_mem_nhdsWithin (mem_boundary.1 hx).1 hN) ε ⟨hε, le_rfl⟩
  obtain ⟨⟨u, -, hu⟩, ⟨v, -, hv⟩, -⟩ := hB hx
  rcases Sym2.eq_iff.1 hP with ⟨h, -⟩ | ⟨h, -⟩
  · rw [← hu] at h
    have := congrFun h 2
    simp [push_up, sheet_apply] at this
    linarith
  · rw [← hv] at h
    have := congrFun h 2
    simp [push_up, sheet_apply] at this
    linarith

/-- Away from the boundary pairs in the polyhedron are no push-offs, even off the sheet's plane. -/
theorem not_isPushOffAt_in_polyhedron :
    ¬IsPushOffAt box slab triangle.space (triangle.boundary 2).space sheet
      (fun y s => s(sheet y + Pi.single 2 s, sheet y + Pi.single 2 (-s))) centre := by
  rintro ⟨g, N, ε, a, b, ⟨-, -, -, -, -, hN, -, -, -⟩, -, hε, -, -, hab⟩
  set s := min ε 1 with hs
  obtain ⟨-, -, hP, -, -, -, hoff⟩ := hab centre (mem_of_mem_nhdsWithin centre_mem.1 hN) s
    ⟨lt_min hε one_pos, min_le_left _ _⟩
  have hmem : ∀ t : ℝ, |t| ≤ 1 → sheet centre + Pi.single 2 t ∈ slab := fun t ht =>
    ⟨by simp [sheet], sheet_add_mem_box centre_mem.1 (by
      simpa using sheet_sub_mem_cube centre_mem.1 centre_mem.1 ht)⟩
  have h1 : |s| ≤ 1 := by rw [abs_of_pos (lt_min hε one_pos)]; exact min_le_right _ _
  obtain ⟨hA, hB, -⟩ := hoff centre_mem.2
  rcases Sym2.eq_iff.1 hP with ⟨e, -⟩ | ⟨e, -⟩
  · exact hA (e ▸ hmem s h1)
  · exact hB (e ▸ hmem s h1)

/-- Away from the boundary a pair of equal points is no push-off, even off the polyhedron. -/
theorem not_isPushOffAt_coincident :
    ¬IsPushOffAt box polyhedron triangle.space (triangle.boundary 2).space sheet
      (fun y s => s(sheet y + Pi.single 3 s, sheet y + Pi.single 3 s)) centre := by
  rintro ⟨g, N, ε, a, b, ⟨⟨hinj, -⟩, -, -, -, -, hN, -, -, -⟩, -, hε, -, -, hab⟩
  obtain ⟨ha, hb, hP, -, -, -, hoff⟩ :=
    hab centre (mem_of_mem_nhdsWithin centre_mem.1 hN) ε ⟨hε, le_rfl⟩
  refine (hoff centre_mem.2).2.2 (hinj ha hb ?_)
  rcases Sym2.eq_iff.1 hP with ⟨e, e'⟩ | ⟨e, e'⟩
  · exact e.symm.trans e'
  · exact e'.symm.trans e

/-- Pairs along the two square roots of the position round `0` have index one half: the line turns
by half a turn. -/
theorem hasIndexAt_half (W : SimplicialComplex ℝ (Fin 4 → ℝ)) (hWf : W.faces.Finite)
    (hW : W.space = box) :
    HasIndexAt (euclideanOrientation W) slab (Icc (-1 : Fin 2 → ℝ) 1) ∅
      (fun y => ![y 0, y 1, 0, 0])
      (fun y s => s(![y 0, y 1, s * ((⟨y 0, y 1⟩ : ℂ) ^ (2⁻¹ : ℂ)).re,
          s * ((⟨y 0, y 1⟩ : ℂ) ^ (2⁻¹ : ℂ)).im],
        ![y 0, y 1, -(s * ((⟨y 0, y 1⟩ : ℂ) ^ (2⁻¹ : ℂ)).re),
          -(s * ((⟨y 0, y 1⟩ : ℂ) ^ (2⁻¹ : ℂ)).im)])) {0} 0 (1 / 2) := by
  have hsub : (fun p : Fin 4 → ℝ => 0 + p) '' Icc (-1) 1 ⊆ W.space := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hW]
    show 0 + p ∈ box
    rw [zero_add, mem_box]
    exact fun l => le_trans (abs_le.2 ⟨hp.1 l, hp.2 l⟩) one_le_two
  refine ⟨fun p => 0 + p, Icc (-1) 1, 1 / 4, ⟨isPLEmbeddingOn_translate _, hsub, ?_, ?_,
    Subset.rfl, self_mem_nhdsWithin, ?_, fun y hy => ⟨![y 0, y 1, 0, 0], ?_, ?_, zero_add _⟩, ?_⟩,
    isPositiveCube_translate W hWf 0 hsub, ⟨by norm_num, by norm_num⟩,
    fun y _ => ⟨notMem_empty y, Finset.mem_singleton.1⟩, ?_, ?_⟩
  · refine mem_nhdsWithin_of_mem_nhds ?_
    have e : (fun y : Fin 2 → ℝ => ![y 0, y 1, 0, 0]) 0 = (0 : Fin 4 → ℝ) := by
      funext l; fin_cases l <;> simp
    rw [e]
    exact image_translate_mem_nhds _
  · funext l; fin_cases l <;> simp
  · intro u _ v _ h
    ext l
    fin_cases l
    · simpa using congrFun h 0
    · simpa using congrFun h 1
  · have h10 : -1 ≤ y 0 := hy.1 0
    have h11 : -1 ≤ y 1 := hy.1 1
    have h20 : y 0 ≤ 1 := hy.2 0
    have h21 : y 1 ≤ 1 := hy.2 1
    constructor <;> intro l <;> fin_cases l <;> simp <;> linarith
  · simp [normalCoord, Complex.ext_iff]
  · rintro q hq ⟨h3, -⟩
    simpa using h3
  · intro q hq
    rw [Metric.mem_closedBall, dist_zero_right] at hq
    have hre := abs_le.1 ((Complex.abs_re_le_norm q).trans hq)
    have him := abs_le.1 ((Complex.abs_im_le_norm q).trans hq)
    refine ⟨![q.re, q.im], ⟨?_, ?_⟩, by simp⟩
    all_goals intro l; fin_cases l <;> simp <;> linarith
  · intro r hr
    filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs
    set ρ := Real.sqrt r with hρ
    have hρ2 : ρ ^ 2 = r := Real.sq_sqrt hr.1.le
    have hρ0 : 0 < ρ := Real.sqrt_pos.2 hr.1
    have hρ1 : |ρ| ≤ 1 := by
      rw [abs_of_pos hρ0]; nlinarith [hr.2, sq_nonneg (ρ - 1)]
    let C : ℝ → ℝ := fun t => Real.cos (Real.pi * t)
    let S : ℝ → ℝ := fun t => Real.sin (Real.pi * t)
    have hCS : ∀ t, C t ^ 2 + S t ^ 2 = 1 := fun t => Real.cos_sq_add_sin_sq _
    have hdbl : ∀ t, Real.cos (2 * Real.pi * t) = C t ^ 2 - S t ^ 2 ∧
        Real.sin (2 * Real.pi * t) = 2 * S t * C t := fun t => by
      rw [mul_assoc, Real.cos_two_mul', Real.sin_two_mul]; exact ⟨rfl, rfl⟩
    let u : ℝ → Fin 2 → ℝ := fun t =>
      ![r * Real.cos (2 * Real.pi * t), r * Real.sin (2 * Real.pi * t)]
    let a : ℝ → ℝ → Fin 4 → ℝ := fun σ t =>
      ![u t 0, u t 1, σ * (ρ * C t), σ * (ρ * S t)]
    have hmem : ∀ σ t, |σ| ≤ 1 → a σ t ∈ Icc (-1 : Fin 4 → ℝ) 1 := fun σ t hσ => by
      have hc : |ρ * C t| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ hρ1 (abs_nonneg _) (Real.abs_cos_le_one _)
      have hs' : |ρ * S t| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ hρ1 (abs_nonneg _) (Real.abs_sin_le_one _)
      have := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * t))
      have := abs_le.1 (Real.abs_sin_le_one (2 * Real.pi * t))
      have := abs_le.1 (show |σ * (ρ * C t)| ≤ 1 by
        rw [abs_mul]; exact mul_le_one₀ hσ (abs_nonneg _) hc)
      have := abs_le.1 (show |σ * (ρ * S t)| ≤ 1 by
        rw [abs_mul]; exact mul_le_one₀ hσ (abs_nonneg _) hs')
      constructor <;> intro l <;> fin_cases l <;> simp [a, u] <;> nlinarith [hr.1, hr.2]
    have hcont : ∀ σ, ContinuousOn (a σ) (Icc 0 1) := fun σ => by
      refine (continuous_pi fun l => ?_).continuousOn
      fin_cases l <;> simp [a, u, C, S] <;> fun_prop
    have hs1 : |s| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], hs.2⟩
    refine ⟨u, a s, a (-s), fun t => 2 * Real.pi * t + Real.pi, hcont s, hcont _,
      by fun_prop, by ring, fun t _ => ⟨?_, ?_, hmem s t hs1,
        hmem (-s) t (by rwa [abs_neg]), ?_, ?_, ?_⟩⟩
    · have := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * t))
      have := abs_le.1 (Real.abs_sin_le_one (2 * Real.pi * t))
      constructor <;> intro l <;> fin_cases l <;> simp [u] <;> nlinarith [hr.1, hr.2]
    · simp [u]
    · set w : ℂ := (⟨u t 0, u t 1⟩ : ℂ) ^ (2⁻¹ : ℂ) with hw
      have h2 : w ^ 2 = (⟨ρ * C t, ρ * S t⟩ : ℂ) ^ 2 := by
        rw [hw, show (2⁻¹ : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num,
          Complex.cpow_nat_inv_pow _ two_ne_zero]
        apply Complex.ext <;> simp [u, sq, hdbl t, ← hρ2] <;> ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h <;> rw [h]
      · simp [a]
      · rw [Sym2.eq_swap]; simp [a]
    all_goals
      have hn : ∀ σ : ℝ, normalCoord (a σ t) =
          ((σ * ρ : ℝ) : ℂ) * Complex.exp ((Real.pi * t : ℝ) * Complex.I) := fun σ => by
        apply Complex.ext <;>
          simp [normalCoord, a, C, S, Complex.exp_re, Complex.exp_im] <;> ring
      have e : normalCoord (a s t) * normalCoord (a (-s) t) = ((s ^ 2 * r : ℝ) : ℂ) *
          Complex.exp ((2 * Real.pi * t + Real.pi : ℝ) * Complex.I) := by
        rw [hn, hn, show ((2 * Real.pi * t + Real.pi : ℝ) : ℂ) * Complex.I =
            (Real.pi * t : ℝ) * Complex.I + (Real.pi * t : ℝ) * Complex.I +
              (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_add,
          Complex.exp_pi_mul_I]
        rw [← hρ2]
        push_cast
        ring
      have hpos : (0 : ℝ) < s ^ 2 * r := mul_pos (pow_pos hs.1 2) hr.1
    · rw [e]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') (Complex.exp_ne_zero _)
    · rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The line field that turns by half a turn on the triangle has gleam `1/2`, on a region. -/
theorem exists_gleam_half :
    ∃ (W : SimplicialComplex ℝ (Fin 4 → ℝ)) (X : Set (Fin 4 → ℝ)) (x : Fin 4 → ℝ)
      (L : RegionLineField (euclideanOrientation W) X (regionAt X x)), L.gleam = 1 / 2 := by
  obtain ⟨W, hWf, hW⟩ := HalfTurnTriangle.exists_space_eq_bigBox
  refine ⟨W, HalfTurnTriangle.polyhedron, ![1 / 3, 1 / 3, 1 / 3, 0], ?_⟩
  rw [HalfTurnTriangle.regionAt_polyhedron HalfTurnTriangle.centre_mem_inner]
  exact ⟨_, HalfTurnTriangle.gleam_lineField W hWf hW⟩

open HalfTurnTriangle in
/-- The half turn has exactly one Möbius circle, the boundary of the triangle. -/
theorem exists_mobiusCount_one :
    ∃ (W : SimplicialComplex ℝ (Fin 4 → ℝ)) (X : Set (Fin 4 → ℝ)) (x : Fin 4 → ℝ)
      (L : RegionLineField (euclideanOrientation W) X (regionAt X x)),
        L.mobiusCount = 1 ∧ L.gleam - (L.mobiusCount : ℝ) / 2 = 0 := by
  obtain ⟨W, hWf, hW⟩ := exists_space_eq_bigBox
  refine ⟨W, HalfTurnTriangle.polyhedron, ![1 / 3, 1 / 3, 1 / 3, 0], ?_⟩
  rw [HalfTurnTriangle.regionAt_polyhedron centre_mem_inner]
  suffices h : (lineField W hWf hW).mobiusCount = 1 from
    ⟨lineField W hWf hW, h, by rw [h, gleam_lineField]; norm_num⟩
  refine Set.ncard_eq_one.2 ⟨(facet.boundary 2).space, ?_⟩
  let B : Set (Fin 4 → ℝ) := (facet.boundary 2).space
  have mem : ∀ {y : Fin 4 → ℝ},
      y ∈ B ↔ y ∈ facet.space ∧ (y 0 = 0 ∨ y 1 = 0 ∨ y 2 = 0) :=
    CoordinateSurface.mem_space_boundary_facet
  have face : ∀ {y : Fin 4 → ℝ}, y ∈ facet.space ↔ _ := CoordinateSurface.mem_space_facet
  let c : Fin 4 → ℝ := ![0, 0, 1, 0]
  let c' : Fin 4 → ℝ := ![0, 1, 0, 0]
  have hc : c ∈ facet.space ∧ c' ∈ facet.space := by
    refine ⟨face.2 ⟨fun l => ?_, ?_, by simp [c]⟩, face.2 ⟨fun l => ?_, ?_, by simp [c']⟩⟩
    all_goals first
      | (fin_cases l <;> simp [c, c'])
      | simp [c, c', Fin.sum_univ_four]
  have side : ∀ (i : Fin 3) (y z : Fin 4 → ℝ), y ∈ facet.space → z ∈ facet.space →
      y i.castSucc = 0 → z i.castSucc = 0 → segment ℝ y z ⊆ B := by
    rintro i y z hy hz hyi hzi _ ⟨a, b, ha, hb, hab, rfl⟩
    obtain ⟨y0, ys, y3⟩ := face.1 hy
    obtain ⟨z0, zs, z3⟩ := face.1 hz
    refine mem.2 ⟨face.2 ⟨fun l => add_nonneg (mul_nonneg ha (y0 l)) (mul_nonneg hb (z0 l)), ?_,
      by simp [y3, z3]⟩, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum, ys, zs]
      simpa using hab
    · have : (a • y + b • z) i.castSucc = 0 := by simp [hyi, hzi]
      fin_cases i <;> first | exact Or.inl this | exact Or.inr (Or.inl this) |
        exact Or.inr (Or.inr this)
  have hconn : IsPreconnected B := isPreconnected_of_forall c fun y hy => by
    obtain ⟨hys, h | h | h⟩ := mem.1 hy
    · exact ⟨segment ℝ c y, side 0 c y hc.1 hys (by simp [c]) h, left_mem_segment ℝ c y,
        right_mem_segment ℝ c y, (convex_segment c y).isPreconnected⟩
    · exact ⟨segment ℝ c y, side 1 c y hc.1 hys (by simp [c]) h, left_mem_segment ℝ c y,
        right_mem_segment ℝ c y, (convex_segment c y).isPreconnected⟩
    · exact ⟨segment ℝ c c' ∪ segment ℝ c' y,
        union_subset (side 0 c c' hc.1 hc.2 (by simp [c]) (by simp [c']))
          (side 2 c' y hc.2 hys (by simp [c']) h),
        Or.inl (left_mem_segment ℝ c c'), Or.inr (right_mem_segment ℝ c' y),
        (convex_segment c c').isPreconnected.union c' (right_mem_segment ℝ c c')
          (left_mem_segment ℝ c' y) (convex_segment c' y).isPreconnected⟩
  have hcomp : ∀ y ∈ B, connectedComponentIn B y = B := fun y hy =>
    (connectedComponentIn_subset B y).antisymm (hconn.subset_connectedComponentIn hy Subset.rfl)
  have hmob : (lineField W hWf hW).IsMobiusOn B := by
    rintro ⟨ε, hε, a, hcont, hmem⟩
    let s := min ε (1 / 6)
    have hs : 0 < s := lt_min hε (by norm_num)
    have hs6 : s ≤ 1 / 6 := min_le_right _ _
    -- the two coordinates across the triangle of the chosen point
    let z : (Fin 4 → ℝ) → ℝ := fun p => (p 0 + p 1 + p 2 - 1) / 3
    have hz : ∀ q : Fin 4 → ℝ, z (lift q) = q 2 ∧ lift q 3 = q 3 := fun q => by
      simp [z, lift_apply]
      ring
    let point : ℝ → ℝ → Fin 4 → ℝ := fun u v => lift ![u, v, 0, 0]
    have hp : ∀ u v, hor (point u v) = u ∧ ver (point u v) = v := fun u v => by
      simp [point, hor, ver, lift_apply]
    have hpB : ∀ u v, -(1 / 3) ≤ u → -(1 / 3) ≤ v → u + v ≤ 1 / 3 →
        (u = -(1 / 3) ∨ v = -(1 / 3) ∨ u + v = 1 / 3) → point u v ∈ B := fun u v h0 h1 h2 h => by
      refine mem.2 ⟨lift_mem_facet_iff.2
        ⟨by simp, by simp, by simpa using h0, by simpa using h1, by simpa using h2⟩, ?_⟩
      simp only [point, lift_apply]
      simp
      rcases h with h | h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
    let G : ℝ → ℝ → ℝ → ℝ := fun e u v => e * z (a (point u v, s)) + a (point u v, s) 3
    have val : ∀ u v, point u v ∈ B → ∀ e,
        (G e u v) ^ 2 = (e * (if 0 ≤ u then s - turn v s else turn v s - s) + turn v s) ^ 2 := by
      intro u v h e
      have h' : a (point u v, s) ∈ pair (point u v) s :=
        hmem _ h s ⟨hs, min_le_left _ _⟩
      rw [pair, (hp u v).1, (hp u v).2] at h'
      rcases Sym2.mem_iff.1 h' with h' | h'
      · simp only [G, h', hz]
        simp
      · simp only [G, h', hz]
        simp
        ring
    have along : ∀ e u₀ v₀ u₁ v₁ : ℝ,
        (∀ t ∈ Icc (0 : ℝ) 1, point (u₀ + t * (u₁ - u₀)) (v₀ + t * (v₁ - v₀)) ∈ B ∧
          G e (u₀ + t * (u₁ - u₀)) (v₀ + t * (v₁ - v₀)) ≠ 0) →
        0 < G e u₀ v₀ * G e u₁ v₁ := by
      intro e u₀ v₀ u₁ v₁ h
      let γ : ℝ → ℝ := fun t => G e (u₀ + t * (u₁ - u₀)) (v₀ + t * (v₁ - v₀))
      have hγ : ContinuousOn γ (Icc 0 1) := by
        have hq : Continuous fun t : ℝ =>
            (point (u₀ + t * (u₁ - u₀)) (v₀ + t * (v₁ - v₀)), s) := by
          refine Continuous.prodMk ?_ continuous_const
          refine continuous_pi fun l => ?_
          simp only [point, lift_apply]
          fin_cases l <;> simp <;> fun_prop
        have ha := hcont.comp hq.continuousOn
          fun t ht => ⟨(h t ht).1, hs, min_le_left _ _⟩
        have hl := fun l => (continuous_apply (A := fun _ : Fin 4 => ℝ) l).comp_continuousOn ha
        exact ((((hl 0).add (hl 1)).add (hl 2)).sub continuousOn_const |>.div_const 3
          |>.const_smul e).add (hl 3)
      have e0 : γ 0 = G e u₀ v₀ := by simp [γ]
      have e1 : γ 1 = G e u₁ v₁ := by simp [γ]
      have n0 : γ 0 ≠ 0 := (h 0 (left_mem_Icc.2 zero_le_one)).2
      have n1 : γ 1 ≠ 0 := (h 1 (right_mem_Icc.2 zero_le_one)).2
      rw [← e0, ← e1]
      rcases n0.lt_or_gt with a0 | a0 <;> rcases n1.lt_or_gt with a1 | a1
      · exact mul_pos_of_neg_of_neg a0 a1
      · obtain ⟨t, ht, h0⟩ := intermediate_value_Icc zero_le_one hγ ⟨a0.le, a1.le⟩
        exact absurd h0 (h t ht).2
      · obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' zero_le_one hγ ⟨a1.le, a0.le⟩
        exact absurd h0 (h t ht).2
      · exact mul_pos a0 a1
    have right : ∀ u v, 0 ≤ u → point u v ∈ B → G 1 u v ≠ 0 := fun u v hu h e => by
      have := val u v h 1
      rw [e, if_pos hu] at this
      ring_nf at this
      nlinarith [hs]
    have left : ∀ u v, u ≤ 0 → point u v ∈ B → v ≤ 0 ∨ s ≤ v ∨ u < 0 → G (-1) u v ≠ 0 := by
      intro u v hu h hv e
      have := val u v h (-1)
      rw [e] at this
      rcases hu.lt_or_eq with hu | rfl
      · rw [if_neg hu.not_ge] at this
        ring_nf at this
        nlinarith [hs]
      · rw [if_pos le_rfl] at this
        rcases hv with hv | hv | hv
        · rw [show turn v s = 0 from max_eq_left ((min_le_left _ _).trans hv)] at this
          nlinarith [hs]
        · rw [show turn v s = s by unfold turn; rw [min_eq_right hv, max_eq_right hs.le]] at this
          nlinarith [hs]
        · exact lt_irrefl _ hv
    -- corners `bot`, `top` on the axis, then the three corners
    have A₁ := along 1 0 (-(1 / 3)) (2 / 3) (-(1 / 3)) fun t ⟨t0, t1⟩ =>
      have h := hpB (0 + t * (2 / 3 - 0)) (-(1 / 3) + t * (-(1 / 3) - -(1 / 3))) (by linarith)
        (by linarith) (by linarith) (Or.inr (Or.inl (by ring)))
      ⟨h, right _ _ (by linarith) h⟩
    have A₂ := along 1 (2 / 3) (-(1 / 3)) 0 (1 / 3) fun t ⟨t0, t1⟩ =>
      have h := hpB (2 / 3 + t * (0 - 2 / 3)) (-(1 / 3) + t * (1 / 3 - -(1 / 3))) (by linarith)
        (by linarith) (by linarith) (Or.inr (Or.inr (by ring)))
      ⟨h, right _ _ (by linarith) h⟩
    have B₁ := along (-1) 0 (-(1 / 3)) (-(1 / 3)) (-(1 / 3)) fun t ⟨t0, t1⟩ =>
      have h := hpB (0 + t * (-(1 / 3) - 0)) (-(1 / 3) + t * (-(1 / 3) - -(1 / 3))) (by linarith)
        (by linarith) (by linarith) (Or.inr (Or.inl (by ring)))
      ⟨h, left _ _ (by linarith) h (Or.inl (by linarith))⟩
    have B₂ := along (-1) (-(1 / 3)) (-(1 / 3)) (-(1 / 3)) (2 / 3) fun t ⟨t0, t1⟩ =>
      have h := hpB (-(1 / 3) + t * (-(1 / 3) - -(1 / 3))) (-(1 / 3) + t * (2 / 3 - -(1 / 3)))
        (by linarith) (by linarith) (by linarith) (Or.inl (by ring))
      ⟨h, left _ _ (by linarith) h (Or.inr (Or.inr (by linarith)))⟩
    have B₃ := along (-1) (-(1 / 3)) (2 / 3) 0 (1 / 3) fun t ⟨t0, t1⟩ =>
      have h := hpB (-(1 / 3) + t * (0 - -(1 / 3))) (2 / 3 + t * (1 / 3 - 2 / 3))
        (by linarith) (by linarith) (by linarith) (Or.inr (Or.inr (by ring)))
      ⟨h, left _ _ (by linarith) h (Or.inr (Or.inl (by linarith)))⟩
    -- at the bottom `h = 0` and at the top `z = 0`
    have zero : ∀ v, point 0 v ∈ B → (v ≤ 0 → a (point 0 v, s) 3 = 0) ∧
        (s ≤ v → z (a (point 0 v, s)) = 0) := by
      intro v h
      have h' : a (point 0 v, s) ∈ pair (point 0 v) s := hmem _ h s ⟨hs, min_le_left _ _⟩
      rw [pair, (hp 0 v).1, (hp 0 v).2] at h'
      refine ⟨fun hv => ?_, fun hv => ?_⟩
      · rw [show turn v s = 0 from max_eq_left ((min_le_left _ _).trans hv)] at h'
        rcases Sym2.mem_iff.1 h' with h' | h' <;> simp [h', hz]
      · rw [show turn v s = s by unfold turn; rw [min_eq_right hv, max_eq_right hs.le]] at h'
        rcases Sym2.mem_iff.1 h' with h' | h' <;> simp [h', hz]
    have hb := (zero (-(1 / 3)) (hpB 0 _ (by norm_num) le_rfl (by norm_num)
      (Or.inr (Or.inl rfl)))).1 (by norm_num)
    have ht := (zero (1 / 3) (hpB 0 _ (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (Or.inr (by norm_num))))).2 (by linarith)
    simp only [G, hb, ht] at A₁ A₂ B₁ B₂ B₃
    have sign : ∀ {x y w : ℝ}, 0 < x * y → 0 < y * w → 0 < x * w := fun {x y w} h h' =>
      pos_of_mul_pos_left (by nlinarith [mul_pos h h'] : 0 < x * w * y ^ 2) (sq_nonneg y)
    nlinarith [sign A₁ A₂, sign (sign B₁ B₂) B₃]
  refine eq_singleton_iff_unique_mem.2 ⟨⟨⟨c, ?_, ?_⟩, hmob⟩, ?_⟩
  · exact mem.2 ⟨hc.1, Or.inl (by simp [c])⟩
  · exact (hcomp c (mem.2 ⟨hc.1, Or.inl (by simp [c])⟩)).symm
  · rintro K ⟨⟨y, hy, rfl⟩, -⟩
    exact hcomp y hy

/-- Only short pushes count: another line field whose pairs over the boundary agree with those of
`L` for short pushes has the same Möbius circles. -/
theorem mobiusCount_eq_of_short {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X D : Set E}
    (L : RegionLineField ω X D) (P : (Fin L.ambientDim → ℝ) → ℝ → Sym2 E) {δ : ℝ} (hδ : 0 < δ)
    (hP : ∀ y ∈ (L.surface.boundary 2).space, ∀ s ∈ Ioc 0 δ, P y s = L.pair y s)
    (h₁ : ∀ y ∈ L.surface.space, y ∉ L.singular → IsPushOffAt W.space X L.surface.space
      (L.surface.boundary 2).space L.map P y)
    (h₂ : ∀ y ∈ L.singular, HasIndexAt ω X L.surface.space (L.surface.boundary 2).space L.map P
      L.singular y (L.index y)) :
    ({ L with pair := P, isPushOffAt := h₁, hasIndexAt := h₂ } :
      RegionLineField ω X D).mobiusCount = L.mobiusCount := by
  refine congrArg Set.ncard (Set.ext fun K => and_congr_right fun hK => not_congr ?_)
  have hKB : K ⊆ (L.surface.boundary 2).space := by
    obtain ⟨y, -, rfl⟩ := hK
    exact connectedComponentIn_subset _ _
  constructor <;> rintro ⟨ε, hε, a, ha, hm⟩ <;>
    refine ⟨min ε δ, lt_min hε hδ, a, ha.mono (prod_mono subset_rfl (Ioc_subset_Ioc_right
      (min_le_left _ _))), fun y hy s hs => ?_⟩ <;>
    have h := hm y hy s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ <;>
    have e := hP y (hKB hy) s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  · exact e ▸ h
  · exact (show a (y, s) ∈ P y s from e.symm ▸ h)

/-- In any manifold and polyhedron, a line field without singular points, whose gleam is `0`, is a
Möbius band over an even number of boundary circles. -/
theorem even_mobiusCount_of_nonsingular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X D : Set E}
    (L : RegionLineField ω X D) (h : L.singular = ∅) : L.gleam = 0 ∧ Even L.mobiusCount :=
  ⟨by rw [RegionLineField.gleam, h, Finset.sum_empty], LineFieldParity.even_mobiusCount L h⟩

/-- For the opposite orientation the gleam changes sign and the Möbius circles stay. -/
theorem exists_lineField_reverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X D : Set E}
    (L : RegionLineField ω X D) :
    ∃ L' : RegionLineField ω.reverse X D,
      L'.gleam = -L.gleam ∧ L'.mobiusCount = L.mobiusCount :=
  ⟨L.reversed, L.gleam_reversed⟩

/-- Gleams have a sign: in the oppositely oriented box the triangle with the half turn has gleam
`-1/2`. -/
theorem exists_gleam_neg_half :
    ∃ (W : SimplicialComplex ℝ (Fin 4 → ℝ)) (X : Set (Fin 4 → ℝ)) (x : Fin 4 → ℝ)
      (L : RegionLineField (euclideanOrientation W).reverse X (regionAt X x)),
        L.gleam = -(1 / 2) := by
  obtain ⟨W, X, x, L, hL⟩ := exists_gleam_half
  obtain ⟨L', h, -⟩ := exists_lineField_reverse L
  exact ⟨W, X, x, L', by rw [h, hL]⟩

/-- Indices are half-integers. -/
theorem two_mul_index_isInt {W : SimplicialComplex ℝ (Fin 4 → ℝ)} {X : Set (Fin 4 → ℝ)}
    {C B : Set (Fin 2 → ℝ)} {f : (Fin 2 → ℝ) → Fin 4 → ℝ}
    {P : (Fin 2 → ℝ) → ℝ → Sym2 (Fin 4 → ℝ)} {S : Finset (Fin 2 → ℝ)} {x : Fin 2 → ℝ} {c : ℝ}
    (h : HasIndexAt (euclideanOrientation W) X C B f P S x c) : ∃ n : ℤ, (n : ℝ) = 2 * c :=
  exists_int_two_mul_index h

/-- So are gleams. -/
theorem two_mul_gleam_isInt {W : SimplicialComplex ℝ (Fin 4 → ℝ)} {X D : Set (Fin 4 → ℝ)}
    (L : RegionLineField (euclideanOrientation W) X D) : ∃ n : ℤ, (n : ℝ) = 2 * L.gleam :=
  L.exists_int_two_mul_gleam

/-- A region outside the manifold has no line field. -/
theorem isEmpty_lineField_outside (W : SimplicialComplex ℝ (Fin 4 → ℝ)) (hW : W.space = box) :
    IsEmpty (RegionLineField (euclideanOrientation W) polyhedron {fun _ => 5}) := by
  refine ⟨fun L => ?_⟩
  obtain ⟨y, hy, hy5⟩ := L.map_interior.surjOn (mem_singleton (fun _ : Fin 4 => (5 : ℝ)))
  have hmem : L.map y ∈ W.space := by
    by_cases hs : y ∈ L.singular
    · obtain ⟨g, N, r, ⟨-, hsub, -, h0, -⟩, -⟩ := L.hasIndexAt y hs
      exact h0 ▸ hsub ⟨0, ⟨fun _ => by simp, fun _ => by simp⟩, rfl⟩
    · obtain ⟨g, N, ε, a, b, ⟨-, hsub, -, h0, -⟩, -⟩ := L.isPushOffAt y hy.1 hs
      exact h0 ▸ hsub ⟨0, ⟨fun _ => by simp, fun _ => by simp⟩, rfl⟩
  rw [hW, hy5] at hmem
  have := mem_box.1 hmem 0
  norm_num at this

/-- The pairs determine the index at a singular point: whatever chart and circles it is read on,
no number but the recorded one is an index there. -/
theorem index_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x : E}
    (L : RegionLineField ω X (regionAt X x)) {y : Fin L.ambientDim → ℝ} (hy : y ∈ L.singular)
    {c : ℝ}
    (h : HasIndexAt ω X L.surface.space (L.surface.boundary 2).space L.map L.pair L.singular y c) :
    c = L.index y :=
  L.index_unique hy h

/-- So the gleam is no choice among indices: any other indices of the same pairs have the same
sum. -/
theorem gleam_eq_of_indices {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x : E}
    (L : RegionLineField ω X (regionAt X x)) (c : (Fin L.ambientDim → ℝ) → ℝ)
    (h : ∀ y ∈ L.singular, HasIndexAt ω X L.surface.space (L.surface.boundary 2).space L.map L.pair
      L.singular y (c y)) :
    ({ L with index := c, hasIndexAt := h } : RegionLineField ω X (regionAt X x)).gleam =
      L.gleam :=
  Finset.sum_congr rfl fun y hy => L.index_unique hy (h y hy)

/-- On the triangle with the half turn the gleam can only be `1/2`: neither `-1/2`, nor `0`, nor
another number is an index of its pairs. -/
theorem half_turn_index_only (W : SimplicialComplex ℝ (Fin 4 → ℝ)) (hWf : W.faces.Finite)
    (hW : W.space = HalfTurnTriangle.bigBox) {c : ℝ}
    (h : HasIndexAt (euclideanOrientation W) HalfTurnTriangle.polyhedron
      (HalfTurnTriangle.lineField W hWf hW).surface.space
      ((HalfTurnTriangle.lineField W hWf hW).surface.boundary 2).space
      (HalfTurnTriangle.lineField W hWf hW).map (HalfTurnTriangle.lineField W hWf hW).pair
      (HalfTurnTriangle.lineField W hWf hW).singular ![1 / 3, 1 / 3, 1 / 3, 0] c) : c = 1 / 2 := by
  have key : ∀ (D : Set (Fin 4 → ℝ)), D = regionAt HalfTurnTriangle.polyhedron
      ![1 / 3, 1 / 3, 1 / 3, 0] → ∀ M : RegionLineField (euclideanOrientation W)
        HalfTurnTriangle.polyhedron D, ∀ y ∈ M.singular, ∀ c : ℝ,
          HasIndexAt (euclideanOrientation W)
          HalfTurnTriangle.polyhedron M.surface.space
          (M.surface.boundary 2).space M.map M.pair M.singular y c → c = M.index y := by
    rintro D rfl M y hy c hc
    exact M.index_unique hy hc
  have := key _ (HalfTurnTriangle.regionAt_polyhedron HalfTurnTriangle.centre_mem_inner).symm
    (HalfTurnTriangle.lineField W hWf hW) _ (Finset.mem_singleton_self _) c h
  simpa [HalfTurnTriangle.lineField] using this

/-- **The gleam belongs to the region and not to the line field**: on a region of a simple
polyhedron flat in an oriented 4-manifold any two line fields have the same gleam, whatever their
cut-open surfaces, singular points and pushes. -/
theorem gleam_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    {W : SimplicialComplex ℝ E} {ω : W.Orientation 4}
    (hW : W.IsCombinatorialManifoldWithBoundary 4) {X : Set E}
    (hX : IsFlatSimpleSubpolyhedron X W.space) {x : E}
    (L L' : RegionLineField ω X (regionAt X x)) : L.gleam = L'.gleam :=
  FurtherTheory.RegionGleam.gleam_eq hW hX L L'

/-- **So does the number `z`**: any two line fields on such a region are Möbius bands over the same
number of circles of the boundary. -/
theorem mobiusCount_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    {W : SimplicialComplex ℝ E} {ω : W.Orientation 4}
    (hW : W.IsCombinatorialManifoldWithBoundary 4) {X : Set E}
    (hX : IsFlatSimpleSubpolyhedron X W.space) {x : E}
    (L L' : RegionLineField ω X (regionAt X x)) : L.mobiusCount = L'.mobiusCount :=
  FurtherTheory.RegionGleam.mobiusCount_eq hW hX L L'

/-- **The gleam is congruent to `z / 2` modulo the integers**, on every region of a simple
polyhedron flat in an oriented 4-manifold. -/
theorem exists_gleam_sub_mobiusCount {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {W : SimplicialComplex ℝ E} {ω : W.Orientation 4}
    (hW : W.IsCombinatorialManifoldWithBoundary 4) {X : Set E}
    (hX : IsFlatSimpleSubpolyhedron X W.space) {x : E}
    (L : RegionLineField ω X (regionAt X x)) :
    ∃ n : ℤ, L.gleam - (L.mobiusCount : ℝ) / 2 = n :=
  FurtherTheory.RegionGleam.exists_gleam_sub_mobiusCount hW hX L

open HalfTurnTriangle in
/-- On the triangle with the half turn, read at any of its inner points, the gleam of every line
field is `1/2`. -/
theorem gleam_half_turn (W : SimplicialComplex ℝ (Fin 4 → ℝ)) (hWf : W.faces.Finite)
    (hW : W.space = bigBox) {x : Fin 4 → ℝ} (hx : x ∈ HalfTurnTriangle.inner)
    (L : RegionLineField (euclideanOrientation W) HalfTurnTriangle.polyhedron
      (regionAt HalfTurnTriangle.polyhedron x)) : L.gleam = 1 / 2 := by
  revert L
  rw [HalfTurnTriangle.regionAt_polyhedron hx]
  exact fun L => gleam_eq_half hWf hW L

/-- **Line fields are given back**: round a singular point of a line field the pairs are read as a
line.  On short circles there is a continuous line, given by two opposite normal vectors `±v`,
whose product is that of the two pushed-off points and whose angle `φ` turns by `2 π` times the
index, so that half a turn counts `1/2`. -/
theorem index_eq_line_turning {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X D : Set E} (L : RegionLineField ω X D)
    {x : Fin L.ambientDim → ℝ} (hx : x ∈ L.singular) :
    ∃ (g : (Fin 4 → ℝ) → E) (r : ℝ), 0 < r ∧ ω.IsPositiveCube g ∧ ∀ r' ∈ Ioc (0 : ℝ) r,
      ∀ᶠ s in 𝓝[>] (0 : ℝ),
        ∃ (y : ℝ → Fin L.ambientDim → ℝ) (a b : ℝ → Fin 4 → ℝ) (v : ℝ → ℂ) (φ : ℝ → ℝ),
          ContinuousOn v (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧
            φ 1 - φ 0 = 2 * Real.pi * L.index x ∧
              ∀ t ∈ Icc (0 : ℝ) 1, L.map (y t) = g ![r' * Real.cos (2 * Real.pi * t),
                  r' * Real.sin (2 * Real.pi * t), 0, 0] ∧
                L.pair (y t) s = s(g (a t), g (b t)) ∧ v t ≠ 0 ∧
                v t * -v t = normalCoord (a t) * normalCoord (b t) ∧
                v t = (‖v t‖ : ℝ) * Complex.exp ((φ t : ℝ) * Complex.I) := by
  obtain ⟨g, N, r, -, hpos, hr, -, -, hev⟩ := L.hasIndexAt x hx
  refine ⟨g, r, hr.1, hpos, fun r' hr' => (hev r' hr').mono fun s hs => ?_⟩
  obtain ⟨y, a, b, θ, ha, hb, hθ, hθc, ht⟩ := hs
  have hn : ∀ {u : ℝ → Fin 4 → ℝ}, ContinuousOn u (Icc 0 1) →
      ContinuousOn (fun t => normalCoord (u t)) (Icc 0 1) := fun {u} hu => by
    have h2 : Continuous fun q : Fin 4 → ℝ => Complex.equivRealProdCLM.symm (q 2, q 3) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_apply 2).prodMk (continuous_apply 3))
    have : Continuous normalCoord := by
      convert h2 using 1
      funext q
      exact Complex.ext (by simp [normalCoord]) (by simp [normalCoord])
    exact this.comp_continuousOn hu
  refine ⟨y, a, b,
    fun t => (Real.sqrt ‖normalCoord (a t) * normalCoord (b t)‖ : ℂ) *
      Complex.exp ((((θ t + Real.pi) / 2 : ℝ) : ℂ) * Complex.I),
    fun t => (θ t + Real.pi) / 2, ?_, (hθ.add continuousOn_const).div_const 2,
    by linarith, fun t htI => ?_⟩
  · exact (Complex.continuous_ofReal.comp_continuousOn
      (((hn ha).mul (hn hb)).norm.sqrt)).mul (Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn
          ((hθ.add continuousOn_const).div_const 2)).mul continuousOn_const))
  obtain ⟨-, hf, -, -, hP, hne, he⟩ := ht t htI
  have hsqrt : 0 < Real.sqrt ‖normalCoord (a t) * normalCoord (b t)‖ :=
    Real.sqrt_pos.2 (norm_pos_iff.2 hne)
  refine ⟨hf, hP, mul_ne_zero (Complex.ofReal_ne_zero.2 hsqrt.ne') (Complex.exp_ne_zero _), ?_, ?_⟩
  · have h2 : ((Real.sqrt ‖normalCoord (a t) * normalCoord (b t)‖ : ℝ) : ℂ) ^ 2 =
        (‖normalCoord (a t) * normalCoord (b t)‖ : ℝ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _)]
    have h3 : Complex.exp ((((θ t + Real.pi) / 2 : ℝ) : ℂ) * Complex.I) ^ 2 =
        -Complex.exp ((θ t : ℝ) * Complex.I) := by
      rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * ((((θ t + Real.pi) / 2 : ℝ) : ℂ) * Complex.I)
          = (θ t : ℝ) * Complex.I + (Real.pi : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    conv_rhs => rw [he]
    linear_combination (-Complex.exp ((((θ t + Real.pi) / 2 : ℝ) : ℂ) * Complex.I) ^ 2) * h2 -
      ((‖normalCoord (a t) * normalCoord (b t)‖ : ℝ) : ℂ) * h3
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hsqrt.le]

/-- **Lines have their number of turns as index**: where the two pushes are opposite, `±v` in the
normal plane of a positive chart, the index is the turning of that line divided by `2 π`. -/
theorem index_eq_of_opposite {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
    (L : RegionLineField ω X (regionAt X x₀)) {x : Fin L.ambientDim → ℝ} (hx : x ∈ L.singular)
    {g : (Fin 4 → ℝ) → E} {N : Set (Fin L.ambientDim → ℝ)} {r c : ℝ}
    (hg : IsAdaptedChart W.space X L.surface.space L.map x g N) (hpos : ω.IsPositiveCube g)
    (hr : r ∈ Ioc (0 : ℝ) 1)
    (hN : ∀ y ∈ N, y ∉ (L.surface.boundary 2).space ∧ (y ∈ L.singular → y = x))
    (hD : ∀ q ∈ Metric.closedBall (0 : ℂ) r, ∃ y ∈ N, L.map y = g ![q.re, q.im, 0, 0])
    (h : ∀ r' ∈ Ioc (0 : ℝ) r, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∃ (y : ℝ → Fin L.ambientDim → ℝ) (v : ℝ → ℂ) (φ : ℝ → ℝ),
        ContinuousOn v (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧ φ 1 - φ 0 = 2 * Real.pi * c ∧
          ∀ t ∈ Icc (0 : ℝ) 1, y t ∈ N ∧
            L.map (y t) = g ![r' * Real.cos (2 * Real.pi * t), r' * Real.sin (2 * Real.pi * t),
              0, 0] ∧ v t ≠ 0 ∧ ‖v t‖ ≤ 1 ∧
            v t = (‖v t‖ : ℝ) * Complex.exp ((φ t : ℝ) * Complex.I) ∧
            L.pair (y t) s = s(g ![r' * Real.cos (2 * Real.pi * t),
                r' * Real.sin (2 * Real.pi * t), (v t).re, (v t).im],
              g ![r' * Real.cos (2 * Real.pi * t), r' * Real.sin (2 * Real.pi * t), (-v t).re,
                (-v t).im])) : L.index x = c := by
  refine (L.index_unique hx ⟨g, N, r, hg, hpos, hr, hN, hD, fun r' hr' =>
    (h r' hr').mono fun s hs => ?_⟩).symm
  obtain ⟨y, v, φ, hv, hφ, hφc, ht⟩ := hs
  have hcirc : ∀ {u : ℝ → ℂ}, ContinuousOn u (Icc 0 1) → ContinuousOn (fun t =>
      (![r' * Real.cos (2 * Real.pi * t), r' * Real.sin (2 * Real.pi * t), (u t).re, (u t).im] :
        Fin 4 → ℝ)) (Icc 0 1) := fun {u} hu => by
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    · exact (by fun_prop : Continuous fun t : ℝ => r' * Real.cos (2 * Real.pi * t)).continuousOn
    · exact (by fun_prop : Continuous fun t : ℝ => r' * Real.sin (2 * Real.pi * t)).continuousOn
    · exact Complex.continuous_re.comp_continuousOn hu
    · exact Complex.continuous_im.comp_continuousOn hu
  have hmem : ∀ {t : ℝ} {u : ℂ}, ‖u‖ ≤ 1 → (![r' * Real.cos (2 * Real.pi * t),
      r' * Real.sin (2 * Real.pi * t), u.re, u.im] : Fin 4 → ℝ) ∈ Icc (-1 : Fin 4 → ℝ) 1 :=
    fun {t u} hu => by
      have h1 : ∀ z : ℝ, |z| ≤ 1 → |r' * z| ≤ 1 := fun z hz => by
        rw [abs_mul, abs_of_pos hr'.1]
        nlinarith [abs_nonneg z, hr'.1, hr'.2, hr.2]
      have key : ∀ i, |(![r' * Real.cos (2 * Real.pi * t), r' * Real.sin (2 * Real.pi * t), u.re,
          u.im] : Fin 4 → ℝ) i| ≤ 1 := fun i => by
        fin_cases i
        · exact h1 _ (Real.abs_cos_le_one _)
        · exact h1 _ (Real.abs_sin_le_one _)
        · exact (Complex.abs_re_le_norm u).trans hu
        · exact (Complex.abs_im_le_norm u).trans hu
      exact ⟨fun i => (abs_le.1 (key i)).1, fun i => (abs_le.1 (key i)).2⟩
  refine ⟨y, fun t => ![r' * Real.cos (2 * Real.pi * t), r' * Real.sin (2 * Real.pi * t),
      (v t).re, (v t).im], fun t => ![r' * Real.cos (2 * Real.pi * t),
      r' * Real.sin (2 * Real.pi * t), (-v t).re, (-v t).im], fun t => 2 * φ t + Real.pi,
    hcirc hv, hcirc hv.neg, (hφ.const_mul 2).add continuousOn_const, by linarith,
    fun t htI => ?_⟩
  obtain ⟨hyN, hmap, hne, hle, hpol, hpair⟩ := ht t htI
  have hprod : normalCoord ![r' * Real.cos (2 * Real.pi * t), r' * Real.sin (2 * Real.pi * t),
      (v t).re, (v t).im] * normalCoord ![r' * Real.cos (2 * Real.pi * t),
      r' * Real.sin (2 * Real.pi * t), (-v t).re, (-v t).im] = v t * -v t := rfl
  refine ⟨hyN, hmap, hmem hle, hmem (by rwa [norm_neg]), hpair, ?_, ?_⟩
  · rw [hprod]
    exact mul_ne_zero hne (neg_ne_zero.2 hne)
  · rw [hprod, norm_mul, norm_neg]
    have h3 : Complex.exp (((2 * φ t + Real.pi : ℝ) : ℂ) * Complex.I) =
        -Complex.exp ((φ t : ℝ) * Complex.I) ^ 2 := by
      rw [← Complex.exp_nat_mul, show (((2 * φ t + Real.pi : ℝ) : ℂ)) * Complex.I =
        ((2 : ℕ) : ℂ) * ((φ t : ℝ) * Complex.I) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    rw [h3]
    conv_lhs => rw [hpol]
    push_cast
    ring

open TetrahedralSphere in
/-- A closed region: the sphere `∂Δ³` in a box is flat, it is all one region, and for either
orientation the line across it extends without singular point, so the region has gleam `0`, the
Euler number of its trivial normal bundle, and no Möbius circle. -/
theorem gleam_closed_region :
    ∃ (W : SimplicialComplex ℝ (Fin 4 → ℝ)) (X : Set (Fin 4 → ℝ)),
      IsFlatSimpleSubpolyhedron X W.space ∧ (discPoints X).Nonempty ∧ discPoints X = X ∧
        ∀ (ω : W.Orientation 4) (x : Fin 4 → ℝ), x ∈ discPoints X →
          ∃ L : RegionLineField ω X (regionAt X x),
            L.singular = ∅ ∧ L.gleam = 0 ∧ L.mobiusCount = 0 := by
  obtain ⟨W, hW⟩ := TetrahedralSphere.exists_space_eq_box
  refine ⟨W, TetrahedralSphere.sphere.space, hW ▸ TetrahedralSphere.isFlat, ?_, discPoints_sphere,
    fun ω x hx => ?_⟩
  · rw [discPoints_sphere]
    exact TetrahedralSphere.isFlat.1.1
  rw [regionAt_sphere hx]
  refine ⟨TetrahedralSphere.lineField W hW ω, rfl, TetrahedralSphere.gleam_lineField W hW ω,
    (congrArg Set.ncard (eq_empty_iff_forall_notMem.2 ?_)).trans (ncard_empty _)⟩
  rintro K ⟨⟨y, hy, -⟩, -⟩
  exact eq_empty_iff_forall_notMem.1 space_boundary y hy

end GleamSanity
