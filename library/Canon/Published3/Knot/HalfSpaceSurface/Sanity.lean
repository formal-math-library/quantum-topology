import Canon.Published3.Knot.HalfSpaceSurface
import Canon.Knot.Slice
import Canon.Lemmas.Knot.PlaneDisc
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Lemmas.Links3.Knot.HalfSpaceBall
import Canon.Lemmas.Surface.DiscType

/-!
# Tests of surfaces in a half-space

* The half-space is the closed unit ball of `ℝ⁴` without a point of its boundary.  The connected
  orientable surfaces in it that are bounded by a knot are the slice surfaces of the knot in the
  ball.
* Every knot bounds a surface in the half-space, and the unit circle bounds a hemisphere.
* The surface lies in the half-space, and it determines the points of the link.
* It leaves the boundary level along the link, so that the link itself is no such surface.
* A plane below the boundary level is no such surface, since it is not compact.
-/

namespace Published3

open scoped Manifold ContDiff
open Set HalfSpaceBall

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}

/-- Property. The surface lies in the half-space. -/
theorem IsHalfSpaceSurface.snd_le_one (h : IsHalfSpaceSurface L S) :
    ∀ p ∈ S, p.2 ≤ 1 := by
  intro p hp
  obtain ⟨φ, hps, -, -, hB, hS⟩ := h.exists_chart p hp
  have h1 : φ p ∈ φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := hS ▸ ⟨p, ⟨hps, hp⟩, rfl⟩
  have h2 : φ p ∈ φ '' (φ.source ∩ {q | q.2 ≤ 1}) := hB ▸ ⟨h1.1, h1.2.1⟩
  obtain ⟨q, ⟨hqs, hq⟩, hqp⟩ := h2
  rwa [φ.injOn hqs hps hqp] at hq

/-- Property. The surface determines the points of the link. -/
theorem IsHalfSpaceSurface.carrier_eq {m : ℕ}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (h : IsHalfSpaceSurface L S)
    (h' : IsHalfSpaceSurface L' S) : L.carrier = L'.carrier :=
  Set.ext fun x => (h.mem_top_iff x).symm.trans (h'.mem_top_iff x)

/-- Property. The half-space is the closed unit ball without a point of its boundary, by an
inversion.  This identifies the connected orientable surfaces in the half-space that are bounded by
a knot with the slice surfaces of the knot in the ball. -/
theorem isSliceSurface_image_iff {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hS : S ⊆ {p | p.2 ≤ 1}) (g : ℕ) :
    Knot.IsSliceSurface K.toSphere (toBall '' S) g ↔
      IsHalfSpaceSurface K S ∧ Surface.IsOfType S g 1 0 := by
  have hsrc : S ⊆ chart.source := fun p hp => (denom_pos (hS hp)).ne'
  have hinj : InjOn toBall chart.source := chart.injOn
  have hsphere : toBall '' S ∩ Metric.sphere 0 1 = Subtype.val '' K.toSphere.carrier ↔
      ∀ x, (x, (1 : ℝ)) ∈ S ↔ x ∈ K.carrier := by
    have h1 (x : EuclideanSpace ℝ (Fin 3)) : (x, (1 : ℝ)) ∈ chart.source := (denom_pos le_rfl).ne'
    have h2 : Subtype.val '' K.toSphere.carrier = toBall '' {p | p.1 ∈ K.carrier ∧ p.2 = 1} := by
      rw [Knot.Link.carrier_toSphere, image_image]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(x, 1), ⟨hx, rfl⟩, toBall_one x⟩
      · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
        obtain rfl : t = 1 := ht
        exact ⟨x, hx, (toBall_one x).symm⟩
    have h3 : toBall '' S ∩ Metric.sphere 0 1 = toBall '' {p | p ∈ S ∧ p.2 = 1} := by
      ext y
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hy⟩
        exact ⟨p, ⟨hp, (norm_toBall_eq_one_iff (hsrc hp)).1 (mem_sphere_zero_iff_norm.1 hy)⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hp1⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, mem_sphere_zero_iff_norm.2 ((norm_toBall_eq_one_iff (hsrc hp)).2 hp1)⟩
    rw [h2, h3, hinj.image_eq_image_iff (fun p hp => hsrc hp.1) fun p hp => ?_]
    · refine ⟨fun h x => by simpa using Set.ext_iff.1 h (x, 1), fun h => ?_⟩
      ext ⟨x, t⟩
      constructor
      · rintro ⟨hp, ht⟩
        obtain rfl : t = 1 := ht
        exact ⟨(h x).1 hp, rfl⟩
      · rintro ⟨hp, ht⟩
        obtain rfl : t = 1 := ht
        exact ⟨(h x).2 hp, rfl⟩
    · obtain ⟨x, t⟩ := p
      obtain rfl : t = 1 := hp.2
      exact h1 x
  have htype : Surface.IsOfType (toBall '' S) g 1 0 ↔ Surface.IsOfType S g 1 0 := by
    have e : S ≃ₜ toBall '' S := chart.homeomorphOfImageSubsetSource hsrc rfl
    exact ⟨fun h => h.of_homeomorph e.symm, fun h => h.of_homeomorph e⟩
  rw [Knot.IsSliceSurface, exists_chart_iff hS, hsphere, htype]
  exact ⟨fun h => ⟨⟨isCompact_iff_compactSpace.2 h.2.2.compactSpace, h.1, h.2.1⟩, h.2.2⟩,
    fun h => ⟨h.1.exists_chart, h.1.mem_top_iff, h.2⟩⟩

/-- Value. Every knot bounds a surface in the half-space. -/
theorem exists_isHalfSpaceSurface (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ S, IsHalfSpaceSurface K S := by
  obtain ⟨T, g, h⟩ := Knot.exists_isSliceSurface (K := K.toSphere)
  have hT {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ T) : ‖y‖ ≤ 1 := by
    obtain ⟨φ, hyφ, -, -, hB, hS⟩ := h.1 y hy
    have h1 : φ y ∈ φ.target ∩ {z | 0 ≤ z 0 ∧ z 2 = 0 ∧ z 3 = 0} := hS ▸ ⟨y, ⟨hyφ, hy⟩, rfl⟩
    have h2 : φ y ∈ φ '' (φ.source ∩ Metric.closedBall 0 1) := hB ▸ ⟨h1.1, h1.2.1⟩
    obtain ⟨z, ⟨hzs, hz⟩, hzy⟩ := h2
    rw [φ.injOn hzs hyφ hzy] at hz
    exact mem_closedBall_zero_iff.1 hz
  -- the surface misses the pole
  have hc {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ T) : codenom y ≠ 0 := by
    intro h0
    unfold codenom at h0
    have h3 : y 3 = 1 := by
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (1 - y 3)]
    have h4 : ‖y‖ = 1 := by
      refine le_antisymm (hT hy) ?_
      have := Knot.norm_sq_eq_sum_four y
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), norm_nonneg y]
    obtain ⟨z, hz, rfl⟩ : y ∈ Subtype.val '' K.toSphere.carrier :=
      h.2.1 ▸ ⟨hy, mem_sphere_zero_iff_norm.2 h4⟩
    exact K.apply_three_ne_one_of_mem_carrier_toSphere hz h3
  have hS : ofBall '' T ⊆ {p | p.2 ≤ 1} := by
    rintro _ ⟨y, hy, rfl⟩
    refine (norm_toBall_le_one_iff (chart.map_target (hc hy))).1 ?_
    exact (congrArg norm (toBall_ofBall (hc hy))).trans_le (hT hy)
  refine ⟨_, ((isSliceSurface_image_iff hS g).1 ?_).1⟩
  rwa [image_image, image_congr (fun y hy => toBall_ofBall (hc hy)), image_id']

/-- Value. The unit circle of a plane of `ℝ³` bounds a hemisphere in the half-space. -/
theorem isHalfSpaceSurface_hemisphere : IsHalfSpaceSurface Knot.unknot
    {p | p.1 2 = 0 ∧ p.1 0 ^ 2 + p.1 1 ^ 2 + (1 - p.2) ^ 2 = 1 ∧ p.2 ≤ 1} :=
  ⟨isCompact_hemisphere, fun _ => exists_chart_hemisphere, fun x => by
    simp [Knot.mem_carrier_unknot_iff, and_comm]⟩

/-- Non-example. The surface leaves the boundary level along a link with a component.  So a set
that lies in this level, such as the link itself, is not a surface in the half-space. -/
theorem IsHalfSpaceSurface.exists_snd_lt_one (h : IsHalfSpaceSurface L S) [NeZero n] :
    ∃ p ∈ S, p.2 < 1 := by
  have hp : (L 0 0, (1 : ℝ)) ∈ S := (h.mem_top_iff _).2 (L.apply_mem_carrier 0 0)
  obtain ⟨φ, hpφ, -, -, hB, hS⟩ := h.exists_chart _ hp
  set y := φ (L 0 0, 1)
  have hy : y ∈ φ.target ∩ {z | 0 ≤ z 0 ∧ z 2 = 0 ∧ z 3 = 0} := hS ▸ ⟨_, ⟨hpφ, hp⟩, rfl⟩
  -- a point of the half-plane near `y`, away from its edge
  have hc : Filter.Tendsto (fun ε : ℝ => y + ε • EuclideanSpace.single 0 1) (nhdsWithin 0 (Ioi 0))
      (nhds y) := by
    have : Continuous fun ε : ℝ => y + ε • EuclideanSpace.single 0 1 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε, hε0⟩ := ((hc.eventually (φ.open_target.mem_nhds hy.1)).and
    self_mem_nhdsWithin).exists
  obtain ⟨q, ⟨hqφ, hq⟩, hqy⟩ : y + ε • EuclideanSpace.single 0 1 ∈ φ '' (φ.source ∩ S) := by
    rw [hS]
    refine ⟨hε, ?_, ?_, ?_⟩
    · simpa using add_nonneg hy.2.1 (le_of_lt hε0)
    · simpa using hy.2.2.1
    · simpa using hy.2.2.2
  refine ⟨q, hq, lt_of_le_of_ne (h.snd_le_one q hq) fun hq1 => ?_⟩
  -- all points near `q` lie in the half-space
  have hU : IsOpen (φ.source ∩ φ ⁻¹' {z | 0 < z 0}) :=
    φ.isOpen_inter_preimage (isOpen_lt continuous_const (by fun_prop))
  have hqU : q ∈ φ.source ∩ φ ⁻¹' {z | 0 < z 0} := by
    refine ⟨hqφ, ?_⟩
    rw [mem_preimage, hqy]
    simpa using add_pos_of_nonneg_of_pos hy.2.1 hε0
  have hd : Filter.Tendsto (fun δ : ℝ => (q.1, q.2 + δ)) (nhdsWithin 0 (Ioi 0)) (nhds q) := by
    have : Continuous fun δ : ℝ => (q.1, q.2 + δ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδ0⟩ := ((hd.eventually (hU.mem_nhds hqU)).and self_mem_nhdsWithin).exists
  obtain ⟨r, ⟨hrφ, hr⟩, hrq⟩ : φ (q.1, q.2 + δ) ∈ φ '' (φ.source ∩ {r | r.2 ≤ 1}) :=
    hB ▸ ⟨φ.map_source hδ.1, le_of_lt (show 0 < φ (q.1, q.2 + δ) 0 from hδ.2)⟩
  rw [φ.injOn hrφ hδ.1 hrq] at hr
  have h1 : q.2 + δ ≤ 1 := hr
  have h2 : 0 < δ := hδ0
  linarith

/-- Non-example. A plane below the height `1` has no boundary, but it is not compact, so it is no
surface of the empty link. -/
theorem not_isHalfSpaceSurface_plane : ¬ IsHalfSpaceSurface L {p | p.1 2 = 0 ∧ p.2 = 0} := by
  intro h
  obtain ⟨r, hr⟩ := h.isCompact.isBounded.subset_closedBall 0
  have := hr (show ((EuclideanSpace.single 0 (|r| + 1) : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)) ∈ _ by
    simp)
  rw [mem_closedBall_zero_iff] at this
  have h1 := (norm_fst_le _).trans this
  rw [PiLp.norm_single, Real.norm_eq_abs] at h1
  have := le_abs_self (|r| + 1)
  have := le_abs_self r
  linarith

end Published3
