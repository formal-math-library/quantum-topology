import Canon.Hyperbolic.CompactCore
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Lemmas.Hyperbolic.HalfSpaceRegions
import Canon.Lemmas.Links.Hyperbolic.Busemann
import Canon.Published3.Hyperbolic.CuspNeighbourhood
import Canon.Published3.Hyperbolic.Horoball

/-!
# Tests for horoballs of hyperbolic 3-space

* Values: the horoballs about infinity are the regions above horizontal planes, and the horoballs
  about a point of the plane at infinity are Euclidean balls tangent to the plane at this point.
* Links: the horoballs of height one are those of `Hyperbolic.horoball`, bounded by the horospheres
  of `Hyperbolic.horosphere`, and the horoballs of a cusp cover its neighbourhoods.  In the
  half-space model the horoballs are those of the Busemann functions,
  `Published.Hyperbolic.horoball`.
* Properties: isometries carry horoballs to horoballs, horoballs are convex, and the horospheres of
  the heights `T` and `T'` about one point have the distance `|log T - log T'|`. -/

namespace Published3.Hyperbolic.HoroballSanity

open _root_.Hyperbolic Matrix Complex

/-- The horoballs about the point at infinity are the regions above horizontal planes. -/
theorem horoball_one (T : ℝ) : horoball 1 T = {p | T < p.t} :=
  Set.image_id _

/-- A point lies in a horoball when its height in the coordinate is large. -/
theorem mem_horoball (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (T : ℝ) (p : UpperHalfSpace) :
    p ∈ horoball g T ↔ T < (g⁻¹ p).t := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [← IsometryEquiv.mul_apply, inv_mul_cancel]
  · exact fun h => ⟨_, h, by rw [← IsometryEquiv.mul_apply, mul_inv_cancel]; rfl⟩

/-- An isometry carries horoballs to horoballs. -/
theorem image_horoball (f g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (T : ℝ) :
    f '' horoball g T = horoball (f * g) T :=
  Set.image_image _ _ _

/-- The horoballs about a point `a / c` of the complex plane are the Euclidean balls tangent to the
plane at this point. -/
theorem mem_horoball_moebius (g : SpecialLinearGroup (Fin 2) ℂ) (hg : g 1 0 ≠ 0) {T : ℝ}
    (hT : 0 < T) (p : UpperHalfSpace) : p ∈ horoball (moebius g) T ↔
      normSq (p.z - g 0 0 / g 1 0) + (p.t - 1 / (2 * T * normSq (g 1 0))) ^ 2 <
        (1 / (2 * T * normSq (g 1 0))) ^ 2 := by
  have hN : 0 < normSq (g 1 0) := normSq_pos.2 hg
  have ht := p.t_pos
  have h0 := normSq_nonneg (p.z - g 0 0 / g 1 0)
  have h1 : ((moebius g)⁻¹ p).t =
      p.t / (normSq (g 1 0) * (normSq (p.z - g 0 0 / g 1 0) + p.t ^ 2)) := by
    have h2 : -g 1 0 * p.z + g 0 0 = -(g 1 0 * (p.z - g 0 0 / g 1 0)) := by
      rw [mul_sub, mul_div_cancel₀ _ hg]
      ring
    have h3 : (moebius g⁻¹ p).t = p.t / (normSq (-g 1 0 * p.z + g 0 0) +
        normSq (-g 1 0) * p.t ^ 2) := by
      change (UpperHalfSpace.mk _ _ _).t = _
      rw [UpperHalfSpace.mk_t, SpecialLinearGroup.SL2_inv_expl]
      rfl
    rw [← map_inv, h3, h2, normSq_neg, normSq_neg, normSq_mul, mul_add]
  rw [mem_horoball, h1, lt_div_iff₀ (by positivity), sub_sq, ← sub_pos, ← sub_pos (b := _ + _)]
  have h4 : (1 / (2 * T * normSq (g 1 0))) ^ 2 - (normSq (p.z - g 0 0 / g 1 0) + (p.t ^ 2 -
      2 * p.t * (1 / (2 * T * normSq (g 1 0))) + (1 / (2 * T * normSq (g 1 0))) ^ 2)) =
      (p.t - T * (normSq (g 1 0) * (normSq (p.z - g 0 0 / g 1 0) + p.t ^ 2))) /
        (T * normSq (g 1 0)) := by
    field_simp
    ring
  rw [h4, div_pos_iff_of_pos_right (by positivity)]

/-- The horoballs of height one are those of `Hyperbolic.horoball`. -/
theorem horoball_moebius_one (g : SpecialLinearGroup (Fin 2) ℂ) :
    horoball (moebius g) 1 = _root_.Hyperbolic.horoball g :=
  rfl

/-- In the half-space model the horoballs are those of the Busemann functions. -/
theorem image_horoball_upperHalfSpaceIsometryEquiv (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (p : UpperHalfSpace) : upperHalfSpaceIsometryEquiv '' horoball g p.t =
      Published.Hyperbolic.horoball
        (Published.Hyperbolic.boundaryMap (conjUpperHalfSpace g) OnePoint.infty)
        (upperHalfSpaceIsometryEquiv (g p)) := by
  rw [← conjUpperHalfSpace_apply, ← Published.Hyperbolic.image_horoball, horoball, Set.image_image]
  simp only [← conjUpperHalfSpace_apply]
  rw [← Set.image_image (conjUpperHalfSpace g)]
  congr 1
  ext x
  obtain ⟨y, rfl⟩ := upperHalfSpaceIsometryEquiv.surjective x
  rw [upperHalfSpaceIsometryEquiv.injective.mem_set_image, Published.Hyperbolic.mem_horoball_infty]
  rfl

/-- The horoballs of height `T` in the coordinate `g` are bounded by the surface of height `T` in
this coordinate. -/
theorem frontier_horoball (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (T : ℝ) :
    frontier (horoball g T) = g '' {p | p.t = T} := by
  have h : frontier {p : UpperHalfSpace | T < p.t} = {p | p.t = T} := by
    have h := (isOpenMap_snd.comp UpperHalfSpace.isOpenEmbedding_coords.isOpenMap
      ).preimage_frontier_eq_frontier_preimage
        (continuous_snd.comp UpperHalfSpace.continuous_coords) (Set.Ioi T)
    rw [frontier_Ioi] at h
    exact h.symm
  exact (g.toHomeomorph.image_frontier _).symm.trans (congrArg (g '' ·) h)

/-- The horoballs of height one are bounded by the horospheres of `Hyperbolic.horosphere`. -/
theorem frontier_horoball_one (g : SpecialLinearGroup (Fin 2) ℂ) :
    frontier (horoball (moebius g) 1) = horosphere g :=
  frontier_horoball _ _

/-- The neighbourhoods of a cusp are covered by horoballs. -/
theorem image_proj_horoball {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    {g : SpecialLinearGroup (Fin 2) ℂ} (hg : S.IsCuspHoroball g) (T : ℝ) :
    S.proj '' horoball (moebius g) T = cuspNeighbourhood S hg T :=
  rfl

/-- Horoballs are convex: they contain the geodesic segment of two of their points. -/
theorem mem_horoball_of_dist_add_eq {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} {T : ℝ}
    {p q x : UpperHalfSpace} (hp : p ∈ horoball g T) (hq : q ∈ horoball g T)
    (h : dist p x + dist x q = dist p q) : x ∈ horoball g T := by
  rw [mem_horoball] at *
  obtain ⟨m, hm⟩ : ∃ m, m = min (g⁻¹ p).t (g⁻¹ q).t := ⟨_, rfl⟩
  have h0 : 0 < m := hm ▸ lt_min (g⁻¹ p).t_pos (g⁻¹ q).t_pos
  have h1 : T < m := hm ▸ lt_min hp hq
  let f := UpperHalfSpace.similarity (LinearIsometryEquiv.refl ℝ ℂ) m⁻¹ (inv_pos.2 h0) 0 * g⁻¹
  have hf (y : UpperHalfSpace) : 1 ≤ (f y).t ↔ m ≤ (g⁻¹ y).t :=
    (le_inv_mul_iff₀' h0).trans (by simp)
  have h2 := UpperHalfSpace.one_le_t_of_dist_add_eq (p := f p) (q := f q) (x := f x)
    ((hf p).2 (hm ▸ min_le_left _ _)) ((hf q).2 (hm ▸ min_le_right _ _))
    (by rw [f.dist_eq, f.dist_eq, f.dist_eq, h])
  exact h1.trans_le ((hf x).1 h2)

/-- The horospheres of the heights `S` and `T` about one point have the distance `|log S - log T|`.
-/
theorem infDist_horosphere (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) {S T : ℝ} (hT : 0 < T)
    {p : UpperHalfSpace} (hp : p ∈ frontier (horoball g S)) :
    Metric.infDist p (frontier (horoball g T)) = |Real.log S - Real.log T| := by
  rw [frontier_horoball] at *
  obtain ⟨q, rfl, rfl⟩ := hp
  have h : (g '' {p | p.t = T}).Nonempty := ⟨_, UpperHalfSpace.mk 0 T hT, rfl, rfl⟩
  refine le_antisymm ?_ ((Metric.le_infDist h).2 ?_)
  · have h1 : g (UpperHalfSpace.mk q.z T hT) ∈ g '' {p | p.t = T} := ⟨_, rfl, rfl⟩
    refine (Metric.infDist_le_dist_of_mem h1).trans (le_of_eq ?_)
    rw [g.dist_eq, ← Real.log_div q.t_pos.ne' hT.ne', dist_comm]
    exact dist_mk_mk_of_z_eq q.z hT q.t_pos
  · rintro _ ⟨y, rfl, rfl⟩
    rw [g.dist_eq]
    exact UpperHalfSpace.abs_log_t_sub_log_t_le q y

end Published3.Hyperbolic.HoroballSanity
