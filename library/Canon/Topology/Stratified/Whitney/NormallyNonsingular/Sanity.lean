/-
Tests for normally nonsingular inclusions.
-/
import Canon.Lemmas.ComplementaryLemmas.NormallyNonsingular.CrossingPlanes
import Canon.Lemmas.ComplementaryLemmas.NormallyNonsingular.CutHalfPlane
import Canon.Topology.Stratified.Whitney.NormallyNonsingular
import Canon.Topology.Stratified.Whitney.Sanity

/-!
# Tests for normally nonsingular inclusions

* Two planes crossing in a line, cut by a plane across the line: a normally nonsingular inclusion
  of codimension `1`, with five strata.
* The `x`-axis of the plane has codimension `1`, and not `0`.
* The surface `x² + y² = t² x` has no normally nonsingular inclusion of codimension `1` at the
  origin, although the plane `t = 0` is transverse to its axis and to the rest of it.
* The half plane `0 ≤ x` without the ray `x = t > 0` is not locally closed, and its half line
  `t = 0` is not normally nonsingular in it.
-/

namespace WhitneySanity

open Set Topology
open scoped Manifold ContDiff

/-- The image of the only stratum of the plane. -/
theorem image_trivialStratification (a : Unit) : Subtype.val '' ((trivialStratification
    (univ : Set (ℝ × ℝ)) ⟨0, trivial⟩).strat ⁻¹' {a}) = univ := by
  rw [trivialStratification_preimage, image_univ, Subtype.range_coe]

/-- The whole plane is normally nonsingular of codimension `0` in itself. -/
theorem isNormallyNonsingularInclusion_univ_zero :
    IsNormallyNonsingularInclusion ℝ (ℝ × ℝ) (univ : Set (ℝ × ℝ)) univ 0 := by
  refine ⟨isClosed_univ.isLocallyClosed, isClosed_univ, Unit, trivialStratification _ ⟨0, trivial⟩,
    fun a => ?_, fun a b h => (h (Subsingleton.elim a b)).elim, univ,
    fun y _ => isSubmanifoldAt_univ _ y, (inter_univ _).symm, fun a y _ => ?_⟩
  · rw [image_trivialStratification]; exact fun y _ => ⟨0, isSubmanifoldAt_univ _ y⟩
  · rw [tangentPlaneIn_univ, top_sup_eq]

/-- The `x`-axis is normally nonsingular of codimension `1` in the plane. -/
theorem isNormallyNonsingularInclusion_xAxis :
    IsNormallyNonsingularInclusion ℝ (ℝ × ℝ) univ xAxis 1 := by
  refine ⟨isClosed_univ.isLocallyClosed,
    (isClosed_eq continuous_snd continuous_const).preimage continuous_subtype_val, Unit,
    trivialStratification _ ⟨0, trivial⟩, fun a => ?_,
    fun a b h => (h (Subsingleton.elim a b)).elim, xAxis, fun y _ => isSubmanifoldAt_xAxis _,
    (univ_inter _).symm, fun a y _ => ?_⟩
  · rw [image_trivialStratification]; exact fun y _ => ⟨0, isSubmanifoldAt_univ _ y⟩
  · rw [image_trivialStratification, tangentPlaneIn_univ, sup_top_eq]

/-- The `x`-axis is not normally nonsingular of codimension `0` in the plane, for any
stratification: a submanifold of codimension `0` is open. -/
theorem not_isNormallyNonsingularInclusion_xAxis_zero :
    ¬ IsNormallyNonsingularInclusion ℝ (ℝ × ℝ) univ {p : ℝ × ℝ | p.2 = 0} 0 := by
  rintro ⟨-, -, ι, S, -, -, N, hN, hX, -⟩
  rw [univ_inter] at hX
  subst hX
  have hopen : IsOpen {p : ℝ × ℝ | p.2 = 0} := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    obtain ⟨e, -, hye, F, hF, himg⟩ := hN y hy
    have hF' : F = ⊤ := Submodule.Quotient.subsingleton_iff.1 (rank_zero_iff.1 (by simpa using hF))
    rw [hF', Submodule.top_coe, inter_univ] at himg
    refine Filter.mem_of_superset (e.open_source.mem_nhds hye) fun z hz => ?_
    have hz' : e z ∈ e '' (e.source ∩ {p : ℝ × ℝ | p.2 = 0}) := by
      rw [himg]; exact e.map_source hz
    obtain ⟨w, ⟨hw, hwN⟩, hwz⟩ := hz'
    exact e.injOn hw hz hwz ▸ hwN
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 rfl
  have hmem : ((0 : ℝ), ε / 2) ∈ Metric.ball (0 : ℝ × ℝ) ε := by
    simp only [mem_ball_zero_iff, Prod.norm_mk, norm_zero, Real.norm_eq_abs]
    rw [abs_of_pos (half_pos hε), max_eq_right (half_pos hε).le]
    exact half_lt_self hε
  exact (half_pos hε).ne' (hball hmem)

end WhitneySanity

namespace ComplementaryLemmas.NormallyNonsingular

open Set

/-- **Two planes that cross in a line**, cut by the plane of height `0`: the cross in which they
meet it is normally nonsingular of codimension `1`.  The strata are the line and four half
planes. -/
theorem isNormallyNonsingularInclusion_crossing :
    IsNormallyNonsingularInclusion ℝ (ℝ × ℝ × ℝ) crossing (crossing ∩ {p | p.2.2 = 0}) 1 :=
  ⟨(isClosed_eq (continuous_fst.mul (continuous_fst.comp continuous_snd))
      continuous_const).isLocallyClosed, by
      rw [Subtype.preimage_coe_self_inter]
      exact (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const).preimage
        continuous_subtype_val,
    _, crossingStratification, isSubmanifold_crossing, fun α β _ => whitneyCondition_crossing α β,
    _, fun y _ => isSubmanifoldAt_plane y, rfl, isTransverseTo_crossing⟩

/-- The origin is **not normally nonsingular** of codimension `1` in the surface
`x² + y² = t² x`, which is no line near the origin.  The plane `t = 0` meets the surface in the
origin alone and is transverse to its axis and to the smooth rest, but these two strata do not
satisfy Whitney's condition. -/
theorem not_isNormallyNonsingularInclusion_circles :
    ¬ IsNormallyNonsingularInclusion ℝ (ℝ × ℝ × ℝ) circles {0} 1 :=
  fun ⟨_, _, _, S, hS, hW, _, hN, hX, hT⟩ => not_slice_circles S hS hW hN hX hT

/-- The half line `t = 0` is **not normally nonsingular** in the half plane `0 ≤ x` without the ray
`x = t > 0`, which is no bundle of lines near the origin.  The half plane without the ray has a
Whitney stratification and the line `t = 0` is transverse to it, but it is not locally closed. -/
theorem not_isNormallyNonsingularInclusion_cutHalfPlane : ¬ IsNormallyNonsingularInclusion ℝ (ℝ × ℝ)
    cutHalfPlane (cutHalfPlane ∩ {p | p.2 = 0}) 1 :=
  fun h => not_isLocallyClosed_cutHalfPlane h.1

end ComplementaryLemmas.NormallyNonsingular
