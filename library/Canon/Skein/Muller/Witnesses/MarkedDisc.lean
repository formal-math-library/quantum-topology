/-
The arcs between the marked points of the disc with three marked points.
-/
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Surface.IdealTriangulation.Vertex
import Canon.Surface.IdealTriangulation.Witnesses.Disc

/-!
# The three arcs of the marked disc

The closed disc with the three marked points `(1, 0)`, `(-3/5, 4/5)`, `(-3/5, -4/5)` on its
boundary circle is cut into one ideal triangle by `Surface.MarkedDisc.triangulation`.  Each edge
of this triangulation is an arc of the boundary circle between two consecutive marked points.
Pushed into the disc it becomes the chord between these points, and the vertical band over the
chord is a tangle of the marked disc.  This file constructs the three bands and reads the chords
in the triangle, which is what the class of an edge in the skein algebra of a marked surface
asks for.

## Main definitions and statements

* `Skein.MarkedDisc.arc k`: the chord from the marked point `k` to the marked point `k + 1`, as a
  curve of the closed disc.
* `Skein.MarkedDisc.isTangleParam_arc`, `Skein.MarkedDisc.arcTangleOpens`: the vertical band
  over the chord is a boundary tangle with its two ends over marked points.
* `Skein.MarkedDisc.lift k`: the chord read in the ideal triangle; `lift_pos`, `injOn_lift`,
  `tendsto_lift_zero`, `tendsto_lift_one`, `verticalBand_arc_fst`: it runs through the interior
  of the triangle from the vertex `k` to the vertex `k + 1`, under the band.
* `Skein.MarkedDisc.not_transGen_cornerGlued`: the three corners of the triangle are at three
  different marked points.
-/

open scoped Manifold ContDiff Topology
open Manifold Set

noncomputable section

namespace Skein

namespace MarkedDisc

open Surface Surface.MarkedDisc Surface.DiscTriangle

/-! ### The chords between the marked points -/

/-- The three marked points of the disc, as vectors of the plane: `(1, 0)`, `(-3/5, 4/5)` and
`(-3/5, -4/5)`. -/
def vert : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, 0], !₂[-(3 / 5), 4 / 5], !₂[-(3 / 5), -(4 / 5)]]

/-- The marked points lie on the unit circle. -/
theorem vert_sq (k : Fin 3) : vert k 0 ^ 2 + vert k 1 ^ 2 = 1 := by
  fin_cases k <;> simp [vert] <;> norm_num

/-- The square of the distance between two consecutive marked points. -/
def gap (k : Fin 3) : ℝ :=
  (vert k 0 - vert (k + 1) 0) ^ 2 + (vert k 1 - vert (k + 1) 1) ^ 2

/-- Two consecutive marked points are different. -/
theorem gap_pos (k : Fin 3) : 0 < gap k := by
  fin_cases k <;> simp [gap, vert] <;> norm_num

/-- The chord from the marked point `k` to the marked point `k + 1`, at the parameter `t`. -/
def chord (k : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vert k + t • (vert (k + 1) - vert k)

/-- The coordinates of a point of a chord. -/
theorem chord_apply (k : Fin 3) (t : ℝ) (i : Fin 2) :
    chord k t i = vert k i + t * (vert (k + 1) i - vert k i) := by
  simp [chord]

/-- The square of the norm of a point of a chord. -/
theorem norm_chord_sq (k : Fin 3) (t : ℝ) : ‖chord k t‖ ^ 2 = 1 - t * (1 - t) * gap k := by
  rw [norm_sq_eq, chord_apply, chord_apply, gap]
  linear_combination (1 - t) * vert_sq k + t * vert_sq (k + 1)

/-- The chords are smooth curves of the plane. -/
theorem contDiff_chord (k : Fin 3) : ContDiff ℝ ∞ (chord k) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

/-- The velocity of a chord. -/
theorem hasDerivAt_chord (k : Fin 3) (t : ℝ) :
    HasDerivAt (chord k) (vert (k + 1) - vert k) t := by
  have h : HasDerivAt (fun s : ℝ => vert k + s • (vert (k + 1) - vert k))
      ((1 : ℝ) • (vert (k + 1) - vert k)) t :=
    ((hasDerivAt_id t).smul_const (vert (k + 1) - vert k)).const_add (vert k)
  rw [one_smul] at h
  exact h

/-- The velocity of a chord is not zero. -/
theorem vert_sub_ne_zero (k : Fin 3) : vert (k + 1) - vert k ≠ 0 := by
  intro h
  have h0 : vert (k + 1) 0 - vert k 0 = 0 := by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
    simpa using this
  have h1 : vert (k + 1) 1 - vert k 1 = 0 := by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
    simpa using this
  have hg := gap_pos k
  unfold gap at hg
  nlinarith

/-- A chord does not cross itself. -/
theorem chord_injective (k : Fin 3) : Function.Injective (chord k) := by
  intro t t' h
  have h0 : (t - t') • (vert (k + 1) - vert k) = 0 := by
    have : chord k t - chord k t' = 0 := sub_eq_zero.2 h
    rw [← this, chord, chord]
    module
  rcases smul_eq_zero.1 h0 with h1 | h1
  · linarith
  · exact absurd h1 (vert_sub_ne_zero k)

/-! ### The arcs of the disc between the marked points -/

/-- The parameter `t`, brought back to the interval `[0, 1]`. -/
def clamp (t : ℝ) : ℝ := max 0 (min t 1)

/-- The clamped parameter lies in `[0, 1]`. -/
theorem clamp_mem (t : ℝ) : clamp t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- Clamping does nothing on `[0, 1]`. -/
theorem clamp_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp t = t := by
  rw [clamp, min_eq_left ht.2, max_eq_right ht.1]

/-- The points of a chord at the parameters of `[0, 1]` lie in the closed disc. -/
theorem norm_chord_le {k : Fin 3} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖chord k t‖ ≤ 1 := by
  have h := norm_chord_sq k t
  have hg := gap_pos k
  have h0 := norm_nonneg (chord k t)
  have h1 : 0 ≤ t * (1 - t) * gap k :=
    mul_nonneg (mul_nonneg ht.1 (by linarith [ht.2])) hg.le
  nlinarith

/-- The arc of the closed disc from the marked point `k` to the marked point `k + 1`: the chord
between them, for the parameters of `[0, 1]`. -/
def arc (k : Fin 3) (t : ℝ) : ClosedBall 2 :=
  ClosedBall.mk (chord k (clamp t)) (norm_chord_le (clamp_mem t))

/-- The point of the plane under a point of an arc. -/
theorem arc_val (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (arc k t).val = chord k t := by
  rw [arc, ClosedBall.val_mk, clamp_of_mem ht]

/-- The arcs are continuous. -/
theorem continuous_arc (k : Fin 3) : Continuous (arc k) := by
  have h : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  exact Continuous.subtype_mk ((contDiff_chord k).continuous.comp h) _

/-- The arcs are smooth on `[0, 1]`. -/
theorem contMDiffOn_arc (k : Fin 3) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (arc k) (Icc 0 1) := by
  refine ClosedBall.contMDiffOn_of_val ?_
  exact (contDiff_chord k).contMDiff.contMDiffOn.congr fun t ht => arc_val k ht

/-- The arcs have nonzero velocity on `[0, 1]`. -/
theorem mfderivWithin_arc_ne_zero (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arc k) (Icc 0 1) t ≠ 0 := by
  intro h0
  have hval : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ClosedBall.val (arc k t) :=
    (ClosedBall.contMDiff_val (arc k t)).mdifferentiableAt (by simp)
  have harc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (arc k) (Icc 0 1) t :=
    (contMDiffOn_arc k t ht).mdifferentiableWithinAt (by simp)
  have hud : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hud
  have hchain := mfderiv_comp_mfderivWithin t hval harc huniq
  rw [h0, ContinuousLinearMap.comp_zero] at hchain
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ClosedBall.val ∘ arc k)
      (Icc 0 1) t = fderiv ℝ (chord k) t := by
    rw [mfderivWithin_eq_fderivWithin,
      ← (hasDerivAt_chord k t).differentiableAt.fderivWithin hud]
    exact fderivWithin_congr (fun s hs => arc_val k hs) (arc_val k ht)
  rw [h1, (hasDerivAt_chord k t).hasFDerivAt.fderiv] at hchain
  have h2 : (1 : ℝ) • (vert (k + 1) - vert k) = 0 := DFunLike.congr_fun hchain (1 : ℝ)
  rw [one_smul] at h2
  exact vert_sub_ne_zero k h2

/-- The arcs do not cross themselves. -/
theorem injOn_arc (k : Fin 3) : InjOn (arc k) (Icc 0 1) := by
  intro t ht t' ht' h
  apply chord_injective k
  rw [← arc_val k ht, ← arc_val k ht', h]

/-- An arc meets the boundary circle exactly at its two ends. -/
theorem arc_mem_boundary_iff (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arc k t ∈ (𝓡∂ 2).boundary (ClosedBall 2) ↔ t = 0 ∨ t = 1 := by
  rw [ClosedBall.boundary_eq]
  change ‖(arc k t).val‖ = 1 ↔ _
  rw [arc_val k ht]
  have h := norm_chord_sq k t
  have hg := gap_pos k
  have h0 := norm_nonneg (chord k t)
  constructor
  · intro h1
    rw [h1] at h
    have h2 : t * (1 - t) * gap k = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · exact Or.inl h4
      · exact Or.inr (by linarith)
    · exact absurd h3 hg.ne'
  · rintro (rfl | rfl)
    · have : ‖chord k 0‖ ^ 2 = 1 := by rw [h]; ring
      nlinarith
    · have : ‖chord k 1‖ ^ 2 = 1 := by rw [h]; ring
      nlinarith

/-- The points of an arc other than its two ends lie in the open disc. -/
theorem norm_arc_lt {k : Fin 3} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ‖(arc k t).val‖ < 1 := by
  rw [arc_val k ⟨ht.1.le, ht.2.le⟩]
  have h := norm_chord_sq k t
  have hg := gap_pos k
  have h0 := norm_nonneg (chord k t)
  have h1 : 0 < t * (1 - t) * gap k := mul_pos (mul_pos ht.1 (by linarith [ht.2])) hg
  nlinarith

/-- The two ends of an arc are the marked points `k` and `k + 1`. -/
theorem arc_zero_val (k : Fin 3) : (arc k 0).val = vert k := by
  rw [arc_val k ⟨le_rfl, zero_le_one⟩, chord, zero_smul, add_zero]

/-- The end of an arc is the marked point `k + 1`. -/
theorem arc_one_val (k : Fin 3) : (arc k 1).val = vert (k + 1) := by
  rw [arc_val k ⟨zero_le_one, le_rfl⟩, chord, one_smul, add_sub_cancel]

/-- A point of the disc over one of the three marked points of the plane is a marked point. -/
theorem mem_marks_of_val_eq_vert {y : ClosedBall 2} (k : Fin 3) (h : y.val = vert k) :
    y ∈ marks := by
  fin_cases k
  · exact Or.inl ⟨by rw [h]; rfl, by rw [h]; rfl⟩
  · exact Or.inr (Or.inl ⟨by rw [h]; rfl, by rw [h]; rfl⟩)
  · exact Or.inr (Or.inr ⟨by rw [h]; rfl, by rw [h]; rfl⟩)

/-- The vertical band of half-width `1` over the arc from the marked point `k` to the marked
point `k + 1`, rising from the height `0` to the height `3`, is a boundary tangle with ends over
the marked points. -/
theorem isTangleParam_arc (k : Fin 3) :
    IsTangleParam (𝓡∂ 2) ((opens : Set (ClosedBall 2))ᶜ) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (arc k) (fun t => 3 * t) 1) := by
  rw [compl_opens]
  refine isTangleParam_verticalArc _ (contMDiffOn_arc k)
    (fun t ht => mfderivWithin_arc_ne_zero k ht) (contDiff_const.mul contDiff_id).contDiffOn
    zero_lt_one (injOn_arc k) (fun t ht => arc_mem_boundary_iff k ht)
    (mem_marks_of_val_eq_vert k (arc_zero_val k))
    (mem_marks_of_val_eq_vert (k + 1) (arc_one_val k)) fun _ => ?_
  norm_num

/-- The arc from the marked point `k` to the marked point `k + 1`, as a tangle of the marked
disc. -/
def arcTangleOpens (k : Fin 3) :
    MarkedTangle (𝓡∂ 2) ((opens : Set (ClosedBall 2))ᶜ) :=
  arcTangle (isTangleParam_arc k) () ()

/-- The points of an arc other than its two ends are not marked points. -/
theorem arc_mem_opens {k : Fin 3} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : arc k t ∈ opens := by
  intro h
  have h1 := marks_subset_boundary h
  rw [ClosedBall.boundary_eq] at h1
  exact (norm_arc_lt ht).ne h1

/-- An arc read in the ideal triangle: the point of the triangle over the point of the arc at
the parameter `t`, for `0 < t < 1`. -/
def lift (k : Fin 3) (t : ℝ) : idealTriangle :=
  if h : t ∈ Ioo (0 : ℝ) 1 then ofOpens ⟨arc k t, arc_mem_opens h⟩ else basePoint

/-- The face map carries the lifted arc to the arc. -/
theorem toOpens_lift (k : Fin 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (toOpens (lift k t) : ClosedBall 2) = arc k t := by
  unfold lift
  rw [dif_pos ht]
  exact congrArg Subtype.val (triangleHomeomorph.apply_symm_apply ⟨arc k t, arc_mem_opens ht⟩)

/-- The barycentric coordinates of the lifted arc. -/
theorem lift_coe (k : Fin 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (lift k t : Fin 3 → ℝ) = (simplexHomeomorph.symm (arc k t)).1 := by
  unfold lift
  rw [dif_pos ht]
  rfl

/-- The lifted arc runs through the interior of the triangle. -/
theorem lift_pos (k : Fin 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (i : Fin 3) :
    0 < (lift k t : Fin 3 → ℝ) i := by
  have hne : (lift k t : Fin 3 → ℝ) 0 * (lift k t : Fin 3 → ℝ) 1 *
      (lift k t : Fin 3 → ℝ) 2 ≠ 0 := by
    intro h
    have h1 := (norm_toDisc_eq_one_iff (toSimplex (lift k t))).2 h
    have h2 : toDisc (toSimplex (lift k t)) = arc k t := toOpens_lift k ht
    rw [h2] at h1
    exact (norm_arc_lt ht).ne h1
  have hnn := idealTriangle_nonneg (lift k t).2 i
  refine lt_of_le_of_ne hnn fun h => hne ?_
  fin_cases i
  · change 0 = (lift k t : Fin 3 → ℝ) 0 at h
    rw [← h]
    ring
  · change 0 = (lift k t : Fin 3 → ℝ) 1 at h
    rw [← h]
    ring
  · change 0 = (lift k t : Fin 3 → ℝ) 2 at h
    rw [← h]
    ring

/-- The lifted arc does not cross itself. -/
theorem injOn_lift (k : Fin 3) : InjOn (lift k) (Ioo 0 1) := by
  intro t ht t' ht' h
  have h1 : arc k t = arc k t' := by
    rw [← toOpens_lift k ht, ← toOpens_lift k ht', h]
  exact injOn_arc k ⟨ht.1.le, ht.2.le⟩ ⟨ht'.1.le, ht'.2.le⟩ h1

/-- The vertex `k` of the closed triangle. -/
def vertexPoint (k : Fin 3) : stdSimplex ℝ (Fin 3) :=
  ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩

/-- The vertex `k` of the closed triangle goes to the marked point `k`. -/
theorem toDisc_vertexPoint (k : Fin 3) : (toDisc (vertexPoint k)).val = vert k := by
  ext i
  fin_cases k
  · have h := disc_vertex_zero (x := Pi.single (0 : Fin 3) (1 : ℝ)) (by simp) (by simp) (by simp)
    fin_cases i
    · exact h.1.trans (by simp [vert])
    · exact h.2.trans (by simp [vert])
  · have h := disc_vertex_one (x := Pi.single (1 : Fin 3) (1 : ℝ)) (by simp) (by simp) (by simp)
    fin_cases i
    · exact h.1.trans (by simp [vert])
    · exact h.2.trans (by simp [vert])
  · have h := disc_vertex_two (x := Pi.single (2 : Fin 3) (1 : ℝ)) (by simp) (by simp) (by simp)
    fin_cases i
    · exact h.1.trans (by simp [vert])
    · exact h.2.trans (by simp [vert])

/-- The point of the closed triangle over the start of an arc is the vertex `k`. -/
theorem symm_arc_zero (k : Fin 3) : simplexHomeomorph.symm (arc k 0) = vertexPoint k := by
  rw [Homeomorph.symm_apply_eq, simplexHomeomorph_apply]
  exact ClosedBall.ext ((arc_zero_val k).trans (toDisc_vertexPoint k).symm)

/-- The point of the closed triangle over the end of an arc is the vertex `k + 1`. -/
theorem symm_arc_one (k : Fin 3) : simplexHomeomorph.symm (arc k 1) = vertexPoint (k + 1) := by
  rw [Homeomorph.symm_apply_eq, simplexHomeomorph_apply]
  exact ClosedBall.ext ((arc_one_val k).trans (toDisc_vertexPoint (k + 1)).symm)

/-- The barycentric coordinates of the point of the closed triangle over a point of an arc
depend continuously on the parameter. -/
theorem continuous_symm_arc (k i : Fin 3) :
    Continuous fun t : ℝ => (simplexHomeomorph.symm (arc k t)).1 i :=
  (continuous_apply i).comp
    (continuous_subtype_val.comp (simplexHomeomorph.symm.continuous.comp (continuous_arc k)))

/-- The lifted arc leaves the vertex `k` of the triangle. -/
theorem tendsto_lift_zero (k : Fin 3) :
    Filter.Tendsto (fun t => (lift k t : Fin 3 → ℝ) k) (𝓝[>] 0) (𝓝 1) := by
  have h1 : (simplexHomeomorph.symm (arc k 0)).1 k = 1 := by
    rw [symm_arc_zero]
    simp [vertexPoint]
  have h2 := (continuous_symm_arc k k).tendsto 0
  rw [h1] at h2
  refine (tendsto_nhdsWithin_of_tendsto_nhds h2).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [lift_coe k ht]

/-- The lifted arc arrives at the vertex `k + 1` of the triangle. -/
theorem tendsto_lift_one (k : Fin 3) :
    Filter.Tendsto (fun t => (lift k t : Fin 3 → ℝ) (k + 1)) (𝓝[<] 1) (𝓝 1) := by
  have h1 : (simplexHomeomorph.symm (arc k 1)).1 (k + 1) = 1 := by
    rw [symm_arc_one]
    simp [vertexPoint]
  have h2 := (continuous_symm_arc k (k + 1)).tendsto 1
  rw [h1] at h2
  refine (tendsto_nhdsWithin_of_tendsto_nhds h2).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
  rw [lift_coe k ht]

/-- The vertical band over an arc lies over the image of the lifted arc under the face map. -/
theorem verticalBand_arc_fst (k : Fin 3) (η : ℝ → ℝ) (r : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (s : ℝ) :
    (verticalBand (arc k) η r (t, s)).1 = (triangulation.faceMap () (lift k t) : ClosedBall 2) :=
  (toOpens_lift k ht).symm

/-! ### The corners of the triangle -/

/-- No two corners of the single triangle are glued. -/
theorem not_cornerGlued (p q : Unit × Fin 3) : ¬ Surface.CornerGlued triangulation.side p q := by
  rintro ⟨hne, hs⟩
  exact hne (Prod.ext rfl hs)

/-- No chain of glued corners joins two corners of the single triangle. -/
theorem not_transGen_cornerGlued (p q : Unit × Fin 3) :
    ¬ Relation.TransGen (fun p q => Surface.CornerGlued triangulation.side q p) p q := by
  intro h
  obtain ⟨r, -, hr⟩ := Relation.TransGen.tail'_iff.1 h
  exact not_cornerGlued _ _ hr

end MarkedDisc

end Skein
