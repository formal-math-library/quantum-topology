/-
The parabola arcs in the skein module of the half-plane: smoothings of the two crossing arcs.
-/
import Canon.Lemmas.SurfaceDiagram.Parabolas
import Canon.Lemmas.SurfaceDiagram.Bracket

/-!
# The two crossing arcs and their smoothings

The two-arc diagram of `Canon.Lemmas.SurfaceDiagram.Parabolas` has one crossing, whose
marked pair of corners is the region on the same side of both parabolas.  This file locates the
two smoothings of a Kauffman triple over it: the first smoothing stays out of the marked corners
and the second one passes through them, whatever the chart of the triple.  It also records that
one arc is a multicurve and that the two crossing arcs are not.

## Main results

* `Skein.SurfaceDiagram.Parabolas.disjoint_marked_of_isKauffmanTriple`: where the two smoothings
  of the two-arc diagram lie.
* `Skein.SurfaceDiagram.Parabolas.isMulticurve_oneArc`,
  `Skein.SurfaceDiagram.Parabolas.not_isMulticurve_twoArcs`.
* `Skein.SurfaceDiagram.Parabolas.B₀_subset_boundary`: the marked point lies on the boundary.
-/

open scoped Manifold ContDiff Topology

namespace Skein.SurfaceDiagram.Parabolas

/-- The marked point of the half-plane lies on its boundary. -/
theorem B₀_subset_boundary : B₀ ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  intro b hb
  rw [Set.mem_singleton_iff.1 hb]
  exact isBoundaryPoint_b₀

/-- The rounded absolute value is `1` at `0`. -/
theorem roundedAbs_zero : roundedAbs 0 = 1 := by
  unfold roundedAbs
  rw [Real.smoothTransition.one_of_one_le (by norm_num)]
  simp

/-- **The smoothings of the two crossing arcs.**  In every Kauffman triple over the two-arc
diagram the first smoothing does not enter the region on the same side of both parabolas, which
is the marked pair of corners of the crossing, and the second smoothing passes through it. -/
theorem disjoint_marked_of_isKauffmanTriple {DA DB : SurfaceDiagram B₀}
    (h : twoArcs.IsKauffmanTriple DA DB) :
    Disjoint DA.carrier marked ∧ (DB.carrier ∩ marked).Nonempty := by
  obtain ⟨p, e, -, hp, hp0, hball, hD, hm, hA, hB, hAo, -, -⟩ := h
  have hQ := fun (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (hx0 : 0 < a * x 0)
      (hx1 : 0 < b * x 1) (hx2 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) =>
    symm_mem_marked_of_quadrant hp hp0 hball hD
      (Q := {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0 * y 1}) hm a b hx0 hx1 hx2
  -- the point `(1/2, 1/2)` of the first quadrant
  have hx2 := half_mem_ball 1 1 (by norm_num) (by norm_num)
  obtain ⟨hpc, hout⟩ := (hQ 1 1 _ (by simp) (by simp) hx2).1 fun y hy =>
    mul_pos (by simpa using hy.1) (by simpa using hy.2)
  refine ⟨Set.disjoint_left.2 fun q hqA hqo => ?_, ?_⟩
  · by_cases hq : q ∈ e.source
    · have hmem : e q ∈ smoothingA ∩ e.target := hA ▸ Set.mem_image_of_mem e ⟨hqA, hq⟩
      by_cases hcross : e q 0 = 0 ∨ e q 1 = 0
      · have h1 : e q ∈ e '' (twoArcs.carrier ∩ e.source) := by
          rw [hD]
          exact ⟨hcross, hmem.2⟩
        obtain ⟨q', ⟨hq'c, hq's⟩, hq'e⟩ := h1
        rw [e.injOn hq's hq hq'e] at hq'c
        exact Set.disjoint_left.1 disjoint_twoArcs_marked hq'c hqo
      · rw [not_or] at hcross
        have hprod : e q 0 * e q 1 ≤ 0 := smoothingA_subset hmem.1
        have hb2 : e q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
          by_contra hnb
          rcases (mem_smoothingA_iff_of_notMem_ball hnb).1 hmem.1 with h0 | h1
          · exact hcross.1 h0
          · exact hcross.2 h1
        have hqo' : e.symm (e q) ∈ marked := by rwa [e.left_inv hq]
        rcases lt_or_gt_of_ne hcross.1 with h0 | h0
        · have h1 : 0 < e q 1 := by
            rcases lt_or_gt_of_ne hcross.2 with h1 | h1
            · nlinarith
            · exact h1
          refine (hQ (-1) 1 (e q) (by linarith) (by linarith) hb2).2 ?_ hpc hqo'
          exact Set.disjoint_left.2 fun y hy hy' => by
            have h2 : 0 < y 0 * y 1 := hy'
            nlinarith [hy.1, hy.2]
        · have h1 : e q 1 < 0 := by
            rcases lt_or_gt_of_ne hcross.2 with h1 | h1
            · exact h1
            · nlinarith
          refine (hQ 1 (-1) (e q) (by linarith) (by linarith) hb2).2 ?_ hpc hqo'
          exact Set.disjoint_left.2 fun y hy hy' => by
            have h2 : 0 < y 0 * y 1 := hy'
            nlinarith [hy.1, hy.2]
    · have h1 : q ∈ DA.carrier \ e.source := ⟨hqA, hq⟩
      rw [hAo] at h1
      exact Set.disjoint_left.1 disjoint_twoArcs_marked h1.1 hqo
  · have hxB : (!₂[(1 : ℝ) / 2, (1 : ℝ) / 2] : EuclideanSpace ℝ (Fin 2)) ∈ smoothingB := by
      show |(1 : ℝ) / 2 + 1 / 2| = roundedAbs (1 / 2 - 1 / 2)
      rw [sub_self, roundedAbs_zero]
      norm_num
    have h1 : (!₂[(1 : ℝ) / 2, (1 : ℝ) / 2] : EuclideanSpace ℝ (Fin 2)) ∈
        e '' (DB.carrier ∩ e.source) := by
      rw [hB]
      exact ⟨hxB, hball (Metric.ball_subset_closedBall hx2)⟩
    obtain ⟨q', ⟨hq'c, hq's⟩, hq'e⟩ := h1
    have hq' : e.symm (!₂[(1 : ℝ) / 2, (1 : ℝ) / 2] : EuclideanSpace ℝ (Fin 2)) = q' := by
      rw [← hq'e, e.left_inv hq's]
    exact ⟨q', hq'c, hq' ▸ hout⟩

/-- The one-arc diagram is a multicurve. -/
theorem isMulticurve_oneArc : oneArc.IsMulticurve :=
  ⟨crossings_oneArc, fun _ _ =>
    not_isContractibleCurve_of_subset_arc (connectedComponentIn_subset _ _)⟩

/-- The two-arc diagram is not a multicurve: it has a crossing. -/
theorem not_isMulticurve_twoArcs : ¬ twoArcs.IsMulticurve := fun h =>
  Set.singleton_ne_empty c₀ (crossings_twoArcs ▸ h.1)

/-! ### Isotopies and the marked point -/

/-- The arc beyond the marked point is a multicurve. -/
theorem isMulticurve_highArc : highArc.IsMulticurve :=
  ⟨crossings_highArc, fun _ _ =>
    not_isContractibleCurve_of_subset_arc (connectedComponentIn_subset _ _)⟩

/-- **The marked point is an obstruction.**  No isotopy of the half-plane that fixes the marked
point `(0, 5)` carries the arc with ends `(0, -1)` and `(0, 1)` onto the arc with ends `(0, 9)`
and `(0, 11)`: an end of the arc stays on the boundary and would have to pass the marked
point. -/
theorem not_isotopic_oneArc_highArc : ¬ oneArc.IsotopicB highArc := by
  rintro ⟨Φ, h1, h0, hB, him, -⟩
  set p : EuclideanHalfSpace 2 := pt 0 1 le_rfl with hp
  have hpb : (𝓡∂ 2).IsBoundaryPoint p := (isBoundaryPoint_halfSpace_iff p).2 rfl
  have hpK : p ∈ oneArc.carrier := by
    show p.1 0 = 1 - (p.1 1 - 0) ^ 2
    simp [hp]
  have hbd : ∀ t, (Φ (t, p)).2.1 0 = 0 := fun t =>
    (isBoundaryPoint_halfSpace_iff _).1
      ((isBoundaryPoint_homeomorph_iff (timeMap Φ.toHomeomorph h1 t) p).2 hpb)
  have hne : ∀ t, (Φ (t, p)).2.1 1 ≠ 5 := fun t h5 => by
    have h2 : (Φ (t, p)).2 = b₀ := eq_pt _ le_rfl (hbd t) h5
    have h3 : Φ (t, p) = Φ (t, b₀) := by
      rw [hB t b₀ rfl]
      exact Prod.ext (h1 _) h2
    have h4 : p = b₀ := congrArg Prod.snd (Φ.injective h3)
    have h5' : p.1 1 = b₀.1 1 := by rw [h4]
    simp [hp, b₀] at h5'
  have hf : Continuous fun t : ℝ => (Φ (t, p)).2.1 1 := by
    have h : Continuous fun t : ℝ => (Φ (t, p)).2 :=
      continuous_snd.comp (Φ.continuous.comp (Continuous.prodMk_left p))
    exact (continuous_plane_apply 1).comp (continuous_subtype_val.comp h)
  have hf0 : (Φ (0, p)).2.1 1 = 1 := by
    rw [h0]
    simp [hp]
  have hf1 : (5 : ℝ) ≤ (Φ (1, p)).2.1 1 := by
    have hq : (Φ (1, p)).2 ∈ highArc.carrier := him ▸ Set.mem_image_of_mem _ hpK
    rcases eq_pt_of_mem_arc hq (hbd 1) with h | h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one' ℝ) hf.continuousOn
    (show (5 : ℝ) ∈ Set.Icc ((Φ (0, p)).2.1 1) ((Φ (1, p)).2.1 1) from
      ⟨by rw [hf0]; norm_num, hf1⟩)
  exact hne t ht

/-- The time-one map of the shearing isotopy `(x₀, x₁) ↦ (x₀, x₁ + x₀)` of the half-plane. -/
noncomputable def shearOne : EuclideanHalfSpace 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2 :=
  timeDiffeo (shear 1) (fun _ => rfl) 1

/-- The shearing isotopy fixes the marked point. -/
theorem shearOne_apply_of_mem {b : EuclideanHalfSpace 2} (hb : b ∈ B₀) : shearOne b = b := by
  rw [Set.mem_singleton_iff.1 hb]
  exact congrArg Prod.snd (shear_apply_of_apply_zero 1 1 (b := b₀) rfl)

/-- The sheared arc: the image of the one-arc diagram under the shear
`(x₀, x₁) ↦ (x₀, x₁ + x₀)` of the half-plane, which fixes the boundary. -/
noncomputable def shearedArc : SurfaceDiagram B₀ :=
  map shearOne (fun _ hb => shearOne_apply_of_mem hb) oneArc

/-- The curve of the sheared arc is `x₀ = 1 - (x₁ - x₀)²`; it has the ends `(0, -1)` and
`(0, 1)` of the parabola arc `x₀ = 1 - x₁²`. -/
theorem shearedArc_carrier :
    shearedArc.carrier = {x : EuclideanHalfSpace 2 | x.1 0 = 1 - (x.1 1 - x.1 0) ^ 2} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : y.1 0 = 1 - (y.1 1 - 0) ^ 2 := hy
    show (shearMap 1 (1, y)).2.1 0 = 1 - ((shearMap 1 (1, y)).2.1 1 - (shearMap 1 (1, y)).2.1 0) ^ 2
    simp only [shearMap, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hy']
    ring
  · intro hx
    have hx' : x.1 0 = 1 - (x.1 1 - x.1 0) ^ 2 := hx
    refine ⟨(shearMap (-1) (1, x)).2, ?_, ?_⟩
    · show (shearMap (-1) (1, x)).2.1 0 = 1 - ((shearMap (-1) (1, x)).2.1 1 - 0) ^ 2
      simp only [shearMap, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hx'
    · exact congrArg Prod.snd ((shear 1).apply_symm_apply (1, x))

/-- The sheared arc is isotopic to the one-arc diagram, by an isotopy that fixes the marked
point. -/
theorem isotopic_oneArc_shearedArc : oneArc.IsotopicB shearedArc :=
  IsImage.isotopic (shear 1) (fun _ => rfl)
    (fun p => by
      refine Prod.ext rfl (Subtype.ext ?_)
      ext i
      fin_cases i
      · simp [shear_apply, shearMap]
      · simp [shear_apply, shearMap])
    (fun t b hb => by
      rw [Set.mem_singleton_iff.1 hb]
      exact shear_apply_of_apply_zero 1 t (b := b₀) rfl)
    (isImage_map shearOne (fun _ hb => shearOne_apply_of_mem hb) oneArc)

/-- The sheared arc is not the one-arc diagram: the point `(1, 0)` of the parabola arc
`x₀ = 1 - x₁²` is not on the sheared arc. -/
theorem shearedArc_ne_oneArc : shearedArc ≠ oneArc := by
  intro h
  have h1 : pt 1 0 zero_le_one ∈ oneArc.carrier := by
    show (pt 1 0 zero_le_one).1 0 = 1 - ((pt 1 0 zero_le_one).1 1 - 0) ^ 2
    simp
  rw [← h, shearedArc_carrier] at h1
  have h2 : (pt 1 0 zero_le_one).1 0 = 1 - ((pt 1 0 zero_le_one).1 1 - (pt 1 0 zero_le_one).1 0) ^ 2 :=
    h1
  simp at h2

/-- The sheared arc is a multicurve. -/
theorem isMulticurve_shearedArc : shearedArc.IsMulticurve :=
  isMulticurve_oneArc.of_isotopic isotopic_oneArc_shearedArc

end Skein.SurfaceDiagram.Parabolas
