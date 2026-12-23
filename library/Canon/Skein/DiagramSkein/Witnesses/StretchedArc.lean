/-
The stretched arc in the half-plane: an arc whose ends have moved along the boundary.
-/
import Canon.Skein.DiagramSkein.Witnesses.TwoArcs

/-!
# An arc whose ends slide along the boundary

The isotopies of a marked surface fix the marked points and nothing else, so the ends of an arc
slide along the boundary as long as they pass no marked point.  This file gives the example on
the half-plane marked at `(0, 5)`: stretching the half-plane along its boundary by the factor `2`
about the line `x₁ = 5` fixes the marked point, moves every other point of the boundary, and
carries the parabola arc `x₀ = 1 - x₁²`, with ends `(0, -1)` and `(0, 1)`, onto the arc
`x₀ = 1 - ((x₁ + 5) / 2)²`, with ends `(0, -7)` and `(0, -3)`.

## Main results

* `Skein.SurfaceDiagram.Parabolas.stretch`: the stretching isotopy.
* `Skein.SurfaceDiagram.Parabolas.isotopic_oneArc_stretchedArc`: the stretched arc is isotopic
  to the one-arc diagram.
* `Skein.SurfaceDiagram.Parabolas.disjoint_stretchedArc_oneArc`: the two arcs are disjoint.
-/

open scoped Manifold ContDiff Topology

namespace Skein.SurfaceDiagram.Parabolas

/-- The map of `ℝ × EuclideanHalfSpace 2` that at time `t` stretches the half-plane along its
boundary by the factor `exp (t a)` about the line `x₁ = 5`: the point `(x₀, x₁)` goes to
`(x₀, 5 + exp (t a) (x₁ - 5))`. -/
noncomputable def stretchMap (a : ℝ) (q : ℝ × EuclideanHalfSpace 2) : ℝ × EuclideanHalfSpace 2 :=
  (q.1, ⟨!₂[q.2.1 0, 5 + Real.exp (q.1 * a) * (q.2.1 1 - 5)], by simpa using q.2.2⟩)

/-- Stretching the half-plane along its boundary is smooth in time and position together. -/
theorem contMDiff_stretchMap (a : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞ (stretchMap a) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞
      (fun q : ℝ × EuclideanHalfSpace 2 => (q.1, (q.2.1 : EuclideanSpace ℝ (Fin 2)))) :=
    contMDiff_fst.prodMk_space ((ModelWithCorners.contMDiff (I := 𝓡∂ 2)).comp contMDiff_snd)
  have h2 : ContDiff ℝ ∞ (fun r : ℝ × EuclideanSpace ℝ (Fin 2) =>
      (!₂[r.2 0, 5 + Real.exp (r.1 * a) * (r.2 1 - 5)] : EuclideanSpace ℝ (Fin 2))) := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    · show ContDiff ℝ ∞ fun r : ℝ × EuclideanSpace ℝ (Fin 2) => r.2 0
      fun_prop
    · show ContDiff ℝ ∞ fun r : ℝ × EuclideanSpace ℝ (Fin 2) =>
        5 + Real.exp (r.1 * a) * (r.2 1 - 5)
      fun_prop
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡 2) ∞
      (fun q : ℝ × EuclideanHalfSpace 2 =>
        (!₂[q.2.1 0, 5 + Real.exp (q.1 * a) * (q.2.1 1 - 5)] : EuclideanSpace ℝ (Fin 2))) :=
    h2.contMDiff.comp h1
  have h4 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      (fun q : ℝ × EuclideanHalfSpace 2 => (stretchMap a q).2) := by
    refine ((ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2)).comp_contMDiff h3 fun q => ?_).congr
      fun q => ?_
    · exact ⟨(stretchMap a q).2, rfl⟩
    · exact ((𝓡∂ 2).left_inv (stretchMap a q).2).symm
  exact contMDiff_fst.prodMk h4

/-- Stretching by `exp (t a)` and then by `exp (-t a)` is the identity. -/
theorem stretchMap_neg_stretchMap (a : ℝ) (q : ℝ × EuclideanHalfSpace 2) :
    stretchMap (-a) (stretchMap a q) = q := by
  refine Prod.ext rfl (Subtype.ext ?_)
  have h : Real.exp (q.1 * -a) * Real.exp (q.1 * a) = 1 := by
    rw [← Real.exp_add]
    simp
  ext i
  fin_cases i
  · simp [stretchMap]
  · show 5 + Real.exp (q.1 * -a) * (5 + Real.exp (q.1 * a) * (q.2.1 1 - 5) - 5) = q.2.1 1
    linear_combination (q.2.1 1 - 5) * h

/-- The isotopy of the closed half-plane that stretches it along its boundary about the line
`x₁ = 5`: the diffeomorphism of `ℝ × EuclideanHalfSpace 2` that at time `t` sends `(x₀, x₁)` to
`(x₀, 5 + exp (t a) (x₁ - 5))`.  It fixes the boundary point `(0, 5)` at all times and, for
`t a ≠ 0`, moves every other point of the boundary. -/
noncomputable def stretch (a : ℝ) :
    (ℝ × EuclideanHalfSpace 2) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯
      (ℝ × EuclideanHalfSpace 2) where
  toFun := stretchMap a
  invFun := stretchMap (-a)
  left_inv := stretchMap_neg_stretchMap a
  right_inv q := by simpa using stretchMap_neg_stretchMap (-a) q
  contMDiff_toFun := contMDiff_stretchMap a
  contMDiff_invFun := contMDiff_stretchMap (-a)

/-- The value of the stretching isotopy at a time and a point. -/
theorem stretch_apply (a : ℝ) (q : ℝ × EuclideanHalfSpace 2) : stretch a q = stretchMap a q :=
  rfl

/-- The stretching isotopy fixes the marked point `(0, 5)` at all times. -/
theorem stretch_apply_b₀ (a t : ℝ) : stretch a (t, b₀) = (t, b₀) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  ext i
  fin_cases i
  · simp [stretch_apply, stretchMap]
  · simp [stretch_apply, stretchMap, b₀]

/-- At time `0` the stretching isotopy is the identity. -/
theorem stretch_apply_zero (a : ℝ) (p : EuclideanHalfSpace 2) : stretch a (0, p) = (0, p) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  ext i
  fin_cases i
  · simp [stretch_apply, stretchMap]
  · simp [stretch_apply, stretchMap]

/-- The time-one map of the stretching isotopy with factor `2`:
`(x₀, x₁) ↦ (x₀, 5 + 2 (x₁ - 5))`. -/
noncomputable def stretchTwo : EuclideanHalfSpace 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2 :=
  timeDiffeo (stretch (Real.log 2)) (fun _ => rfl) 1

/-- The stretching by the factor `2` fixes the marked point. -/
theorem stretchTwo_apply_of_mem {b : EuclideanHalfSpace 2} (hb : b ∈ B₀) : stretchTwo b = b := by
  rw [Set.mem_singleton_iff.1 hb]
  exact congrArg Prod.snd (stretch_apply_b₀ (Real.log 2) 1)

/-- The stretching by the factor `2` moves every boundary point other than the marked point:
the boundary point `(0, s)` goes to `(0, 2 s - 5)`. -/
theorem stretchTwo_pt (s : ℝ) : stretchTwo (pt 0 s le_rfl) = pt 0 (2 * s - 5) le_rfl := by
  refine eq_pt _ le_rfl ?_ ?_
  · show (stretchMap (Real.log 2) (1, pt 0 s le_rfl)).2.1 0 = 0
    simp [stretchMap]
  · show (stretchMap (Real.log 2) (1, pt 0 s le_rfl)).2.1 1 = 2 * s - 5
    simp only [stretchMap, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), pt_coe_one]
    ring

/-- The stretched arc: the image of the one-arc diagram under the stretching
`(x₀, x₁) ↦ (x₀, 5 + 2 (x₁ - 5))` of the half-plane, which fixes the marked point `(0, 5)` and
no other point of the boundary. -/
noncomputable def stretchedArc : SurfaceDiagram B₀ :=
  map stretchTwo (fun _ hb => stretchTwo_apply_of_mem hb) oneArc

/-- The curve of the stretched arc is `x₀ = 1 - ((x₁ + 5) / 2)²`. -/
theorem stretchedArc_carrier :
    stretchedArc.carrier = {x : EuclideanHalfSpace 2 | x.1 0 = 1 - ((x.1 1 + 5) / 2) ^ 2} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : y.1 0 = 1 - (y.1 1 - 0) ^ 2 := hy
    show (stretchMap (Real.log 2) (1, y)).2.1 0 =
      1 - (((stretchMap (Real.log 2) (1, y)).2.1 1 + 5) / 2) ^ 2
    simp only [stretchMap, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [hy']
    ring
  · intro hx
    have hx' : x.1 0 = 1 - ((x.1 1 + 5) / 2) ^ 2 := hx
    refine ⟨(stretchMap (-Real.log 2) (1, x)).2, ?_, ?_⟩
    · show (stretchMap (-Real.log 2) (1, x)).2.1 0 =
        1 - ((stretchMap (-Real.log 2) (1, x)).2.1 1 - 0) ^ 2
      simp only [stretchMap, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, Real.exp_neg,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [hx']
      ring
    · exact congrArg Prod.snd ((stretch (Real.log 2)).apply_symm_apply (1, x))

/-- The ends `(0, -7)` and `(0, -3)` of the stretched arc: the images of the ends `(0, -1)` and
`(0, 1)` of the parabola arc `x₀ = 1 - x₁²`. -/
theorem pt_mem_stretchedArc :
    pt 0 (-7) le_rfl ∈ stretchedArc.carrier ∧ pt 0 (-3) le_rfl ∈ stretchedArc.carrier := by
  rw [stretchedArc_carrier]
  constructor
  · show (pt 0 (-7) le_rfl).1 0 = 1 - (((pt 0 (-7) le_rfl).1 1 + 5) / 2) ^ 2
    simp only [pt_coe_zero, pt_coe_one]
    norm_num
  · show (pt 0 (-3) le_rfl).1 0 = 1 - (((pt 0 (-3) le_rfl).1 1 + 5) / 2) ^ 2
    simp only [pt_coe_zero, pt_coe_one]
    norm_num

/-- The stretched arc is disjoint from the parabola arc `x₀ = 1 - x₁²`: in particular the two
arcs have no end in common. -/
theorem disjoint_stretchedArc_oneArc : Disjoint stretchedArc.carrier oneArc.carrier := by
  rw [stretchedArc_carrier]
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  have h1 : x.1 0 = 1 - ((x.1 1 + 5) / 2) ^ 2 := hx
  have h2 : x.1 0 = 1 - (x.1 1 - 0) ^ 2 := hx'
  have h0 : 0 ≤ x.1 0 := x.2
  nlinarith [sq_nonneg (x.1 1 + 5), sq_nonneg (x.1 1), sq_nonneg (x.1 1 - 1), sq_nonneg (x.1 1 + 1)]

/-- The stretched arc is isotopic to the one-arc diagram, by an isotopy that fixes the marked
point and moves the ends of the arc along the boundary. -/
theorem isotopic_oneArc_stretchedArc : oneArc.IsotopicB stretchedArc :=
  IsImage.isotopic (stretch (Real.log 2)) (fun _ => rfl) (stretch_apply_zero (Real.log 2))
    (fun t b hb => by
      rw [Set.mem_singleton_iff.1 hb]
      exact stretch_apply_b₀ (Real.log 2) t)
    (isImage_map stretchTwo (fun _ hb => stretchTwo_apply_of_mem hb) oneArc)

/-- The stretched arc is a multicurve. -/
theorem isMulticurve_stretchedArc : stretchedArc.IsMulticurve :=
  isMulticurve_oneArc.of_isotopic isotopic_oneArc_stretchedArc

end Skein.SurfaceDiagram.Parabolas
