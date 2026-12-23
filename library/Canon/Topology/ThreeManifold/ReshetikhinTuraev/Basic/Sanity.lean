import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic
import Canon.Models.InvarianceOfDomain.Final
import Canon.Models.HopfBands
import Canon.Lemmas.GaussSum.Lickorish
import Canon.Lemmas.Knot.UnknotLinkingMatrix
import Canon.Topology.ThreeManifold.Surgery
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Tests for the surgery data of the Reshetikhin–Turaev invariant

## `Circle.toUnitSquare`

The map sends a point `ζ` of the unit circle to the point where the ray from the centre
`(1/2, 1/2)` of the unit square in the direction `ζ` leaves the square.  It identifies the
boundary circle of a meridian disc with the boundary of the square cross-section of a tube.

* Characterisation: the value lies on the boundary of the square and on the ray from the centre
  in the direction `ζ`, and it is the only such point.
* Properties: the map is a closed embedding of the circle whose range is the boundary of the
  square (the frontier of `[0, 1] × [0, 1]` in the plane); the centre is not a value; a quarter
  turn, the antipodal map and complex conjugation of the circle become the quarter turn about
  the centre, the point reflection in the centre and the reflection in the horizontal midline.
* Values: `1, i, -1, -i` go to the midpoints of the right, top, left and bottom sides (so the
  circle runs counterclockwise around the square), `exp (π/4)` to the corner `(1, 1)` and
  `3/5 + 4/5 i` to `(7/8, 1)`.

## `FramedLink.positiveUnknot`

* Shape: in polar coordinates about the vertical axis, the cross-section at each angle is a
  square of side `1/4` centred on the unit circle of the horizontal plane, which is the core.
* Values: the cross-sections at the angles `0` and `π/2`; between them the square makes a
  quarter of a turn against the half-plane that holds it.
* Framing: the edge of the ribbon passes once through the flat disc that the core bounds, at
  the angle `π`, transversally and from below: the framing is `+1`.

## `FramedLink.exterior`

* Characterisation on the tubes: a point of a tube is in the exterior exactly when it is on the
  boundary torus; the points that the surgery glues along are in it, the cores and the ribbon
  are not; every point off the tubes is in it.
* Properties: the exterior is closed, its complement is bounded, and its frontier is the union
  of the boundary tori; leaving components out enlarges it.
* Examples: the exterior of the empty link is the whole space; that of the positive unknot holds
  the origin and `(9/8, 0, 0)` and not `(1, 0, 0)`.

## `FramedLink.IsLinkingMatrix`

* Examples: `0` for the flat unknot, `1` for two split round unknots of framing `+1`,
  `diag(1, -1)` when one of them is mirrored, and `0` on the diagonal with `1` off it for the
  Hopf link of two flat bands.
* Non-examples: `1` is not a linking matrix of the flat unknot, and no matrix with a nonzero
  entry off the diagonal is one of the split pair.

## `FramedLink.SurgeryGlue` and `FramedLink.surgery`

* Properties: the surgery is compact; the gluing identifies no two points of the exterior, and a
  point of a solid torus off its boundary meets no point of the exterior.
* Values: surgery on the empty link is the 3-sphere; on the positive unknot the boundary point
  `(-1, 1)` of the solid torus is glued to `(-7/8, 0, 0)`.
* Framing: a boundary circle of a meridian disc is glued along the whole component, onto a knot
  whose linking number with the core is the framing (`1`, `-1` and `0`).

## `FramedLink.sublink`

* The components, their number and the ribbon of a sublink; the ribbons of the sublinks on a
  union and on disjoint sets of components.
* Examples: the sublink on all the components is isotopic to the link; the sublink of the
  positive unknot on no component is not isotopic to the positive unknot.

## `ChainMailDiagram`

* Example: a ball, with one 0-handle and the empty link.
* Non-example: no nonempty closed manifold has a chain-mail diagram, as the handle decompositions
  are without 3-handles.
-/

namespace Circle

open Set unitInterval Topology

/-- The real and imaginary parts of a point of the unit circle have squares that add up
to `1`. -/
theorem coe_re_sq_add_im_sq (ζ : Circle) : (ζ : ℂ).re ^ 2 + (ζ : ℂ).im ^ 2 = 1 := by
  rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]

/-- The larger of `|re ζ|` and `|im ζ|` is positive on the unit circle: the formula
for `Circle.toUnitSquare` never divides by zero. -/
theorem max_abs_re_im_pos (ζ : Circle) : 0 < max |(ζ : ℂ).re| |(ζ : ℂ).im| := by
  by_contra h
  have h0 : max |(ζ : ℂ).re| |(ζ : ℂ).im| = 0 :=
    le_antisymm (not_lt.1 h) (le_max_of_le_left (abs_nonneg _))
  have h1 : (ζ : ℂ).re = 0 := abs_eq_zero.1 (le_antisymm (h0 ▸ le_max_left _ _) (abs_nonneg _))
  have h2 : (ζ : ℂ).im = 0 := abs_eq_zero.1 (le_antisymm (h0 ▸ le_max_right _ _) (abs_nonneg _))
  have := coe_re_sq_add_im_sq ζ
  rw [h1, h2] at this
  norm_num at this

/-- The first coordinate, as a real number: the clamp to `[0, 1]` in the definition never
acts. -/
theorem toUnitSquare_fst (ζ : Circle) :
    ((Circle.toUnitSquare ζ).1 : ℝ) =
      1 / 2 + (ζ : ℂ).re / (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|) := by
  have hm := max_abs_re_im_pos ζ
  have h1 : |(ζ : ℂ).re / (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|),
      div_le_iff₀ (by positivity)]
    linarith [le_max_left |(ζ : ℂ).re| |(ζ : ℂ).im|]
  have h2 := abs_le.1 h1
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith [h2.1], by linarith [h2.2]⟩)

/-- The second coordinate, as a real number: the clamp to `[0, 1]` in the definition never
acts. -/
theorem toUnitSquare_snd (ζ : Circle) :
    ((Circle.toUnitSquare ζ).2 : ℝ) =
      1 / 2 + (ζ : ℂ).im / (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|) := by
  have hm := max_abs_re_im_pos ζ
  have h1 : |(ζ : ℂ).im / (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|),
      div_le_iff₀ (by positivity)]
    linarith [le_max_right |(ζ : ℂ).re| |(ζ : ℂ).im|]
  have h2 := abs_le.1 h1
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith [h2.1], by linarith [h2.2]⟩)

/-- `Circle.toUnitSquare ζ` lies on the ray that leaves the centre `(1/2, 1/2)` of the unit
square in the direction `ζ`. -/
theorem toUnitSquare_sub_center (ζ : Circle) :
    ∃ c : ℝ, 0 < c ∧ ((Circle.toUnitSquare ζ).1 : ℝ) - 1 / 2 = c * (ζ : ℂ).re ∧
      ((Circle.toUnitSquare ζ).2 : ℝ) - 1 / 2 = c * (ζ : ℂ).im := by
  have hm := max_abs_re_im_pos ζ
  refine ⟨1 / (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|), by positivity, ?_, ?_⟩
  · rw [toUnitSquare_fst]
    ring
  · rw [toUnitSquare_snd]
    ring

/-- `Circle.toUnitSquare ζ` lies on the boundary of the unit square: one of its coordinates is
`0` or `1`. -/
theorem toUnitSquare_mem_boundary (ζ : Circle) :
    ((Circle.toUnitSquare ζ).1 : ℝ) = 0 ∨ ((Circle.toUnitSquare ζ).1 : ℝ) = 1 ∨
      ((Circle.toUnitSquare ζ).2 : ℝ) = 0 ∨ ((Circle.toUnitSquare ζ).2 : ℝ) = 1 := by
  have hm := max_abs_re_im_pos ζ
  rw [toUnitSquare_fst, toUnitSquare_snd]
  rcases max_choice |(ζ : ℂ).re| |(ζ : ℂ).im| with h | h
  · rw [h]
    rw [h] at hm
    rcases abs_choice (ζ : ℂ).re with h' | h'
    · rw [h'] at hm ⊢
      right; left
      rw [show (ζ : ℂ).re / (2 * (ζ : ℂ).re) = 1 / 2 by
        rw [div_eq_iff (mul_pos two_pos hm).ne']; ring]
      norm_num
    · rw [h'] at hm ⊢
      left
      rw [show (ζ : ℂ).re / (2 * -(ζ : ℂ).re) = -(1 / 2) by
        rw [div_eq_iff (mul_pos two_pos hm).ne']; ring]
      norm_num
  · rw [h]
    rw [h] at hm
    rcases abs_choice (ζ : ℂ).im with h' | h'
    · rw [h'] at hm ⊢
      right; right; right
      rw [show (ζ : ℂ).im / (2 * (ζ : ℂ).im) = 1 / 2 by
        rw [div_eq_iff (mul_pos two_pos hm).ne']; ring]
      norm_num
    · rw [h'] at hm ⊢
      right; right; left
      rw [show (ζ : ℂ).im / (2 * -(ζ : ℂ).im) = -(1 / 2) by
        rw [div_eq_iff (mul_pos two_pos hm).ne']; ring]
      norm_num

/-- The map is characterised by the two properties above: a point `p` of the boundary of the
unit square on the ray from the centre in the direction `ζ` is `Circle.toUnitSquare ζ`. -/
theorem eq_toUnitSquare_of_ray (ζ : Circle) (p : I × I)
    (hp : (p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1 ∨ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1) (c : ℝ) (hc : 0 < c)
    (h1 : (p.1 : ℝ) - 1 / 2 = c * (ζ : ℂ).re) (h2 : (p.2 : ℝ) - 1 / 2 = c * (ζ : ℂ).im) :
    p = Circle.toUnitSquare ζ := by
  have hm := max_abs_re_im_pos ζ
  have ha : |(p.1 : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩
  have hb : |(p.2 : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
  have hmax : max |(p.1 : ℝ) - 1 / 2| |(p.2 : ℝ) - 1 / 2| = 1 / 2 := by
    refine le_antisymm (max_le ha hb) ?_
    rcases hp with h | h | h | h
    · exact le_max_of_le_left (by rw [h]; norm_num)
    · exact le_max_of_le_left (by rw [h]; norm_num)
    · exact le_max_of_le_right (by rw [h]; norm_num)
    · exact le_max_of_le_right (by rw [h]; norm_num)
  have hcm : c * max |(ζ : ℂ).re| |(ζ : ℂ).im| = 1 / 2 := by
    rw [← hmax, h1, h2, abs_mul, abs_mul, abs_of_pos hc, mul_max_of_nonneg _ _ hc.le]
  have hc' : c = 1 / (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|) := by
    field_simp
    linarith
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [toUnitSquare_fst, ← sub_eq_iff_eq_add', h1, hc']
    ring
  · rw [toUnitSquare_snd, ← sub_eq_iff_eq_add', h2, hc']
    ring

/-- `Circle.toUnitSquare` is injective: different directions give different boundary points. -/
theorem toUnitSquare_injective : Function.Injective Circle.toUnitSquare := by
  intro ζ ζ' h
  obtain ⟨c, hc, h1, h2⟩ := toUnitSquare_sub_center ζ
  obtain ⟨c', hc', h1', h2'⟩ := toUnitSquare_sub_center ζ'
  rw [h] at h1 h2
  have e1 : c * (ζ : ℂ).re = c' * (ζ' : ℂ).re := h1.symm.trans h1'
  have e2 : c * (ζ : ℂ).im = c' * (ζ' : ℂ).im := h2.symm.trans h2'
  have hζ := coe_re_sq_add_im_sq ζ
  have hζ' := coe_re_sq_add_im_sq ζ'
  have hsq : (c - c') * (c + c') = 0 := by
    linear_combination (c * (ζ : ℂ).re + c' * (ζ' : ℂ).re) * e1 +
      (c * (ζ : ℂ).im + c' * (ζ' : ℂ).im) * e2 - c ^ 2 * hζ + c' ^ 2 * hζ'
  have hcc : c = c' := by
    rcases mul_eq_zero.1 hsq with h | h <;> linarith
  subst hcc
  exact Circle.ext (Complex.ext (mul_left_cancel₀ hc.ne' e1) (mul_left_cancel₀ hc.ne' e2))

/-- `Circle.toUnitSquare` is continuous. -/
theorem continuous_toUnitSquare : Continuous Circle.toUnitSquare := by
  have hre : Continuous fun ζ : Circle => (ζ : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun ζ : Circle => (ζ : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  have hm : Continuous fun ζ : Circle => 2 * max |(ζ : ℂ).re| |(ζ : ℂ).im| :=
    continuous_const.mul (hre.abs.max him.abs)
  have hne : ∀ ζ : Circle, 2 * max |(ζ : ℂ).re| |(ζ : ℂ).im| ≠ 0 := fun ζ =>
    (mul_pos two_pos (max_abs_re_im_pos ζ)).ne'
  exact (continuous_projIcc.comp (continuous_const.add (hre.div hm hne))).prodMk
    (continuous_projIcc.comp (continuous_const.add (him.div hm hne)))

/-- `Circle.toUnitSquare` is a closed embedding of the circle in the unit square. -/
theorem isClosedEmbedding_toUnitSquare : IsClosedEmbedding Circle.toUnitSquare :=
  continuous_toUnitSquare.isClosedEmbedding toUnitSquare_injective

/-- Every point of the boundary of the unit square is `Circle.toUnitSquare ζ` for some `ζ`. -/
theorem exists_toUnitSquare_eq (p : I × I)
    (hp : (p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1 ∨ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1) :
    ∃ ζ : Circle, Circle.toUnitSquare ζ = p := by
  have hv : (⟨(p.1 : ℝ) - 1 / 2, (p.2 : ℝ) - 1 / 2⟩ : ℂ) ≠ 0 := by
    intro h0
    have h1 : (p.1 : ℝ) - 1 / 2 = 0 := congrArg Complex.re h0
    have h2 : (p.2 : ℝ) - 1 / 2 = 0 := congrArg Complex.im h0
    rcases hp with h | h | h | h
    · rw [h] at h1
      norm_num at h1
    · rw [h] at h1
      norm_num at h1
    · rw [h] at h2
      norm_num at h2
    · rw [h] at h2
      norm_num at h2
  have hn : 0 < ‖(⟨(p.1 : ℝ) - 1 / 2, (p.2 : ℝ) - 1 / 2⟩ : ℂ)‖ := norm_pos_iff.2 hv
  have hmem : (⟨(p.1 : ℝ) - 1 / 2, (p.2 : ℝ) - 1 / 2⟩ : ℂ) /
      ((‖(⟨(p.1 : ℝ) - 1 / 2, (p.2 : ℝ) - 1 / 2⟩ : ℂ)‖ : ℝ) : ℂ) ∈ Submonoid.unitSphere ℂ :=
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self hn.ne'])
  refine ⟨⟨_, hmem⟩, (eq_toUnitSquare_of_ray ⟨_, hmem⟩ p hp _ hn ?_ ?_).symm⟩
  · change (p.1 : ℝ) - 1 / 2 = ‖(⟨(p.1 : ℝ) - 1 / 2, (p.2 : ℝ) - 1 / 2⟩ : ℂ)‖ *
      ((⟨(p.1 : ℝ) - 1 / 2, (p.2 : ℝ) - 1 / 2⟩ : ℂ) /
        ((‖(⟨(p.1 : ℝ) - 1 / 2, (p.2 : ℝ) - 1 / 2⟩ : ℂ)‖ : ℝ) : ℂ)).re
    rw [Complex.div_ofReal_re, mul_div_assoc', mul_div_cancel_left₀ _ hn.ne']
  · change (p.2 : ℝ) - 1 / 2 = ‖(⟨(p.1 : ℝ) - 1 / 2, (p.2 : ℝ) - 1 / 2⟩ : ℂ)‖ *
      ((⟨(p.1 : ℝ) - 1 / 2, (p.2 : ℝ) - 1 / 2⟩ : ℂ) /
        ((‖(⟨(p.1 : ℝ) - 1 / 2, (p.2 : ℝ) - 1 / 2⟩ : ℂ)‖ : ℝ) : ℂ)).im
    rw [Complex.div_ofReal_im, mul_div_assoc', mul_div_cancel_left₀ _ hn.ne']

/-- The range of `Circle.toUnitSquare` is the boundary of the unit square. -/
theorem range_toUnitSquare :
    Set.range Circle.toUnitSquare =
      {p : I × I | (p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1 ∨ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1} := by
  ext p
  constructor
  · rintro ⟨ζ, rfl⟩
    exact toUnitSquare_mem_boundary ζ
  · exact exists_toUnitSquare_eq p

/-- In the plane, the values of `Circle.toUnitSquare` make up the frontier of the square
`[0, 1] × [0, 1]`. -/
theorem coe_image_range_toUnitSquare :
    (fun p : I × I => ((p.1 : ℝ), (p.2 : ℝ))) '' Set.range Circle.toUnitSquare =
      frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  rw [range_toUnitSquare, frontier_prod_eq, frontier_Icc zero_le_one, closure_Icc]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases hp with h | h | h | h
    · exact Or.inr ⟨Or.inl h, p.2.2⟩
    · exact Or.inr ⟨Or.inr h, p.2.2⟩
    · exact Or.inl ⟨p.1.2, Or.inl h⟩
    · exact Or.inl ⟨p.1.2, Or.inr h⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨(⟨q.1, h1⟩, ⟨q.2, ?_⟩), ?_, rfl⟩
      · rcases h2 with h | h
        · rw [h]; exact ⟨le_rfl, zero_le_one⟩
        · rw [h]; exact ⟨zero_le_one, le_rfl⟩
      · rcases h2 with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    · refine ⟨(⟨q.1, ?_⟩, ⟨q.2, h2⟩), ?_, rfl⟩
      · rcases h1 with h | h
        · rw [h]; exact ⟨le_rfl, zero_le_one⟩
        · rw [h]; exact ⟨zero_le_one, le_rfl⟩
      · rcases h1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)

/-- The centre `(1/2, 1/2)` of the square is not a value of `Circle.toUnitSquare`: the map is
not surjective. -/
theorem center_notMem_range_toUnitSquare :
    ∀ p : I × I, (p.1 : ℝ) = 1 / 2 → (p.2 : ℝ) = 1 / 2 → p ∉ Set.range Circle.toUnitSquare := by
  intro p h1 h2 hp
  rw [range_toUnitSquare] at hp
  rcases hp with h | h | h | h
  · rw [h] at h1
    norm_num at h1
  · rw [h] at h1
    norm_num at h1
  · rw [h] at h2
    norm_num at h2
  · rw [h] at h2
    norm_num at h2

/-- In the angle coordinate: `Circle.toUnitSquare (Circle.exp t)` has the coordinates
`1/2 + cos t / (2 max (|cos t|, |sin t|))` and `1/2 + sin t / (2 max (|cos t|, |sin t|))`. -/
theorem toUnitSquare_exp (t : ℝ) :
    ((Circle.toUnitSquare (Circle.exp t)).1 : ℝ) =
        1 / 2 + Real.cos t / (2 * max |Real.cos t| |Real.sin t|) ∧
      ((Circle.toUnitSquare (Circle.exp t)).2 : ℝ) =
        1 / 2 + Real.sin t / (2 * max |Real.cos t| |Real.sin t|) := by
  rw [toUnitSquare_fst, toUnitSquare_snd, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩

/-- Value: `1` goes to the midpoint `(1, 1/2)` of the right side of the square. -/
theorem toUnitSquare_one :
    ((Circle.toUnitSquare 1).1 : ℝ) = 1 ∧ ((Circle.toUnitSquare 1).2 : ℝ) = 1 / 2 := by
  rw [toUnitSquare_fst, toUnitSquare_snd, Circle.coe_one]
  norm_num

/-- Value: `i = exp (π/2)` goes to the midpoint `(1/2, 1)` of the top side. -/
theorem toUnitSquare_exp_pi_div_two :
    ((Circle.toUnitSquare (Circle.exp (Real.pi / 2))).1 : ℝ) = 1 / 2 ∧
      ((Circle.toUnitSquare (Circle.exp (Real.pi / 2))).2 : ℝ) = 1 := by
  obtain ⟨h1, h2⟩ := toUnitSquare_exp (Real.pi / 2)
  rw [h1, h2, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

/-- Value: `-1 = exp π` goes to the midpoint `(0, 1/2)` of the left side. -/
theorem toUnitSquare_exp_pi :
    ((Circle.toUnitSquare (Circle.exp Real.pi)).1 : ℝ) = 0 ∧
      ((Circle.toUnitSquare (Circle.exp Real.pi)).2 : ℝ) = 1 / 2 := by
  obtain ⟨h1, h2⟩ := toUnitSquare_exp Real.pi
  rw [h1, h2, Real.cos_pi, Real.sin_pi]
  norm_num

/-- Value: `-i = exp (-π/2)` goes to the midpoint `(1/2, 0)` of the bottom side.  With the three
values before, the circle runs counterclockwise around the square: right, top, left, bottom. -/
theorem toUnitSquare_exp_neg_pi_div_two :
    ((Circle.toUnitSquare (Circle.exp (-(Real.pi / 2)))).1 : ℝ) = 1 / 2 ∧
      ((Circle.toUnitSquare (Circle.exp (-(Real.pi / 2)))).2 : ℝ) = 0 := by
  obtain ⟨h1, h2⟩ := toUnitSquare_exp (-(Real.pi / 2))
  rw [h1, h2, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

/-- Value: `exp (π/4)` goes to the corner `(1, 1)`. -/
theorem toUnitSquare_exp_pi_div_four :
    ((Circle.toUnitSquare (Circle.exp (Real.pi / 4))).1 : ℝ) = 1 ∧
      ((Circle.toUnitSquare (Circle.exp (Real.pi / 4))).2 : ℝ) = 1 := by
  obtain ⟨h1, h2⟩ := toUnitSquare_exp (Real.pi / 4)
  have hs : (0 : ℝ) < √2 / 2 := by positivity
  rw [h1, h2, Real.cos_pi_div_four, Real.sin_pi_div_four, max_self, abs_of_pos hs,
    show √2 / 2 / (2 * (√2 / 2)) = 1 / 2 by rw [div_eq_iff (by positivity)]; ring]
  norm_num

/-- Value off the axes and the diagonals: the point `3/5 + 4/5 i` of the circle goes to the
point `(7/8, 1)` of the top side, where the ray of slope `4/3` from the centre leaves the
square. -/
theorem exists_toUnitSquare_three_fifths :
    ∃ ζ : Circle, (ζ : ℂ) = ⟨3 / 5, 4 / 5⟩ ∧ ((Circle.toUnitSquare ζ).1 : ℝ) = 7 / 8 ∧
      ((Circle.toUnitSquare ζ).2 : ℝ) = 1 := by
  have hmem : (⟨3 / 5, 4 / 5⟩ : ℂ) ∈ Submonoid.unitSphere ℂ :=
    mem_sphere_zero_iff_norm.2 (by
      rw [Complex.norm_eq_sqrt_sq_add_sq, show ((3 : ℝ) / 5) ^ 2 + (4 / 5) ^ 2 = 1 by norm_num,
        Real.sqrt_one])
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Circle, (ζ : ℂ) = ⟨3 / 5, 4 / 5⟩ := ⟨⟨_, hmem⟩, rfl⟩
  refine ⟨ζ, hζ, ?_, ?_⟩
  · rw [toUnitSquare_fst, hζ]
    change (1 : ℝ) / 2 + 3 / 5 / (2 * max |(3 : ℝ) / 5| |(4 : ℝ) / 5|) = 7 / 8
    rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num), max_eq_right (by norm_num)]
    norm_num
  · rw [toUnitSquare_snd, hζ]
    change (1 : ℝ) / 2 + 4 / 5 / (2 * max |(3 : ℝ) / 5| |(4 : ℝ) / 5|) = 1
    rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num), max_eq_right (by norm_num)]
    norm_num

/-- A quarter turn of the circle is a quarter turn of the square about its centre:
multiplication by `i = exp (π/2)` sends the boundary point `(x, y)` to `(1 - y, x)`. -/
theorem toUnitSquare_exp_pi_div_two_mul (ζ : Circle) :
    ((Circle.toUnitSquare (Circle.exp (Real.pi / 2) * ζ)).1 : ℝ) =
        1 - ((Circle.toUnitSquare ζ).2 : ℝ) ∧
      ((Circle.toUnitSquare (Circle.exp (Real.pi / 2) * ζ)).2 : ℝ) =
        ((Circle.toUnitSquare ζ).1 : ℝ) := by
  have hI : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two, Complex.I_re]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two, Complex.I_im]
  have hre : ((Circle.exp (Real.pi / 2) * ζ : Circle) : ℂ).re = -(ζ : ℂ).im := by
    rw [Circle.coe_mul, hI, Complex.I_mul_re]
  have him : ((Circle.exp (Real.pi / 2) * ζ : Circle) : ℂ).im = (ζ : ℂ).re := by
    rw [Circle.coe_mul, hI, Complex.I_mul_im]
  rw [toUnitSquare_fst, toUnitSquare_snd, toUnitSquare_fst, toUnitSquare_snd, hre, him, abs_neg,
    max_comm |(ζ : ℂ).im| |(ζ : ℂ).re|]
  constructor <;> ring

/-- The antipodal map of the circle is the point reflection of the square in its centre:
`(x, y) ↦ (1 - x, 1 - y)`. -/
theorem toUnitSquare_neg (ζ : Circle) :
    ((Circle.toUnitSquare (-ζ)).1 : ℝ) = 1 - ((Circle.toUnitSquare ζ).1 : ℝ) ∧
      ((Circle.toUnitSquare (-ζ)).2 : ℝ) = 1 - ((Circle.toUnitSquare ζ).2 : ℝ) := by
  rw [toUnitSquare_fst, toUnitSquare_snd, toUnitSquare_fst, toUnitSquare_snd, Circle.coe_neg,
    Complex.neg_re, Complex.neg_im, abs_neg, abs_neg]
  constructor <;> ring

/-- Complex conjugation on the circle, `ζ ↦ ζ⁻¹`, is the reflection of the square in its
horizontal midline: `(x, y) ↦ (x, 1 - y)`. -/
theorem toUnitSquare_inv (ζ : Circle) :
    ((Circle.toUnitSquare ζ⁻¹).1 : ℝ) = ((Circle.toUnitSquare ζ).1 : ℝ) ∧
      ((Circle.toUnitSquare ζ⁻¹).2 : ℝ) = 1 - ((Circle.toUnitSquare ζ).2 : ℝ) := by
  rw [toUnitSquare_fst, toUnitSquare_snd, toUnitSquare_fst, toUnitSquare_snd,
    Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im, abs_neg]
  constructor <;> ring

end Circle

namespace FramedLink

open Set unitInterval Topology

/-- The positive unknot has one component. -/
theorem card_positiveUnknot : Nat.card positiveUnknot.ι = 1 :=
  Nat.card_unique (α := Unit)

/-- In polar coordinates about the vertical axis: the point with parameters `(θ, s, u)` lies in
the half-plane of angle `θ`, at the distance `ρ` from the axis, and its offset `(ρ - 1, z)` from
the point `θ` of the unit circle has the length of `(s - 1/2, u - 1/2) / 4`.  So the
cross-section at each angle is a square of side `1/4` centred on the unit circle. -/
theorem positiveUnknot_toFun_polar (θ : Circle) (s u : I) :
    ∃ ρ : ℝ, 0 < ρ ∧ (positiveUnknot.toFun () (θ, s, u)).1 = ρ * (θ : ℂ).re ∧
      (positiveUnknot.toFun () (θ, s, u)).2.1 = ρ * (θ : ℂ).im ∧
      (ρ - 1) ^ 2 + (positiveUnknot.toFun () (θ, s, u)).2.2 ^ 2 =
        (((s : ℝ) - 1 / 2) ^ 2 + ((u : ℝ) - 1 / 2) ^ 2) / 16 := by
  have hθ := Circle.coe_re_sq_add_im_sq θ
  have m1 := mul_nonneg s.2.1 (sub_nonneg.2 s.2.2)
  have m2 := mul_nonneg u.2.1 (sub_nonneg.2 u.2.2)
  have e1 := sq_nonneg ((θ : ℂ).re + ((s : ℝ) - 1 / 2))
  have e2 := sq_nonneg ((θ : ℂ).im + ((u : ℝ) - 1 / 2))
  refine ⟨1 + ((θ : ℂ).re * ((s : ℝ) - 1 / 2) + (θ : ℂ).im * ((u : ℝ) - 1 / 2)) / 4, by nlinarith,
    rfl, rfl, ?_⟩
  show (1 + ((θ : ℂ).re * ((s : ℝ) - 1 / 2) + (θ : ℂ).im * ((u : ℝ) - 1 / 2)) / 4 - 1) ^ 2 +
    (((θ : ℂ).re * ((u : ℝ) - 1 / 2) - (θ : ℂ).im * ((s : ℝ) - 1 / 2)) / 4) ^ 2 = _
  linear_combination ((((s : ℝ) - 1 / 2) ^ 2 + ((u : ℝ) - 1 / 2) ^ 2) / 16) * hθ

/-- The core of the positive unknot is the unit circle of the horizontal plane, run
counterclockwise. -/
theorem positiveUnknot_core (θ : Circle) :
    positiveUnknot.core () θ = ((θ : ℂ).re, (θ : ℂ).im, 0) := by
  show ((1 + ((θ : ℂ).re * ((1 / 2 : ℝ) - 1 / 2) + (θ : ℂ).im * ((1 / 2 : ℝ) - 1 / 2)) / 4) *
    (θ : ℂ).re, (1 + ((θ : ℂ).re * ((1 / 2 : ℝ) - 1 / 2) + (θ : ℂ).im * ((1 / 2 : ℝ) - 1 / 2)) / 4)
      * (θ : ℂ).im, ((θ : ℂ).re * ((1 / 2 : ℝ) - 1 / 2) - (θ : ℂ).im * ((1 / 2 : ℝ) - 1 / 2)) / 4)
        = _
  norm_num

/-- The cross-section at the angle `0`: the square `[7/8, 9/8] × {0} × [-1/8, 1/8]`, with the
first coordinate of the square pointing away from the axis and the second one upwards. -/
theorem positiveUnknot_toFun_one (s u : I) :
    positiveUnknot.toFun () (1, s, u) = (1 + ((s : ℝ) - 1 / 2) / 4, 0, ((u : ℝ) - 1 / 2) / 4) := by
  show ((1 + (((1 : Circle) : ℂ).re * ((s : ℝ) - 1 / 2) + ((1 : Circle) : ℂ).im *
    ((u : ℝ) - 1 / 2)) / 4) * ((1 : Circle) : ℂ).re, (1 + (((1 : Circle) : ℂ).re *
      ((s : ℝ) - 1 / 2) + ((1 : Circle) : ℂ).im * ((u : ℝ) - 1 / 2)) / 4) * ((1 : Circle) : ℂ).im,
        (((1 : Circle) : ℂ).re * ((u : ℝ) - 1 / 2) - ((1 : Circle) : ℂ).im * ((s : ℝ) - 1 / 2)) / 4)
          = _
  rw [Circle.coe_one, Complex.one_re, Complex.one_im]
  norm_num

/-- The cross-section at the angle `π/2`: there the second coordinate of the square points away
from the axis and the first one downwards; the square has made a quarter of a turn against the
half-plane that holds it. -/
theorem positiveUnknot_toFun_exp_pi_div_two (s u : I) :
    positiveUnknot.toFun () (Circle.exp (Real.pi / 2), s, u) =
      (0, 1 + ((u : ℝ) - 1 / 2) / 4, -(((s : ℝ) - 1 / 2) / 4)) := by
  have hre : ((Circle.exp (Real.pi / 2) : Circle) : ℂ).re = 0 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two]
  have him : ((Circle.exp (Real.pi / 2) : Circle) : ℂ).im = 1 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]
  show ((1 + (((Circle.exp (Real.pi / 2) : Circle) : ℂ).re * ((s : ℝ) - 1 / 2) +
    ((Circle.exp (Real.pi / 2) : Circle) : ℂ).im * ((u : ℝ) - 1 / 2)) / 4) *
      ((Circle.exp (Real.pi / 2) : Circle) : ℂ).re,
    (1 + (((Circle.exp (Real.pi / 2) : Circle) : ℂ).re * ((s : ℝ) - 1 / 2) +
      ((Circle.exp (Real.pi / 2) : Circle) : ℂ).im * ((u : ℝ) - 1 / 2)) / 4) *
        ((Circle.exp (Real.pi / 2) : Circle) : ℂ).im,
    (((Circle.exp (Real.pi / 2) : Circle) : ℂ).re * ((u : ℝ) - 1 / 2) -
      ((Circle.exp (Real.pi / 2) : Circle) : ℂ).im * ((s : ℝ) - 1 / 2)) / 4) = _
  rw [hre, him]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (1 + (0 * ((s : ℝ) - 1 / 2) + 1 * ((u : ℝ) - 1 / 2)) / 4) * 0 = 0
    ring
  · show (1 + (0 * ((s : ℝ) - 1 / 2) + 1 * ((u : ℝ) - 1 / 2)) / 4) * 1 =
      1 + ((u : ℝ) - 1 / 2) / 4
    ring
  · show (0 * ((u : ℝ) - 1 / 2) - 1 * ((s : ℝ) - 1 / 2)) / 4 = -(((s : ℝ) - 1 / 2) / 4)
    ring

/-- The edge `s = 3/4`, `u = 1/2` of the ribbon of the positive unknot: the curve
`θ ↦ ((1 + cos θ / 16) cos θ, (1 + cos θ / 16) sin θ, - sin θ / 16)`. -/
theorem positiveUnknot_toFun_edge (θ : Circle) :
    positiveUnknot.toFun () (θ, ⟨3 / 4, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num,
      by norm_num⟩) = ((1 + (θ : ℂ).re / 16) * (θ : ℂ).re, (1 + (θ : ℂ).re / 16) * (θ : ℂ).im,
        -((θ : ℂ).im / 16)) := by
  show ((1 + ((θ : ℂ).re * ((3 / 4 : ℝ) - 1 / 2) + (θ : ℂ).im * ((1 / 2 : ℝ) - 1 / 2)) / 4) *
    (θ : ℂ).re, (1 + ((θ : ℂ).re * ((3 / 4 : ℝ) - 1 / 2) + (θ : ℂ).im * ((1 / 2 : ℝ) - 1 / 2)) / 4)
      * (θ : ℂ).im, ((θ : ℂ).re * ((1 / 2 : ℝ) - 1 / 2) - (θ : ℂ).im * ((3 / 4 : ℝ) - 1 / 2)) / 4)
        = _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show _ = (1 + (θ : ℂ).re / 16) * (θ : ℂ).re
    ring
  · show _ = (1 + (θ : ℂ).re / 16) * (θ : ℂ).im
    ring
  · show _ = -((θ : ℂ).im / 16)
    ring

/-- The edge `s = 3/4`, `u = 1/2` of the ribbon of the positive unknot meets the flat disc that
the core bounds in one point only, at `θ = -1`.  It runs under the disc for `im θ > 0` and over
it for `im θ < 0`, so it passes upwards through the disc, which the core runs around
counterclockwise: the edge and the core have linking number `+1`. -/
theorem positiveUnknot_edge_mem_disc_iff (θ : Circle) :
    ((positiveUnknot.toFun () (θ, ⟨3 / 4, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num,
        by norm_num⟩)).2.2 = 0 ∧
      (positiveUnknot.toFun () (θ, ⟨3 / 4, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num,
        by norm_num⟩)).1 ^ 2 +
      (positiveUnknot.toFun () (θ, ⟨3 / 4, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num,
        by norm_num⟩)).2.1 ^ 2 ≤ 1) ↔ θ = -1 := by
  rw [positiveUnknot_toFun_edge]
  have hθ := Circle.coe_re_sq_add_im_sq θ
  constructor
  · rintro ⟨h1, h2⟩
    have him : (θ : ℂ).im = 0 := by
      have h1' : -((θ : ℂ).im / 16) = 0 := h1
      linarith
    have h2' : ((1 + (θ : ℂ).re / 16) * (θ : ℂ).re) ^ 2 + ((1 + (θ : ℂ).re / 16) * (θ : ℂ).im) ^ 2
        ≤ 1 := h2
    rw [him] at hθ h2'
    have hre : (θ : ℂ).re = -1 := by
      have h3 : ((θ : ℂ).re - 1) * ((θ : ℂ).re + 1) = 0 := by linear_combination hθ
      rcases mul_eq_zero.1 h3 with h | h
      · have h4 : (θ : ℂ).re = 1 := by linarith
        rw [h4] at h2'
        norm_num at h2'
      · linarith
    apply Circle.ext
    rw [Circle.coe_neg, Circle.coe_one]
    exact Complex.ext (by rw [hre]; simp) (by rw [him]; simp)
  · rintro rfl
    have hre : ((-1 : Circle) : ℂ).re = -1 := by rw [Circle.coe_neg, Circle.coe_one]; simp
    have him : ((-1 : Circle) : ℂ).im = 0 := by rw [Circle.coe_neg, Circle.coe_one]; simp
    refine ⟨?_, ?_⟩
    · show -(((-1 : Circle) : ℂ).im / 16) = 0
      rw [him]
      norm_num
    · show ((1 + ((-1 : Circle) : ℂ).re / 16) * ((-1 : Circle) : ℂ).re) ^ 2 +
        ((1 + ((-1 : Circle) : ℂ).re / 16) * ((-1 : Circle) : ℂ).im) ^ 2 ≤ 1
      rw [hre, him]
      norm_num

/-- The sign of the intersection of the edge `s = 3/4`, `u = 1/2` with the flat disc.  The core
runs counterclockwise in the horizontal plane, so the disc that it bounds has the upward normal;
at the only crossing, the angle `π`, the height of the edge grows, at the rate `1/16`.  The
crossing is transversal and positive: the edge and the core have linking number `+1`, not `-1`. -/
theorem positiveUnknot_edge_crosses_upwards :
    (∀ t : ℝ, positiveUnknot.core () (Circle.exp t) = (Real.cos t, Real.sin t, 0)) ∧
      HasDerivAt (fun t : ℝ => (positiveUnknot.toFun () (Circle.exp t,
        ⟨3 / 4, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)).2.2)
        (1 / 16) Real.pi := by
  refine ⟨fun t => ?_, ?_⟩
  · rw [positiveUnknot_core, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  · simp only [positiveUnknot_toFun_edge, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have h : HasDerivAt (fun t : ℝ => -(Real.sin t / 16)) (-(Real.cos Real.pi / 16)) Real.pi :=
      ((Real.hasDerivAt_sin Real.pi).div_const 16).neg
    rw [Real.cos_pi, neg_div, neg_neg] at h
    exact h

/-- A point `L.toFun k p` of the `k`-th tube lies in the exterior exactly when `p` is on the
boundary torus: one of the two coordinates of `p` in the square is `0` or `1`. -/
theorem toFun_mem_exterior_iff (L : FramedLink (ℝ × ℝ × ℝ)) (k : L.ι) (p : Circle × I × I) :
    L.toFun k p ∈ L.exterior ↔
      (p.2.1 : ℝ) = 0 ∨ (p.2.1 : ℝ) = 1 ∨ (p.2.2 : ℝ) = 0 ∨ (p.2.2 : ℝ) = 1 := by
  constructor
  · intro h
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨h1, h2, h3, h4⟩ := hne
    exact h (mem_iUnion.2 ⟨k, p, ⟨⟨lt_of_le_of_ne p.2.1.2.1 (Ne.symm h1),
      lt_of_le_of_ne p.2.1.2.2 h2⟩, ⟨lt_of_le_of_ne p.2.2.2.1 (Ne.symm h3),
      lt_of_le_of_ne p.2.2.2.2 h4⟩⟩, rfl⟩)
  · intro h hx
    obtain ⟨k', q, ⟨hq1, hq2⟩, hq⟩ := mem_iUnion.1 hx
    obtain ⟨-, rfl⟩ := Prod.mk.inj (@L.injective (k', q) (k, p) hq)
    rcases h with h | h | h | h
    · exact hq1.1.ne' h
    · exact hq1.2.ne h
    · exact hq2.1.ne' h
    · exact hq2.2.ne h

/-- The points at which the surgery glues the solid tori in, `L.toFun k (ζ, θ.toUnitSquare)`,
lie in the exterior. -/
theorem toFun_toUnitSquare_mem_exterior (L : FramedLink (ℝ × ℝ × ℝ)) (k : L.ι) (ζ θ : Circle) :
    L.toFun k (ζ, θ.toUnitSquare) ∈ L.exterior :=
  (toFun_mem_exterior_iff L k _).2 (Circle.toUnitSquare_mem_boundary θ)

/-- No point of the core of a component lies in the exterior. -/
theorem core_notMem_exterior (L : FramedLink (ℝ × ℝ × ℝ)) (k : L.ι) (θ : Circle) :
    L.core k θ ∉ L.exterior := by
  intro h
  have h' := (toFun_mem_exterior_iff L k _).1 h
  norm_num at h'

/-- The ribbon of a framed link does not meet its exterior. -/
theorem disjoint_ribbon_exterior (L : FramedLink (ℝ × ℝ × ℝ)) : Disjoint L.ribbon L.exterior := by
  rw [Set.disjoint_left]
  rintro x ⟨k, θ, s, rfl⟩ h
  have h' := (toFun_mem_exterior_iff L k _).1 h
  simp only [band] at h'
  rcases h' with h' | h' | h' | h'
  · linarith [s.2.1]
  · linarith [s.2.2]
  · norm_num at h'
  · norm_num at h'

/-- A point off all the tubes lies in the exterior. -/
theorem mem_exterior_of_forall_notMem_range (L : FramedLink (ℝ × ℝ × ℝ)) (x : ℝ × ℝ × ℝ)
    (hx : ∀ k, x ∉ range (L.toFun k)) : x ∈ L.exterior := by
  intro h
  obtain ⟨k, p, -, hp⟩ := mem_iUnion.1 h
  exact hx k ⟨p, hp⟩

/-- The exterior and the tubes cover the space. -/
theorem exterior_union_iUnion_range (L : FramedLink (ℝ × ℝ × ℝ)) :
    L.exterior ∪ ⋃ k, range (L.toFun k) = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases h : ∀ k, x ∉ range (L.toFun k)
  · exact Or.inl (mem_exterior_of_forall_notMem_range L x h)
  · exact Or.inr (mem_iUnion.2 (not_forall_not.1 h))

/-- The exterior of the empty link is the whole space. -/
theorem exterior_empty : (FramedLink.empty (ℝ × ℝ × ℝ)).exterior = univ :=
  eq_univ_of_forall fun x =>
    mem_exterior_of_forall_notMem_range _ x fun k => k.elim

/-- The exterior of a link with a component is not the whole space. -/
theorem exterior_ne_univ (L : FramedLink (ℝ × ℝ × ℝ)) (k : L.ι) : L.exterior ≠ univ := fun h =>
  core_notMem_exterior L k 1 (h ▸ mem_univ _)

/-- The complement of the exterior is bounded: the exterior contains a neighbourhood of
infinity. -/
theorem isBounded_compl_exterior (L : FramedLink (ℝ × ℝ × ℝ)) :
    Bornology.IsBounded L.exteriorᶜ := by
  have hc : IsCompact (⋃ k, range (L.toFun k)) :=
    isCompact_iUnion fun k => isCompact_range (L.toFun k).continuous
  refine hc.isBounded.subset fun x hx => ?_
  rw [exterior, compl_compl] at hx
  obtain ⟨k, p, -, hp⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨k, p, hp⟩

/-- The exterior is closed: the open tubes are open, by invariance of domain. -/
theorem isClosed_exterior (L : FramedLink (ℝ × ℝ × ℝ)) : IsClosed L.exterior := by
  rw [exterior, isClosed_compl_iff]
  refine isOpen_iUnion fun k => ?_
  have hf : Continuous fun q : ℝ × ℝ × ℝ => L.toFun k
      (Circle.exp q.1, projIcc 0 1 zero_le_one q.2.1, projIcc 0 1 zero_le_one q.2.2) :=
    (L.toFun k).continuous.comp ((Circle.exp.continuous.comp continuous_fst).prodMk
      ((continuous_projIcc.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_projIcc.comp (continuous_snd.comp continuous_snd))))
  have himg : L.toFun k '' {x | (x.2.1 : ℝ) ∈ Ioo 0 1 ∧ (x.2.2 : ℝ) ∈ Ioo 0 1} =
      ⋃ a : ℝ, (fun q : ℝ × ℝ × ℝ => L.toFun k
        (Circle.exp q.1, projIcc 0 1 zero_le_one q.2.1, projIcc 0 1 zero_le_one q.2.2)) ''
          (Ioo a (a + 2 * Real.pi) ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    ext x
    simp only [mem_image, mem_iUnion]
    constructor
    · rintro ⟨⟨θ, s, u⟩, ⟨hs, hu⟩, rfl⟩
      refine ⟨Complex.arg θ - Real.pi, (Complex.arg θ, s, u), ⟨⟨?_, ?_⟩, hs, hu⟩, ?_⟩
      · show Complex.arg θ - Real.pi < Complex.arg θ
        linarith [Real.pi_pos]
      · show Complex.arg θ < Complex.arg θ - Real.pi + 2 * Real.pi
        linarith [Real.pi_pos]
      · show L.toFun k (Circle.exp (Complex.arg θ), projIcc 0 1 zero_le_one (s : ℝ),
          projIcc 0 1 zero_le_one (u : ℝ)) = _
        rw [Circle.exp_arg, projIcc_val, projIcc_val]
    · rintro ⟨a, ⟨t, s, u⟩, ⟨-, hs, hu⟩, rfl⟩
      refine ⟨(Circle.exp t, projIcc 0 1 zero_le_one s, projIcc 0 1 zero_le_one u), ⟨?_, ?_⟩, rfl⟩
      · show ((projIcc 0 1 zero_le_one s : I) : ℝ) ∈ Ioo (0 : ℝ) 1
        rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)]
        exact hs
      · show ((projIcc 0 1 zero_le_one u : I) : ℝ) ∈ Ioo (0 : ℝ) 1
        rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hu)]
        exact hu
  rw [himg]
  refine isOpen_iUnion fun a => InvarianceOfDomain.isOpen_image_of_injOn rfl
    (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)) hf.continuousOn ?_
  rintro ⟨t, s, u⟩ ⟨ht, hs, hu⟩ ⟨t', s', u'⟩ ⟨ht', hs', hu'⟩ h
  obtain ⟨-, h⟩ := Prod.mk.inj (@L.injective (k, _) (k, _) h)
  obtain ⟨h1, h⟩ := Prod.mk.inj h
  obtain ⟨h2, h3⟩ := Prod.mk.inj h
  have e2 : s = s' := by
    have := congrArg Subtype.val h2
    rwa [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs),
      projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs')] at this
  have e3 : u = u' := by
    have := congrArg Subtype.val h3
    rwa [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hu),
      projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hu')] at this
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  have hm0 : m = 0 := by
    have h1 : (-1 : ℝ) < m := by
      by_contra hle
      rw [not_lt] at hle
      nlinarith [Real.pi_pos, ht.1, ht.2, ht'.1, ht'.2]
    have h2 : (m : ℝ) < 1 := by
      by_contra hle
      rw [not_lt] at hle
      nlinarith [Real.pi_pos, ht.1, ht.2, ht'.1, ht'.2]
    have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
    have h2' : m < (1 : ℤ) := by exact_mod_cast h2
    omega
  rw [hm0] at hm
  simp only [Int.cast_zero, zero_mul, add_zero] at hm
  exact Prod.ext hm (Prod.ext e2 e3)

/-- The open square is dense in the square. -/
theorem dense_openSquare :
    Dense {x : Circle × I × I | (x.2.1 : ℝ) ∈ Ioo 0 1 ∧ (x.2.2 : ℝ) ∈ Ioo 0 1} := by
  have hA : Dense {s : I | (s : ℝ) ∈ Ioo 0 1} := by
    rw [Subtype.dense_iff]
    have himg : ((↑) : I → ℝ) '' {s : I | (s : ℝ) ∈ Ioo 0 1} = Ioo 0 1 := by
      ext x
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact hs
      · intro hx
        exact ⟨⟨x, Ioo_subset_Icc_self hx⟩, hx, rfl⟩
    rw [himg, closure_Ioo zero_ne_one]
  have hprod : {x : Circle × I × I | (x.2.1 : ℝ) ∈ Ioo 0 1 ∧ (x.2.2 : ℝ) ∈ Ioo 0 1} =
      univ ×ˢ ({s : I | (s : ℝ) ∈ Ioo 0 1} ×ˢ {s : I | (s : ℝ) ∈ Ioo 0 1}) := by
    ext x
    simp
  rw [hprod]
  exact dense_univ.prod (hA.prod hA)

/-- Every point of a tube is a limit of points that are not in the exterior. -/
theorem toFun_mem_closure_compl_exterior (L : FramedLink (ℝ × ℝ × ℝ)) (k : L.ι)
    (p : Circle × I × I) : L.toFun k p ∈ closure L.exteriorᶜ := by
  have h1 : L.toFun k p ∈
      closure (L.toFun k '' {x | (x.2.1 : ℝ) ∈ Ioo 0 1 ∧ (x.2.2 : ℝ) ∈ Ioo 0 1}) :=
    image_closure_subset_closure_image (L.toFun k).continuous
      (mem_image_of_mem _ (dense_openSquare p))
  refine closure_mono (fun x hx => ?_) h1
  rw [exterior, compl_compl]
  exact mem_iUnion.2 ⟨k, hx⟩

/-- The frontier of the exterior is the union of the boundary tori of the tubes. -/
theorem frontier_exterior (L : FramedLink (ℝ × ℝ × ℝ)) :
    frontier L.exterior = ⋃ k, L.toFun k '' {p | (p.2.1 : ℝ) = 0 ∨ (p.2.1 : ℝ) = 1 ∨
      (p.2.2 : ℝ) = 0 ∨ (p.2.2 : ℝ) = 1} := by
  rw [frontier_eq_closure_inter_closure, (isClosed_exterior L).closure_eq]
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    have hc : IsClosed (⋃ k, range (L.toFun k)) :=
      (isCompact_iUnion fun k => isCompact_range (L.toFun k).continuous).isClosed
    have hsub : L.exteriorᶜ ⊆ ⋃ k, range (L.toFun k) := by
      intro y hy
      rw [exterior, compl_compl] at hy
      obtain ⟨k, p, -, hp⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨k, p, hp⟩
    obtain ⟨k, p, rfl⟩ := mem_iUnion.1 (closure_minimal hsub hc hx')
    exact mem_iUnion.2 ⟨k, p, (toFun_mem_exterior_iff L k p).1 hx, rfl⟩
  · intro hx
    obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact ⟨(toFun_mem_exterior_iff L k p).2 hp, toFun_mem_closure_compl_exterior L k p⟩

/-- The exterior of the positive unknot holds the origin. -/
theorem zero_mem_exterior_positiveUnknot : (0 : ℝ × ℝ × ℝ) ∈ positiveUnknot.exterior := by
  refine mem_exterior_of_forall_notMem_range _ _ fun k => ?_
  rintro ⟨⟨θ, s, u⟩, h⟩
  obtain ⟨ρ, hρ, h1, h2, -⟩ := positiveUnknot_toFun_polar θ s u
  have h' : positiveUnknot.toFun () (θ, s, u) = 0 := h
  rw [h'] at h1 h2
  have hθ := Circle.coe_re_sq_add_im_sq θ
  have hre : (θ : ℂ).re = 0 := (mul_eq_zero.1 h1.symm).resolve_left hρ.ne'
  have him : (θ : ℂ).im = 0 := (mul_eq_zero.1 h2.symm).resolve_left hρ.ne'
  rw [hre, him] at hθ
  norm_num at hθ

/-- The exterior of the positive unknot does not hold the point `(1, 0, 0)` of the core, and
holds the point `(9/8, 0, 0)` of the boundary torus. -/
theorem exterior_positiveUnknot_points :
    ((1, 0, 0) : ℝ × ℝ × ℝ) ∉ positiveUnknot.exterior ∧
      ((9 / 8, 0, 0) : ℝ × ℝ × ℝ) ∈ positiveUnknot.exterior := by
  constructor
  · have h := core_notMem_exterior positiveUnknot () 1
    rwa [positiveUnknot_core, Circle.coe_one, Complex.one_re, Complex.one_im] at h
  · have h := (toFun_mem_exterior_iff positiveUnknot ()
      (1, 1, ⟨1 / 2, by norm_num, by norm_num⟩)).2 (Or.inr (Or.inl rfl))
    rw [positiveUnknot_toFun_one] at h
    have e : ((1 + (((1 : I) : ℝ) - 1 / 2) / 4, 0, ((1 / 2 : ℝ) - 1 / 2) / 4) : ℝ × ℝ × ℝ) =
        (9 / 8, 0, 0) := by
      rw [Set.Icc.coe_one]
      norm_num
    rwa [e] at h

/-- The components of `L.sublink S` are the components of `L` with index in `S`, with the same
tubes. -/
theorem sublink_toFun {M : Type*} [TopologicalSpace M] (L : FramedLink M) (S : Set L.ι) (k : S) :
    (L.sublink S).toFun k = L.toFun k :=
  rfl

/-- The number of components of `L.sublink S` is the number of elements of `S`. -/
theorem card_sublink {M : Type*} [TopologicalSpace M] (L : FramedLink M) (S : Set L.ι) :
    Nat.card (L.sublink S).ι = S.ncard :=
  Nat.card_coe_set_eq S

/-- The ribbon of `L.sublink S` is made of the ribbons of the components of `L` with index in
`S`. -/
theorem ribbon_sublink {M : Type*} [TopologicalSpace M] (L : FramedLink M) (S : Set L.ι) :
    (L.sublink S).ribbon =
      {x | ∃ k ∈ S, ∃ θ s, L.toFun k (θ, band s, ⟨1 / 2, by norm_num, by norm_num⟩) = x} := by
  ext x
  constructor
  · rintro ⟨k, θ, s, h⟩
    exact ⟨k.1, k.2, θ, s, h⟩
  · rintro ⟨k, hk, θ, s, h⟩
    exact ⟨⟨k, hk⟩, θ, s, h⟩

/-- The ribbon of a sublink is a part of the ribbon of the link. -/
theorem ribbon_sublink_subset {M : Type*} [TopologicalSpace M] (L : FramedLink M)
    (S : Set L.ι) : (L.sublink S).ribbon ⊆ L.ribbon := by
  rintro x ⟨k, θ, s, h⟩
  exact ⟨k.1, θ, s, h⟩

/-- The sublink on all the components has the ribbon of the link. -/
theorem ribbon_sublink_univ {M : Type*} [TopologicalSpace M] (L : FramedLink M) :
    (L.sublink univ).ribbon = L.ribbon := by
  refine (ribbon_sublink_subset L univ).antisymm ?_
  rintro x ⟨k, θ, s, h⟩
  exact ⟨⟨k, mem_univ k⟩, θ, s, h⟩

/-- The sublink on no component has an empty ribbon. -/
theorem ribbon_sublink_empty {M : Type*} [TopologicalSpace M] (L : FramedLink M) :
    (L.sublink ∅).ribbon = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨k, -⟩
  exact k.2

/-- The ribbon of the sublink on a union is the union of the ribbons. -/
theorem ribbon_sublink_union {M : Type*} [TopologicalSpace M] (L : FramedLink M)
    (S T : Set L.ι) :
    (L.sublink (S ∪ T)).ribbon = (L.sublink S).ribbon ∪ (L.sublink T).ribbon := by
  ext x
  constructor
  · rintro ⟨⟨k, hk | hk⟩, θ, s, h⟩
    · exact Or.inl ⟨⟨k, hk⟩, θ, s, h⟩
    · exact Or.inr ⟨⟨k, hk⟩, θ, s, h⟩
  · rintro (⟨k, θ, s, h⟩ | ⟨k, θ, s, h⟩)
    · exact ⟨⟨k.1, Or.inl k.2⟩, θ, s, h⟩
    · exact ⟨⟨k.1, Or.inr k.2⟩, θ, s, h⟩

/-- Sublinks on disjoint sets of components have disjoint ribbons. -/
theorem disjoint_ribbon_sublink {M : Type*} [TopologicalSpace M] (L : FramedLink M)
    {S T : Set L.ι} (h : Disjoint S T) :
    Disjoint (L.sublink S).ribbon (L.sublink T).ribbon := by
  rw [Set.disjoint_left]
  rintro x ⟨k, θ, s, hx⟩ ⟨k', θ', s', hx'⟩
  have e : L.toFun k.1 (θ, band s, ⟨1 / 2, by norm_num, by norm_num⟩) =
      L.toFun k'.1 (θ', band s', ⟨1 / 2, by norm_num, by norm_num⟩) := hx.trans hx'.symm
  obtain ⟨e1, -⟩ := Prod.mk.inj (@L.injective (k.1, _) (k'.1, _) e)
  exact Set.disjoint_left.1 h k.2 (e1 ▸ k'.2)

/-- The sublink on all the components is isotopic to the link. -/
theorem sublink_univ_isotopic {M : Type*} [TopologicalSpace M] (L : FramedLink M) :
    (L.sublink univ).Isotopic L :=
  ⟨ContinuousMap.id M, ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl M, rfl⟩, by
    rw [ribbon_sublink_univ]
    exact image_id _⟩

/-- The sublink of the positive unknot on its one component is isotopic to the positive
unknot. -/
theorem sublink_univ_positiveUnknot_isotopic :
    (positiveUnknot.sublink univ).Isotopic positiveUnknot :=
  sublink_univ_isotopic _

/-- The sublink of the positive unknot on no component is not isotopic to the positive unknot:
its ribbon is empty. -/
theorem not_isotopic_sublink_empty_positiveUnknot :
    ¬ (positiveUnknot.sublink ∅).Isotopic positiveUnknot := by
  rintro ⟨φ, -, h⟩
  rw [ribbon_sublink_empty, image_empty] at h
  have hx : positiveUnknot.toFun () (1, band 0, ⟨1 / 2, by norm_num, by norm_num⟩) ∈
      positiveUnknot.ribbon := ⟨(), 1, 0, rfl⟩
  rw [← h] at hx
  exact hx

/-- Leaving components out enlarges the exterior. -/
theorem exterior_subset_exterior_sublink (L : FramedLink (ℝ × ℝ × ℝ)) (S : Set L.ι) :
    L.exterior ⊆ (L.sublink S).exterior := by
  intro x hx h
  obtain ⟨k, p, hp, e⟩ := mem_iUnion.1 h
  exact hx (mem_iUnion.2 ⟨k.1, p, hp, e⟩)

/-- The sublink on all the components has the exterior of the link. -/
theorem exterior_sublink_univ (L : FramedLink (ℝ × ℝ × ℝ)) :
    (L.sublink univ).exterior = L.exterior := by
  refine Subset.antisymm (fun x hx h => ?_) (exterior_subset_exterior_sublink L univ)
  obtain ⟨k, p, hp, e⟩ := mem_iUnion.1 h
  exact hx (mem_iUnion.2 ⟨⟨k, mem_univ k⟩, p, hp, e⟩)

/-- The exterior of the sublink on no component is the whole space. -/
theorem exterior_sublink_empty (L : FramedLink (ℝ × ℝ × ℝ)) :
    (L.sublink ∅).exterior = univ :=
  eq_univ_of_forall fun x => mem_exterior_of_forall_notMem_range _ x fun k => k.2.elim

end FramedLink

/-!
## Linking matrices
-/

namespace FramedLink.LinkingMatrixSanity

open Set

/-- The flat round unknot has linking matrix `0`. -/
theorem isLinkingMatrix_unknot : FramedLink.unknot.IsLinkingMatrix 0 :=
  FramedUnlink.isLinkingMatrix_unknot

open scoped Classical in
/-- The flat round unknot does not have the linking matrix `1`: its framing number is `0` only. -/
theorem not_isLinkingMatrix_unknot_one : ¬ FramedLink.unknot.IsLinkingMatrix 1 := fun h => by
  have h0 := FramedUnlink.isFramingNumber_eq_zero_of_planar (L := FramedLink.unknot) (k := ())
    (fun p => by
      change (FramedLink.unknot.toFun () (_, FramedLink.band p.2, _)).2.2 = 0
      simp [FramedLink.unknot, SolidTorus.toEuclidean, SolidTorus.core]) (h.1 ())
  have h1 : (1 : Matrix FramedLink.unknot.ι FramedLink.unknot.ι ℤ) () () = 1 :=
    @Matrix.one_apply_eq _ _ (fun a b => Classical.propDecidable (a = b)) _ _ ()
  exact one_ne_zero (h1.symm.trans h0)

open scoped Classical in
/-- The split unlink of two `+1`-framed round unknots has the identity as linking matrix, and one
of its components lies strictly above the plane `x = z`. -/
theorem exists_isLinkingMatrix_one_component_above :
    ∃ (L : FramedLink (ℝ × ℝ × ℝ)) (j k : L.ι), j ≠ k ∧ L.IsLinkingMatrix 1 ∧
      ∀ p : Circle × unitInterval, (L.ribbonMap (j, p)).1 < (L.ribbonMap (j, p)).2.2 := by
  refine ⟨FramedUnlink.splitPair, true, false, fun h => Bool.noConfusion h,
    FramedUnlink.isLinkingMatrix_splitPair, fun p => ?_⟩
  have h := abs_lt.1 (FramedUnlink.abs_height_positiveUnknot_lt (p.1, FramedLink.band p.2,
    ⟨1 / 2, by norm_num, by norm_num⟩))
  have hx := abs_le.1 (Circle.norm_coe p.1 ▸ Complex.abs_re_le_norm (p.1 : ℂ))
  have hy := abs_le.1 (Circle.norm_coe p.1 ▸ Complex.abs_im_le_norm (p.1 : ℂ))
  have hs := (FramedLink.band p.2).2.1
  have hs' := (FramedLink.band p.2).2.2
  simp only [FramedLink.ribbonMap, FramedUnlink.splitPair, FramedUnlink.height, if_true,
    ContinuousMap.coe_mk, Prod.fst_add, Prod.snd_add, add_zero]
  simp only [FramedLink.positiveUnknot, ContinuousMap.coe_mk] at h ⊢
  have h1 : |(p.1 : ℂ).re * ((FramedLink.band p.2 : ℝ) - 1 / 2)| ≤ 1 * (1 / 2) := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 hx) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) zero_le_one
  have h2 := abs_le.1 h1
  have h3 : |(1 + (p.1 : ℂ).re * ((FramedLink.band p.2 : ℝ) - 1 / 2) / 4) * (p.1 : ℂ).re| ≤
      9 / 8 * 1 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 hx) (abs_nonneg _)
      (by norm_num)
  have h4 := abs_le.1 h3
  ring_nf at h h4 ⊢
  linarith

open scoped Classical in
/-- Every linking matrix of the split unlink vanishes between its two components, and there is
such a matrix. -/
theorem exists_linking_forced_zero :
    ∃ (L : FramedLink (ℝ × ℝ × ℝ)) (j k : L.ι), j ≠ k ∧ (∃ Λ, L.IsLinkingMatrix Λ) ∧
      ∀ Λ, L.IsLinkingMatrix Λ → Λ j k = 0 :=
  ⟨FramedUnlink.splitPair, false, true, fun h => Bool.noConfusion h,
    ⟨1, FramedUnlink.isLinkingMatrix_splitPair⟩,
    fun _ h => FramedUnlink.isLinkingMatrix_splitPair_apply h fun e => Bool.noConfusion e⟩

/-- Framings of both signs occur on the diagonal: a round unknot of framing `1` and a mirrored
one split from it have the linking matrix `diag(1, -1)`. -/
theorem isLinkingMatrix_mixedPair :
    ∃ Λ, FramedUnlink.mixedPair.IsLinkingMatrix Λ ∧ Λ false false = 1 ∧ Λ true true = -1 ∧
      Λ false true = 0 := by
  classical
  exact ⟨_, FramedUnlink.isLinkingMatrix_mixedPair, Matrix.diagonal_apply_eq _ _,
    Matrix.diagonal_apply_eq _ _, Matrix.diagonal_apply_ne _ fun h => Bool.noConfusion h⟩

/-- The Hopf link of two flat bands has a symmetric linking matrix with diagonal `0` and linking
number `1` between the components. -/
theorem exists_isLinkingMatrix_hopfPair :
    ∃ Λ : Matrix Bool Bool ℤ, HopfBands.hopfPair.IsLinkingMatrix Λ ∧
      Λ false false = 0 ∧ Λ true true = 0 ∧ Λ false true = 1 ∧ Λ true false = 1 :=
  ⟨_, HopfBands.isLinkingMatrix_hopfPair, rfl, rfl, rfl, rfl⟩

end FramedLink.LinkingMatrixSanity

/-!
## Integral surgery
-/

namespace FramedLink.SurgerySanity

open Set unitInterval

/-- The point of the pieces that stands for a piece: a boundary point of a solid torus stands as
the point of the exterior that it is glued to. -/
noncomputable def glueTarget (L : FramedLink (ℝ × ℝ × ℝ))
    (a : L.exterior ⊕ (Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × Circle)) :
    L.exterior ⊕ (Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × Circle) :=
  open scoped Classical in
  Sum.elim Sum.inl (fun y => if h : ‖(y.2.1 : ℂ)‖ = 1 then
    Sum.inl ⟨L.toFun y.1 (⟨y.2.1, mem_sphere_zero_iff_norm.2 h⟩, y.2.2.toUnitSquare),
      toFun_toUnitSquare_mem_exterior L y.1 _ _⟩ else Sum.inr y) a

/-- Glued pieces stand as the same point. -/
theorem glueTarget_eq_of_quot_eq {L : FramedLink (ℝ × ℝ × ℝ)}
    {a b : L.exterior ⊕ (Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × Circle)}
    (h : Quot.mk L.SurgeryGlue a = Quot.mk L.SurgeryGlue b) :
    glueTarget L a = glueTarget L b := by
  refine congrArg (Quot.lift (glueTarget L) ?_) h
  rintro _ _ ⟨k, ζ, θ, h, rfl, rfl⟩
  simp only [glueTarget, Sum.elim_inl, Sum.elim_inr]
  split_ifs with hn
  · rfl
  · exact absurd (Circle.norm_coe ζ) hn

/-- The surgery identifies no two points of the exterior. -/
theorem exterior_injective_surgery (L : FramedLink (ℝ × ℝ × ℝ)) :
    Function.Injective fun x : L.exterior => Quot.mk L.SurgeryGlue (Sum.inl x) :=
  fun _ _ h => Sum.inl_injective (glueTarget_eq_of_quot_eq h)

/-- A point of a solid torus off its boundary is no point of the exterior. -/
theorem inner_ne_exterior (L : FramedLink (ℝ × ℝ × ℝ)) (k : L.ι)
    (w : Metric.closedBall (0 : ℂ) 1) (hw : ‖(w : ℂ)‖ < 1) (θ : Circle) (x : L.exterior) :
    Quot.mk L.SurgeryGlue (Sum.inr ⟨k, w, θ⟩) ≠ Quot.mk L.SurgeryGlue (Sum.inl x) := fun h => by
  have := glueTarget_eq_of_quot_eq h
  simp [glueTarget, hw.ne] at this

/-- Only points of the exterior are related to points of solid tori, never the other way. -/
theorem not_surgeryGlue_inr (L : FramedLink (ℝ × ℝ × ℝ))
    (y : Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × Circle)
    (b : L.exterior ⊕ (Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × Circle)) :
    ¬ L.SurgeryGlue (Sum.inr y) b := by
  rintro ⟨k, ζ, θ, h, e, -⟩
  exact Sum.inr_ne_inl e

/-- On the positive unknot the boundary point `(-1, 1)` of the solid torus is glued to the point
`(-7/8, 0, 0)`. -/
theorem surgeryGlue_positiveUnknot_value :
    ∃ h, FramedLink.positiveUnknot.SurgeryGlue (Sum.inl ⟨(-(7 / 8), 0, 0), h⟩)
      (Sum.inr ⟨(), ⟨-1, by simp⟩, 1⟩) := by
  have e : FramedLink.positiveUnknot.toFun () (-1, (1 : Circle).toUnitSquare) =
      (-(7 / 8), 0, 0) := by
    have h1 : (((1 : Circle).toUnitSquare).1 : ℝ) = 1 := by simp [Circle.toUnitSquare_fst]; norm_num
    have h2 : (((1 : Circle).toUnitSquare).2 : ℝ) = 1 / 2 := by simp [Circle.toUnitSquare_snd]
    simp [FramedLink.positiveUnknot, h1, h2, Circle.coe_neg]
    norm_num
  have hm := toFun_toUnitSquare_mem_exterior FramedLink.positiveUnknot () (-1) 1
  refine ⟨e ▸ hm, (), -1, 1, hm, ?_, ?_⟩
  · simp only [e]
  · simp [Circle.coe_neg]

/-- The surgery is compact. -/
theorem compactSpace_surgery (L : FramedLink (ℝ × ℝ × ℝ)) : CompactSpace L.surgery :=
  inferInstance

/-- Surgery on the empty link is the 3-sphere. -/
theorem surgery_empty :
    Nonempty ((FramedLink.empty (ℝ × ℝ × ℝ)).surgery ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  let L := FramedLink.empty (ℝ × ℝ × ℝ)
  have : IsEmpty L.ι := ⟨fun k => k.elim⟩
  have hext : ∀ x, x ∈ L.exterior := fun x => (exterior_empty : L.exterior = univ) ▸ mem_univ x
  have hr : ∀ a b, L.SurgeryGlue a b →
      Sum.elim Subtype.val (fun y => isEmptyElim y.1) a =
        (Sum.elim Subtype.val (fun y => isEmptyElim y.1) b : ℝ × ℝ × ℝ) :=
    fun _ _ ⟨k, _⟩ => isEmptyElim k
  let e : Quot L.SurgeryGlue ≃ₜ ℝ × ℝ × ℝ :=
    { toFun := Quot.lift _ hr
      invFun := fun x => Quot.mk _ (Sum.inl ⟨x, hext x⟩)
      left_inv := by
        rintro ⟨a | y⟩
        · rfl
        · exact isEmptyElim y.1
      right_inv := fun _ => rfl
      continuous_toFun := continuous_quot_lift hr (continuous_subtype_val.sumElim
        (continuous_iff_continuousAt.2 fun y => isEmptyElim y.1))
      continuous_invFun := continuous_quot_mk.comp
        (continuous_inl.comp (continuous_id.subtype_mk hext)) }
  exact ⟨(Homeomorph.onePointCongr e).trans (onePointEquivSphereOfFinrankEq (by simp))⟩

/-- A band whose map gives the ribbon has the linking number of its two knots as that of
the core and a glued circle of the surgery on the inner tubes. -/
theorem exists_glued_circle (L : FramedLink (ℝ × ℝ × ℝ)) {k : L.ι} {n : ℤ} (b : KnottedBand)
    (hn : b.IsSelfLinkingNumber n) (hb : ∀ (z : Circle) (s : I),
      (b.toFun (z, s) 0, b.toFun (z, s) 1, b.toFun (z, s) 2) = L.ribbonMap (k, z, s)) :
    ∃ C K : ParametrizedKnot, C.IsLinkingNumber K n ∧ ∀ ζ : Circle,
      (C ζ 0, C ζ 1, C ζ 2) = L.tubularNbhd.toFun k
        (ζ, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) ∧
      ∃ h, L.tubularNbhd.SurgeryGlue (Sum.inl ⟨(K ζ 0, K ζ 1, K ζ 2), h⟩)
        (Sum.inr ⟨k, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, 1⟩) := by
  have hh : band ⟨1 / 2, by norm_num, by norm_num⟩ = ⟨1 / 2, by norm_num, by norm_num⟩ :=
    Subtype.ext (by norm_num [band])
  have hq : (1 : Circle).toUnitSquare = (1, ⟨1 / 2, by norm_num, by norm_num⟩) := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp [Circle.toUnitSquare_fst]; norm_num
    · simp [Circle.toUnitSquare_snd]
  refine ⟨b.core, b.pushoff, hn, fun ζ => ⟨?_, ?_⟩⟩
  · refine (hb ζ ⟨1 / 2, by norm_num, by norm_num⟩).trans ?_
    simp only [tubularNbhd, ribbonMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hh]
  · have e : (b.pushoff ζ 0, b.pushoff ζ 1, b.pushoff ζ 2) =
        L.tubularNbhd.toFun k (ζ, (1 : Circle).toUnitSquare) := by
      refine (hb ζ 1).trans ?_
      simp only [tubularNbhd, ribbonMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hh, hq]
    have hm := toFun_toUnitSquare_mem_exterior L.tubularNbhd k ζ 1
    exact ⟨e ▸ hm, k, ζ, 1, hm, by simp only [e], rfl⟩

/-- Framings `1`, `-1` and `0`: on the inner tubes of the two round unknots and of a flat band,
a boundary circle of a meridian disc is glued onto a knot of that linking number with the
core. -/
theorem surgeryGlue_framing :
    (∃ C K : ParametrizedKnot, C.IsLinkingNumber K 1 ∧ ∀ ζ : Circle,
      (C ζ 0, C ζ 1, C ζ 2) = SlabUnknotModel.liftedUnknot.tubularNbhd.toFun ()
        (ζ, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) ∧
      ∃ h, SlabUnknotModel.liftedUnknot.tubularNbhd.SurgeryGlue
        (Sum.inl ⟨(K ζ 0, K ζ 1, K ζ 2), h⟩)
        (Sum.inr ⟨(), ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, 1⟩)) ∧
    (∃ C K : ParametrizedKnot, C.IsLinkingNumber K (-1) ∧ ∀ ζ : Circle,
      (C ζ 0, C ζ 1, C ζ 2) = FramedUnlink.negativeUnknot.tubularNbhd.toFun ()
        (ζ, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) ∧
      ∃ h, FramedUnlink.negativeUnknot.tubularNbhd.SurgeryGlue
        (Sum.inl ⟨(K ζ 0, K ζ 1, K ζ 2), h⟩)
        (Sum.inr ⟨(), ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, 1⟩)) ∧
    ∃ C K : ParametrizedKnot, C.IsLinkingNumber K 0 ∧ ∀ ζ : Circle,
      (C ζ 0, C ζ 1, C ζ 2) = HopfBands.hopfPair.tubularNbhd.toFun false
        (ζ, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) ∧
      ∃ h, HopfBands.hopfPair.tubularNbhd.SurgeryGlue (Sum.inl ⟨(K ζ 0, K ζ 1, K ζ 2), h⟩)
        (Sum.inr ⟨false, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, 1⟩) :=
  ⟨exists_glued_circle SlabUnknotModel.liftedUnknot SlabUnknotModel.slabBand
      SlabUnknotModel.isSelfLinkingNumber_slabBand SlabUnknotModel.bandMap_eq_toFun,
    exists_glued_circle FramedUnlink.negativeUnknot (k := ()) (FramedUnlink.mixedBand true)
      (FramedUnlink.isSelfLinkingNumber_shiftBand _
        (FramedUnlink.isSelfLinkingNumber_flipBand SlabUnknotModel.isSelfLinkingNumber_slabBand))
      fun z s => FramedUnlink.mixedBand_eq_ribbonMap true z s,
    exists_glued_circle HopfBands.hopfPair (k := false) _
      (HopfBands.isSelfLinkingNumber_scaledBand _) (HopfBands.ribbonMap_hopfPair false)⟩

end FramedLink.SurgerySanity

/-!
## The Kirby colours of small levels
-/

namespace Kauffman.KirbySanity

open LaurentPolynomial
open scoped Manifold

variable (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))

/-- The Kirby color of level `1` is zero, and that of level `2` is the bracket of the empty
colour, a constant. -/
theorem kirbyColor_one_two :
    kirbyColor o 1 = 0 ∧ kirbyColor o 2 = Polynomial.C (unknotBracket o 1) := by
  simp [kirbyColor]

/-- At level `3` the colours are `1` and `z`, weighted by their brackets. -/
theorem kirbyColor_three : kirbyColor o 3 =
    Polynomial.C (unknotBracket o 1) + Polynomial.C (unknotBracket o Polynomial.X) * Polynomial.X := by
  simp [kirbyColor, Finset.sum_range_succ]

/-- The weight of the colour `z^2 - 1` enters at level `4`. -/
theorem kirbyColor_four : kirbyColor o 4 = kirbyColor o 3 +
    Polynomial.C (unknotBracket o (Polynomial.X ^ 2 - 1)) * (Polynomial.X ^ 2 - 1) := by
  simp [kirbyColor, Finset.sum_range_succ, Polynomial.Chebyshev.S_two]

/-- The `SO(3)` color of level `5` takes only the even colours `1` and `z^2 - 1`. -/
theorem so3KirbyColor_five : so3KirbyColor o 5 = Polynomial.C (unknotBracket o 1) +
    Polynomial.C (unknotBracket o (Polynomial.X ^ 2 - 1)) * (Polynomial.X ^ 2 - 1) := by
  simp [so3KirbyColor, Finset.sum_range_succ, Polynomial.Chebyshev.S_two]

open Polynomial Complex in
/-- **Normalisation.** At `A = exp (π i / r)`, `r ≥ 3` odd, the colour `e_i` has the value
`S_i (-A² - A⁻²)` on the unknot. There the Kirby colour has the value `∑ ⟨e_i⟩²`, whose inverse is
the square of `η_r`. -/
theorem eta_sq_mul_sum {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) :
    TuraevViro.eta r (Units.mk0 (cexp (Real.pi * I / r)) (exp_ne_zero _) ^ 2) ^ 2 *
      ∑ i ∈ Finset.range (r - 1), (Chebyshev.S ℂ (i : ℤ)).eval
        (-cexp (Real.pi * I / r) ^ 2 - (cexp (Real.pi * I / r))⁻¹ ^ 2) ^ 2 = 1 := by
  obtain ⟨N, rfl⟩ := hr
  have hN : 0 < N := by omega
  have hsin := GaussBinomial.sin_two_pi_div_pos hN
  have hs : (Real.sin (2 * Real.pi / (2 * N + 1)) : ℂ) ≠ 0 := ofReal_ne_zero.2 hsin.ne'
  have hN' : (0 : ℝ) ≤ 2 * (2 * N + 1 : ℕ) := by positivity
  have hr0 : (2 * N + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * N))
  have hsq : ((Real.sqrt (2 * (2 * N + 1 : ℕ)) : ℝ) : ℂ) ^ 2 = 2 * (2 * N + 1) := by
    rw [← ofReal_pow, Real.sq_sqrt hN']
    push_cast
    ring
  rw [Nat.add_sub_cancel, GaussBinomial.sum_eval_chebyshevS_sq hN, TuraevViro.eta, div_pow, mul_pow,
    I_sq, hsq]
  rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
    Units.val_mk0, GaussBinomial.exp_pi_div_sq_sub_inv_sq, mul_pow, mul_pow, I_sq]
  field_simp

open Polynomial Complex in
/-- The even colours have half the sum of the squares of all values. -/
theorem two_mul_sum_even {N : ℕ} (hN : 0 < N) :
    2 * ∑ i ∈ Finset.range N, (Chebyshev.S ℂ ((2 * i : ℕ) : ℤ)).eval
        (-cexp (Real.pi * I / (2 * N + 1 : ℕ)) ^ 2 -
          (cexp (Real.pi * I / (2 * N + 1 : ℕ)))⁻¹ ^ 2) ^ 2 =
      ∑ i ∈ Finset.range (2 * N), (Chebyshev.S ℂ (i : ℤ)).eval
        (-cexp (Real.pi * I / (2 * N + 1 : ℕ)) ^ 2 -
          (cexp (Real.pi * I / (2 * N + 1 : ℕ)))⁻¹ ^ 2) ^ 2 := by
  set f : ℕ → ℂ := fun i => (Chebyshev.S ℂ (i : ℤ)).eval
    (-cexp (Real.pi * I / (2 * N + 1 : ℕ)) ^ 2 - (cexp (Real.pi * I / (2 * N + 1 : ℕ)))⁻¹ ^ 2) ^ 2
    with hf
  have hsplit : ∀ n, ∑ i ∈ Finset.range (2 * n), f i =
      ∑ i ∈ Finset.range n, f (2 * i) + ∑ i ∈ Finset.range n, f (2 * i + 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have hsymm : ∀ i ∈ Finset.range N, f (2 * (N - 1 - i) + 1) = f (2 * i) := fun i hi => by
    have hi' := Finset.mem_range.1 hi
    rw [hf]
    simp only
    rw [GaussBinomial.eval_chebyshevS_exp_pi_div_eq_sin hN,
      GaussBinomial.eval_chebyshevS_exp_pi_div_eq_sin hN, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      Even.neg_one_pow (by simp), Even.neg_one_pow (by simp), ← ofReal_pow, ← ofReal_pow, div_pow,
      div_pow]
    have hc : ((N - 1 - i : ℕ) : ℝ) = N - 1 - i := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs : Real.sin (2 * (((2 * (N - 1 - i) + 1 : ℕ) : ℝ) + 1) * Real.pi / (2 * N + 1)) =
        -Real.sin (2 * (((2 * i : ℕ) : ℝ) + 1) * Real.pi / (2 * N + 1)) := by
      rw [← Real.sin_two_pi_sub]
      congr 1
      push_cast
      rw [hc]
      field_simp
      ring
    rw [hs, neg_sq]
  rw [hsplit, two_mul, ← Finset.sum_range_reflect (fun i => f (2 * i + 1)),
    Finset.sum_congr rfl hsymm]

open Polynomial Complex in
/-- The normalisation for the even colours: there the inverse of the sum of the squares of the
values is the square of `η'_r`. -/
theorem so3Eta_sq_mul_sum {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) :
    TuraevViro.so3Eta r (Units.mk0 (cexp (Real.pi * I / r)) (exp_ne_zero _) ^ 2) ^ 2 *
      ∑ i ∈ Finset.range ((r - 1) / 2), (Chebyshev.S ℂ ((2 * i : ℕ) : ℤ)).eval
        (-cexp (Real.pi * I / r) ^ 2 - (cexp (Real.pi * I / r))⁻¹ ^ 2) ^ 2 = 1 := by
  have h := eta_sq_mul_sum hr h3
  obtain ⟨N, rfl⟩ := hr
  rw [Nat.add_sub_cancel, ← two_mul_sum_even (by omega)] at h
  rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left N two_pos, ← h, ← mul_assoc]
  congr 1
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt two_pos.le]
    norm_num
  rw [TuraevViro.eta, TuraevViro.so3Eta, Real.sqrt_mul two_pos.le, ofReal_mul, div_pow, div_pow,
    mul_pow, mul_pow, mul_pow, h2]
  field_simp

end Kauffman.KirbySanity

/-! ### Chain-mail diagrams

The source's handle decompositions have no 3-handles. -/

namespace ChainMailDiagram.Sanity

open Set Topology unitInterval

/-- The points of the one 0-handle of a ball are those of the ball. -/
theorem mem_cube {x : ℝ × ℝ × ℝ} (h : x ∈ (⋃ _ : Unit, range (Subtype.val : SkeinCube → ℝ × ℝ × ℝ)) ∪
    ⋃ j : Empty, range (j.elim : C(I × I × I, ℝ × ℝ × ℝ))) : x ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 := by
  rcases h with h | h
  · obtain ⟨-, y, rfl⟩ := mem_iUnion.1 h
    exact y.2
  · obtain ⟨j, -⟩ := mem_iUnion.1 h
    exact j.elim

/-- **A chain-mail diagram of a ball**: one 0-handle and no other handle, with the empty link. -/
noncomputable def ball : ChainMailDiagram SkeinCube where
  ι₀ := Unit
  ι₁ := Empty
  ι₂ := Empty
  zeroHandle _ := ⟨Subtype.val, continuous_subtype_val⟩
  oneHandle j := j.elim
  attach i := i.elim
  isEmbedding := ⟨fun _ => .subtypeVal, fun j => j.elim, fun i => i.elim⟩
  disjoint := ⟨fun i j h => (h (Subsingleton.elim i j)).elim, fun j => j.elim, fun i => i.elim⟩
  oneHandle_mem_iff j := j.elim
  skeleton := _
  skeleton_eq := rfl
  attach_mem i := i.elim
  equiv :=
    { toFun x := Quot.mk _ (.inl ⟨x.1, .inl (mem_iUnion.2 ⟨(), x, rfl⟩)⟩)
      invFun := Quot.lift (Sum.elim (fun a => ⟨a.1, mem_cube a.2⟩) fun b => b.1.elim)
        fun _ _ ⟨i, _⟩ => i.elim
      left_inv _ := rfl
      right_inv := by
        rintro ⟨a | b⟩
        exacts [rfl, b.1.elim]
      continuous_toFun := continuous_quot_mk.comp (continuous_inl.comp
        (continuous_subtype_val.subtype_mk _))
      continuous_invFun := continuous_quot_lift _ (continuous_sum_dom.2
        ⟨continuous_subtype_val.subtype_mk fun a => mem_cube a.2, continuous_sigma fun b => b.elim⟩) }
  link := FramedLink.empty _
  linkEquiv := Equiv.equivOfIsEmpty Empty _
  lambdaPush := ⟨fun x => x.2.1.elim, continuous_iff_continuousAt.2 fun x => x.2.1.elim⟩
  lambdaPush_injective _ x := x.1.elim
  lambdaPush_zero i := i.elim
  lambdaPush_mem_interior _ x := x.1.elim
  lambdaPush_one i := i.elim
  delta_band j := j.elim

/-- A 2-handle gives a point at which the manifold has a boundary: a neighbourhood of the centre of
its bottom disc embeds in a half space, and the centre goes to the boundary plane. -/
theorem exists_halfSpace {M : Type*} [TopologicalSpace M] (D : ChainMailDiagram M) (i : D.ι₂) :
    ∃ (U : Set M) (f : M → ℂ × ℝ), IsOpen U ∧ ContinuousOn f U ∧ InjOn f U ∧
      (0, 0) ∈ f '' U ∧ ∀ p ∈ f '' U, 0 ≤ p.2 := by
  classical
  let R := D.skeleton ⊕ (Σ _ : D.ι₂, Metric.closedBall (0 : ℂ) 1 × I)
  let g : R → ℂ × ℝ := Sum.elim (fun _ => 0) fun b => if ‖(b.2.1 : ℂ)‖ < 1 then (b.2.1, b.2.2) else 0
  let P : R → Prop := Sum.elim (fun _ => False) fun b => b.1 = i ∧ ‖(b.2.1 : ℂ)‖ < 1
  have hr (a b : R) (h : ∃ (i : D.ι₂) (ζ : Circle) (t : I) (h : _),
      a = .inl ⟨D.attach i (ζ, t), h⟩ ∧
        b = .inr ⟨i, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, t⟩) :
      g a = g b ∧ P a = P b := by
    obtain ⟨j, ζ, t, h, rfl, rfl⟩ := h
    have h1 : ¬ ‖(ζ : ℂ)‖ < 1 := (Circle.norm_coe ζ).not_lt
    simp [g, P, h1]
  have hPo : IsOpen {a | P a} := by
    refine isOpen_sum_iff.2 ⟨isOpen_empty, isOpen_sigma_iff.2 fun k => ?_⟩
    by_cases hk : k = i
    · convert isOpen_lt (f := fun b : Metric.closedBall (0 : ℂ) 1 × I => ‖(b.1 : ℂ)‖)
        (by fun_prop) continuous_const using 1
      ext b
      exact and_iff_right hk
    · convert isOpen_empty using 1
      ext b
      exact iff_of_false (fun h => hk h.1) id
  have hgc : ContinuousOn g {a | P a} := by
    have : Continuous (Sum.elim (fun _ => 0) fun b => ((b.2.1 : ℂ), (b.2.2 : ℝ)) : R → ℂ × ℝ) :=
      continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun k => by dsimp; fun_prop⟩
    refine this.continuousOn.congr ?_
    rintro (a | b) h
    · exact h.elim
    · exact if_pos h.2
  have hQ := isQuotientMap_quot_mk (r := fun a b : R => ∃ (i : D.ι₂) (ζ : Circle) (t : I) (h : _),
    a = .inl ⟨D.attach i (ζ, t), h⟩ ∧
      b = .inr ⟨i, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, t⟩)
  let G := Quot.lift g fun a b h => (hr a b h).1
  let Q := Quot.lift P fun a b h => (hr a b h).2
  have hQo : IsOpen {x | Q x} := hQ.isOpen_preimage.1 hPo
  have hGc : ContinuousOn G {x | Q x} := by
    rw [continuousOn_open_iff hQo]
    exact fun t ht => hQ.isOpen_preimage.1 ((continuousOn_open_iff hPo).1 hgc t ht)
  have hGi : InjOn G {x | Q x} := by
    rintro ⟨x | ⟨k, z, t⟩⟩ hx ⟨y | ⟨k', z', t'⟩⟩ hy h
    · exact hx.elim
    · exact hx.elim
    · exact hy.elim
    obtain ⟨rfl, hz⟩ : k = i ∧ ‖(z : ℂ)‖ < 1 := hx
    obtain ⟨rfl, hz'⟩ : k' = k ∧ ‖(z' : ℂ)‖ < 1 := hy
    have e : (if ‖(z : ℂ)‖ < 1 then ((z : ℂ), (t : ℝ)) else 0) =
      if ‖(z' : ℂ)‖ < 1 then ((z' : ℂ), (t' : ℝ)) else 0 := h
    rw [if_pos hz, if_pos hz', Prod.mk.injEq] at e
    rw [Subtype.ext e.1, Subtype.ext e.2]
  refine ⟨D.equiv ⁻¹' {x | Q x}, G ∘ D.equiv, hQo.preimage D.equiv.continuous,
    hGc.comp D.equiv.continuous.continuousOn fun _ h => h,
    hGi.comp D.equiv.injective.injOn fun _ h => h, ?_, ?_⟩
  · refine ⟨D.equiv.symm (Quot.mk _ (.inr ⟨i, ⟨0, by simp⟩, 0⟩)), ?_, ?_⟩
    · rw [mem_preimage, D.equiv.apply_symm_apply]
      exact ⟨rfl, by simp⟩
    · rw [Function.comp_apply, D.equiv.apply_symm_apply]
      show (if ‖((0 : ℂ))‖ < 1 then ((0 : ℂ), ((0 : I) : ℝ)) else 0) = _
      simp
  · rintro _ ⟨m, -, rfl⟩
    show 0 ≤ (G (D.equiv m)).2
    generalize D.equiv m = x
    obtain ⟨x | ⟨k, z, t⟩⟩ := x
    · exact le_rfl
    · show 0 ≤ (if ‖(z : ℂ)‖ < 1 then ((z : ℂ), (t : ℝ)) else 0).2
      split_ifs
      exacts [t.2.1, le_rfl]

/-- **No closed manifold has a chain-mail diagram**, the source's handle decompositions being
without 3-handles: a nonempty compact space with charts to `ℝ³` has none. -/
theorem isEmpty_of_closed (M : Type) [TopologicalSpace M] [CompactSpace M] [Nonempty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] : IsEmpty (ChainMailDiagram M) := by
  refine ⟨fun D => ?_⟩
  rcases isEmpty_or_nonempty D.ι₂ with h2 | ⟨⟨i⟩⟩
  · let F : M → ℝ × ℝ × ℝ := fun m => Quot.lift
      (Sum.elim (fun a : D.skeleton => (a : ℝ × ℝ × ℝ)) fun b => h2.elim b.1)
      (fun a b ⟨i, _⟩ => h2.elim i) (D.equiv m)
    have hFc : Continuous F := (continuous_quot_lift _ (continuous_sum_dom.2
      ⟨continuous_subtype_val, continuous_sigma fun k => h2.elim k⟩)).comp D.equiv.continuous
    have hFi : Function.Injective F := by
      refine Function.Injective.comp (g := Quot.lift _ _) ?_ D.equiv.injective
      rintro ⟨x | x⟩ ⟨y | y⟩ h
      · exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (Subtype.ext h)
      exacts [h2.elim y.1, h2.elim x.1, h2.elim x.1]
    have ho : IsOpenMap F := InvarianceOfDomain.isOpenMap_of_charted
      (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ × ℝ × ℝ) (by simp) hFc hFi
    have hu : range F = univ :=
      IsClopen.eq_univ ⟨(isCompact_range hFc).isClosed, ho.isOpen_range⟩ (range_nonempty F)
    exact noncompact_univ (ℝ × ℝ × ℝ) (hu ▸ isCompact_range hFc)
  · obtain ⟨U, f, hU, hc, hi, h0, hp⟩ := exists_halfSpace D i
    have ho := InvarianceOfDomain.isOpen_image_of_charted
      (E := EuclideanSpace ℝ (Fin 3)) (F := ℂ × ℝ) (by simp) (X := M) (Y := ℂ × ℝ) hU hc hi
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho _ h0
    have h : ((0 : ℂ), -(ε / 2)) ∈ Metric.ball ((0 : ℂ), (0 : ℝ)) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_neg,
        abs_of_pos (half_pos hε)]
      exact max_lt hε (half_lt_self hε)
    exact (hp _ (hb h)).not_gt (neg_lt_zero.2 (half_pos hε))

end ChainMailDiagram.Sanity
