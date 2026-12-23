/-
The homeomorphism between the complements of a torus knot and its mirror image.
-/
import Canon.Knot.Complement
import Canon.Knot.Torus

/-!
# The complements of a torus knot and of its mirror image

The 3-sphere is the unit sphere of `ℂ² = ℝ⁴`, and the torus knot `T(p, q)` is the closed curve
`t ↦ (e^{iqt}, e^{ipt}) / √2`.  The map `(z, w) ↦ (z, w̄)` is a reflection of the sphere.  It takes
`T(p, -q)` to the curve `t ↦ (e^{-iqt}, e^{-ipt}) / √2`, which is `T(p, q)` run through backwards,
so that it restricts to a homeomorphism between the complements of the two knots.

## Main definitions

* `Published2.TorusKnotMirror.reflection`: the map `(z, w) ↦ (z, w̄)` of the 3-sphere.
* `Published2.TorusKnotMirror.complementHomeomorph`: its restriction to the complement of
  `T(p, -q)`.
-/

open Metric
open scoped Manifold

noncomputable section

namespace Published2.TorusKnotMirror

open Knot

/-- The point `(z, w̄)` of `ℂ² = ℝ⁴` for the point `(z, w)`. -/
private def conj (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[x 0, x 1, x 2, -x 3]

private theorem conj_conj (x : EuclideanSpace ℝ (Fin 4)) : conj (conj x) = x := by
  ext i
  fin_cases i <;> simp [conj]

private theorem conj_mem {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ sphere 0 1) :
    conj x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq] at hx ⊢
  simpa [conj, Fin.sum_univ_four] using hx

private theorem continuous_conj : Continuous conj := by
  unfold conj
  fun_prop

/-- The **mirror reflection of the 3-sphere** in complex coordinates: the unit sphere of `ℂ²` is
mapped to itself by `(z, w) ↦ (z, w̄)`, the conjugation of the second coordinate.

See more: standard textbooks
Convention: `ℂ²` is `ℝ⁴` with `z = x₀ + i x₁` and `w = x₂ + i x₃`, so the map changes the sign of `x₃`; the reflections in other hyperplanes differ from it by a rotation. -/
def reflection :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun x := ⟨conj x, conj_mem x.2⟩
  invFun x := ⟨conj x, conj_mem x.2⟩
  left_inv x := Subtype.ext (conj_conj x)
  right_inv x := Subtype.ext (conj_conj x)
  continuous_toFun := (continuous_conj.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_conj.comp continuous_subtype_val).subtype_mk _

/-- The reflection takes the torus knot `T(p, -q)` to `T(p, q)`, run through backwards. -/
private theorem reflection_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) (i : Fin 1) (t : ℝ) :
    reflection (torusKnot p (-q) (Int.gcd_neg.trans h) i t) = torusKnot p q h i (-t) := by
  apply Subtype.ext
  show conj (torusCurve p (-q) 0 t) = torusCurve p q 0 (-t)
  ext j
  fin_cases j <;> simp [conj, torusCurve, torusPoint, h, Int.gcd_neg]

/-- The **homeomorphism between the complements of a torus knot and its mirror image**: the mirror
image of the torus knot `T(p, q)` is `T(p, -q)`, and the reflection `(z, w) ↦ (z, w̄)` of the
3-sphere maps the complement of `T(p, -q)` onto the complement of `T(p, q)`.

See more: bem-torus-knots-mirror p.6
See more: standard notion (a reflection of the 3-sphere carries the complement of a knot onto that of its mirror image)
Convention: the source says that the mirror image of the knot with the coprime numbers `(Q, P)` is the one with `(Q, -P)`; here the reflection of the 3-sphere that shows it is given by a formula and restricted to the complements, for the torus knots drawn on the torus `|z| = |w|` by `Knot.torusKnot`. -/
def complementHomeomorph (p q : ℤ) (h : Int.gcd p q = 1) :
    (torusKnot p (-q) (Int.gcd_neg.trans h)).complement ≃ₜ (torusKnot p q h).complement :=
  reflection.subtype fun x => by
    rw [Link.mem_complement, Link.mem_complement]
    refine ⟨fun hx i t ht => hx i (-t) (reflection.injective ?_), fun hx i t ht => hx i (-t) ?_⟩
    · rw [reflection_torusKnot p q h, neg_neg, ht]
    · rw [← reflection_torusKnot p q h, ht]

end Published2.TorusKnotMirror
