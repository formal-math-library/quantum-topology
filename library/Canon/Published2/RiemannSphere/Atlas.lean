import Canon.Lemmas.RiemannSurface.SphereCharts
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The standard atlas of the Riemann sphere

The Riemann sphere is the plane with one point at infinity, `OnePoint ℂ`.  It is covered by two
charts: the coordinate `z` of the plane, and the coordinate `1 / z` off the origin.  Read in
`ℝ²`, by `x + i y ↦ (x, y)`, the same two charts make it a real surface.

## Main definitions

* `Published2.RiemannSphere.coordinate`, `Published2.RiemannSphere.coordinateAtInfinity`: the
  coordinates `z` and `1 / z` with values in `ℂ`.
* `Published2.RiemannSphere.finiteChart`, `Published2.RiemannSphere.infiniteChart`: the same charts
  with values in `ℝ²`.
-/

open Set OnePoint
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace Published2.RiemannSphere

/-- The **coordinate `z`** of the Riemann sphere `ℂ ∪ {∞}`: the chart defined at every point but
`∞`, which sends the point `z` of the plane to the number `z`.

Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.22; Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.16.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405, Chapter 1, §2.1; Lyubich,
Conformal Geometry and Dynamics of Quadratic Polynomials, vol I-II
Convention: outside its domain, at `∞`, the function is given the value `0`. -/
def coordinate : OpenPartialHomeomorph (OnePoint ℂ) ℂ where
  toFun x := x.elim 0 fun z => z
  invFun z := z
  source := {∞}ᶜ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' z _ := coe_ne_infty z
  left_inv' x hx := by
    induction x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe z => rfl
  right_inv' _ _ := rfl
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun := chartZero.continuousOn.congr_mono
    (fun x hx => by
      induction x using OnePoint.rec with
      | infty => exact absurd rfl hx
      | coe z => exact (chartZero_coe z).symm)
    (by rw [chartZero_source, compl_infty])
  continuousOn_invFun := continuous_coe.continuousOn

/-- The **coordinate `1 / z`** of the Riemann sphere `ℂ ∪ {∞}`: the chart defined at every point but
`0`, which sends the point `z` of the plane to the number `1 / z` and `∞` to `0`.

Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.22; Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.16.
See more: Lyubich, Conformal Geometry and Dynamics of Quadratic Polynomials, vol I-II; Eynard, Lectures
on compact Riemann surfaces, arXiv:1805.06405, Chapter 1, §2.1; Benedetti, Lectures on Differential
Topology, arXiv:1907.10297
Convention: it is the projection from the south pole followed by complex conjugation, so that the two charts change holomorphically; outside its domain, at `0`, the function is given the value `0`. -/
def coordinateAtInfinity : OpenPartialHomeomorph (OnePoint ℂ) ℂ where
  toFun x := x.elim 0 fun z => 1 / z
  invFun w := if w = 0 then ∞ else ((1 / w : ℂ) : OnePoint ℂ)
  source := {((0 : ℂ) : OnePoint ℂ)}ᶜ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' w _ := by
    by_cases hw : w = 0 <;> simp [hw]
  left_inv' x hx := by
    induction x using OnePoint.rec with
    | infty => simp
    | coe z => simp_all
  right_inv' w _ := by
    by_cases hw : w = 0 <;> simp [hw]
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun := chartInfty.continuousOn.congr_mono
    (fun x hx => by
      induction x using OnePoint.rec with
      | infty => simp [chartInfty_apply]
      | coe z => simp_all [chartInfty_apply, sphereInv_coe])
    (fun x hx => by
      induction x using OnePoint.rec with
      | infty => simp [chartInfty_source]
      | coe z => simp_all [chartInfty_source, sphereInv_coe])
  continuousOn_invFun := by
    refine (continuous_sphereInv.comp continuous_coe).continuousOn.congr fun w _ => ?_
    simp [sphereInv_coe]

/-- The **chart of the finite points** of the Riemann sphere in the real plane: the coordinate
`z = x + i y` read as the point `(x, y)` of `ℝ²`.

Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.16; Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.22.
See more: Wilton, Riemann Surfaces
Convention: the usual charts have values in `ℂ`, which is read as `ℝ²` by the real and the imaginary part, in this order. -/
def finiteChart : OpenPartialHomeomorph (OnePoint ℂ) (EuclideanSpace ℝ (Fin 2)) :=
  coordinate.transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph

/-- The **chart at infinity** of the Riemann sphere in the real plane: the coordinate
`1 / z = x + i y` read as the point `(x, y)` of `ℝ²`.

Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.22; Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.16.
See more: Lyubich, Conformal Geometry and Dynamics of Quadratic Polynomials, vol I-II; Eynard, Lectures
on compact Riemann surfaces, arXiv:1805.06405, Chapter 1, §2.1; Benedetti, Lectures on Differential
Topology, arXiv:1907.10297
Convention: the usual charts have values in `ℂ`, which is read as `ℝ²` by the real and the imaginary part, in this order; the chart is the projection from the south pole followed by complex conjugation, so that the two charts preserve the same orientation. -/
def infiniteChart : OpenPartialHomeomorph (OnePoint ℂ) (EuclideanSpace ℝ (Fin 2)) :=
  coordinateAtInfinity.transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph

end Published2.RiemannSphere

end
