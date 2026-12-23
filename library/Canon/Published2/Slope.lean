/-
Slopes: isotopy classes of essential simple closed curves on a torus.
-/
import Canon.Knot.Ambient
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Torus.Automorphism
import Canon.Lemmas.Torus.CircleCurve
import Canon.Surface.CurveGraph
import Canon.Topology.TorusMeridianLongitude
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Slopes on a torus

A slope on a torus is the isotopy class of an essential simple closed curve.  On the standard torus
`S¹ × S¹`, with the meridian `S¹ × {1}` and the longitude `{1} × S¹`, the curve that runs `p` times
along the meridian and `q` times along the longitude is a simple closed curve for coprime `p` and
`q`; its slope is denoted by the fraction `p / q`, a rational number or `∞ = 1 / 0`.

## Main definitions

* `Published2.Slope T`: the slopes on the torus `T`, the classes of the equivalence relation
  `Published2.Slope.isotopySetoid T` of ambient isotopy.
* `Published2.Slope.ofCurve C`: the slope of the curve `C`.
* `Published2.Slope.ofCoprime p q`: the slope of `p` meridians plus `q` longitudes.
* `Published2.Slope.ofRat r`: the slope `r` of the standard torus, for `r ∈ ℚ ∪ {∞}`.
* `Published2.Slope.meridian`: the slope of the meridian.
-/

noncomputable section

namespace Published2

namespace Slope

/-- **Ambient isotopy of essential simple closed curves** on a torus `T`, as an equivalence relation
on the set of these curves: two of them are equivalent when the identity of `T` can be deformed
through homeomorphisms of `T` into one that carries the first curve onto the second.

See more: boyer-zhang-exceptional-surgery-knots p.1
Convention: curves are unoriented subsets and the isotopy is continuous; `T` may be any space, and in the source it is a torus. -/
@[instance_reducible]
def isotopySetoid (T : Type*) [TopologicalSpace T] :
    Setoid {C : Set T // Surface.IsEssentialCurve C} where
  r C D := Knot.AmbientIsotopic C.1 D.1
  iseqv := ⟨fun C => .refl C.1, .symm, .trans⟩

end Slope

/-- The set of **slopes** on a torus `T`: the isotopy classes of essential simple closed curves
on `T`.

See more: boyer-zhang-exceptional-surgery-knots p.1
See more: purcell-hyperbolic-knot-theory p.119
Convention: curves are unoriented subsets and isotopy is ambient; `T` may be any space, and in the sources it is a torus, the boundary or a boundary component of a 3-manifold. -/
def Slope (T : Type*) [TopologicalSpace T] : Type _ :=
  Quotient (Slope.isotopySetoid T)

namespace Slope

/-- The **slope of an essential simple closed curve** `C` on a torus `T`: its isotopy class.

See more: boyer-zhang-exceptional-surgery-knots p.1 -/
def ofCurve {T : Type*} [TopologicalSpace T] (C : Set T) (hC : Surface.IsEssentialCurve C) :
    Slope T :=
  Quotient.mk (isotopySetoid T) ⟨C, hC⟩

/-- The first factor of the torus is an essential curve. -/
private theorem isEssentialCurve_meridian :
    Surface.IsEssentialCurve {x : Circle × Circle | x.2 = 1} :=
  ⟨Surface.isSimpleClosedCurve_torus_meridian, Surface.not_boundsDisk_torus_meridian,
    Surface.not_isPeripheralLoop_of_compactSpace _⟩

/-- The meridian of the torus is an essential curve. -/
private theorem isEssentialCurve_range_meridian :
    Surface.IsEssentialCurve (Set.range torusMeridianLongitude.1) := by
  have h : Set.range torusMeridianLongitude.1 = {x : Circle × Circle | x.2 = 1} :=
    Set.ext fun x => ⟨fun ⟨_, hz⟩ => hz ▸ rfl, fun hx => ⟨x.1, Prod.ext rfl (Eq.symm hx)⟩⟩
  exact h ▸ isEssentialCurve_meridian

/-- For coprime `p` and `q` the curve `z ↦ (z ^ p, z ^ q)` is essential: a linear automorphism of
the torus carries the first factor onto it. -/
private theorem isEssentialCurve_range_zpow {p q : ℤ} (h : IsCoprime p q) :
    Surface.IsEssentialCurve (Set.range fun z : Circle => (z ^ p, z ^ q)) := by
  obtain ⟨u, v, huv⟩ := h
  have hdet : p * u - -v * q = 1 := by linarith
  have himg := Torus.linMap_image_range_slopeMap p (-v) q u 1 0
  rw [Torus.range_slopeMap_one_zero] at himg
  simp only [mul_one, mul_zero, add_zero] at himg
  exact himg ▸ isEssentialCurve_meridian.image (Torus.linDiffeomorph hdet).toHomeomorph

/-- The slope of the curve with **`p` meridians plus `q` longitudes** on the standard torus
`S¹ × S¹`, for coprime integers `p` and `q`: the slope of the simple closed curve
`z ↦ (z ^ p, z ^ q)`, which runs `p` times along the meridian `S¹ × {1}` and `q` times along the
longitude `{1} × S¹`.

See more: kalfagianni-tran-knot-cabling p.6
Convention: the meridian is the first factor and the longitude the second; `(-p, -q)` gives the same slope; a pair that is not coprime has no slope. -/
def ofCoprime (p q : ℤ) (h : IsCoprime p q) : Slope (Circle × Circle) :=
  ofCurve (Set.range fun z : Circle => (z ^ p, z ^ q)) (isEssentialCurve_range_zpow h)

/-- The **slope `r ∈ ℚ ∪ {∞}`** on the standard torus `S¹ × S¹`: for a fraction `r = p / q` in
lowest terms the slope of `p` meridians plus `q` longitudes, and for `r = ∞ = 1 / 0` the slope of
the meridian.

See more: kalfagianni-tran-knot-cabling p.6
Convention: the numerator counts the meridians `S¹ × {1}` and the denominator the longitudes `{1} × S¹`, so the longitude has slope `0` and the meridian has slope `∞`. -/
def ofRat (r : OnePoint ℚ) : Slope (Circle × Circle) :=
  r.elim (ofCoprime 1 0 isCoprime_one_left) fun x =>
    ofCoprime x.num x.den (Int.isCoprime_iff_gcd_eq_one.2 x.reduced)

/-- The **meridian slope** of the solid torus `D² × S¹`: the slope, on its boundary torus
`S¹ × S¹`, of the meridian `∂D² × {1}`, the boundary circle of the disc `D² × {1}`.

See more: purcell-hyperbolic-knot-theory p.159
Convention: the solid torus is the standard one, its boundary is identified with `S¹ × S¹`, and the meridian is the circle `z ↦ (z, 1)`. -/
def meridian : Slope (Circle × Circle) :=
  ofCurve (Set.range torusMeridianLongitude.1) isEssentialCurve_range_meridian

end Slope

end Published2
