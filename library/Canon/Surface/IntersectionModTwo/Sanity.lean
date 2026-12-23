/-
Tests for the mod-2 geometric intersection number of `Canon.Surface.IntersectionModTwo`.
-/
import Canon.Surface.IntersectionModTwo
import Canon.Surface.Even
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.Surface.IntersectionValues
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Lemmas.Surface.IntersectionTangent
import Canon.Lemmas.Surface.IntersectionSimpleDiagram
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `Surface.geometricIntersectionModTwo`

* Reduction modulo two: a finite geometric intersection number `n` gives the class of `n`; the
  value is `0` exactly for even and `1` exactly for odd intersection numbers, and `0` when the
  intersection number is infinite, as for the circle with itself inside the circle.
* Properties: symmetry, invariance under isotopies with compact support of either set and under
  homeomorphisms, the value `0` for disjoint sets.
* Values: on the torus `1` for the meridian and the longitude, `0` for the meridian with itself,
  the class of `p * s - q * r` for the curves of coprime slopes `(p, q)` and `(r, s)`, `0` for
  the meridian and the curve `w = z ^ 2`, which cannot be made to meet in fewer than two points,
  and `0` for two parallel meridians with any curve; in the plane `0` for two tangent circles,
  which have one common point.
* A simple diagram is even exactly when its intersection numbers with the simple closed curves
  are finite and vanish modulo two.
* The number is the class modulo two of `geometricIntersection` of
  `Canon.Skein.Surface.SimpleDiagram`.
-/

namespace Surface

namespace IntersectionModTwoSanity

open Set Metric

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Reduction modulo two -/

/-- If the geometric intersection number is the natural number `n`, the mod-2 number is the
class of `n`. -/
theorem geometricIntersectionModTwo_eq_natCast {α β : Set X} {n : ℕ}
    (h : geometricIntersection α β = n) : geometricIntersectionModTwo α β = (n : ZMod 2) := by
  unfold geometricIntersectionModTwo
  rw [h, ENat.toNat_natCast]

/-- For a finite geometric intersection number, the mod-2 number vanishes exactly when the
intersection number is even. -/
theorem geometricIntersectionModTwo_eq_zero_iff {α β : Set X}
    (h : geometricIntersection α β ≠ ⊤) :
    geometricIntersectionModTwo α β = 0 ↔
      ∃ n : ℕ, Even n ∧ geometricIntersection α β = n := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h
  rw [geometricIntersectionModTwo_eq_natCast hm.symm, ZMod.natCast_eq_zero_iff_even]
  constructor
  · exact fun he => ⟨m, he, hm.symm⟩
  · rintro ⟨n, hn, hn'⟩
    rw [← hm] at hn'
    rwa [ENat.natCast_inj.1 hn']

/-- The mod-2 number is `1` exactly when the geometric intersection number is an odd natural
number. -/
theorem geometricIntersectionModTwo_eq_one_iff {α β : Set X} :
    geometricIntersectionModTwo α β = 1 ↔
      ∃ n : ℕ, Odd n ∧ geometricIntersection α β = n := by
  rcases eq_or_ne (geometricIntersection α β) ⊤ with h | h
  · constructor
    · intro h1
      unfold geometricIntersectionModTwo at h1
      rw [h, ENat.toNat_top, Nat.cast_zero] at h1
      exact absurd h1 (by decide)
    · rintro ⟨n, -, hn⟩
      rw [h] at hn
      exact absurd hn (ENat.top_ne_natCast n)
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h
    rw [geometricIntersectionModTwo_eq_natCast hm.symm, ZMod.natCast_eq_one_iff_odd]
    constructor
    · exact fun ho => ⟨m, ho, hm.symm⟩
    · rintro ⟨n, hn, hn'⟩
      rw [← hm] at hn'
      rwa [ENat.natCast_inj.1 hn']

/-- **The default.**  The circle, as a subset of itself, has infinite geometric intersection
number with itself, and the mod-2 number is `0`. -/
theorem geometricIntersectionModTwo_circle_univ :
    geometricIntersection (univ : Set Circle) univ = ⊤ ∧
      geometricIntersectionModTwo (univ : Set Circle) univ = 0 := by
  refine ⟨geometricIntersection_circle_univ_univ, ?_⟩
  unfold geometricIntersectionModTwo
  rw [geometricIntersection_circle_univ_univ, ENat.toNat_top, Nat.cast_zero]

/-! ### Properties -/

/-- The mod-2 number is symmetric. -/
theorem geometricIntersectionModTwo_comm (α β : Set X) :
    geometricIntersectionModTwo α β = geometricIntersectionModTwo β α := by
  unfold geometricIntersectionModTwo
  rw [geometricIntersection_comm]

/-- Moving the first set by an isotopy with compact support does not change the mod-2 number. -/
theorem geometricIntersectionModTwo_congr_left {α α' : Set X}
    (h : IsotopicWithCompactSupport α α') (β : Set X) :
    geometricIntersectionModTwo α β = geometricIntersectionModTwo α' β := by
  unfold geometricIntersectionModTwo
  rw [geometricIntersection_congr_left h]

/-- Moving the second set by an isotopy with compact support does not change the mod-2
number. -/
theorem geometricIntersectionModTwo_congr_right (α : Set X) {β β' : Set X}
    (h : IsotopicWithCompactSupport β β') :
    geometricIntersectionModTwo α β = geometricIntersectionModTwo α β' := by
  unfold geometricIntersectionModTwo
  rw [geometricIntersection_congr_right α h]

/-- A homeomorphism of the ambient spaces preserves the mod-2 number. -/
theorem geometricIntersectionModTwo_image (e : X ≃ₜ Y) (α β : Set X) :
    geometricIntersectionModTwo (e '' α) (e '' β) = geometricIntersectionModTwo α β := by
  unfold geometricIntersectionModTwo
  rw [geometricIntersection_image]

/-- Disjoint sets have mod-2 number `0`. -/
theorem geometricIntersectionModTwo_eq_zero_of_disjoint {α β : Set X} (h : Disjoint α β) :
    geometricIntersectionModTwo α β = 0 := by
  unfold geometricIntersectionModTwo
  rw [geometricIntersection_eq_zero_of_disjoint_self h]
  rfl

/-- Sets which an isotopy with compact support makes disjoint have mod-2 number `0`, whatever
the number of their common points. -/
theorem geometricIntersectionModTwo_eq_zero_of_isotopic_disjoint {α α' β : Set X}
    (h : IsotopicWithCompactSupport α α') (hd : Disjoint α' β) :
    geometricIntersectionModTwo α β = 0 := by
  rw [geometricIntersectionModTwo_congr_left h]
  exact geometricIntersectionModTwo_eq_zero_of_disjoint hd

/-! ### Values -/

/-- On the torus the meridian and the longitude, which cross once, have mod-2 number `1`. -/
theorem geometricIntersectionModTwo_torus_meridian_longitude :
    geometricIntersectionModTwo {p : Circle × Circle | p.2 = 1}
      {p : Circle × Circle | p.1 = 1} = 1 := by
  rw [geometricIntersectionModTwo_eq_natCast
    (n := 1) (by exact_mod_cast geometricIntersection_torus_meridian_longitude)]
  rfl

/-- On the torus the meridian has mod-2 number `0` with itself: it can be pushed off itself. -/
theorem geometricIntersectionModTwo_torus_meridian_self :
    geometricIntersectionModTwo {p : Circle × Circle | p.2 = 1}
      {p : Circle × Circle | p.2 = 1} = 0 := by
  rw [geometricIntersectionModTwo_eq_natCast
    (n := 0) (by exact_mod_cast geometricIntersection_torus_meridian_self)]
  rfl

/-- On the torus the curves of coprime slopes `(p, q)` and `(r, s)` have mod-2 number the class
of the determinant `p * s - q * r`. -/
theorem geometricIntersectionModTwo_torus_slope {p q r s : ℤ} (hpq : IsCoprime p q)
    (hrs : IsCoprime r s) :
    geometricIntersectionModTwo (range fun z : Circle => (z ^ p, z ^ q))
      (range fun z : Circle => (z ^ r, z ^ s)) = ((p * s - q * r : ℤ) : ZMod 2) := by
  rw [geometricIntersectionModTwo_eq_natCast (geometricIntersection_torus_slope hpq hrs)]
  rcases Int.natAbs_eq (p * s - q * r) with h | h
  · conv_rhs => rw [h]
    rw [Int.cast_natCast]
  · conv_rhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, ZMod.neg_eq_self_mod_two]

/-- On the torus the meridian `{w = 1}` and the curve `{w = z ^ 2}` of slope `(1, 2)` have
geometric intersection number `2`, and mod-2 number `0`: they cannot be pulled apart, but the
mod-2 number does not see it. -/
theorem geometricIntersectionModTwo_torus_slope_one_zero_one_two :
    geometricIntersection (range fun z : Circle => (z ^ (1 : ℤ), z ^ (0 : ℤ)))
        (range fun z : Circle => (z ^ (1 : ℤ), z ^ (2 : ℤ))) = 2 ∧
      geometricIntersectionModTwo (range fun z : Circle => (z ^ (1 : ℤ), z ^ (0 : ℤ)))
        (range fun z : Circle => (z ^ (1 : ℤ), z ^ (2 : ℤ))) = 0 := by
  have h : geometricIntersection (range fun z : Circle => (z ^ (1 : ℤ), z ^ (0 : ℤ)))
      (range fun z : Circle => (z ^ (1 : ℤ), z ^ (2 : ℤ))) = ((2 : ℕ) : ℕ∞) := by
    rw [geometricIntersection_torus_slope isCoprime_one_left isCoprime_one_left]
    rfl
  exact ⟨h, by rw [geometricIntersectionModTwo_eq_natCast h]; rfl⟩

/-- On the torus two parallel meridians together have mod-2 number `0` with the curve of every
coprime slope: the union of the two meridians is an even diagram. -/
theorem geometricIntersectionModTwo_torus_two_meridians_slope {r s : ℤ} (hrs : IsCoprime r s) :
    geometricIntersectionModTwo
      ({p : Circle × Circle | p.2 = 1} ∪ {p : Circle × Circle | p.2 = -1})
      (range fun z : Circle => (z ^ r, z ^ s)) = 0 := by
  rw [geometricIntersectionModTwo_eq_natCast (geometricIntersection_torus_two_meridians_slope hrs),
    ZMod.natCast_eq_zero_iff_even]
  exact even_two_mul _

/-- **Tangent circles.**  In the plane the unit circle and the circle of radius `1` about `2`
have exactly one common point, and mod-2 number `0`: the number is computed after the circles
have been moved apart. -/
theorem geometricIntersectionModTwo_tangent_circles :
    (sphere (0 : ℂ) 1 ∩ sphere (2 : ℂ) 1).encard = 1 ∧
      geometricIntersectionModTwo (sphere (0 : ℂ) 1) (sphere (2 : ℂ) 1) = 0 := by
  refine ⟨encard_sphere_zero_inter_sphere_two, ?_⟩
  rw [geometricIntersectionModTwo_eq_natCast (n := 0) (by
    exact_mod_cast geometricIntersection_complex_eq_zero (isCompact_sphere 0 1)
      (isCompact_sphere 2 1))]
  rfl

/-! ### Even diagrams -/

/-- A subset is an even diagram exactly when it is a multicurve whose geometric intersection
number with every simple closed curve is finite and vanishes modulo two. -/
theorem isEvenDiagram_iff_geometricIntersectionModTwo (α : Set X) :
    IsEvenDiagram α ↔ IsMulticurve α ∧ ∀ β : Set X, Surface.IsSimpleClosedCurve β →
      geometricIntersection α β ≠ ⊤ ∧ geometricIntersectionModTwo α β = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun β hβ => ?_⟩
    obtain ⟨n, hn, hn'⟩ := h2 β hβ
    have hne : geometricIntersection α β ≠ ⊤ := by
      rw [hn']
      exact ENat.natCast_ne_top n
    exact ⟨hne, (geometricIntersectionModTwo_eq_zero_iff hne).2 ⟨n, hn, hn'⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun β hβ => (geometricIntersectionModTwo_eq_zero_iff (h2 β hβ).1).1 (h2 β hβ).2⟩

/-! ### The other geometric intersection number of the library -/

/-- The mod-2 number is the class modulo two of the number `geometricIntersection` defined in
`Canon.Skein.Surface.SimpleDiagram` through pairs of isotopies. -/
theorem geometricIntersectionModTwo_eq_root (α β : Set X) :
    geometricIntersectionModTwo α β = ((_root_.geometricIntersection α β).toNat : ZMod 2) := by
  unfold geometricIntersectionModTwo
  rw [geometricIntersection_eq_root]

end IntersectionModTwoSanity

end Surface
