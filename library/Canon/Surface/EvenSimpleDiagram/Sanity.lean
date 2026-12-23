/-
Tests for `Surface.IsEvenSimpleDiagram`.
-/
import Canon.Surface.EvenSimpleDiagram
import Canon.Surface.Even
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.IntersectionValues
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Lemmas.Surface.TorusEvenDegree
import Canon.Lemmas.Surface.TorusEvenMeridians
import Canon.Lemmas.Surface.TorusEvenPairs

/-!
# Tests for even simple diagrams

The notion is compared with `Surface.IsEvenDiagram`, which asks for even intersection numbers
without the passage to `ℤ/2ℤ`: the two agree.

The examples are the two of the entry and one more.  The empty diagram is even.  The loop
around the puncture of the punctured plane `{z : ℂ // z ≠ 0}` is even, as is every simple
diagram there.  Two parallel meridians of the torus `Circle × Circle` form an even simple
diagram that meets the longitude twice however the two are moved, so an even diagram need not
be movable off every loop.

A single meridian of the torus is not even: it meets the longitude once.  No simple loop of the
torus is even.  The unit circle of the plane meets every simple loop in an even number of
points after a move, and is not even because it bounds a disc and so is no simple diagram.  On
the circle, taken as a space, the whole circle meets itself in infinitely many points and is
not even.
-/

namespace Surface.EvenSimpleDiagramSanity

open Topology Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### The other form of the definition -/

/-- The notion agrees with `Surface.IsEvenDiagram`: the class of a natural number in `ℤ/2ℤ`
vanishes exactly when the number is even. -/
theorem isEvenSimpleDiagram_iff_isEvenDiagram (α : Set X) :
    IsEvenSimpleDiagram α ↔ IsEvenDiagram α := by
  refine and_congr_right fun _ => forall_congr' fun β => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨n, h, hn⟩
    exact ⟨n, (ZMod.natCast_eq_zero_iff_even).1 hn, h⟩
  · rintro ⟨n, hn, h⟩
    exact ⟨n, h, (ZMod.natCast_eq_zero_iff_even).2 hn⟩

/-- An even simple diagram is a simple diagram. -/
theorem isMulticurve_of_isEvenSimpleDiagram {α : Set X} (h : IsEvenSimpleDiagram α) :
    IsMulticurve α :=
  h.1

/-- The intersection number of an even simple diagram with a simple loop is finite. -/
theorem geometricIntersection_ne_top_of_isEvenSimpleDiagram {α β : Set X}
    (h : IsEvenSimpleDiagram α) (hβ : IsSimpleClosedCurve β) :
    geometricIntersection α β ≠ ⊤ := by
  obtain ⟨n, hn, -⟩ := h.2 β hβ
  rw [hn]
  exact ENat.natCast_ne_top n

/-- The intersection number of an even simple diagram with a simple loop is an even number. -/
theorem even_of_isEvenSimpleDiagram {α β : Set X} (h : IsEvenSimpleDiagram α)
    (hβ : IsSimpleClosedCurve β) {n : ℕ} (hn : geometricIntersection α β = n) : Even n := by
  obtain ⟨m, hm, h2⟩ := h.2 β hβ
  rw [hn] at hm
  rw [Nat.cast_inj.1 hm]
  exact (ZMod.natCast_eq_zero_iff_even).1 h2

/-- A set with an odd intersection number against some simple loop is not an even simple
diagram. -/
theorem not_isEvenSimpleDiagram_of_odd {α β : Set X} (hβ : IsSimpleClosedCurve β) {n : ℕ}
    (hn : Odd n) (h : geometricIntersection α β = n) : ¬ IsEvenSimpleDiagram α := fun hα =>
  (Nat.not_even_iff_odd.2 hn) (even_of_isEvenSimpleDiagram hα hβ h)

/-- A simple diagram whose intersection numbers with the simple loops are even numbers is an
even simple diagram. -/
theorem isEvenSimpleDiagram_of_forall_even {α : Set X} (h : IsMulticurve α)
    (he : ∀ β : Set X, IsSimpleClosedCurve β →
      ∃ k : ℕ, geometricIntersection α β = (2 * k : ℕ)) : IsEvenSimpleDiagram α :=
  ⟨h, fun β hβ => by
    obtain ⟨k, hk⟩ := he β hβ
    exact ⟨2 * k, hk, (ZMod.natCast_eq_zero_iff_even).2 (even_two_mul k)⟩⟩

/-! ### Examples -/

/-- The empty diagram is an even simple diagram. -/
theorem isEvenSimpleDiagram_empty : IsEvenSimpleDiagram (∅ : Set X) :=
  isEvenSimpleDiagram_of_forall_even isMulticurve_empty fun β _ =>
    ⟨0, by simp [geometricIntersection_empty_left β]⟩

/-- The empty diagram of the torus is an even simple diagram. -/
theorem isEvenSimpleDiagram_torus_empty :
    IsEvenSimpleDiagram (∅ : Set (Circle × Circle)) :=
  isEvenSimpleDiagram_empty

/-- In the punctured plane every simple diagram is even: it can be pushed towards infinity, off
any given simple loop. -/
theorem isEvenSimpleDiagram_punctured_plane_of_isMulticurve {α : Set {z : ℂ // z ≠ 0}}
    (h : IsMulticurve α) : IsEvenSimpleDiagram α :=
  isEvenSimpleDiagram_of_forall_even h fun _ hβ =>
    ⟨0, by simpa using geometricIntersection_puncturedPlane_eq_zero h.isCompact hβ.isCompact⟩

/-- The loop around the puncture of the punctured plane, the unit circle, is an even simple
diagram. -/
theorem isEvenSimpleDiagram_punctured_plane_unit_circle :
    IsEvenSimpleDiagram {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} :=
  isEvenSimpleDiagram_punctured_plane_of_isMulticurve isMulticurve_punctured_plane_unit_circle

/-- Two parallel meridians of the torus form an even simple diagram. -/
theorem isEvenSimpleDiagram_torus_two_meridians :
    IsEvenSimpleDiagram {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} :=
  (isEvenSimpleDiagram_iff_isEvenDiagram _).2 TorusEven.isEvenDiagram_torus_two_meridians

/-- Two parallel meridians of the torus meet the longitude twice, however the two are moved by
isotopies: the intersection numbers of an even simple diagram need not vanish. -/
theorem geometricIntersection_torus_two_meridians_longitude :
    IsSimpleClosedCurve {p : Circle × Circle | p.1 = 1} ∧
      geometricIntersection {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1}
        {p : Circle × Circle | p.1 = 1} = 2 := by
  refine ⟨isSimpleClosedCurve_torus_longitude, ?_⟩
  have h := geometricIntersection_torus_two_meridians_slope (r := 0) (s := 1) isCoprime_one_right
  rw [Torus.range_slopeMap_zero_one] at h
  exact h

/-! ### Sets that are not even simple diagrams -/

/-- The meridian of the torus is a simple diagram but not an even one: it meets the longitude
once, and no isotopies remove that point. -/
theorem not_isEvenSimpleDiagram_torus_meridian :
    ¬ IsEvenSimpleDiagram {p : Circle × Circle | p.2 = 1} :=
  not_isEvenSimpleDiagram_of_odd isSimpleClosedCurve_torus_longitude (n := 1) odd_one
    (by simpa using geometricIntersection_torus_meridian_longitude)

/-- No simple loop of the torus is an even simple diagram. -/
theorem not_isEvenSimpleDiagram_torus_of_isSimpleClosedCurve {C : Set (Circle × Circle)}
    (hC : IsSimpleClosedCurve C) : ¬ IsEvenSimpleDiagram C := fun h =>
  TorusEven.not_isEvenDiagram_of_isSimpleClosedCurve hC
    ((isEvenSimpleDiagram_iff_isEvenDiagram C).1 h)

/-- In the plane the unit circle has geometric intersection number zero with every simple loop,
and yet it is not an even simple diagram: it bounds a disc, so it is not a simple diagram. -/
theorem not_isEvenSimpleDiagram_unit_circle :
    ¬ IsEvenSimpleDiagram (Metric.sphere (0 : ℂ) 1) := fun h =>
  not_isMulticurve_unit_circle h.1

/-- On the circle, taken as a space, no simple loop is an even simple diagram: the loop is the
whole circle, and its intersection number with itself is infinite. -/
theorem not_isEvenSimpleDiagram_circle {C : Set Circle} (hC : IsSimpleClosedCurve C) :
    ¬ IsEvenSimpleDiagram C := by
  have hu : C = univ := hC.eq_univ_of_circle
  subst hu
  exact fun h => geometricIntersection_ne_top_of_isEvenSimpleDiagram h
    isSimpleClosedCurve_circle_univ geometricIntersection_circle_univ_univ

/-! ### Invariance -/

/-- Evenness is a property of the isotopy class of the diagram. -/
theorem isEvenSimpleDiagram_of_isotopicWithCompactSupport {α α' : Set X}
    (h : IsEvenSimpleDiagram α) (hi : IsotopicWithCompactSupport α α') :
    IsEvenSimpleDiagram α' := by
  obtain ⟨f, rfl⟩ := hi.exists_homeomorph
  refine ⟨h.1.image_homeomorph f, fun β hβ => ?_⟩
  obtain ⟨n, hn, h2⟩ := h.2 β hβ
  exact ⟨n, by rw [← geometricIntersection_congr_left hi β, hn], h2⟩

/-- A homeomorphism maps even simple diagrams to even simple diagrams. -/
theorem isEvenSimpleDiagram_image_homeomorph (e : X ≃ₜ Y) {α : Set X}
    (h : IsEvenSimpleDiagram α) : IsEvenSimpleDiagram (e '' α) :=
  (isEvenSimpleDiagram_iff_isEvenDiagram _).2
    (((isEvenSimpleDiagram_iff_isEvenDiagram α).1 h).image_homeomorph e)

end Surface.EvenSimpleDiagramSanity
