/-
Tests for the notions of `Canon.Skein.ThreadedDiagram`.
-/
import Canon.Skein.ThreadedDiagram
import Canon.Lemmas.Skein.ThreadedDiagramExamples
import Canon.Lemmas.Surface.SmoothIsotopyRound
import Canon.Lemmas.Skein.ParallelCopy
import Canon.Lemmas.Skein.ThreadedIndependent
import Canon.Lemmas.Skein.ThreadedDiagramFiniteType
import Canon.Lemmas.Skein.HalfPlaneBall
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Tests for threaded primitive diagrams

The examples live on a surface of finite type and on three surfaces with boundary.  The surface
of finite type is the open half-plane without the point `(2, 0)`, an open annulus: a sphere
without two points; the circle `openPuncturedCircle` of radius `1` about the removed point is
its core.  The surfaces with boundary are the closed half-plane `EuclideanHalfSpace 2`, whose
round circles `halfPlaneCircle a` bound discs; the half-plane without the point `(2, 0)`, in
which the circle `puncturedCircle 0` of radius `1` and the circle of radius `1 / 2` with the same
centre go round the puncture and are parallel, while `puncturedCircle 3` does not go round it;
and the half-plane without the points `(2, 0)` and `(2, 3)`, in which the circles
`twicePuncturedCircle 0` and `twicePuncturedCircle 3` go round one puncture each and form a
diagram with two curves.  The proofs are in `Canon.Lemmas.Skein.ThreadedDiagram`,
`Canon.Lemmas.Skein.ThreadedDiagramExamples`, `Canon.Lemmas.Skein.ThreadedDiagramFiniteType`
(the surface of finite type), `Canon.Lemmas.Surface.SmoothIsotopyRound` (the isotopy between
the two parallel circles), `Canon.Lemmas.Skein.ParallelCopy` (parallel copies of a curve of an
oriented surface), `Canon.Lemmas.Skein.ThreadedComb` (the basis of the threaded diagrams) and
`Canon.Lemmas.Skein.ThreadedIndependent` (its consequences).
-/

namespace Skein.ThreadedDiagramSanity

open scoped Manifold ContDiff

open Set Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The round circle of radius `1` about the point `(2, a)` of the closed half-plane. -/
abbrev halfPlaneCircle (a : ℝ) : Set (EuclideanHalfSpace 2) :=
  {x | (x.1 0 - 2) ^ 2 + (x.1 1 - a) ^ 2 = 1}

/-- The round circle of radius `1` about `(2, a)` in the half-plane without the point `(2, 0)`:
for `a = 0` it goes round the puncture, for `a = 3` it does not. -/
abbrev puncturedCircle (a : ℝ) : Set PuncturedPlane.surface :=
  {x | (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - a) ^ 2 = 1}

/-- The round circle of radius `1` about `(2, a)` in the half-plane without the points `(2, 0)`
and `(2, 3)`: for `a = 0` and for `a = 3` it goes round one of the two punctures. -/
abbrev twicePuncturedCircle (a : ℝ) : Set TwoPunctures.surface :=
  {x | (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - a) ^ 2 = 1}

/-- The round circle of radius `1` about the removed point `(2, 0)` in the open half-plane
without that point: the core of this open annulus. -/
abbrev openPuncturedCircle : Set OpenPuncturedPlane.surface :=
  {x | (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - 0) ^ 2 = 1}

/-! ### Diagrams: examples -/

/-- The open half-plane without the point `(2, 0)` is a surface of finite type: it is a sphere
without two points, of genus `0` with two punctures and without boundary circles. -/
theorem isFiniteType_openPuncturedPlane :
    Surface.IsOfType OpenPuncturedPlane.surface 0 0 2 ∧
      Surface.IsFiniteType OpenPuncturedPlane.surface :=
  ⟨OpenPuncturedPlane.isOfType_surface, OpenPuncturedPlane.isFiniteType_surface⟩

/-- On this surface of finite type, the core of the annulus with each integer `k ≥ 0` is a
diagram with one component. -/
theorem exists_openPuncturedPlane_core (k : ℕ) :
    ∃ w : ThreadedDiagram OpenPuncturedPlane.surface, w.n = 1 ∧
      w.curves.carrier = openPuncturedCircle ∧ ∀ i, w.colour i = k :=
  ThreadedDiagram.exists_openPuncturedPlane_core k

variable (F) in
/-- Every surface carries the empty diagram. -/
theorem exists_empty : ∃ w : ThreadedDiagram F, w.n = 0 :=
  ThreadedDiagram.exists_n_eq_zero F

/-- A diagram without components has no points. -/
theorem carrier_eq_empty (w : ThreadedDiagram F) (hn : w.n = 0) : w.curves.carrier = ∅ :=
  w.carrier_eq_empty hn

/-- On the punctured half-plane, the circle about the puncture with each integer `k ≥ 0` is a
diagram with one component: the diagrams that thread the core of an annulus with the
polynomials `T_k`. -/
theorem exists_puncturedPlane_core (k : ℕ) :
    ∃ w : ThreadedDiagram PuncturedPlane.surface, w.n = 1 ∧
      w.curves.carrier = puncturedCircle 0 ∧ ∀ i, w.colour i = k :=
  ThreadedDiagram.exists_core k

/-- On the punctured half-plane, the circle of radius `1 / 2` about the puncture with each
integer `k ≥ 0` is a diagram with one component as well. -/
theorem exists_puncturedPlane_halfCircle (k : ℕ) :
    ∃ w : ThreadedDiagram PuncturedPlane.surface, w.n = 1 ∧
      w.curves.carrier = {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4} ∧
        ∀ i, w.colour i = k :=
  ThreadedDiagram.exists_halfCircle k

/-- On the twice-punctured half-plane, the circles about the two punctures, with any two
integers, form a diagram with two curves. -/
theorem exists_twoPunctures_cores (k : Fin 2 → ℕ) :
    ∃ w : ThreadedDiagram TwoPunctures.surface, ∃ h : w.n = 2,
      range (w.curves (Fin.cast h.symm 0)) = twicePuncturedCircle 0 ∧
      range (w.curves (Fin.cast h.symm 1)) = twicePuncturedCircle 3 ∧
      ∀ i, w.colour (Fin.cast h.symm i) = k i :=
  ThreadedDiagram.exists_cores k

/-- Every finite family of pairwise disjoint smooth simple closed curves, none of which bounds a
smooth disc and no two of which cobound a smooth annulus, with an integer on each curve, is a
diagram: a diagram is such a family, numbered and parametrised. -/
theorem exists_of_family {n : ℕ} {c : Fin n → Set F}
    (hc : ∀ i, Surface.IsSmoothSimpleClosedCurve (c i) ∧ ¬ Surface.BoundsSmoothDisk (c i))
    (hdis : Pairwise (Function.onFun Disjoint c))
    (hann : ∀ i j, ¬ Surface.CoboundSmoothAnnulus (c i) (c j)) (k : Fin n → ℕ) :
    ∃ w : ThreadedDiagram F, ∃ h : w.n = n, ∀ i : Fin n,
      range (w.curves (Fin.cast h.symm i)) = c i ∧ w.colour (Fin.cast h.symm i) = k i :=
  ThreadedDiagram.exists_of_family hc hdis hann k

/-! ### Diagrams: what is excluded -/

/-- The two concentric circles about the puncture of the punctured half-plane do not form a
diagram: they cobound a smooth annulus.  Two parallel copies of the core are not primitive. -/
theorem not_exists_puncturedPlane_parallel :
    ¬ ∃ w : ThreadedDiagram PuncturedPlane.surface, w.curves.carrier =
      puncturedCircle 0 ∪
        {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4} :=
  ThreadedDiagram.not_exists_core_union_halfCircle

/-- A round circle of the punctured half-plane that does not go round the puncture is not a
diagram: it bounds a smooth disc. -/
theorem not_exists_puncturedPlane_circle_three :
    ¬ ∃ w : ThreadedDiagram PuncturedPlane.surface,
      w.curves.carrier = puncturedCircle 3 :=
  ThreadedDiagram.not_exists_circle_three

/-- The circle about the puncture of the punctured half-plane together with a round circle that
does not go round the puncture do not form a diagram either: every curve of a diagram, and not
only the union of its curves, is asked not to bound a smooth disc. -/
theorem not_exists_puncturedPlane_core_union_circle_three :
    ¬ ∃ w : ThreadedDiagram PuncturedPlane.surface,
      w.curves.carrier = puncturedCircle 0 ∪ puncturedCircle 3 :=
  ThreadedDiagram.not_exists_core_union_circle_three

section HalfPlane

attribute [local instance] PuncturedPlane.t2Space_halfSpace

/-- A round circle of the half-plane is not a diagram: it bounds a smooth disc. -/
theorem not_exists_halfPlane_circle (a : ℝ) :
    ¬ ∃ w : ThreadedDiagram (EuclideanHalfSpace 2), w.curves.carrier = halfPlaneCircle a :=
  ThreadedDiagram.not_exists_circle a

/-- The round circle of radius `1` about `(1, 0)`, which touches the boundary of the half-plane
at the origin, is not a diagram: the curves of a diagram lie in the interior of the surface. -/
theorem not_exists_halfPlane_tangent_circle :
    ¬ ∃ w : ThreadedDiagram (EuclideanHalfSpace 2),
      w.curves.carrier = {x : EuclideanHalfSpace 2 | (x.1 0 - 1) ^ 2 + x.1 1 ^ 2 = 1} :=
  ThreadedDiagram.not_exists_tangent_circle

end HalfPlane

/-! ### Diagrams: the curves -/

/-- Each curve of a diagram is a smooth simple closed curve. -/
theorem isSmoothSimpleClosedCurve_range (w : ThreadedDiagram F) (i : Fin w.n) :
    Surface.IsSmoothSimpleClosedCurve (range (w.curves i)) :=
  w.isSmoothSimpleClosedCurve_range i

/-- Distinct curves of a diagram are disjoint. -/
theorem disjoint_range (w : ThreadedDiagram F) {i j : Fin w.n} (hij : i ≠ j) :
    Disjoint (range (w.curves i)) (range (w.curves j)) :=
  w.disjoint_range hij

/-- The curves of a diagram form a smooth primitive diagram. -/
theorem isSmoothPrimitiveDiagram_carrier (w : ThreadedDiagram F) :
    Surface.IsSmoothPrimitiveDiagram w.curves.carrier :=
  w.isPrimitive

/-- The unions of the curves of the diagrams of a surface are exactly its smooth primitive
diagrams: a diagram is a smooth primitive diagram whose curves are numbered, parametrised and
given integers. -/
theorem exists_carrier_eq_iff (C : Set F) :
    (∃ w : ThreadedDiagram F, w.curves.carrier = C) ↔ Surface.IsSmoothPrimitiveDiagram C :=
  ThreadedDiagram.exists_carrier_eq_iff C

/-- The curves of a diagram form a smooth multicurve (a simple diagram). -/
theorem isSmoothMulticurve_carrier (w : ThreadedDiagram F) :
    Surface.IsSmoothMulticurve w.curves.carrier :=
  w.isSmoothMulticurve_carrier

/-- The curves of a diagram lie in the interior of the surface. -/
theorem range_subset_interior (w : ThreadedDiagram F) (i : Fin w.n) :
    range (w.curves i) ⊆ (𝓡∂ 2).interior F :=
  w.range_subset_interior i

/-- The union of the curves of a diagram is never a curve that bounds a smooth disc. -/
theorem carrier_ne_of_boundsSmoothDisk (w : ThreadedDiagram F) {S : Set F}
    (hS : Surface.BoundsSmoothDisk S) : w.curves.carrier ≠ S :=
  w.carrier_ne_of_boundsSmoothDisk hS

/-! ### Isotopy: general facts -/

/-- Every diagram is isotopic to itself. -/
theorem isotopic_refl (w : ThreadedDiagram F) : w.IsotopicB w :=
  ThreadedDiagram.IsotopicB.refl w

/-- Isotopy of diagrams is symmetric. -/
theorem isotopic_symm {w w' : ThreadedDiagram F} (h : w.IsotopicB w') : w'.IsotopicB w :=
  h.symm

/-- Isotopy of diagrams is transitive. -/
theorem isotopic_trans {w w' w'' : ThreadedDiagram F} (h : w.IsotopicB w')
    (h' : w'.IsotopicB w'') : w.IsotopicB w'' :=
  h.trans h'

/-- In the quotient of the diagrams by isotopy, two diagrams have the same class exactly when
they are isotopic: the quotient is the set of isotopy classes. -/
theorem quot_mk_eq_iff {w w' : ThreadedDiagram F} :
    Quot.mk ThreadedDiagram.IsotopicB w = Quot.mk ThreadedDiagram.IsotopicB w' ↔ w.IsotopicB w' :=
  ThreadedDiagram.quot_mk_eq_iff

/-- Isotopic diagrams have the same number of components. -/
theorem n_eq_of_isotopic {w w' : ThreadedDiagram F} (h : w.IsotopicB w') : w.n = w'.n :=
  h.n_eq

/-- Isotopic diagrams carry the same integers with the same multiplicities. -/
theorem map_colour_eq_of_isotopic {w w' : ThreadedDiagram F} (h : w.IsotopicB w') :
    (Finset.univ : Finset (Fin w.n)).val.map w.colour =
      (Finset.univ : Finset (Fin w'.n)).val.map w'.colour :=
  h.map_colour_eq

/-- The unions of the curves of isotopic diagrams are smoothly isotopic subsets of the
surface. -/
theorem smoothIsotopic_of_isotopic {w w' : ThreadedDiagram F} (h : w.IsotopicB w') :
    Surface.SmoothIsotopic w.curves.carrier w'.curves.carrier :=
  h.smoothIsotopic

/-- An isotopy of diagrams ends at a diffeomorphism of the surface that carries the curves of
the first diagram onto the curves of the second, respecting the integers. -/
theorem exists_diffeomorph_of_isotopic {w w' : ThreadedDiagram F} (h : w.IsotopicB w') :
    ∃ (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (σ : Fin w.n ≃ Fin w'.n), ∀ i,
      φ '' range (w.curves i) = range (w'.curves (σ i)) ∧ w'.colour (σ i) = w.colour i :=
  h.exists_diffeomorph

/-- Isotopy does not see the numbering, the parametrisations or the directions of the curves:
two diagrams with the same curves and the same integers, matched by some bijection of the
indices, are isotopic. -/
theorem isotopic_of_range_eq {w w' : ThreadedDiagram F} (σ : Fin w.n ≃ Fin w'.n)
    (h : ∀ i, range (w.curves i) = range (w'.curves (σ i)) ∧ w'.colour (σ i) = w.colour i) :
    w.IsotopicB w' :=
  ThreadedDiagram.isotopic_of_range_eq σ h

/-- Isotopy forgets the numbering: on the twice-punctured half-plane, the diagram in which the
circle about the first puncture is numbered `0` and the circle about the second is numbered `1`
is isotopic to the diagram with the opposite numbering, as soon as each circle carries the same
integer in both diagrams.  No isotopy carries one of the two circles onto the other. -/
theorem isotopic_twoPunctures_cores_swap (w w' : ThreadedDiagram TwoPunctures.surface)
    (h : w.n = 2) (h' : w'.n = 2)
    (h0 : range (w.curves (Fin.cast h.symm 0)) = twicePuncturedCircle 0)
    (h1 : range (w.curves (Fin.cast h.symm 1)) = twicePuncturedCircle 3)
    (h0' : range (w'.curves (Fin.cast h'.symm 0)) = twicePuncturedCircle 3)
    (h1' : range (w'.curves (Fin.cast h'.symm 1)) = twicePuncturedCircle 0)
    (hk0 : w'.colour (Fin.cast h'.symm 1) = w.colour (Fin.cast h.symm 0))
    (hk1 : w'.colour (Fin.cast h'.symm 0) = w.colour (Fin.cast h.symm 1)) : w.IsotopicB w' := by
  refine ThreadedDiagram.isotopic_of_range_eq
    (((finCongr h).trans (Equiv.swap 0 1)).trans (finCongr h'.symm)) fun i => ?_
  obtain ⟨j, rfl⟩ : ∃ j : Fin 2, i = Fin.cast h.symm j := ⟨Fin.cast h i, rfl⟩
  fin_cases j
  · exact ⟨h0.trans h1'.symm, hk0⟩
  · exact ⟨h1.trans h0'.symm, hk1⟩

/-- Two diagrams with one component each, whose curves are smoothly isotopic subsets of the
surface and carry the same integer, are isotopic. -/
theorem isotopic_of_smoothIsotopic {w w' : ThreadedDiagram F} (hn : w.n = 1) (hn' : w'.n = 1)
    (h : Surface.SmoothIsotopic w.curves.carrier w'.curves.carrier)
    (hk : ∀ i j, w'.colour j = w.colour i) : w.IsotopicB w' :=
  ThreadedDiagram.isotopic_of_smoothIsotopic hn hn' h hk

/-- Any two diagrams without components are isotopic: there is one empty diagram up to
isotopy. -/
theorem isotopic_of_n_eq_zero {w w' : ThreadedDiagram F} (hn : w.n = 0) (hn' : w'.n = 0) :
    w.IsotopicB w' :=
  ThreadedDiagram.isotopic_of_n_eq_zero hn hn'

/-- A diagram with a component is not isotopic to a diagram without components. -/
theorem not_isotopic_of_n_ne {w w' : ThreadedDiagram F} (h : w.n ≠ w'.n) : ¬ w.IsotopicB w' :=
  fun h' => h h'.n_eq

/-! ### Isotopy on the punctured half-planes -/

/-- A diagram on the twice-punctured half-plane whose curve is the circle about the first
puncture is not isotopic to a diagram whose curve is the circle about the second puncture,
whatever the integers: an isotopy, unlike the reflection that exchanges the two punctures,
cannot exchange the two circles. -/
theorem not_isotopic_twoPunctures_cores (w w' : ThreadedDiagram TwoPunctures.surface)
    (hc : w.curves.carrier = twicePuncturedCircle 0)
    (hc' : w'.curves.carrier = twicePuncturedCircle 3) : ¬ w.IsotopicB w' :=
  ThreadedDiagram.not_isotopic_cores hc hc'

/-- On the punctured half-plane, a diagram whose curve is the circle of radius `1` about the
puncture and a diagram whose curve is the circle of radius `1 / 2` with the same centre, with
the same integer, are isotopic: an isotopy of the surface slides one circle onto the other.
The two diagrams have different curves and the same isotopy class. -/
theorem isotopic_puncturedPlane_core_halfCircle (w w' : ThreadedDiagram PuncturedPlane.surface)
    (hn : w.n = 1) (hn' : w'.n = 1)
    (hc : w.curves.carrier = puncturedCircle 0)
    (hc' : w'.curves.carrier =
      {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4})
    (hk : ∀ i j, w'.colour j = w.colour i) : w.IsotopicB w' :=
  ThreadedDiagram.isotopic_of_smoothIsotopic hn hn'
    (hc ▸ hc' ▸ Surface.PuncturedPlane.smoothIsotopic_core_halfCircle) hk

/-- On an oriented surface, every diagram with one curve is isotopic to a diagram whose curve is
disjoint from its own, a parallel copy of the curve with the same integer: isotopic diagrams
need not have a point in common. -/
theorem exists_isotopic_disjoint (o : Manifold.Orientation (𝓡∂ 2) F) (w : ThreadedDiagram F)
    (hn : w.n = 1) :
    ∃ w' : ThreadedDiagram F, w.IsotopicB w' ∧ Disjoint w.curves.carrier w'.curves.carrier :=
  ThreadedDiagram.exists_isotopic_disjoint o w hn

/-- Two diagrams on the punctured half-plane with one component each and different integers are
not isotopic, even if their curves are the same. -/
theorem not_isotopic_puncturedPlane_of_colour_ne (w w' : ThreadedDiagram PuncturedPlane.surface)
    (hn : w.n = 1) (hk : ∀ i j, w'.colour j ≠ w.colour i) : ¬ w.IsotopicB w' := by
  intro h
  have hn' : w'.n = 1 := h.n_eq ▸ hn
  exact hk (Fin.cast hn.symm 0) (Fin.cast hn'.symm 0) (h.colour_eq hn _ _)

/-! ### The skein of a diagram -/

section Skein

variable (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ)

/-- The empty diagram gives the unit of the skein algebra. -/
theorem skein_of_n_eq_zero (w : ThreadedDiagram F) (hn : w.n = 0) : w.skein o R A = 1 :=
  ThreadedDiagram.skein_of_n_eq_zero o R A w hn

/-- The skein of a diagram with one curve `S` and the integer `k` is `T_k (S)`: the polynomial
`T_k` evaluated at the class of the curve. -/
theorem skein_of_n_eq_one (w : ThreadedDiagram F) (hn : w.n = 1) (i : Fin w.n) :
    w.skein o R A = Polynomial.aeval (curveClass o R A w.curves.carrier)
      (Polynomial.Chebyshev.C R (w.colour i)) :=
  ThreadedDiagram.skein_of_n_eq_one o R A w hn i

/-- `T_0 (S) = 2`: a curve threaded with `T_0` gives twice the unit. -/
theorem skein_of_colour_eq_zero (w : ThreadedDiagram F) (hn : w.n = 1)
    (hk : ∀ i, w.colour i = 0) : w.skein o R A = 2 :=
  ThreadedDiagram.skein_of_colour_eq_zero o R A w hn hk

/-- `T_1 (S) = S`: a curve threaded with `T_1` gives its class. -/
theorem skein_of_colour_eq_one (w : ThreadedDiagram F) (hn : w.n = 1)
    (hk : ∀ i, w.colour i = 1) : w.skein o R A = curveClass o R A w.curves.carrier :=
  ThreadedDiagram.skein_of_colour_eq_one o R A w hn hk

/-- `T_2 (S) = S ^ 2 - 2`. -/
theorem skein_of_colour_eq_two (w : ThreadedDiagram F) (hn : w.n = 1)
    (hk : ∀ i, w.colour i = 2) :
    w.skein o R A = curveClass o R A w.curves.carrier ^ 2 - 2 :=
  ThreadedDiagram.skein_of_colour_eq_two o R A w hn hk

/-- The recursion `T_(k+2) (S) = S * T_(k+1) (S) - T_k (S)`, for three diagrams with the same
curve `S` and the integers `k`, `k + 1`, `k + 2`. -/
theorem skein_add_two {w₀ w₁ w₂ : ThreadedDiagram F} (h₀ : w₀.n = 1) (h₁ : w₁.n = 1)
    (h₂ : w₂.n = 1) (hc₁ : w₁.curves.carrier = w₀.curves.carrier)
    (hc₂ : w₂.curves.carrier = w₀.curves.carrier) (k : ℕ) (hk₀ : ∀ i, w₀.colour i = k)
    (hk₁ : ∀ i, w₁.colour i = k + 1) (hk₂ : ∀ i, w₂.colour i = k + 2) :
    w₂.skein o R A = curveClass o R A w₀.curves.carrier * w₁.skein o R A - w₀.skein o R A :=
  ThreadedDiagram.skein_add_two o R A h₀ h₁ h₂ hc₁ hc₂ k hk₀ hk₁ hk₂

/-- The product-to-sum formula `T_m (S) * T_n (S) = T_(m+n) (S) + T_|m-n| (S)` for all
`m, n ≥ 0`, for four diagrams with the same curve `S`. -/
theorem skein_mul_skein {w w' wp wm : ThreadedDiagram F} (h : w.n = 1) (h' : w'.n = 1)
    (hp : wp.n = 1) (hm : wm.n = 1) (hc' : w'.curves.carrier = w.curves.carrier)
    (hcp : wp.curves.carrier = w.curves.carrier) (hcm : wm.curves.carrier = w.curves.carrier)
    (m n : ℕ) (hk : ∀ i, w.colour i = m) (hk' : ∀ i, w'.colour i = n)
    (hkp : ∀ i, wp.colour i = m + n) (hkm : ∀ i, wm.colour i = ((m : ℤ) - n).natAbs) :
    w.skein o R A * w'.skein o R A = wp.skein o R A + wm.skein o R A :=
  ThreadedDiagram.skein_mul_skein o R A h h' hp hm hc' hcp hcm m n hk hk' hkp hkm

/-- The composition rule `T_m (T_n (S)) = T_(mn) (S)`: the polynomial `T_m` evaluated at the
skein of a diagram with one curve `S` and the integer `n` is the skein of the diagram with the
same curve and the integer `m * n`. -/
theorem aeval_skein {w w' : ThreadedDiagram F} (h : w.n = 1) (h' : w'.n = 1)
    (hc' : w'.curves.carrier = w.curves.carrier) (m n : ℕ) (hk : ∀ i, w.colour i = n)
    (hk' : ∀ i, w'.colour i = m * n) :
    Polynomial.aeval (w.skein o R A) (Polynomial.Chebyshev.C R m) = w'.skein o R A :=
  ThreadedDiagram.aeval_skein o R A h h' hc' m n hk hk'

/-- The skein of a diagram with two curves `S_0`, `S_1` and the integers `k_0`, `k_1` is the
product `T_(k_0) (S_0) * T_(k_1) (S_1)`. -/
theorem skein_of_n_eq_two (w : ThreadedDiagram F) (h : w.n = 2) :
    w.skein o R A =
      Polynomial.aeval (curveClass o R A (range (w.curves (Fin.cast h.symm 0))))
          (Polynomial.Chebyshev.C R (w.colour (Fin.cast h.symm 0))) *
        Polynomial.aeval (curveClass o R A (range (w.curves (Fin.cast h.symm 1))))
          (Polynomial.Chebyshev.C R (w.colour (Fin.cast h.symm 1))) :=
  ThreadedDiagram.skein_of_n_eq_two o R A w h

/-- The two factors of the skein of a diagram with two curves commute: the skein is also the
product `T_(k_1) (S_1) * T_(k_0) (S_0)`. -/
theorem skein_of_n_eq_two_swap (w : ThreadedDiagram F) (h : w.n = 2) :
    w.skein o R A =
      Polynomial.aeval (curveClass o R A (range (w.curves (Fin.cast h.symm 1))))
          (Polynomial.Chebyshev.C R (w.colour (Fin.cast h.symm 1))) *
        Polynomial.aeval (curveClass o R A (range (w.curves (Fin.cast h.symm 0))))
          (Polynomial.Chebyshev.C R (w.colour (Fin.cast h.symm 0))) := by
  rw [ThreadedDiagram.skein_of_n_eq_two o R A w h]
  exact ThreadedDiagram.commute_aeval_curveClass o R A w
    (fun h01 => absurd (congrArg Fin.val h01) (by simp)) _ _

/-- The classes of two different curves of a diagram commute in the skein algebra, so the order
of the factors of the skein does not matter. -/
theorem commute_curveClass (w : ThreadedDiagram F) {i j : Fin w.n} (hij : i ≠ j) :
    Commute (curveClass o R A (range (w.curves i))) (curveClass o R A (range (w.curves j))) :=
  ThreadedDiagram.commute_curveClass o R A w hij

/-- Renumbering and reparametrising the curves of a diagram does not change its skein. -/
theorem skein_eq_of_range_eq {w w' : ThreadedDiagram F} (σ : Fin w.n ≃ Fin w'.n)
    (h : ∀ i, range (w.curves i) = range (w'.curves (σ i)) ∧ w'.colour (σ i) = w.colour i) :
    w.skein o R A = w'.skein o R A :=
  ThreadedDiagram.skein_eq_of_range_eq o R A σ h

/-- Isotopic diagrams have the same skein: the skein is an invariant of the isotopy class of the
diagram. -/
theorem skein_eq_of_isotopic {w w' : ThreadedDiagram F} (h : w.IsotopicB w') :
    w.skein o R A = w'.skein o R A :=
  h.skein_eq o R A

/-- The skein is defined on the quotient of the diagrams by isotopy. -/
theorem exists_skein_quot :
    ∃ f : Quot (ThreadedDiagram.IsotopicB (F := F)) → SkeinAlgebra o R A,
      ∀ w, f (Quot.mk _ w) = w.skein o R A :=
  ⟨Quot.lift (fun w => w.skein o R A) fun _ _ h => h.skein_eq o R A, fun _ => rfl⟩

/-- The skein of a diagram with one curve is the threading, in the sense of `Skein.threadFamily`, of
the polynomial `T_k` along the vertical band of heights `[-1, 1]` over the curve, run through
with period `1`: the monomial `X ^ j` of `T_k` stands for `j` parallel copies of the band. -/
theorem skein_eq_thread (w : ThreadedDiagram F) (hn : w.n = 1) (i : Fin w.n) :
    w.skein o R A = threadFamily (thickenedOrientation o) A
      (fun _ : Fin 1 => Polynomial.Chebyshev.C R (w.colour i))
      (fun _ => verticalBand (fun t => w.curves i (2 * Real.pi * t)) (fun _ => 0) 1) :=
  ThreadedDiagram.skein_eq_thread o R A w hn i

/-- The case of the annulus, as far as it concerns threading: if the powers `S ^ k`, `k ≥ 0`, of
the class of a curve `S` form a basis of the skein algebra, as the source says for the core of
the annulus, and `2` is invertible, then the threaded curves `T_k (S)`, `k ≥ 0`, form a basis. -/
theorem exists_basis_skein_of_basis_pow (h2 : IsUnit (2 : R)) (w : ℕ → ThreadedDiagram F)
    (hn : ∀ k, (w k).n = 1) (C : Set F) (hc : ∀ k, (w k).curves.carrier = C)
    (hk : ∀ k i, (w k).colour i = k) (b : Module.Basis ℕ R (SkeinAlgebra o R A))
    (hb : ∀ k, b k = curveClass o R A C ^ k) :
    ∃ b' : Module.Basis ℕ R (SkeinAlgebra o R A), ∀ k, b' k = (w k).skein o R A :=
  ThreadedDiagram.exists_basis_skein_of_basis_pow o R A h2 w hn C hc hk b hb

/-- Under the same hypothesis on the powers of `S`, over every ring: the unit, which is the
skein of the empty diagram, and the threaded curves `T_k (S)`, `k ≥ 1`, form a basis.  Leaving
out the integer `0` makes the invertibility of `2` unnecessary. -/
theorem exists_basis_one_skein_of_basis_pow (w : ℕ → ThreadedDiagram F)
    (hn : ∀ k, (w k).n = 1) (C : Set F) (hc : ∀ k, (w k).curves.carrier = C)
    (hk : ∀ k i, (w k).colour i = k) (b : Module.Basis ℕ R (SkeinAlgebra o R A))
    (hb : ∀ k, b k = curveClass o R A C ^ k) :
    ∃ b' : Module.Basis ℕ R (SkeinAlgebra o R A),
      b' 0 = 1 ∧ ∀ k, 1 ≤ k → b' k = (w k).skein o R A :=
  ThreadedDiagram.exists_basis_one_skein_of_basis_pow o R A w hn C hc hk b hb

/-- For `A ^ 4 = -1` over a nontrivial ring, a curve threaded with `T_1` is not the unit of the
skein algebra, which is the skein of the empty diagram. -/
theorem skein_ne_one [Nontrivial R] (hA : (A : R) ^ 4 = -1) (w : ThreadedDiagram F)
    (hn : w.n = 1) (hk : ∀ i, w.colour i = 1) : w.skein o R A ≠ 1 :=
  ThreadedDiagram.skein_ne_one o R A hA w hn hk

/-! ### The basis of the threaded diagrams and its consequences -/

/-- Over a nontrivial ring, the skeins of the diagrams with integers `k i ≥ 1`, one diagram for
each isotopy class, form a basis of the skein algebra of the surface; the empty diagram is among
them and gives the unit.  The surface is any oriented surface. -/
theorem exists_basis_skein [Nontrivial R] :
    ∃ b : Module.Basis
        (Quot fun w w' : {w : ThreadedDiagram F // ∀ i, 1 ≤ w.colour i} => w.1.IsotopicB w'.1)
        R (SkeinAlgebra o R A), ∀ w, b (Quot.mk _ w) = w.1.skein o R A :=
  ThreadedDiagram.exists_basis_skein o R A

/-- Over a nontrivial ring, two diagrams with integers `k i ≥ 1` have the same skein exactly
when they are isotopic: isotopy is neither finer nor coarser than the equality of the skeins. -/
theorem skein_eq_iff_isotopic [Nontrivial R] {w w' : ThreadedDiagram F}
    (hw : ∀ i, 1 ≤ w.colour i) (hw' : ∀ i, 1 ≤ w'.colour i) :
    w.skein o R A = w'.skein o R A ↔ w.IsotopicB w' :=
  ThreadedDiagram.skein_eq_iff_isotopic o R A hw hw'

/-- The integer `0` behaves differently: a diagram with one curve and the integer `0` has the
skein `2`, twice the skein of the empty diagram, and the two diagrams are not isotopic.  So the
basis leaves out the integer `0`. -/
theorem skein_colour_zero_eq_two_mul_skein_empty (w w₀ : ThreadedDiagram F) (hn : w.n = 1)
    (hk : ∀ i, w.colour i = 0) (h₀ : w₀.n = 0) :
    w.skein o R A = 2 * w₀.skein o R A ∧ ¬ w.IsotopicB w₀ := by
  refine ⟨?_, fun h => ?_⟩
  · rw [ThreadedDiagram.skein_of_colour_eq_zero o R A w hn hk,
      ThreadedDiagram.skein_of_n_eq_zero o R A w₀ h₀, mul_one]
  · have hn' := h.n_eq
    rw [hn, h₀] at hn'
    exact absurd hn' (by norm_num)

/-- Over a nontrivial ring, the skeins of pairwise non-isotopic diagrams with integers `k i ≥ 1`
are linearly independent. -/
theorem linearIndependent_skein [Nontrivial R] {ι : Type*} (w : ι → ThreadedDiagram F)
    (hw : ∀ a i, 1 ≤ (w a).colour i) (hne : ∀ a a', a ≠ a' → ¬ (w a).IsotopicB (w a')) :
    LinearIndependent R fun a => (w a).skein o R A :=
  ThreadedDiagram.linearIndependent_skein o R A w hw hne

/-- Over a nontrivial ring, the unit and the skeins `T_1 (S_1)`, `T_2 (S_2)`, … of diagrams with
one curve each, the `k`-th with the integer `k`, are linearly independent, whatever the
curves. -/
theorem linearIndependent_one_skein [Nontrivial R] (w : ℕ → ThreadedDiagram F)
    (h0 : (w 0).n = 0) (hn : ∀ k, 1 ≤ k → (w k).n = 1)
    (hk : ∀ k, 1 ≤ k → ∀ i, (w k).colour i = k) :
    LinearIndependent R fun k => (w k).skein o R A :=
  ThreadedDiagram.linearIndependent_skein_nat o R A w h0 hn hk

/-- Over a nontrivial ring, the class of each curve of a diagram is transcendental in the skein
algebra: the evaluation of polynomials at the class is injective, so the powers of the class are
linearly independent. -/
theorem aeval_curveClass_injective [Nontrivial R] (w : ThreadedDiagram F) (i : Fin w.n) :
    Function.Injective (Polynomial.aeval (R := R) (curveClass o R A (range (w.curves i)))) :=
  ThreadedDiagram.aeval_curveClass_injective o R A (w.isSmoothSimpleClosedCurve_range i)
    (w.not_boundsSmoothDisk_range i)

/-- Over a nontrivial ring, two curves of diagrams have the same class in the skein algebra
exactly when they are smoothly isotopic subsets of the surface. -/
theorem curveClass_eq_iff_smoothIsotopic [Nontrivial R] (w w' : ThreadedDiagram F)
    (i : Fin w.n) (j : Fin w'.n) :
    curveClass o R A (range (w.curves i)) = curveClass o R A (range (w'.curves j)) ↔
      Surface.SmoothIsotopic (range (w.curves i)) (range (w'.curves j)) :=
  ThreadedDiagram.curveClass_eq_iff_smoothIsotopic o R A (w.isSmoothSimpleClosedCurve_range i)
    (w.not_boundsSmoothDisk_range i) (w'.isSmoothSimpleClosedCurve_range j)
    (w'.not_boundsSmoothDisk_range j)

end Skein

/-- On the open annulus, the open half-plane without a point, over a nontrivial ring: the
evaluation of polynomials at the class `x` of the core is injective, so the polynomial ring
`R[x]` is a subalgebra of the skein algebra of the annulus. -/
theorem aeval_curveClass_openPuncturedPlane_core_injective
    (o : Manifold.Orientation (𝓡∂ 2) OpenPuncturedPlane.surface) (R : Type) [CommRing R]
    [Nontrivial R] (A : Rˣ) :
    Function.Injective (Polynomial.aeval (R := R) (curveClass o R A openPuncturedCircle)) :=
  ThreadedDiagram.aeval_curveClass_injective o R A
    (Surface.isSmoothSimpleClosedCurve_preimage_circle OpenPuncturedPlane.circle_subset_surface)
    (Surface.not_boundsSmoothDisk_preimage_circle OpenPuncturedPlane.circle_subset_surface
      OpenPuncturedPlane.apply_one_ne_zero)

/-- On the open annulus, over a nontrivial ring, the powers `1, x, x ^ 2, …` of the class of the
core are linearly independent in the skein algebra. -/
theorem linearIndependent_pow_curveClass_openPuncturedPlane_core
    (o : Manifold.Orientation (𝓡∂ 2) OpenPuncturedPlane.surface) (R : Type) [CommRing R]
    [Nontrivial R] (A : Rˣ) :
    LinearIndependent R fun k : ℕ => curveClass o R A openPuncturedCircle ^ k := by
  have h := (Polynomial.basisMonomials R).linearIndependent.map'
    (Polynomial.aeval (R := R) (curveClass o R A openPuncturedCircle)).toLinearMap
    (LinearMap.ker_eq_bot.2 (aeval_curveClass_openPuncturedPlane_core_injective o R A))
  have hfun : (fun k : ℕ => curveClass o R A openPuncturedCircle ^ k) =
      ⇑(Polynomial.aeval (R := R) (curveClass o R A openPuncturedCircle)).toLinearMap ∘
        ⇑(Polynomial.basisMonomials R) := by
    funext k
    rw [Function.comp_apply, Polynomial.coe_basisMonomials, AlgHom.toLinearMap_apply,
      Polynomial.aeval_monomial, map_one, one_mul]
  rw [hfun]
  exact h

/-- An example with nothing assumed: the open annulus carries an orientation, the restriction of
the standard orientation of the half-plane, and over a nontrivial ring the skeins `T_1 (x)`,
`T_2 (x)`, … of its core `x`, taken for this orientation, are linearly independent. -/
theorem exists_orientation_linearIndependent_skein_openPuncturedPlane_core (R : Type) [CommRing R]
    [Nontrivial R] (A : Rˣ) :
    ∃ (o : Manifold.Orientation (𝓡∂ 2) OpenPuncturedPlane.surface)
      (w : ℕ → ThreadedDiagram OpenPuncturedPlane.surface),
      (∀ k, (w k).n = 1 ∧ (w k).curves.carrier = openPuncturedCircle ∧
        ∀ i, (w k).colour i = k + 1) ∧
      LinearIndependent R fun k => (w k).skein o R A := by
  choose w hn hc hk using fun k : ℕ => ThreadedDiagram.exists_openPuncturedPlane_core (k + 1)
  refine ⟨HalfPlaneBand.halfPlaneOrientation.restrictOpens OpenPuncturedPlane.surface, w,
    fun k => ⟨hn k, hc k, hk k⟩, ?_⟩
  refine ThreadedDiagram.linearIndependent_skein _ R A w (fun k i => ?_) fun k k' hkk h => ?_
  · rw [hk k i]
    exact Nat.succ_le_succ (Nat.zero_le k)
  · have hcol := h.colour_eq (hn k) (Fin.cast (hn k).symm 0) (Fin.cast (hn k').symm 0)
    rw [hk, hk] at hcol
    exact hkk (Nat.succ_injective hcol).symm

/-- On the punctured half-plane, over a nontrivial ring, the skeins `T_k (x)`, `k ≥ 1`, of the
circle about the puncture are pairwise different and different from the unit and from `0`. -/
theorem skein_puncturedPlane_core_ne
    (o : Manifold.Orientation (𝓡∂ 2) PuncturedPlane.surface) (R : Type) [CommRing R]
    [Nontrivial R] (A : Rˣ) (w w' : ThreadedDiagram PuncturedPlane.surface) (hn : w.n = 1)
    (hn' : w'.n = 1) (k k' : ℕ) (hk : ∀ i, w.colour i = k) (hk' : ∀ i, w'.colour i = k')
    (h1 : 1 ≤ k) (h1' : 1 ≤ k') (hkk : k ≠ k') :
    w.skein o R A ≠ w'.skein o R A ∧ w.skein o R A ≠ 1 ∧ w.skein o R A ≠ 0 := by
  obtain ⟨w₀, h₀⟩ := ThreadedDiagram.exists_n_eq_zero PuncturedPlane.surface
  have hw : ∀ i, 1 ≤ w.colour i := fun i => (hk i).symm ▸ h1
  have hw' : ∀ i, 1 ≤ w'.colour i := fun i => (hk' i).symm ▸ h1'
  have hw₀ : ∀ i, 1 ≤ w₀.colour i := fun i => (Fin.cast h₀ i).elim0
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hiso := (ThreadedDiagram.skein_eq_iff_isotopic o R A hw hw').1 h
    have hc := hiso.colour_eq hn (Fin.cast hn.symm 0) (Fin.cast hn'.symm 0)
    rw [hk, hk'] at hc
    exact hkk hc.symm
  · rw [← ThreadedDiagram.skein_of_n_eq_zero o R A w₀ h₀] at h
    have hn0 := ((ThreadedDiagram.skein_eq_iff_isotopic o R A hw hw₀).1 h).n_eq
    rw [hn, h₀] at hn0
    exact absurd hn0 (by norm_num)
  · exact (ThreadedDiagram.linearIndependent_skein o R A (fun _ : Unit => w) (fun _ => hw)
      (fun a a' haa => absurd (Subsingleton.elim a a') haa)).ne_zero () h

/-- On the twice-punctured half-plane, over a nontrivial ring, the circles about the two
punctures have different classes in the skein algebra. -/
theorem curveClass_twoPunctures_cores_ne
    (o : Manifold.Orientation (𝓡∂ 2) TwoPunctures.surface) (R : Type) [CommRing R]
    [Nontrivial R] (A : Rˣ) :
    curveClass o R A (twicePuncturedCircle 0) ≠ curveClass o R A (twicePuncturedCircle 3) :=
  fun h => Surface.TwoPunctures.not_smoothIsotopic_cores
    ((ThreadedDiagram.curveClass_eq_iff_smoothIsotopic o R A
      Surface.TwoPunctures.isSmoothSimpleClosedCurve_core_zero
      Surface.TwoPunctures.not_boundsSmoothDisk_core_zero
      Surface.TwoPunctures.isSmoothSimpleClosedCurve_core_three
      Surface.TwoPunctures.not_boundsSmoothDisk_core_three).1 h)

/-- On the twice-punctured half-plane, the circles `a` and `b` about the two punctures with the
integers `k 0` and `k 1` form a diagram whose skein is the product `T_(k 0) (a) * T_(k 1) (b)`,
for every orientation of the surface. -/
theorem skein_twoPunctures_cores (o : Manifold.Orientation (𝓡∂ 2) TwoPunctures.surface)
    (R : Type) [CommRing R] (A : Rˣ) (k : Fin 2 → ℕ) :
    ∃ w : ThreadedDiagram TwoPunctures.surface, w.n = 2 ∧ w.skein o R A =
      Polynomial.aeval (curveClass o R A (twicePuncturedCircle 0))
          (Polynomial.Chebyshev.C R (k 0)) *
        Polynomial.aeval (curveClass o R A (twicePuncturedCircle 3))
          (Polynomial.Chebyshev.C R (k 1)) := by
  obtain ⟨w, h, h0, h1, hk⟩ := ThreadedDiagram.exists_cores k
  refine ⟨w, h, ?_⟩
  rw [ThreadedDiagram.skein_of_n_eq_two o R A w h, h0, h1, hk 0, hk 1]
  rfl

/-- On the punctured half-plane, the circles of radii `1` and `1 / 2` about the puncture,
threaded with the same polynomial `T_k`, give the same skein, for every orientation, over every
ring and at every unit: the two diagrams are isotopic. -/
theorem skein_puncturedPlane_core_eq_halfCircle
    (o : Manifold.Orientation (𝓡∂ 2) PuncturedPlane.surface) (R : Type) [CommRing R] (A : Rˣ)
    (w w' : ThreadedDiagram PuncturedPlane.surface) (hn : w.n = 1) (hn' : w'.n = 1)
    (hc : w.curves.carrier = puncturedCircle 0)
    (hc' : w'.curves.carrier =
      {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4})
    (hk : ∀ i j, w'.colour j = w.colour i) : w.skein o R A = w'.skein o R A :=
  (isotopic_puncturedPlane_core_halfCircle w w' hn hn' hc hc' hk).skein_eq o R A

/-- On the punctured half-plane, a diagram with one curve and the integer `0` has the skein `2`,
for every orientation, over every ring and at every unit: the normalisation `T_0 = 2`. -/
theorem skein_puncturedPlane_colour_zero
    (o : Manifold.Orientation (𝓡∂ 2) PuncturedPlane.surface) (R : Type) [CommRing R] (A : Rˣ)
    (w : ThreadedDiagram PuncturedPlane.surface) (hn : w.n = 1) (hk : ∀ i, w.colour i = 0) :
    w.skein o R A = 2 :=
  ThreadedDiagram.skein_of_colour_eq_zero o R A w hn hk

end Skein.ThreadedDiagramSanity
