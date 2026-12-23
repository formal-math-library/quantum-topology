/-
Tests for the quantum bracelets of the integer laminations of a marked surface.
-/
import Canon.Skein.Muller.QuantumBracelet
import Canon.Skein.MullerBracelet.Sanity
import Canon.Lemmas.Skein.BandOverReflect
import Canon.Lemmas.Skein.EndOrder
import Canon.Lemmas.Skein.EndVelocity

/-!
# Tests for quantum bracelets

Vertical bands over curves (`Skein.MullerSkein.IsQuantumBracelet.IsBandOver`).

* Properties: the tangles that are vertical bands over a parametrisation of a curve are its
  lifts in the sense of `Skein.StatedTangle.IsCurveLift`; the curve is the projection of the
  band; a band meets the marked points, when these lie on the boundary, at its two ends only,
  and an arc between two different marked points runs from one to the other; the tangle of a
  vertical band over an arc, and the link tangle of a vertical band over a closed curve that is
  run through once, are vertical bands.
* Real examples: the U-turn over the arc `t ↦ (t (1 - t), t)` of the half-plane with two marked
  points; the teardrop, with two ends at different heights over one marked point; the cylinder
  over the unit circle of the plane; the band over the loop `Circle × {1}` of the torus; the
  near arc and the far arc of the half-plane with three marked points.
* Things that fail: a band of half-width `≤ 0`; the empty tangle; two tangles stacked over a
  common point outside the marked points, such as two copies of the cylinder over the circle.

Ends at one marked point (`IsPositivePair`, `IsClockwiseAt`, `endPairExponent`, `selfExponent`,
`crossExponent`, `exponent`).

* In the half-plane a pair of vectors is positively oriented exactly when its determinant is
  positive, and a curve lies clockwise of another exactly when the determinant of their points
  at equal distances from the common point is positive.  The pair `((1, 0), (0, 1))` is
  positively oriented and the pair in the other order is not; no pair is positively oriented
  together with the pair in the other order, nor a vector with itself; such pairs exist in
  dimension two only; the opposite orientation exchanges the two orders.
* A curve lies clockwise of another when their velocities at the common point form a
  positively oriented basis.  Clockwise is asymmetric for continuous curves that leave the
  point, on every oriented surface, so the exponent of a pair of ends changes its sign when
  the two ends are exchanged; a curve is not clockwise of itself.
* The teardrop: its end lies clockwise of its start and not the other way round; the exponent
  of its two ends is `-1` when the end is the higher and `1` when the start is the higher; with
  weight `2` its exponent of Muller is `-2`, respectively `2`; the `k`-th power of its class is
  a product with the exponent `-k`.
* The exponent of the two ends vanishes for a curve with different ends and for a curve that
  does not start at a marked point; the exponent of the ends of a curve against those of another
  vanishes when they have no common marked point, and is the exponent of the one pair when they
  have exactly one pair of common ends; the exponent of Muller of one curve and of two curves.
* The near arc and the far arc of the half-plane, which end at the marked point `(0, 9)`: for
  all bands over them, the exponent of the ends of the near arc against the ends of the far arc
  is `-1`, in the other order it is `1`, and the exponents of their own ends are `0`.

Products of bracelet factors with their exponents (`IsProduct`).

* Without the exponents they are the products in the sense of
  `Skein.MullerSkein.IsBraceletProduct`.  The empty collection has the product `1` only, with
  the exponent `0`; the products of a single curve and of two curves with weights, with the
  formula for their exponents; the exponent vanishes for collections of loops, and for
  collections in which no marked point lies on two curves and the arcs join different marked
  points.
* The near arc with weight `j` and the far arc with weight `k`: exactly the two products
  `a ^ j * b ^ k`, with the exponent `-(j k)`, and `b ^ k * a ^ j`, with the exponent `j k`.

Quantum bracelets (`Skein.MullerSkein.IsQuantumBracelet`).

* Values: a collection has at most one quantum bracelet, which is its one normalised product;
  the empty lamination has the quantum bracelet `1`; a collection that is no integer lamination
  has none; a quantum bracelet is a power of `q` times a plain product; when no two ends meet
  at a marked point, and at `q = 1`, the quantum bracelet is the only bracelet in the sense of
  `Skein.MullerSkein.IsBracelet`; a single curve with a weight; a single loop has the quantum
  bracelet `T_k(⟨C⟩)` and an arc between two different marked points the quantum bracelet
  `⟨C⟩ ^ k`; the product rule `T_m T_k = T_(m+k) + T_(m-k)`.
* Real examples: the loop `Circle × {1}` of the torus with a weight `n`, whose quantum bracelet
  is `T_n` of the class of its band, for every orientation of the torus and for its standard
  orientation, for the weights `1` and `2` the elements `⟨K⟩` and `⟨K⟩ ^ 2 - 2`; the arc of
  the half-plane with two marked points, whose quantum bracelet is the `k`-th power of the
  class of a U-turn, whatever the heights of its ends; the near arc with weight `j` and the
  far arc with weight `k`, whose quantum bracelet is `q ^ ⌊j k / 2⌋ • b ^ k * a ^ j` for both
  orders of the factors and all bands, and for the weights `1` the element `b * a`.
* Things that fail: the unit circle of the plane, which bounds a disc; two parallel loops of
  the torus; `0` for the empty lamination; the empty set with a positive weight; over the
  integers modulo `3` at `q = -1`, the product `a * b` of the classes of the near arc and the
  far arc in the other order.
* The specialisation of the variable to a unit `a` sends the quantum bracelet over the Laurent
  polynomials to the quantum bracelet at `a`; at `a = 1` the image is the only bracelet of the
  lamination.

Classes of Muller (`Skein.MullerSkein.IsBraceletClass`).

* Values: a collection has at most one class; the empty lamination has the class `1`; a
  collection that is no integer lamination has none; the class is the quantum bracelet or `v`
  times it: the quantum bracelet when all the exponents are even, as for loops, and `v` times
  it when all the exponents are odd; a single loop has the class `T_k(⟨C⟩)`.
* Real examples: the loop `Circle × {1}` of the torus, with the class `T_n(⟨K⟩)`; the near arc
  with weight `j` and the far arc with weight `k`, with the class
  `v ^ (j k) • b ^ k * a ^ j = v ^ (-(j k)) • a ^ j * b ^ k`, which for the weights `1` is `v`
  times the quantum bracelet.
* Things that fail: the unit circle of the plane; over `(ℤ/3)[i]` at `v = i`, the quantum
  bracelet `b * a` of the two arcs with weight `1` is not their class.
* Bar invariance: over every endomorphism of the ground ring that inverts `v` there is a
  semilinear anti-endomorphism of the skein algebra which turns bands upside down, and every such
  map fixes every class, which determines the sign of the power of `v`.
* Outside marked surfaces nothing has a class: a puncture, infinitely many marked points such as
  the whole boundary line of the half-plane, a manifold of a dimension other than two.
-/

namespace QuantumBraceletSanity

open scoped Manifold ContDiff LaurentPolynomial
open Set Skein

/-! ### Vertical bands over curves -/

section Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

open MullerSkein

/-- The tangles that are vertical bands over a parametrisation of a curve `C` are the lifts of
`C`, in the sense of `Skein.StatedTangle.IsCurveLift`. -/
theorem isCurveLift_iff_exists_isBandOver {T : StatedTangle I X L} {C : Set S} :
    T.IsCurveLift C ↔ ∃ γ η r, γ '' Icc 0 1 = C ∧ IsQuantumBracelet.IsBandOver T γ η r := by
  constructor
  · rintro ⟨γ, η, r, hr, hC, hinj, hT, hp⟩
    exact ⟨γ, η, r, hC, hr, hinj, hT, hp⟩
  · rintro ⟨γ, η, r, hC, hr, hinj, hT, hp⟩
    exact ⟨γ, η, r, hr, hC, hinj, hT, hp⟩

/-- The curve under a vertical band is the projection of the tangle to the surface. -/
theorem image_fst_of_isBandOver {T : StatedTangle I X L} {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ}
    (h : IsQuantumBracelet.IsBandOver T γ η r) : Prod.fst '' T.1.1 = γ '' Icc 0 1 :=
  MullerBraceletSanity.image_fst_of_isCurveLift
    (isCurveLift_iff_exists_isBandOver.2 ⟨γ, η, r, rfl, h⟩)

/-- A vertical band has a positive half-width. -/
theorem not_isBandOver_of_nonpos {T : StatedTangle I X L} (γ : ℝ → S) (η : ℝ → ℝ) {r : ℝ}
    (hr : r ≤ 0) : ¬ IsQuantumBracelet.IsBandOver T γ η r := fun h => absurd h.1 (not_lt.2 hr)

/-- The empty tangle is not a vertical band over any curve: a band has one component. -/
theorem not_isBandOver_empty (γ : ℝ → S) (η : ℝ → ℝ) (r : ℝ) :
    ¬ IsQuantumBracelet.IsBandOver (StatedTangle.empty I X L) γ η r := fun h =>
  MullerBraceletSanity.not_isCurveLift_empty _
    (isCurveLift_iff_exists_isBandOver.2 ⟨γ, η, r, rfl, h⟩)

/-- A vertical band covers its curve once: two tangles stacked on each other are not a vertical
band, if both have a point over the same point of the surface outside the end locus. -/
theorem not_isBandOver_stack {T₁ T₂ : StatedTangle I X L} {z : S} (hz : z ∉ X)
    (h₁ : z ∈ Prod.fst '' T₁.1.1) (h₂ : z ∈ Prod.fst '' T₂.1.1) (γ : ℝ → S) (η : ℝ → ℝ) (r : ℝ) :
    ¬ IsQuantumBracelet.IsBandOver (T₁.stack T₂) γ η r := fun h =>
  MullerBraceletSanity.not_isCurveLift_stack hz h₁ h₂ _
    (isCurveLift_iff_exists_isBandOver.2 ⟨γ, η, r, rfl, h⟩)

/-- The tangle of one vertical band over an arc `γ` that passes through no point twice, except
that its two end points may coincide, is the vertical band over `γ`. -/
theorem isBandOver_arcTangle {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r))
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ t = γ t' →
      t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0))
    (ε₁ ε₂ : L) : IsQuantumBracelet.IsBandOver (arcTangle h ε₁ ε₂) γ η r :=
  ⟨hr, hinj, arcTangle_bands h ε₁ ε₂, Or.inr h⟩

/-- The link tangle of one vertical band over a closed curve `γ` that is run through once is the
vertical band over `γ`. -/
theorem isBandOver_linkTangle {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ η r))
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) :
    IsQuantumBracelet.IsBandOver (linkTangle X L hb) γ η r :=
  ⟨hr, fun _ ht _ ht' e => eq_or_ends_of_exists_int hinj ht ht' e,
    bandSet_verticalBand_eq_image hr (VerticalBandFamily.periodic_curve hb)
      (VerticalBandFamily.periodic_height hb),
    Or.inl (isTangleParam_of_isBandFamily hb _)⟩

/-- **A band meets the marked points at its two ends only.**  If the end locus lies on the
boundary of the surface, a point of the curve of a vertical band that lies in the end locus is
one of the two ends of the curve; in particular the curve of a band without ends, a loop, does
not meet the end locus. -/
theorem eq_zero_or_eq_one_of_isBandOver (hXb : X ⊆ I.boundary S) {T : StatedTangle I X L}
    {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ} (h : IsQuantumBracelet.IsBandOver T γ η r) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hmem : γ t ∈ X) : t = 0 ∨ t = 1 := by
  obtain ⟨-, -, -, hloop | harc⟩ := h
  · have hint := VerticalBandFamily.isInteriorPoint_curve hloop.1.1 t
    exact absurd (hXb hmem) ((I.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint)
  · exact (VerticalArcTangle.curve_mem_boundary_iff harc ht).1 (hXb hmem)

/-- The curve of a vertical band that starts in the end locus is the curve of an arc: it ends in
the end locus, and it is continuous on `[0, 1]`. -/
theorem mem_and_continuousOn_of_isBandOver {T : StatedTangle I X L} {γ : ℝ → S} {η : ℝ → ℝ}
    {r : ℝ} (h : IsQuantumBracelet.IsBandOver T γ η r) (h0 : γ 0 ∈ X ∨ γ 1 ∈ X)
    (hXb : X ⊆ I.boundary S) : γ 0 ∈ X ∧ γ 1 ∈ X ∧ ContinuousOn γ (Icc 0 1) := by
  obtain ⟨-, -, -, hloop | harc⟩ := h
  · have hint := fun t => VerticalBandFamily.isInteriorPoint_curve hloop.1.1 t
    rcases h0 with h0 | h0
    · exact absurd (hXb h0) ((I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint 0))
    · exact absurd (hXb h0) ((I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint 1))
  · exact ⟨(VerticalArcTangle.curve_mem harc).1, (VerticalArcTangle.curve_mem harc).2,
      (VerticalArcTangle.contMDiffOn_curve harc).continuousOn⟩

end Band

/-! ### Examples of vertical bands -/

section Examples

open MarkedHalfPlane MullerSkein

/-- A real example: the U-turn is the vertical band over the arc `t ↦ (t (1 - t), t)` of the
half-plane that joins the two marked points, at heights that go linearly from `h₀` to `h₁`. -/
theorem isBandOver_uTurn (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) :
    IsQuantumBracelet.IsBandOver (uTurn h₀ h₁ hh) (arch id) (fun t => h₀ + (h₁ - h₀) * t) (1 / 2) :=
  isBandOver_arcTangle (by norm_num) _ (fun _ _ _ _ e => Or.inl (injective_arch_id e)) () ()

/-- A real example with two ends over one marked point: the teardrop is the vertical band over
the closed curve `t ↦ (t (1 - t), t (1 - t) (1 - 2 t))`, which leaves the marked point `(0, 0)`
at the height `0` and comes back to it at the height `1`. -/
theorem isBandOver_teardrop :
    IsQuantumBracelet.IsBandOver teardrop (arch teardropCoord) (fun t => 0 + (1 - 0) * t) (1 / 4) :=
  isBandOver_arcTangle (by norm_num) _ (fun _ ht _ ht' e => arch_teardropCoord_eq ht ht' e) () ()

/-- A real example of a loop: the cylinder of half-height `1` over the unit circle of the plane
is the vertical band over the curve `t ↦ exp (2πit)`, at the height `0`. -/
theorem isBandOver_circle (X : Set ℂ) :
    IsQuantumBracelet.IsBandOver (linkTangle X Unit CircleBand.isBandFamily_band)
      CircleBand.curve (fun _ => 0) 1 :=
  isBandOver_linkTangle (γ := CircleBand.curve) (η := fun _ => 0) one_pos
    CircleBand.isBandFamily_band fun _ _ e => CircleBand.curve_eq_imp e

/-- Two copies of the cylinder over the unit circle, stacked on each other, are not a vertical
band over any curve: they cover the circle twice. -/
theorem not_isBandOver_stack_circle (γ : ℝ → ℂ) (η : ℝ → ℝ) (r : ℝ) :
    ¬ IsQuantumBracelet.IsBandOver ((linkTangle (∅ : Set ℂ) Unit CircleBand.isBandFamily_band).stack
      (linkTangle (∅ : Set ℂ) Unit CircleBand.isBandFamily_band)) γ η r := by
  have h1 : (1 : ℂ) ∈
      Prod.fst '' (linkTangle (∅ : Set ℂ) Unit CircleBand.isBandFamily_band).1.1 := by
    rw [image_fst_of_isBandOver (isBandOver_circle ∅)]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [CircleBand.curve]⟩
  exact not_isBandOver_stack (notMem_empty _) h1 h1 γ η r

/-- A real example on a closed surface: the link tangle of the band over the loop
`Circle × {1}` of the torus is the vertical band over the curve `Torus.slopeParam 1 0`. -/
theorem isBandOver_torus_loop :
    IsQuantumBracelet.IsBandOver (linkTangle (∅ : Set (Circle × Circle)) Unit
      MullerBraceletSanity.isBandFamily_torus_loop) (Torus.slopeParam 1 0)
        (fun _ => 0) 1 :=
  isBandOver_linkTangle one_pos MullerBraceletSanity.isBandFamily_torus_loop
    fun _ _ e => (Torus.slopeParam_eq_iff isCoprime_one_left).1 e

end Examples

/-! ### Ends at one marked point -/

section Ends

open MarkedHalfPlane HalfPlaneBand EndOrder MullerSkein

/-- In the half-plane with its standard orientation, two vectors form a positively oriented
pair exactly when their determinant is positive. -/
theorem isPositivePair_halfPlane_iff (p : EuclideanHalfSpace 2)
    (a b : EuclideanSpace ℝ (Fin 2)) :
    IsQuantumBracelet.IsPositivePair (HalfPlaneBand.halfPlaneOrientation.toFun p) a b ↔
      0 < a 0 * b 1 - a 1 * b 0 :=
  exists_basis_halfPlaneOrientation_iff p a b

/-- A real example: in the half-plane the vector `(1, 0)`, which points into the half-plane, and
the vector `(0, 1)`, which points along the boundary line, form a positively oriented pair. -/
theorem isPositivePair_single (p : EuclideanHalfSpace 2) :
    IsQuantumBracelet.IsPositivePair (HalfPlaneBand.halfPlaneOrientation.toFun p)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  rw [isPositivePair_halfPlane_iff]
  simp

/-- Something that fails: the same two vectors in the other order. -/
theorem not_isPositivePair_single_swap (p : EuclideanHalfSpace 2) :
    ¬ IsQuantumBracelet.IsPositivePair (HalfPlaneBand.halfPlaneOrientation.toFun p)
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rw [isPositivePair_halfPlane_iff]
  simp

/-- A pair of vectors and the same pair in the other order are not both positively oriented. -/
theorem not_isPositivePair_swap {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {w : Orientation ℝ V (Fin n)} {a b : V} (h : IsQuantumBracelet.IsPositivePair w a b) :
    ¬ IsQuantumBracelet.IsPositivePair w b a :=
  not_exists_basis_swap w a b h

/-- A vector does not form a positively oriented pair with itself. -/
theorem not_isPositivePair_self {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (w : Orientation ℝ V (Fin n)) (a : V) : ¬ IsQuantumBracelet.IsPositivePair w a a :=
  fun h => not_isPositivePair_swap h h

/-- Positively oriented pairs exist in dimension two only: the orientation is indexed by
`Fin 2`. -/
theorem eq_two_of_isPositivePair {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {w : Orientation ℝ V (Fin n)} {a b : V} (h : IsQuantumBracelet.IsPositivePair w a b) :
    n = 2 := by
  obtain ⟨e, -⟩ := h
  exact eq_two_of_orderIso e

/-- A pair of vectors is positively oriented for the opposite orientation exactly when the pair
in the other order is positively oriented, in a space of dimension two. -/
theorem isPositivePair_neg_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (w : Orientation ℝ V (Fin 2)) (a b : V) :
    IsQuantumBracelet.IsPositivePair (-w) a b ↔ IsQuantumBracelet.IsPositivePair w b a := by
  have key : ∀ (w : Orientation ℝ V (Fin 2)) (a b : V),
      IsQuantumBracelet.IsPositivePair w b a → IsQuantumBracelet.IsPositivePair (-w) a b := by
    rintro w a b ⟨e, β, rfl, rfl, rfl⟩
    have he : e = OrderIso.refl (Fin 2) := Subsingleton.elim _ _
    subst he
    refine ⟨OrderIso.refl (Fin 2), β.reindex (Equiv.swap 0 1), ?_, ?_, ?_⟩
    · refine (Module.Basis.orientation_ne_iff_eq_neg β _).1 fun he => ?_
      have hpos := (Module.Basis.orientation_eq_iff_det_pos β (β.reindex (Equiv.swap 0 1))).1
        he.symm
      have h4 : ((β.reindex (Equiv.swap 0 1) : Module.Basis (Fin 2) ℝ V) : Fin 2 → V) =
          (β : Fin 2 → V) ∘ Equiv.swap (0 : Fin 2) 1 := by
        ext i
        simp
      rw [h4, β.det.map_swap (v := β) (i := 0) (j := 1) (by decide), Module.Basis.det_self]
        at hpos
      norm_num at hpos
    · simp
    · simp
  refine ⟨fun h => ?_, key w a b⟩
  have h2 : - -w = w := neg_neg w
  have := key (-w) b a h
  rwa [h2] at this

/-- The curve run from its start. -/
theorem endGerm_false {S : Type*} (γ : ℝ → S) (s : ℝ) :
    IsQuantumBracelet.endGerm γ false s = γ s := by
  simp [IsQuantumBracelet.endGerm]

/-- The curve run backwards from its end. -/
theorem endGerm_true {S : Type*} (γ : ℝ → S) (s : ℝ) :
    IsQuantumBracelet.endGerm γ true s = γ (1 - s) := by
  simp [IsQuantumBracelet.endGerm]

/-- **Clockwise in the half-plane.**  In the half-plane with its standard orientation a curve
`c` lies clockwise of a curve `c'` at `p` exactly when, for all small positive parameters at
which the two curves are at the same distance from `p`, the determinant of the vectors from `p`
to the point of `c` and to the point of `c'` is positive. -/
theorem isClockwiseAt_halfPlane_iff (p : EuclideanHalfSpace 2)
    (c c' : ℝ → EuclideanHalfSpace 2) :
    IsQuantumBracelet.IsClockwiseAt HalfPlaneBand.halfPlaneOrientation p c c' ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε, ∀ s' ∈ Ioo 0 ε,
        sqDist p (c s) = sqDist p (c' s') → 0 < cross p (c s) (c' s') :=
  clockwise_halfPlane_iff p c c'

/-- A curve does not lie clockwise of itself. -/
theorem not_isClockwiseAt_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*}
    [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S)
    (p : S) (c : ℝ → S) : ¬ IsQuantumBracelet.IsClockwiseAt o p c c := by
  rintro ⟨ε, hε, h⟩
  exact not_isPositivePair_self _ _
    (h (ε / 2) ⟨by positivity, by linarith⟩ (ε / 2) ⟨by positivity, by linarith⟩ rfl)

/-- A real example: at the marked point `(0, 0)` of the half-plane, the end of the teardrop
curve `t ↦ (t (1 - t), t (1 - t) (1 - 2 t))`, which comes back along the direction `(1, -1)`,
lies clockwise of its start, which leaves along the direction `(1, 1)`. -/
theorem isClockwiseAt_teardrop :
    IsQuantumBracelet.IsClockwiseAt HalfPlaneBand.halfPlaneOrientation (arch teardropCoord 0)
      (IsQuantumBracelet.endGerm (arch teardropCoord) true)
      (IsQuantumBracelet.endGerm (arch teardropCoord) false) :=
  (clockwise_halfPlane_iff _ _ _).2 clockwise_teardrop

/-- Something that fails: the start of the teardrop curve does not lie clockwise of its end. -/
theorem not_isClockwiseAt_teardrop :
    ¬ IsQuantumBracelet.IsClockwiseAt HalfPlaneBand.halfPlaneOrientation (arch teardropCoord 0)
      (IsQuantumBracelet.endGerm (arch teardropCoord) false)
      (IsQuantumBracelet.endGerm (arch teardropCoord) true) := fun h =>
  not_clockwise_teardrop ((clockwise_halfPlane_iff _ _ _).1 h)

/-- The exponent of the pair of ends of the teardrop is `-1` when its end, which lies clockwise
of its start, is the higher. -/
theorem endPairExponent_teardrop :
    IsQuantumBracelet.endPairExponent HalfPlaneBand.halfPlaneOrientation (arch teardropCoord 0)
      (IsQuantumBracelet.endGerm (arch teardropCoord) true)
      (IsQuantumBracelet.endGerm (arch teardropCoord) false) = -1 := by
  rw [IsQuantumBracelet.endPairExponent, if_pos isClockwiseAt_teardrop]

/-- The exponent of the pair of ends of the teardrop is `1` when its start is the higher. -/
theorem endPairExponent_teardrop_swap :
    IsQuantumBracelet.endPairExponent HalfPlaneBand.halfPlaneOrientation (arch teardropCoord 0)
      (IsQuantumBracelet.endGerm (arch teardropCoord) false)
      (IsQuantumBracelet.endGerm (arch teardropCoord) true) = 1 := by
  rw [IsQuantumBracelet.endPairExponent, if_neg not_isClockwiseAt_teardrop,
    if_pos isClockwiseAt_teardrop]

/-- The exponent of a pair of ends that leave along one curve is `0`: neither lies clockwise of
the other. -/
theorem endPairExponent_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*}
    [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S)
    (p : S) (c : ℝ → S) : IsQuantumBracelet.endPairExponent o p c c = 0 := by
  rw [IsQuantumBracelet.endPairExponent, if_neg (not_isClockwiseAt_self o p c),
    if_neg (not_isClockwiseAt_self o p c)]

/-- The two ends of the teardrop are the marked point `(0, 0)`. -/
theorem arch_teardropCoord_mem_marks :
    arch teardropCoord 0 ∈ marks ∧ arch teardropCoord 1 = arch teardropCoord 0 :=
  ⟨arch_mem_marks (Or.inl rfl) (Or.inl (by simp [teardropCoord])),
    arch_teardropCoord_zero_eq_one.symm⟩

/-- **The exponent of the two ends of the teardrop** is `-1` when its end is the higher: the
higher end lies clockwise of the lower. -/
theorem selfExponent_teardrop {η : ℝ → ℝ} (h : η 0 ≤ η 1) :
    IsQuantumBracelet.selfExponent HalfPlaneBand.halfPlaneOrientation marks (arch teardropCoord)
      η = -1 := by
  rw [IsQuantumBracelet.selfExponent, if_pos arch_teardropCoord_mem_marks, if_neg (not_lt.2 h)]
  exact endPairExponent_teardrop

/-- The exponent of the two ends of the teardrop is `1` when its start is the higher. -/
theorem selfExponent_teardrop_of_lt {η : ℝ → ℝ} (h : η 1 < η 0) :
    IsQuantumBracelet.selfExponent HalfPlaneBand.halfPlaneOrientation marks (arch teardropCoord)
      η = 1 := by
  rw [IsQuantumBracelet.selfExponent, if_pos arch_teardropCoord_mem_marks, if_pos h]
  exact endPairExponent_teardrop_swap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] (o : Manifold.Orientation I S) (P : Set S)

/-- **The order of two ends is read from their velocities.**  Let the curves `c` and `c'` of an
oriented surface start at `p` and have, in the chart at `p`, the one-sided velocities `u` and
`u'` at the parameter `0`.  If `(u, u')` is a positively oriented basis of the tangent plane at
`p`, then `c` lies clockwise of `c'` at `p`. -/
theorem isClockwiseAt_of_hasDerivWithinAt [FiniteDimensional ℝ E] {p : S} {c c' : ℝ → S}
    (hc : c 0 = p) (hc' : c' 0 = p) {u u' : E}
    (hu : HasDerivWithinAt (fun s => extChartAt I p (c s)) u (Ici 0) 0)
    (hu' : HasDerivWithinAt (fun s => extChartAt I p (c' s)) u' (Ici 0) 0)
    (h : IsQuantumBracelet.IsPositivePair (o.toFun p) u u') :
    IsQuantumBracelet.IsClockwiseAt o p c c' := by
  obtain ⟨ε, hε, H⟩ :=
    EndOrder.exists_basis_sub_of_hasDerivWithinAt (V := E) (o.toFun p) hu hu' h
  refine ⟨ε, hε, fun s hs s' hs' _ => ?_⟩
  have h1 := H s hs s' hs'
  simp only [hc, hc'] at h1
  exact h1

/-- **Clockwise is asymmetric.**  Let `c` and `c'` be two curves of an oriented surface that are
continuous on `[0, δ]`, start at `p` and do not come back to `p` on `(0, δ]`.  If `c` lies
clockwise of `c'` at `p`, then `c'` does not lie clockwise of `c`: there are points of the two
curves at the same distance from `p` for arbitrarily small parameters. -/
theorem not_isClockwiseAt_symm {p : S} {c c' : ℝ → S} {δ : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn c (Icc 0 δ)) (hc' : ContinuousOn c' (Icc 0 δ)) (h0 : c 0 = p)
    (h0' : c' 0 = p) (hne : ∀ s ∈ Ioc 0 δ, c s ≠ p) (hne' : ∀ s ∈ Ioc 0 δ, c' s ≠ p)
    (h : IsQuantumBracelet.IsClockwiseAt o p c c') :
    ¬ IsQuantumBracelet.IsClockwiseAt o p c' c := by
  rintro ⟨ε', hε', h'⟩
  obtain ⟨ε, hε, h⟩ := h
  -- both curves stay in the source of the chart at `p` for small parameters
  have hsrc : ∀ {k : ℝ → S}, ContinuousOn k (Icc 0 δ) → k 0 = p →
      ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ s ∈ Icc 0 δ₁, k s ∈ (extChartAt I p).source := by
    intro k hk hk0
    have hmem : (extChartAt I p).source ∈ nhds (k 0) := by
      rw [hk0]
      exact extChartAt_source_mem_nhds p
    have hev := (hk 0 (left_mem_Icc.2 hδ.le)).eventually hmem
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ρ, hρ, hev⟩ := hev
    refine ⟨min δ (ρ / 2), lt_min hδ (by positivity), fun s hs => ?_⟩
    refine hev ?_ ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (hs.2.trans (min_le_right _ _)) (by linarith)
  obtain ⟨δ₁, hδ₁, hs₁⟩ := hsrc hc h0
  obtain ⟨δ₂, hδ₂, hs₂⟩ := hsrc hc' h0'
  set δ₀ := min (min δ (min δ₁ δ₂)) (min (ε / 2) (ε' / 2)) with hδ₀
  have hδ₀pos : 0 < δ₀ :=
    lt_min (lt_min hδ (lt_min hδ₁ hδ₂)) (lt_min (by positivity) (by positivity))
  have hle : δ₀ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₁ : δ₀ ≤ δ₁ :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle₂ : δ₀ ≤ δ₂ :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hltε : δ₀ < ε :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hltε' : δ₀ < ε' :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  have hcont : ∀ {k : ℝ → S} {δ' : ℝ}, ContinuousOn k (Icc 0 δ) → δ₀ ≤ δ' →
      (∀ s ∈ Icc 0 δ', k s ∈ (extChartAt I p).source) →
      ContinuousOn (fun s => ‖extChartAt I p (k s) - extChartAt I p p‖) (Icc 0 δ₀) := by
    intro k δ' hk hδ' hks
    refine ((ContinuousOn.comp (continuousOn_extChartAt p)
      (hk.mono (Icc_subset_Icc le_rfl hle)) fun s hs => ?_).sub continuousOn_const).norm
    exact hks s ⟨hs.1, hs.2.trans hδ'⟩
  have hpos : ∀ {k : ℝ → S} {δ' : ℝ}, (∀ s ∈ Ioc 0 δ, k s ≠ p) → δ₀ ≤ δ' →
      (∀ s ∈ Icc 0 δ', k s ∈ (extChartAt I p).source) →
      ∀ s ∈ Ioc 0 δ₀, 0 < ‖extChartAt I p (k s) - extChartAt I p p‖ := by
    intro k δ' hk hδ' hks s hs
    rw [norm_pos_iff, sub_ne_zero]
    intro e
    exact hk s ⟨hs.1, hs.2.trans hle⟩ ((extChartAt I p).injOn
      (hks s ⟨hs.1.le, hs.2.trans hδ'⟩) (mem_extChartAt_source p) e)
  obtain ⟨s, hs, s', hs', e⟩ := EndOrder.exists_eq_of_continuousOn hδ₀pos
    (hcont hc hle₁ hs₁) (hcont hc' hle₂ hs₂) (by simp [h0]) (by simp [h0'])
    (hpos hne hle₁ hs₁) (hpos hne' hle₂ hs₂)
  have hI : ∀ {u : ℝ} {ε₀ : ℝ}, u ∈ Ioc 0 δ₀ → δ₀ < ε₀ → u ∈ Ioo 0 ε₀ := fun hu hε₀ =>
    ⟨hu.1, lt_of_le_of_lt hu.2 hε₀⟩
  exact not_isPositivePair_swap (h s (hI hs hltε) s' (hI hs' hltε) e)
    (h' s' (hI hs' hltε') s (hI hs hltε') e.symm)

/-- **The exponent of a pair of ends changes its sign** when the heights of the two ends are
exchanged, for two curves that are continuous on `[0, δ]`, start at `p` and do not come back to
`p` on `(0, δ]`. -/
theorem endPairExponent_swap {p : S} {c c' : ℝ → S} {δ : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn c (Icc 0 δ)) (hc' : ContinuousOn c' (Icc 0 δ)) (h0 : c 0 = p)
    (h0' : c' 0 = p) (hne : ∀ s ∈ Ioc 0 δ, c s ≠ p) (hne' : ∀ s ∈ Ioc 0 δ, c' s ≠ p) :
    IsQuantumBracelet.endPairExponent o p c' c = -IsQuantumBracelet.endPairExponent o p c c' := by
  classical
  rw [IsQuantumBracelet.endPairExponent, IsQuantumBracelet.endPairExponent]
  by_cases h : IsQuantumBracelet.IsClockwiseAt o p c c'
  · rw [if_neg (not_isClockwiseAt_symm o hδ hc hc' h0 h0' hne hne' h), if_pos h, if_pos h, neg_neg]
  · by_cases h' : IsQuantumBracelet.IsClockwiseAt o p c' c
    · rw [if_pos h', if_neg h, if_pos h']
    · rw [if_neg h', if_neg h, if_neg h, if_neg h', neg_zero]

/-- The exponent of the two ends of a curve with two different ends is `0`. -/
theorem selfExponent_eq_zero_of_ne {γ : ℝ → S} (η : ℝ → ℝ) (h : γ 1 ≠ γ 0) :
    IsQuantumBracelet.selfExponent o P γ η = 0 := by
  rw [IsQuantumBracelet.selfExponent, if_neg fun h' => h h'.2]

/-- The exponent of the two ends of a curve that does not start at a marked point, such as a
loop, is `0`. -/
theorem selfExponent_eq_zero_of_notMem {γ : ℝ → S} (η : ℝ → ℝ) (h : γ 0 ∉ P) :
    IsQuantumBracelet.selfExponent o P γ η = 0 := by
  rw [IsQuantumBracelet.selfExponent, if_neg fun h' => h h'.1]

/-- The exponent of the ends of a curve against the ends of another is `0` when the two curves
have no common marked point. -/
theorem crossExponent_eq_zero {γ γ' : ℝ → S}
    (h : γ '' Icc 0 1 ∩ γ' '' Icc 0 1 ∩ P = ∅) : IsQuantumBracelet.crossExponent o P γ γ' = 0 := by
  have hmem : ∀ (δ : ℝ → S) (b : Bool), IsQuantumBracelet.endGerm δ b 0 ∈ δ '' Icc 0 1 := by
    intro δ b
    cases b
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, (endGerm_false δ 0).symm⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [endGerm_true, sub_zero]⟩
  rw [IsQuantumBracelet.crossExponent]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun b' _ => if_neg ?_
  rintro ⟨hP, e⟩
  have : IsQuantumBracelet.endGerm γ b 0 ∈ γ '' Icc 0 1 ∩ γ' '' Icc 0 1 ∩ P :=
    ⟨⟨hmem γ b, e ▸ hmem γ' b'⟩, hP⟩
  rw [h] at this
  exact this

/-- **One pair of common ends.**  If two curves have exactly one pair of ends at a common
point, and this point is marked, then the exponent of the ends of the first curve against the
ends of the second is the exponent of this pair of ends. -/
theorem crossExponent_eq_of_unique {γ γ' : ℝ → S} {e e' : Bool}
    (hP : IsQuantumBracelet.endGerm γ e 0 ∈ P)
    (he : IsQuantumBracelet.endGerm γ e 0 = IsQuantumBracelet.endGerm γ' e' 0)
    (huniq : ∀ b b', IsQuantumBracelet.endGerm γ b 0 = IsQuantumBracelet.endGerm γ' b' 0 →
      b = e ∧ b' = e') :
    IsQuantumBracelet.crossExponent o P γ γ' =
      IsQuantumBracelet.endPairExponent o (IsQuantumBracelet.endGerm γ e 0)
        (IsQuantumBracelet.endGerm γ e) (IsQuantumBracelet.endGerm γ' e') := by
  classical
  rw [IsQuantumBracelet.crossExponent, Finset.sum_eq_single e, Finset.sum_eq_single e',
    if_pos ⟨hP, he⟩]
  · intro b' _ hb'
    exact if_neg fun h => hb' (huniq e b' h.2).2
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    exact Finset.sum_eq_zero fun b' _ => if_neg fun h => hb (huniq b b' h.2).1
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The exponent of Muller of a product of curves vanishes when no curve returns to its marked
point and no two of the curves have a common marked end. -/
theorem exponent_eq_zero {k : ℕ} (a : Fin k → ℤ) {γ : Fin k → ℝ → S} (η : Fin k → ℝ → ℝ)
    (hs : ∀ i, IsQuantumBracelet.selfExponent o P (γ i) (η i) = 0)
    (hc : ∀ i j, i ≠ j → IsQuantumBracelet.crossExponent o P (γ i) (γ j) = 0) :
    IsQuantumBracelet.exponent o P a γ η = 0 := by
  rw [IsQuantumBracelet.exponent]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hs i, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [hc i j (Finset.mem_Ioi.1 hj).ne, mul_zero]

/-- The exponent of Muller of a single curve is its weight times the exponent of its two
ends. -/
theorem exponent_one (a : Fin 1 → ℤ) (γ : Fin 1 → ℝ → S) (η : Fin 1 → ℝ → ℝ) :
    IsQuantumBracelet.exponent o P a γ η =
      a 0 * IsQuantumBracelet.selfExponent o P (γ 0) (η 0) := by
  simp [IsQuantumBracelet.exponent]

/-- The exponent of Muller of two curves: their weights times the exponents of their own ends,
and the product of the weights times the exponent of the ends of the first, which is the upper
curve, against the ends of the second. -/
theorem exponent_two (a : Fin 2 → ℤ) (γ : Fin 2 → ℝ → S) (η : Fin 2 → ℝ → ℝ) :
    IsQuantumBracelet.exponent o P a γ η = a 0 * IsQuantumBracelet.selfExponent o P (γ 0) (η 0) +
      a 0 * a 1 * IsQuantumBracelet.crossExponent o P (γ 0) (γ 1) +
      a 1 * IsQuantumBracelet.selfExponent o P (γ 1) (η 1) := by
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [IsQuantumBracelet.exponent, Fin.sum_univ_two, h0, h1, Finset.sum_singleton, Finset.sum_empty,
    add_zero]

/-- A real example: the exponent of Muller of the teardrop with weight `2` and with its end the
higher is `-2`, and with its start the higher it is `2`. -/
theorem exponent_teardrop :
    IsQuantumBracelet.exponent HalfPlaneBand.halfPlaneOrientation marks (fun _ : Fin 1 => 2)
        (fun _ => arch teardropCoord) (fun _ t => t) = -2 ∧
      IsQuantumBracelet.exponent HalfPlaneBand.halfPlaneOrientation marks (fun _ : Fin 1 => 2)
        (fun _ => arch teardropCoord) (fun _ t => -t) = 2 := by
  rw [exponent_one, exponent_one, selfExponent_teardrop (by norm_num),
    selfExponent_teardrop_of_lt (by norm_num)]
  norm_num

end Ends

/-! ### Products of bracelet factors, with their exponents -/

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R] (q : Rˣ)

open MullerSkein

/-- **The products of bracelet factors, without their exponents**, are the products in the sense
of `Skein.MullerSkein.IsBraceletProduct`: the products, over the curves `C` of the collection
taken once each in some order, of the elements `T_a(⟨C⟩)` for the loops and `⟨C⟩ ^ a` for the
arcs, with `⟨C⟩` the class of a lift of `C`. -/
theorem exists_isProduct_iff (μ : Set S →₀ ℕ) (y : MullerSkein o P R q) :
    (∃ n, IsQuantumBracelet.IsProduct o P R q μ n y) ↔ IsBraceletProduct o P R q μ y := by
  classical
  constructor
  · rintro ⟨d, k, C, γ, η, r, T, hl, hT, -, rfl⟩
    have hinj : Function.Injective C :=
      List.nodup_ofFn.1 (hl.nodup_iff.2 (Finset.nodup_toList _))
    obtain ⟨T', hT'⟩ : ∃ T' : Set S → MarkedTangle I P, ∀ i, T' (C i) = T i := by
      refine ⟨fun D => if h : ∃ i, C i = D then T h.choose else StatedTangle.empty I P Unit,
        fun i => ?_⟩
      have h : ∃ j, C j = C i := ⟨i, rfl⟩
      simp only [dif_pos h]
      rw [hinj h.choose_spec]
    refine ⟨List.ofFn C, T', hl, ?_, ?_⟩
    · intro D hD
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' C D).1 hD
      rw [hT' i]
      exact isCurveLift_iff_exists_isBandOver.2 ⟨γ i, η i, r i, (hT i).1, (hT i).2⟩
    · rw [List.map_ofFn]
      congr 2
      funext i
      simp only [Function.comp_apply]
      rw [hT' i]
  · rintro ⟨l, T, hl, hT, rfl⟩
    choose γ η r h using fun i : Fin l.length =>
      isCurveLift_iff_exists_isBandOver.1 (hT (l.get i) (List.get_mem l i))
    refine ⟨_, l.length, l.get, γ, η, r, fun i => T (l.get i), ?_, fun i => h i, rfl, ?_⟩
    · rw [List.ofFn_get]
      exact hl
    · conv_lhs => rw [← List.ofFn_get l]
      rw [List.map_ofFn]
      rfl

/-- **The empty collection** of curves has exactly one product of bracelet factors, the unit,
and its exponent is `0`. -/
theorem isProduct_zero_iff (n : ℤ) (y : MullerSkein o P R q) :
    IsQuantumBracelet.IsProduct o P R q 0 n y ↔ n = 0 ∧ y = 1 := by
  constructor
  · rintro ⟨k, C, γ, η, r, T, hl, -, rfl, rfl⟩
    rw [Finsupp.support_zero, Finset.toList_empty, List.perm_nil, List.ofFn_eq_nil_iff] at hl
    subst hl
    simp [IsQuantumBracelet.exponent]
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, by simp, fun i => i.elim0, by simp [IsQuantumBracelet.exponent],
      by simp⟩

/-- **A single curve** `C` with weight `k ≥ 1`: its products of bracelet factors are the
elements `T_k(⟨C⟩)`, if `C` is a loop, and `⟨C⟩ ^ k`, if `C` is an arc, for the vertical bands
over the parametrisations of `C`, and the exponent of such a product is `k` times the exponent
of the two ends of the band. -/
theorem isProduct_single_iff {C : Set S} {k : ℕ} (hk : k ≠ 0) (n : ℤ) (y : MullerSkein o P R q) :
    IsQuantumBracelet.IsProduct o P R q (Finsupp.single C k) n y ↔
      ∃ (γ : ℝ → S) (η : ℝ → ℝ) (r : ℝ) (T : MarkedTangle I P),
        γ '' Icc 0 1 = C ∧ IsQuantumBracelet.IsBandOver T γ η r ∧
        n = k * IsQuantumBracelet.selfExponent o P γ η ∧
        y = if C ∩ P = ∅ then Polynomial.aeval (mk o P R q T) (Polynomial.Chebyshev.C R k)
          else mk o P R q T ^ k := by
  classical
  have hs : (Finsupp.single C k).support.toList = [C] := by
    rw [Finsupp.support_single _ hk, Finset.toList_singleton]
  constructor
  · rintro ⟨j, D, γ, η, r, T, hl, hT, rfl, rfl⟩
    rw [hs, List.perm_singleton] at hl
    have hj : j = 1 := by simpa using congrArg List.length hl
    subst hj
    have hD : D 0 = C := by simpa using hl
    refine ⟨γ 0, η 0, r 0, T 0, hD ▸ (hT 0).1, (hT 0).2, ?_, ?_⟩
    · rw [exponent_one, hD, Finsupp.single_eq_same]
    · simp [hD]
  · rintro ⟨γ, η, r, T, hC, hT, rfl, rfl⟩
    refine ⟨1, fun _ => C, fun _ => γ, fun _ => η, fun _ => r, fun _ => T, ?_,
      fun _ => ⟨hC, hT⟩, ?_, ?_⟩
    · rw [hs]
      simp
    · rw [exponent_one, Finsupp.single_eq_same]
    · simp

/-- **Two curves** `C ≠ C'` with the weights `a, b ≥ 1`: their products of bracelet factors are
the products `Brac_a(C) Brac_b(C')` and `Brac_b(C') Brac_a(C)`, for the vertical bands over the
parametrisations of the two curves, and the exponent of such a product is the sum of the
weights times the exponents of the two ends of each band, and of `a b` times the exponent of
the ends of the first factor, which is the upper one, against the ends of the second. -/
theorem isProduct_pair_iff {C C' : Set S} (hne : C ≠ C') {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (n : ℤ) (y : MullerSkein o P R q) :
    IsQuantumBracelet.IsProduct o P R q (Finsupp.single C a + Finsupp.single C' b) n y ↔
      ∃ (γ γ' : ℝ → S) (η η' : ℝ → ℝ) (r r' : ℝ) (T T' : MarkedTangle I P),
        γ '' Icc 0 1 = C ∧ IsQuantumBracelet.IsBandOver T γ η r ∧ γ' '' Icc 0 1 = C' ∧
        IsQuantumBracelet.IsBandOver T' γ' η' r' ∧
        ((n = a * IsQuantumBracelet.selfExponent o P γ η +
              a * b * IsQuantumBracelet.crossExponent o P γ γ' +
              b * IsQuantumBracelet.selfExponent o P γ' η' ∧
            y = (if C ∩ P = ∅ then
                  Polynomial.aeval (mk o P R q T) (Polynomial.Chebyshev.C R a)
                else mk o P R q T ^ a) *
              (if C' ∩ P = ∅ then
                  Polynomial.aeval (mk o P R q T') (Polynomial.Chebyshev.C R b)
                else mk o P R q T' ^ b)) ∨
          (n = b * IsQuantumBracelet.selfExponent o P γ' η' +
              b * a * IsQuantumBracelet.crossExponent o P γ' γ +
              a * IsQuantumBracelet.selfExponent o P γ η ∧
            y = (if C' ∩ P = ∅ then
                  Polynomial.aeval (mk o P R q T') (Polynomial.Chebyshev.C R b)
                else mk o P R q T' ^ b) *
              (if C ∩ P = ∅ then
                  Polynomial.aeval (mk o P R q T) (Polynomial.Chebyshev.C R a)
                else mk o P R q T ^ a))) := by
  classical
  have hμC : (Finsupp.single C a + Finsupp.single C' b : Set S →₀ ℕ) C = a := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero]
  have hμC' : (Finsupp.single C a + Finsupp.single C' b : Set S →₀ ℕ) C' = b := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, zero_add]
  have hsupp : ∀ D, D ∈ (Finsupp.single C a + Finsupp.single C' b : Set S →₀ ℕ).support ↔
      D = C ∨ D = C' := by
    intro D
    rw [Finsupp.mem_support_iff, Finsupp.add_apply]
    constructor
    · intro h
      by_contra hD
      rw [not_or] at hD
      rw [Finsupp.single_eq_of_ne hD.1, Finsupp.single_eq_of_ne hD.2] at h
      exact h rfl
    · rintro (rfl | rfl)
      · rw [← Finsupp.add_apply, hμC]
        exact ha
      · rw [← Finsupp.add_apply, hμC']
        exact hb
  have hs : (Finsupp.single C a + Finsupp.single C' b : Set S →₀ ℕ).support = {C, C'} := by
    ext D
    rw [hsupp, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨j, D, γ, η, r, T, hl, hT, rfl, rfl⟩
    have hj : j = 2 := by
      have := hl.length_eq
      rwa [List.length_ofFn, Finset.length_toList, hs, Finset.card_pair hne] at this
    subst hj
    have hmem : ∀ i, D i = C ∨ D i = C' := fun i => by
      rw [← hsupp, ← Finset.mem_toList, ← hl.mem_iff]
      exact (List.mem_ofFn' D (D i)).2 ⟨i, rfl⟩
    have hinj : Function.Injective D :=
      List.nodup_ofFn.1 (hl.nodup_iff.2 (Finset.nodup_toList _))
    have h01 : D 0 ≠ D 1 := fun e => absurd (hinj e) (by decide)
    have hprod : ∀ f : Fin 2 → MullerSkein o P R q, (List.ofFn f).prod = f 0 * f 1 := by
      intro f
      simp [List.ofFn_succ]
    rw [exponent_two, hprod]
    rcases hmem 0 with h0 | h0 <;> rcases hmem 1 with h1 | h1
    · exact absurd (h0.trans h1.symm) h01
    · refine ⟨γ 0, γ 1, η 0, η 1, r 0, r 1, T 0, T 1, h0 ▸ (hT 0).1, (hT 0).2,
        h1 ▸ (hT 1).1, (hT 1).2, Or.inl ⟨?_, ?_⟩⟩
      · rw [h0, h1, hμC, hμC']
      · simp only [h0, h1, hμC, hμC']
    · refine ⟨γ 1, γ 0, η 1, η 0, r 1, r 0, T 1, T 0, h1 ▸ (hT 1).1, (hT 1).2,
        h0 ▸ (hT 0).1, (hT 0).2, Or.inr ⟨?_, ?_⟩⟩
      · rw [h0, h1, hμC, hμC']
      · simp only [h0, h1, hμC, hμC']
    · exact absurd (h0.trans h1.symm) h01
  · rintro ⟨γ, γ', η, η', r, r', T, T', hC, hT, hC', hT', h⟩
    have hperm : ∀ l : List (Set S), l.Nodup → (∀ D, D ∈ l ↔ D = C ∨ D = C') →
        l.Perm (Finsupp.single C a + Finsupp.single C' b : Set S →₀ ℕ).support.toList :=
      fun l hnd hmem => (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).2 fun D => by
        rw [hmem, Finset.mem_toList, hsupp]
    have hprod : ∀ f : Fin 2 → MullerSkein o P R q, (List.ofFn f).prod = f 0 * f 1 := by
      intro f
      simp [List.ofFn_succ]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨2, ![C, C'], ![γ, γ'], ![η, η'], ![r, r'], ![T, T'], ?_, ?_, ?_, ?_⟩
      · refine hperm _ ?_ ?_
        · simp [List.ofFn_succ, hne]
        · simp [List.ofFn_succ]
      · intro i
        fin_cases i
        · exact ⟨hC, hT⟩
        · exact ⟨hC', hT'⟩
      · rw [exponent_two]
        simp [hμC, hμC']
      · rw [hprod]
        simp [hμC, hμC']
    · refine ⟨2, ![C', C], ![γ', γ], ![η', η], ![r', r], ![T', T], ?_, ?_, ?_, ?_⟩
      · refine hperm _ ?_ ?_
        · simp [List.ofFn_succ, hne.symm]
        · simp [List.ofFn_succ, or_comm]
      · intro i
        fin_cases i
        · exact ⟨hC', hT'⟩
        · exact ⟨hC, hT⟩
      · rw [exponent_two]
        simp [hμC, hμC']
      · rw [hprod]
        simp [hμC, hμC']

/-- **The exponent vanishes for loops**: a product of bracelet factors of a collection of curves
without marked points has the exponent `0`. -/
theorem exponent_eq_zero_of_isProduct_of_loops {μ : Set S →₀ ℕ}
    (hμ : ∀ C ∈ μ.support, C ∩ P = ∅) {n : ℤ} {y : MullerSkein o P R q}
    (h : IsQuantumBracelet.IsProduct o P R q μ n y) : n = 0 := by
  obtain ⟨k, C, γ, η, r, T, hl, hT, rfl, -⟩ := h
  have hC : ∀ i, C i ∩ P = ∅ := fun i =>
    hμ _ (Finset.mem_toList.1 (hl.mem_iff.1 ((List.mem_ofFn' C (C i)).2 ⟨i, rfl⟩)))
  refine exponent_eq_zero o P _ η (fun i => selfExponent_eq_zero_of_notMem o P _ fun h0 => ?_)
    fun i j _ => crossExponent_eq_zero o P ?_
  · have : γ i 0 ∈ C i ∩ P := ⟨(hT i).1 ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, h0⟩
    rw [hC i] at this
    exact this
  · rw [(hT i).1, (hT j).1]
    exact eq_empty_of_subset_empty (hC i ▸ fun x hx => ⟨hx.1.1, hx.2⟩)

/-- **The exponent vanishes when no two ends meet**: let the marked points lie on the boundary of
the surface.  A product of bracelet factors of a collection of curves, in which every curve
through a marked point passes through two different marked points and no marked point lies on
two curves, has the exponent `0`. -/
theorem exponent_eq_zero_of_isProduct (hPb : P ⊆ I.boundary S) {μ : Set S →₀ ℕ}
    (harc : ∀ C ∈ μ.support, C ∩ P = ∅ ∨ ∃ a ∈ C ∩ P, ∃ b ∈ C ∩ P, a ≠ b)
    (hd : ∀ C ∈ μ.support, ∀ C' ∈ μ.support, C ≠ C' → C ∩ C' ∩ P = ∅) {n : ℤ}
    {y : MullerSkein o P R q} (h : IsQuantumBracelet.IsProduct o P R q μ n y) : n = 0 := by
  obtain ⟨k, C, γ, η, r, T, hl, hT, rfl, -⟩ := h
  have hmem : ∀ i, C i ∈ μ.support := fun i =>
    Finset.mem_toList.1 (hl.mem_iff.1 ((List.mem_ofFn' C (C i)).2 ⟨i, rfl⟩))
  have hinj : Function.Injective C :=
    List.nodup_ofFn.1 (hl.nodup_iff.2 (Finset.nodup_toList _))
  refine exponent_eq_zero o P _ η (fun i => ?_) fun i j hij => crossExponent_eq_zero o P ?_
  · rw [IsQuantumBracelet.selfExponent, if_neg]
    rintro ⟨h0, h1⟩
    have hend : ∀ x ∈ C i ∩ P, x = γ i 0 := by
      rintro x ⟨hxC, hxP⟩
      rw [← (hT i).1] at hxC
      obtain ⟨t, ht, rfl⟩ := hxC
      rcases eq_zero_or_eq_one_of_isBandOver hPb (hT i).2 ht hxP with rfl | rfl
      · rfl
      · exact h1
    rcases harc _ (hmem i) with hC | ⟨a, ha, b, hb, hab⟩
    · have : γ i 0 ∈ C i ∩ P := ⟨(hT i).1 ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, h0⟩
      rw [hC] at this
      exact this
    · exact hab ((hend a ha).trans (hend b hb).symm)
  · rw [(hT i).1, (hT j).1]
    exact hd _ (hmem i) _ (hmem j) fun e => hij (hinj e)

end Product

/-! ### The ends of a band -/

section BandEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

open MullerSkein

/-- The two ends of an arc between two different marked points: if the end locus lies on the
boundary and the curve of a vertical band passes through two different points `a` and `b` of
the end locus, then it runs from `a` to `b` or from `b` to `a`. -/
theorem ends_of_isBandOver (hXb : X ⊆ I.boundary S) {T : StatedTangle I X L} {γ : ℝ → S}
    {η : ℝ → ℝ} {r : ℝ} (h : IsQuantumBracelet.IsBandOver T γ η r) {a b : S}
    (ha : a ∈ γ '' Icc 0 1 ∩ X) (hb : b ∈ γ '' Icc 0 1 ∩ X) (hab : a ≠ b) :
    (γ 0 = a ∧ γ 1 = b) ∨ (γ 0 = b ∧ γ 1 = a) := by
  obtain ⟨⟨t, ht, rfl⟩, haX⟩ := ha
  obtain ⟨⟨t', ht', rfl⟩, hbX⟩ := hb
  rcases eq_zero_or_eq_one_of_isBandOver hXb h ht haX with rfl | rfl <;>
    rcases eq_zero_or_eq_one_of_isBandOver hXb h ht' hbX with rfl | rfl
  · exact absurd rfl hab
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hab

/-- The curve of a vertical band, run from one of its two ends, stays on the curve and leaves
the end locus at once, when the end locus lies on the boundary. -/
theorem endGerm_mem_of_isBandOver (hXb : X ⊆ I.boundary S) {T : StatedTangle I X L} {γ : ℝ → S}
    {η : ℝ → ℝ} {r : ℝ} (h : IsQuantumBracelet.IsBandOver T γ η r) (e : Bool) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    IsQuantumBracelet.endGerm γ e s ∈ γ '' Icc 0 1 ∧ IsQuantumBracelet.endGerm γ e s ∉ X := by
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ γ '' Icc 0 1 ∧ γ t ∉ X := fun t ht =>
    ⟨⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, fun hX => by
      rcases eq_zero_or_eq_one_of_isBandOver hXb h ⟨ht.1.le, ht.2.le⟩ hX with rfl | rfl
      · exact lt_irrefl _ ht.1
      · exact lt_irrefl _ ht.2⟩
  cases e
  · rw [endGerm_false]
    exact key s hs
  · rw [endGerm_true]
    exact key (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- A curve that is continuous on `[0, 1]` is continuous on `[0, 1]` when run from either of
its ends. -/
theorem continuousOn_endGerm {γ : ℝ → S} (hγ : ContinuousOn γ (Icc 0 1)) (e : Bool) :
    ContinuousOn (IsQuantumBracelet.endGerm γ e) (Icc 0 1) := by
  cases e
  · exact hγ.congr fun s _ => endGerm_false γ s
  · refine (hγ.comp (f := fun s : ℝ => 1 - s) (by fun_prop) fun s hs => ?_).congr
      fun s _ => endGerm_true γ s
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

end BandEnds

/-! ### Two arcs that end at one marked point -/

section TwoArcs

open HalfPlaneBand HalfPlaneCrossing MullerSkein MullerBraceletSanity

/-- The near arc and the far arc, as sets, in the two ways of writing them. -/
theorem nearCurve_eq_nearSet : nearCurve = nearSet ∧ farCurve = farSet :=
  ⟨rfl, rfl⟩

/-- **The ends of the near arc and of the far arc at their common marked point.**  Let `γ` be
the curve of a vertical band over the near arc and `γ'` the curve of a vertical band over the
far arc of the half-plane with the three marked points.  The two curves have one common marked
end, the point `(0, 9)`, where the near arc lies clockwise of the far arc.  So the exponent of
the ends of `γ` against the ends of `γ'` is `-1`, and the exponent of the ends of `γ'` against
the ends of `γ` is `1`; the exponents of the two ends of each of the curves are `0`. -/
theorem exponent_nearCurve_farCurve {T T' : MarkedTangle (𝓡∂ 2) MullerSanity.threeMarks}
    {γ γ' : ℝ → EuclideanHalfSpace 2} {η η' : ℝ → ℝ} {r r' : ℝ} (hγ : γ '' Icc 0 1 = nearCurve)
    (hT : IsQuantumBracelet.IsBandOver T γ η r) (hγ' : γ' '' Icc 0 1 = farCurve)
    (hT' : IsQuantumBracelet.IsBandOver T' γ' η' r') :
    IsQuantumBracelet.crossExponent HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks
        γ γ' = -1 ∧
      IsQuantumBracelet.crossExponent HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks
        γ' γ = 1 ∧
      IsQuantumBracelet.selfExponent HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks
        γ η = 0 ∧
      IsQuantumBracelet.selfExponent HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks
        γ' η' = 0 := by
  classical
  have hb := threeMarks_subset_boundary
  have h9 : pt 0 9 ∈ MullerSanity.threeMarks := pt_mem_threeMarks.2.1
  have hne8 : pt 0 (-8) ≠ pt 0 9 := fun e => by
    rw [pt_eq_iff] at e
    norm_num at e
  have hne10 : pt 0 (-10) ≠ pt 0 9 := fun e => by
    rw [pt_eq_iff] at e
    norm_num at e
  have hne810 : pt 0 (-8) ≠ pt 0 (-10) := fun e => by
    rw [pt_eq_iff] at e
    norm_num at e
  -- the ends of the two curves
  have hends : ∃ e : Bool, IsQuantumBracelet.endGerm γ e 0 = pt 0 9 ∧
      IsQuantumBracelet.endGerm γ (!e) 0 = pt 0 (-8) := by
    rcases ends_of_isBandOver hb hT (a := pt 0 (-8)) (b := pt 0 9)
      ⟨hγ ▸ pt_neg_eight_mem_nearCurve, pt_mem_threeMarks.1⟩ ⟨hγ ▸ pt_nine_mem_nearCurve, h9⟩
      hne8 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨true, by simp [IsQuantumBracelet.endGerm, h1],
        by simp [IsQuantumBracelet.endGerm, h0]⟩
    · exact ⟨false, by simp [IsQuantumBracelet.endGerm, h0],
        by simp [IsQuantumBracelet.endGerm, h1]⟩
  have hends' : ∃ e : Bool, IsQuantumBracelet.endGerm γ' e 0 = pt 0 9 ∧
      IsQuantumBracelet.endGerm γ' (!e) 0 = pt 0 (-10) := by
    rcases ends_of_isBandOver hb hT' (a := pt 0 (-10)) (b := pt 0 9)
      ⟨hγ' ▸ pt_neg_ten_mem_farCurve, pt_mem_threeMarks.2.2.1⟩ ⟨hγ' ▸ pt_nine_mem_farCurve, h9⟩
      hne10 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨true, by simp [IsQuantumBracelet.endGerm, h1],
        by simp [IsQuantumBracelet.endGerm, h0]⟩
    · exact ⟨false, by simp [IsQuantumBracelet.endGerm, h0],
        by simp [IsQuantumBracelet.endGerm, h1]⟩
  obtain ⟨e, he9, he8⟩ := hends
  obtain ⟨e', he9', he10'⟩ := hends'
  have hnot : ∀ b e : Bool, b ≠ e → b = !e := by decide
  have huniq : ∀ b b', IsQuantumBracelet.endGerm γ b 0 = IsQuantumBracelet.endGerm γ' b' 0 →
      b = e ∧ b' = e' := by
    intro b b' h
    by_cases hbe : b = e
    · refine ⟨hbe, ?_⟩
      by_contra hbe'
      rw [hbe, he9, hnot b' e' hbe', he10'] at h
      exact hne10 h.symm
    · rw [hnot b e hbe, he8] at h
      by_cases hbe' : b' = e'
      · rw [hbe', he9'] at h
        exact absurd h hne8
      · rw [hnot b' e' hbe', he10'] at h
        exact absurd h hne810
  -- the two germs at `(0, 9)`
  have hmem : ∀ s ∈ Ioo (0 : ℝ) 1, IsQuantumBracelet.endGerm γ e s ∈ nearSet ∧
      IsQuantumBracelet.endGerm γ e s ≠ pt 0 9 := fun s hs =>
    ⟨hγ.subset (endGerm_mem_of_isBandOver hb hT e hs).1, fun h =>
      (endGerm_mem_of_isBandOver hb hT e hs).2 (h ▸ h9)⟩
  have hmem' : ∀ s ∈ Ioo (0 : ℝ) 1, IsQuantumBracelet.endGerm γ' e' s ∈ farSet ∧
      IsQuantumBracelet.endGerm γ' e' s ≠ pt 0 9 := fun s hs =>
    ⟨hγ'.subset (endGerm_mem_of_isBandOver hb hT' e' hs).1, fun h =>
      (endGerm_mem_of_isBandOver hb hT' e' hs).2 (h ▸ h9)⟩
  have h0X : γ 0 ∈ MullerSanity.threeMarks ∨ γ 1 ∈ MullerSanity.threeMarks := by
    cases e
    · exact Or.inl (by rw [← endGerm_false γ 0, he9]; exact h9)
    · exact Or.inr (by rw [← sub_zero (1 : ℝ), ← endGerm_true γ 0, he9]; exact h9)
  have h0X' : γ' 0 ∈ MullerSanity.threeMarks ∨ γ' 1 ∈ MullerSanity.threeMarks := by
    cases e'
    · exact Or.inl (by rw [← endGerm_false γ' 0, he9']; exact h9)
    · exact Or.inr (by rw [← sub_zero (1 : ℝ), ← endGerm_true γ' 0, he9']; exact h9)
  have hcont := continuousOn_endGerm (mem_and_continuousOn_of_isBandOver hT h0X hb).2.2 e
  have hcont' := continuousOn_endGerm (mem_and_continuousOn_of_isBandOver hT' h0X' hb).2.2 e'
  have hcw : IsQuantumBracelet.IsClockwiseAt HalfPlaneBand.halfPlaneOrientation (pt 0 9)
      (IsQuantumBracelet.endGerm γ e) (IsQuantumBracelet.endGerm γ' e') :=
    (isClockwiseAt_halfPlane_iff _ _ _).2 (clockwise_near_far (fun s hs => (hmem s hs).1) hmem')
  have hncw : ¬ IsQuantumBracelet.IsClockwiseAt HalfPlaneBand.halfPlaneOrientation (pt 0 9)
      (IsQuantumBracelet.endGerm γ' e') (IsQuantumBracelet.endGerm γ e) := fun h =>
    not_clockwise_far_near hcont hcont' he9 he9' hmem hmem'
      ((isClockwiseAt_halfPlane_iff _ _ _).1 h)
  have h01 : γ 1 ≠ γ 0 := by
    intro h
    have h2 : IsQuantumBracelet.endGerm γ true 0 = IsQuantumBracelet.endGerm γ false 0 := by
      rw [endGerm_true, endGerm_false, sub_zero, h]
    cases e
    · rw [he9] at h2
      exact hne8 (he8.symm.trans h2)
    · rw [he9] at h2
      exact hne8 (he8.symm.trans h2.symm)
  have h01' : γ' 1 ≠ γ' 0 := by
    intro h
    have h2 : IsQuantumBracelet.endGerm γ' true 0 = IsQuantumBracelet.endGerm γ' false 0 := by
      rw [endGerm_true, endGerm_false, sub_zero, h]
    cases e'
    · rw [he9'] at h2
      exact hne10 (he10'.symm.trans h2)
    · rw [he9'] at h2
      exact hne10 (he10'.symm.trans h2.symm)
  refine ⟨?_, ?_, selfExponent_eq_zero_of_ne _ _ η h01, selfExponent_eq_zero_of_ne _ _ η' h01'⟩
  · rw [crossExponent_eq_of_unique _ _ (he9 ▸ h9) (he9.trans he9'.symm) huniq, he9,
      IsQuantumBracelet.endPairExponent, if_pos hcw]
  · rw [crossExponent_eq_of_unique _ _ (he9' ▸ h9) (he9'.trans he9.symm)
      fun b' b h => (huniq b b' h.symm).symm, he9', IsQuantumBracelet.endPairExponent,
      if_neg hncw, if_pos hcw]

/-- A real example: the tangle `Skein.HalfPlaneCrossing.nearArc` is the vertical band over the
near arc, run from `(0, -8)` to `(0, 9)`. -/
theorem isBandOver_nearArc :
    IsQuantumBracelet.IsBandOver (nearArc pt_mem_threeMarks) nearParam
      (fun t => smoothAbs (param (-8) 9 t)) (1 / 4) :=
  isBandOver_arcTangle (by norm_num) _
    (fun _ ht _ ht' e => Or.inl (injOn_curve_graph (by norm_num) ht ht' e)) () ()

/-- A real example: the tangle `Skein.HalfPlaneCrossing.farArc` is the vertical band over the
far arc, run from `(0, -10)` to `(0, 9)`. -/
theorem isBandOver_farArc :
    IsQuantumBracelet.IsBandOver (farArc pt_mem_threeMarks) farParam
      (fun t => -smoothAbs (param (-10) 9 t)) (1 / 4) :=
  isBandOver_arcTangle (by norm_num) _
    (fun _ ht _ ht' e => Or.inl (injOn_curve_graph (by norm_num) ht ht' e)) () ()

/-- All the vertical bands over the near arc have the class of the tangle `nearArc`, and all the
vertical bands over the far arc have the class of the tangle `farArc`: the two arcs join
different marked points. -/
theorem mk_eq_of_isBandOver_nearCurve (R : Type*) [CommRing R] (q : Rˣ)
    {T : MarkedTangle (𝓡∂ 2) MullerSanity.threeMarks} {γ : ℝ → EuclideanHalfSpace 2}
    {η : ℝ → ℝ} {r : ℝ} (hT : IsQuantumBracelet.IsBandOver T γ η r) :
    (γ '' Icc 0 1 = nearCurve →
        mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q T =
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
            (nearArc pt_mem_threeMarks)) ∧
      (γ '' Icc 0 1 = farCurve →
        mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q T =
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
            (farArc pt_mem_threeMarks)) := by
  have hne8 : connectedComponentIn MullerSanity.threeMarks (pt 0 (-8)) ≠
      connectedComponentIn MullerSanity.threeMarks (pt 0 9) := fun e => by
    have := eq_of_connectedComponentIn_pt_eq countable_threeMarks pt_mem_threeMarks.2.1 e
    norm_num at this
  have hne10 : connectedComponentIn MullerSanity.threeMarks (pt 0 (-10)) ≠
      connectedComponentIn MullerSanity.threeMarks (pt 0 9) := fun e => by
    have := eq_of_connectedComponentIn_pt_eq countable_threeMarks pt_mem_threeMarks.2.1 e
    norm_num at this
  exact ⟨fun hγ => mk_eq_of_isCurveLift_arc _ _ R q threeMarks_subset_boundary
      (isCurveLift_iff_exists_isBandOver.2 ⟨γ, η, r, hγ, hT⟩) isCurveLift_nearArc
      ⟨pt_neg_eight_mem_nearCurve, pt_mem_threeMarks.1⟩
      ⟨pt_nine_mem_nearCurve, pt_mem_threeMarks.2.1⟩ hne8,
    fun hγ => mk_eq_of_isCurveLift_arc _ _ R q threeMarks_subset_boundary
      (isCurveLift_iff_exists_isBandOver.2 ⟨γ, η, r, hγ, hT⟩) isCurveLift_farArc
      ⟨pt_neg_ten_mem_farCurve, pt_mem_threeMarks.2.2.1⟩
      ⟨pt_nine_mem_farCurve, pt_mem_threeMarks.2.1⟩ hne10⟩

/-- **The products of two arcs that end at one marked point, with their exponents.**  In the
half-plane with the three marked points `(0, -10)`, `(0, -8)`, `(0, 9)`, let `a` be the class of
the near arc, from `(0, -8)` to `(0, 9)`, and `b` the class of the far arc, from `(0, -10)` to
`(0, 9)`; they satisfy `a * b = q • (b * a)`.  The collection of the near arc with weight `j`
and the far arc with weight `k` has exactly two products of bracelet factors with their
exponents: `a ^ j * b ^ k` with the exponent `-(j k)`, the near arc being the upper one and
clockwise of the far arc at each of the `j k` pairs of ends, and `b ^ k * a ^ j` with the
exponent `j k`.  The bands chosen over the two arcs do not matter. -/
theorem isProduct_nearCurve_add_farCurve_iff (R : Type*) [CommRing R] (q : Rˣ) {j k : ℕ}
    (hj : j ≠ 0) (hk : k ≠ 0) (n : ℤ)
    (y : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q) :
    IsQuantumBracelet.IsProduct HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
        (Finsupp.single nearCurve j + Finsupp.single farCurve k) n y ↔
      (n = -(j * k : ℤ) ∧ y =
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
            (nearArc pt_mem_threeMarks) ^ j *
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
            (farArc pt_mem_threeMarks) ^ k) ∨
        (n = (j * k : ℤ) ∧ y =
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
            (farArc pt_mem_threeMarks) ^ k *
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
            (nearArc pt_mem_threeMarks) ^ j) := by
  have hn : ¬ nearCurve ∩ MullerSanity.threeMarks = ∅ :=
    nonempty_iff_ne_empty.1 ⟨_, pt_nine_mem_nearCurve, pt_mem_threeMarks.2.1⟩
  have hf : ¬ farCurve ∩ MullerSanity.threeMarks = ∅ :=
    nonempty_iff_ne_empty.1 ⟨_, pt_nine_mem_farCurve, pt_mem_threeMarks.2.1⟩
  rw [isProduct_pair_iff _ _ R q nearCurve_ne_farCurve hj hk]
  simp only [if_neg hn, if_neg hf]
  constructor
  · rintro ⟨γ, γ', η, η', r, r', T, T', hC, hT, hC', hT', h⟩
    obtain ⟨hc, hc', hs, hs'⟩ := exponent_nearCurve_farCurve hC hT hC' hT'
    rw [hc, hc', hs, hs', (mk_eq_of_isBandOver_nearCurve R q hT).1 hC,
      (mk_eq_of_isBandOver_nearCurve R q hT').2 hC'] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨by ring, rfl⟩
    · exact Or.inr ⟨by ring, rfl⟩
  · intro h
    obtain ⟨hc, hc', hs, hs'⟩ :=
      exponent_nearCurve_farCurve (γ := nearParam) (γ' := farParam) rfl isBandOver_nearArc rfl
        isBandOver_farArc
    refine ⟨nearParam, farParam, _, _, _, _, _, _, rfl, isBandOver_nearArc, rfl,
      isBandOver_farArc, ?_⟩
    rw [hc, hc', hs, hs']
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨by ring, rfl⟩
    · exact Or.inr ⟨by ring, rfl⟩

end TwoArcs

/-! ### Quantum bracelets of integer laminations -/

section Lamination

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R] (q : Rˣ)

open MullerSkein

/-- A weighted collection of curves that is no integer lamination has no quantum bracelet. -/
theorem not_isQuantumBracelet_of_not_isIntegerLamination {μ : Set S →₀ ℕ}
    (hμ : ¬ MarkedSurface.IsIntegerLamination P μ) (x : MullerSkein o P R q) :
    ¬ IsQuantumBracelet o P R q μ x := fun h => hμ h.2.1

/-- **A collection of curves has at most one quantum bracelet.**  Nothing is chosen: neither the
order of the curves, nor the bands over them. -/
theorem isQuantumBracelet_unique {μ : Set S →₀ ℕ} {x x' : MullerSkein o P R q}
    (hx : IsQuantumBracelet o P R q μ x) (hx' : IsQuantumBracelet o P R q μ x') : x = x' := by
  obtain ⟨-, -, ⟨n, y, hy⟩, h⟩ := hx
  rw [h n (n / 2) y hy (by omega), hx'.2.2.2 n (n / 2) y hy (by omega)]

/-- **The quantum bracelet is the one normalised product.**  An element `x` is the quantum
bracelet of a collection `μ` exactly when `μ` is an integer lamination and `x` is the only
element `q ^ m • y`, for the products `y` of the bracelet factors of `μ` in all orders and over
all bands, with their exponents `2 m` or `2 m + 1`. -/
theorem isQuantumBracelet_iff_setOf_eq_singleton (μ : Set S →₀ ℕ) (x : MullerSkein o P R q) :
    IsQuantumBracelet o P R q μ x ↔ (Module.finrank ℝ E = 2 ∧ P.Finite ∧ P ⊆ I.boundary S) ∧
      MarkedSurface.IsIntegerLamination P μ ∧
      {z | ∃ (n m : ℤ) (y : MullerSkein o P R q), IsQuantumBracelet.IsProduct o P R q μ n y ∧
        (n = m + m ∨ n = 1 + m + m) ∧ z = ((q ^ m : Rˣ) : R) • y} = {x} := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [Set.eq_singleton_iff_unique_mem]
  constructor
  · rintro ⟨⟨n, y, hy⟩, h⟩
    exact ⟨⟨n, n / 2, y, hy, by omega, h n _ y hy (by omega)⟩,
      fun z ⟨n', m', y', hy', hnm', hz⟩ => hz.trans (h n' m' y' hy' hnm').symm⟩
  · rintro ⟨⟨n, m, y, hy, -, -⟩, h⟩
    exact ⟨⟨n, y, hy⟩, fun n' m' y' hy' hnm' => (h _ ⟨n', m', y', hy', hnm', rfl⟩).symm⟩

/-- **The empty lamination** has exactly one quantum bracelet, the unit. -/
theorem isQuantumBracelet_zero_iff
    (hPS : Module.finrank ℝ E = 2 ∧ P.Finite ∧ P ⊆ I.boundary S)
    (x : MullerSkein o P R q) :
    IsQuantumBracelet o P R q 0 x ↔ x = 1 := by
  constructor
  · rintro ⟨-, -, -, h⟩
    rw [h 0 0 1 ((isProduct_zero_iff o P R q 0 1).2 ⟨rfl, rfl⟩) (Or.inl rfl), zpow_zero,
      Units.val_one, one_smul]
  · rintro rfl
    refine ⟨hPS, LaminationSanity.isIntegerLamination_zero P,
      ⟨0, 1, (isProduct_zero_iff o P R q 0 1).2 ⟨rfl, rfl⟩⟩, fun n m y hy hnm => ?_⟩
    obtain ⟨rfl, rfl⟩ := (isProduct_zero_iff o P R q n y).1 hy
    have hm : m = 0 := by omega
    rw [hm, zpow_zero, Units.val_one, one_smul]

/-- **A quantum bracelet is a power of `q` times a plain product.**  The quantum bracelet of an
integer lamination is a power of `q` times a bracelet in the sense of
`Skein.MullerSkein.IsBracelet`, which is a product of the factors `Brac_a(C)` in some order. -/
theorem exists_isBracelet_of_isQuantumBracelet {μ : Set S →₀ ℕ} {x : MullerSkein o P R q}
    (h : IsQuantumBracelet o P R q μ x) :
    ∃ (m : ℤ) (y : MullerSkein o P R q), IsBracelet o P R q μ y ∧ x = ((q ^ m : Rˣ) : R) • y := by
  obtain ⟨-, hμ, ⟨n, y, hy⟩, h⟩ := h
  exact ⟨n / 2, y, ⟨hμ, (exists_isProduct_iff o P R q μ y).1 ⟨n, hy⟩⟩, h n _ y hy (by omega)⟩

/-- **Without ends at a common marked point the normalisation is trivial.**  If all the products
of bracelet factors of a collection have the exponent `0`, an element is its quantum bracelet
exactly when it is its only bracelet in the sense of `Skein.MullerSkein.IsBracelet`: the plain
product of the factors, the same in every order. -/
theorem isQuantumBracelet_iff_isBracelet_of_exponent_eq_zero
    (hPS : Module.finrank ℝ E = 2 ∧ P.Finite ∧ P ⊆ I.boundary S)
    {μ : Set S →₀ ℕ}
    (h0 : ∀ n y, IsQuantumBracelet.IsProduct o P R q μ n y → n = 0) (x : MullerSkein o P R q) :
    IsQuantumBracelet o P R q μ x ↔
      IsBracelet o P R q μ x ∧ ∀ y, IsBracelet o P R q μ y → x = y := by
  constructor
  · rintro ⟨-, hμ, ⟨n, y, hy⟩, h⟩
    have key : ∀ n y, IsQuantumBracelet.IsProduct o P R q μ n y → x = y := fun n y hy => by
      have hn := h0 n y hy
      subst hn
      rw [h 0 0 y hy (Or.inl rfl), zpow_zero, Units.val_one, one_smul]
    refine ⟨⟨hμ, (exists_isProduct_iff o P R q μ x).1 ⟨n, by rw [key n y hy]; exact hy⟩⟩,
      fun y' hy' => ?_⟩
    obtain ⟨n', hn'⟩ := (exists_isProduct_iff o P R q μ y').2 hy'.2
    exact key n' y' hn'
  · rintro ⟨⟨hμ, hx⟩, huniq⟩
    obtain ⟨n, hn⟩ := (exists_isProduct_iff o P R q μ x).2 hx
    refine ⟨hPS, hμ, ⟨n, x, hn⟩, fun n' m' y' hy' hnm' => ?_⟩
    have h0' := h0 n' y' hy'
    have hm : m' = 0 := by omega
    rw [hm, zpow_zero, Units.val_one, one_smul]
    exact huniq y' ⟨hμ, (exists_isProduct_iff o P R q μ y').1 ⟨n', hy'⟩⟩

/-- The quantum bracelet of a lamination without arcs is its bracelet, the plain product of its
factors: the bracelets of such a lamination are equal. -/
theorem isQuantumBracelet_iff_isBracelet_of_loops
    (hPS : Module.finrank ℝ E = 2 ∧ P.Finite ∧ P ⊆ I.boundary S)
    {μ : Set S →₀ ℕ}
    (hμ : ∀ C ∈ μ.support, C ∩ P = ∅) (x : MullerSkein o P R q) :
    IsQuantumBracelet o P R q μ x ↔ IsBracelet o P R q μ x := by
  rw [isQuantumBracelet_iff_isBracelet_of_exponent_eq_zero o P R q hPS
    (fun _ _ h => exponent_eq_zero_of_isProduct_of_loops o P R q hμ h) x]
  exact ⟨fun h => h.1, fun h => ⟨h, fun y hy =>
    MullerBraceletSanity.isBracelet_unique_of_loops o P R q hμ h hy⟩⟩

/-- The quantum bracelet of a lamination in which no marked point lies on two curves, and whose
arcs join different marked points, is its bracelet, the plain product of its factors, on a
marked surface with its marked points on the boundary: the bracelets of such a lamination are
equal. -/
theorem isQuantumBracelet_iff_isBracelet_of_disjoint [T2Space S] [SecondCountableTopology S]
    (hSP : MarkedSurface.IsMarkedSurface I S P) (hPb : P ⊆ I.boundary S) {μ : Set S →₀ ℕ}
    (harc : ∀ C ∈ μ.support, C ∩ P = ∅ ∨ ∃ a ∈ C ∩ P, ∃ b ∈ C ∩ P, a ≠ b)
    (hd : ∀ C ∈ μ.support, ∀ C' ∈ μ.support, C ≠ C' → C ∩ C' ∩ P = ∅)
    (x : MullerSkein o P R q) : IsQuantumBracelet o P R q μ x ↔ IsBracelet o P R q μ x := by
  rw [isQuantumBracelet_iff_isBracelet_of_exponent_eq_zero o P R q
    ⟨hSP.finrank_eq_two, hSP.finite, hPb⟩
    (fun _ _ h => exponent_eq_zero_of_isProduct o P R q hPb harc hd h) x]
  exact ⟨fun h => h.1, fun h => ⟨h, fun y hy =>
    MullerBraceletSanity.isBracelet_unique_of_disjoint o P R q hSP hPb harc hd h hy⟩⟩

/-- **At `q = 1` no normalisation is needed**: an element of the skein algebra at the parameter
`1` is the quantum bracelet of a collection of curves exactly when it is its only bracelet in
the sense of `Skein.MullerSkein.IsBracelet`, the plain product of the factors in every order. -/
theorem isQuantumBracelet_one_iff
    (hPS : Module.finrank ℝ E = 2 ∧ P.Finite ∧ P ⊆ I.boundary S)
    (μ : Set S →₀ ℕ) (x : MullerSkein o P R 1) :
    IsQuantumBracelet o P R 1 μ x ↔
      IsBracelet o P R 1 μ x ∧ ∀ y, IsBracelet o P R 1 μ y → x = y := by
  constructor
  · rintro ⟨-, hμ, ⟨n, y, hy⟩, h⟩
    have key : ∀ n y, IsQuantumBracelet.IsProduct o P R 1 μ n y → x = y := fun n y hy => by
      rw [h n (n / 2) y hy (by omega), one_zpow, Units.val_one, one_smul]
    refine ⟨⟨hμ, (exists_isProduct_iff o P R 1 μ x).1 ⟨n, by rw [key n y hy]; exact hy⟩⟩,
      fun y' hy' => ?_⟩
    obtain ⟨n', hn'⟩ := (exists_isProduct_iff o P R 1 μ y').2 hy'.2
    exact key n' y' hn'
  · rintro ⟨⟨hμ, hx⟩, huniq⟩
    obtain ⟨n, hn⟩ := (exists_isProduct_iff o P R 1 μ x).2 hx
    refine ⟨hPS, hμ, ⟨n, x, hn⟩, fun n' m' y' hy' _ => ?_⟩
    rw [one_zpow, Units.val_one, one_smul]
    exact huniq y' ⟨hμ, (exists_isProduct_iff o P R 1 μ y').1 ⟨n', hy'⟩⟩

/-- **A single curve** `C` with weight `k ≥ 1`: an element `x` is its quantum bracelet exactly
when the curve is an integer lamination, there is a vertical band over it, and for every
vertical band over `C`, with the class `⟨C⟩`, the element `x` is `q ^ m • T_k(⟨C⟩)`, for a
loop, and `q ^ m • ⟨C⟩ ^ k`, for an arc, where `k` times the exponent of the two ends of the
band is `2 m` or `2 m + 1`. -/
theorem isQuantumBracelet_single_iff
    (hPS : Module.finrank ℝ E = 2 ∧ P.Finite ∧ P ⊆ I.boundary S)
    {C : Set S} {k : ℕ} (hk : k ≠ 0)
    (x : MullerSkein o P R q) :
    IsQuantumBracelet o P R q (Finsupp.single C k) x ↔
      MarkedSurface.IsIntegerLamination P (Finsupp.single C k) ∧
        (∃ (γ : ℝ → S) (η : ℝ → ℝ) (r : ℝ) (T : MarkedTangle I P),
          γ '' Icc 0 1 = C ∧ IsQuantumBracelet.IsBandOver T γ η r) ∧
        ∀ (γ : ℝ → S) (η : ℝ → ℝ) (r : ℝ) (T : MarkedTangle I P) (m : ℤ),
          γ '' Icc 0 1 = C → IsQuantumBracelet.IsBandOver T γ η r →
          (k * IsQuantumBracelet.selfExponent o P γ η = m + m ∨
            k * IsQuantumBracelet.selfExponent o P γ η = 1 + m + m) →
          x = ((q ^ m : Rˣ) : R) •
            if C ∩ P = ∅ then Polynomial.aeval (mk o P R q T) (Polynomial.Chebyshev.C R k)
            else mk o P R q T ^ k := by
  refine (and_iff_right hPS).trans (and_congr_right fun _ => and_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩)
  · rintro ⟨n, y, hy⟩
    obtain ⟨γ, η, r, T, hC, hT, -, -⟩ := (isProduct_single_iff o P R q hk n y).1 hy
    exact ⟨γ, η, r, T, hC, hT⟩
  · rintro ⟨γ, η, r, T, hC, hT⟩
    exact ⟨_, _, (isProduct_single_iff o P R q hk _ _).2 ⟨γ, η, r, T, hC, hT, rfl, rfl⟩⟩
  · intro h γ η r T m hC hT hnm
    exact h _ m _ ((isProduct_single_iff o P R q hk _ _).2 ⟨γ, η, r, T, hC, hT, rfl, rfl⟩) hnm
  · intro h n m y hy hnm
    obtain ⟨γ, η, r, T, hC, hT, rfl, rfl⟩ := (isProduct_single_iff o P R q hk n y).1 hy
    exact h γ η r T m hC hT hnm

/-- **A single loop** `C` with weight `k ≥ 1` has a quantum bracelet exactly when it is an
irreducible diagram and has a vertical band over it, and the quantum bracelet is `T_k(⟨C⟩)`,
for the class `⟨C⟩` of the vertical bands over `C`. -/
theorem isQuantumBracelet_single_loop_iff
    (hPS : Module.finrank ℝ E = 2 ∧ P.Finite ∧ P ⊆ I.boundary S)
    {C : Set S} (hC : C ∩ P = ∅) {k : ℕ} (hk : k ≠ 0)
    (x : MullerSkein o P R q) :
    IsQuantumBracelet o P R q (Finsupp.single C k) x ↔
      (MarkedSurface.IsIrreducible P C ∧ IsConnected (C \ P)) ∧
        ∃ (γ : ℝ → S) (η : ℝ → ℝ) (r : ℝ) (T : MarkedTangle I P),
          γ '' Icc 0 1 = C ∧ IsQuantumBracelet.IsBandOver T γ η r ∧
          x = Polynomial.aeval (mk o P R q T) (Polynomial.Chebyshev.C R k) := by
  rw [isQuantumBracelet_iff_isBracelet_of_loops o P R q hPS (fun D hD => by
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hD)]
      exact hC),
    MullerBraceletSanity.isBracelet_single_loop_iff o P R q hC hk]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨γ, η, r, hγ, hT⟩ := isCurveLift_iff_exists_isBandOver.1 hT
    exact ⟨γ, η, r, T, hγ, hT, rfl⟩
  · rintro ⟨γ, η, r, T, hγ, hT, rfl⟩
    exact ⟨T, isCurveLift_iff_exists_isBandOver.2 ⟨γ, η, r, hγ, hT⟩, rfl⟩

/-- **A single arc between two different marked points**, with weight `k ≥ 1`, on a marked
surface whose marked points lie on the boundary, has a quantum bracelet exactly when it is an
irreducible diagram that is connected away from the marked points and has a vertical band over
it, and the quantum bracelet is the `k`-th power of the class of the vertical bands over the
arc: no power of `q` enters. -/
theorem isQuantumBracelet_single_arc_iff [T2Space S] [SecondCountableTopology S]
    (hSP : MarkedSurface.IsMarkedSurface I S P) (hPb : P ⊆ I.boundary S) {C : Set S} {a b : S}
    (ha : a ∈ C ∩ P) (hb : b ∈ C ∩ P) (hab : a ≠ b) {k : ℕ} (hk : k ≠ 0)
    (x : MullerSkein o P R q) :
    IsQuantumBracelet o P R q (Finsupp.single C k) x ↔
      (MarkedSurface.IsIrreducible P C ∧ IsConnected (C \ P)) ∧
        ∃ (γ : ℝ → S) (η : ℝ → ℝ) (r : ℝ) (T : MarkedTangle I P),
          γ '' Icc 0 1 = C ∧ IsQuantumBracelet.IsBandOver T γ η r ∧ x = mk o P R q T ^ k := by
  have hsupp : ∀ D ∈ (Finsupp.single C k).support, D = C := fun D hD =>
    Finset.mem_singleton.1 (Finsupp.support_single_subset hD)
  rw [isQuantumBracelet_iff_isBracelet_of_disjoint o P R q hSP hPb
      (fun D hD => by
        rw [hsupp D hD]
        exact Or.inr ⟨a, ha, b, hb, hab⟩)
      (fun D hD D' hD' hne => absurd ((hsupp D hD).trans (hsupp D' hD').symm) hne),
    MullerBraceletSanity.isBracelet_single_arc_iff o P R q ⟨a, ha⟩ hk]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨γ, η, r, hγ, hT⟩ := isCurveLift_iff_exists_isBandOver.1 hT
    exact ⟨γ, η, r, T, hγ, hT, rfl⟩
  · rintro ⟨γ, η, r, T, hγ, hT, rfl⟩
    exact ⟨T, isCurveLift_iff_exists_isBandOver.2 ⟨γ, η, r, hγ, hT⟩, rfl⟩

/-- **The product rule for the quantum bracelets of a loop**, `T_m T_k = T_(m+k) + T_(m-k)` for
`m > k ≥ 1`: the product of the quantum bracelets of a loop `C` with the weights `m` and `k` is
the sum of its quantum bracelets with the weights `m + k` and `m - k`. -/
theorem isQuantumBracelet_single_loop_mul {C : Set S} (hC : C ∩ P = ∅) {m k : ℕ} (hk : k ≠ 0)
    (hkm : k < m) {x y : MullerSkein o P R q}
    (hx : IsQuantumBracelet o P R q (Finsupp.single C m) x)
    (hy : IsQuantumBracelet o P R q (Finsupp.single C k) y) :
    ∃ z w, IsQuantumBracelet o P R q (Finsupp.single C (m + k)) z ∧
      IsQuantumBracelet o P R q (Finsupp.single C (m - k)) w ∧ x * y = z + w := by
  have hl : ∀ j : ℕ, ∀ D ∈ (Finsupp.single C j).support, D ∩ P = ∅ := fun j D hD => by
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hD)]
    exact hC
  have hPb := hx.1
  rw [isQuantumBracelet_iff_isBracelet_of_loops o P R q hPb (hl _)] at hx hy
  obtain ⟨z, w, hz, hw, e⟩ :=
    MullerBraceletSanity.isBracelet_single_loop_mul o P R q hC hk hkm hx hy
  exact ⟨z, w, (isQuantumBracelet_iff_isBracelet_of_loops o P R q hPb (hl _) z).2 hz,
    (isQuantumBracelet_iff_isBracelet_of_loops o P R q hPb (hl _) w).2 hw, e⟩

/-- Something that has no quantum bracelet: the empty set, taken as a curve with a positive
weight. -/
theorem not_isQuantumBracelet_single_empty {k : ℕ} (hk : k ≠ 0) (x : MullerSkein o P R q) :
    ¬ IsQuantumBracelet o P R q (Finsupp.single ∅ k) x := fun h => by
  obtain ⟨m, y, hy, -⟩ := exists_isBracelet_of_isQuantumBracelet o P R q h
  exact MullerBraceletSanity.not_isBracelet_single_empty o P R q hk y hy

end Lamination

/-! ### Examples of quantum bracelets -/

section LaminationExamples

open MarkedHalfPlane HalfPlaneBand HalfPlaneCrossing MullerSkein MullerBraceletSanity

/-- The half-plane with its two marked points is a marked surface of Muller: it has dimension
two and finitely many marked points, all on the boundary. -/
theorem surfaceSetting_marks : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧ marks.Finite ∧
    marks ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  refine ⟨by simp, ?_, marks_subset_boundary⟩
  refine Set.Finite.subset (s := {pt 0 0, pt 0 1}) (Set.toFinite _) fun x hx => ?_
  rw [eq_pt x, hx.1]
  rcases hx.2 with h | h <;> simp [h]

/-- The half-plane with its three marked points is a marked surface of Muller. -/
theorem surfaceSetting_threeMarks : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
    MullerSanity.threeMarks.Finite ∧
    MullerSanity.threeMarks ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  refine ⟨by simp, ?_, threeMarks_subset_boundary⟩
  refine Set.Finite.subset (s := {pt 0 (-10), pt 0 (-8), pt 0 9}) (Set.toFinite _) fun x hx => ?_
  rw [eq_pt x, hx.1]
  rcases hx.2 with h | h | h <;> simp [h]

/-- **A real example: the quantum bracelet of a loop of the torus.**  On the torus without
marked points, for every `n ≥ 1` the loop `Circle × {1}` with weight `n` is an integer
lamination, and its quantum bracelet is the Chebyshev polynomial `T_n` of the class of the
vertical band over the loop, for every orientation of the torus. -/
theorem isQuantumBracelet_torus_loop_iff
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) (R : Type*) [CommRing R]
    (q : Rˣ) {n : ℕ} (hn : n ≠ 0) (x : MullerSkein o (∅ : Set (Circle × Circle)) R q) :
    IsQuantumBracelet o ∅ R q (Finsupp.single {p : Circle × Circle | p.2 = 1} n) x ↔
      x = Polynomial.aeval (mk o ∅ R q (linkTangle ∅ Unit isBandFamily_torus_loop))
        (Polynomial.Chebyshev.C R n) := by
  rw [isQuantumBracelet_iff_isBracelet_of_loops o ∅ R q
    ⟨by simp, finite_empty, empty_subset _⟩ fun _ _ => inter_empty _,
    isBracelet_torus_loop_iff o R q hn]

/-- The same with nothing assumed: on the torus with its standard orientation
`Surface.torusOrientation`, the loop `Circle × {1}` with a weight `n ≥ 1` has the quantum
bracelet `T_n(⟨K⟩)`, for the vertical band `K` over the loop. -/
theorem isQuantumBracelet_torusOrientation_loop_iff (R : Type*) [CommRing R] (q : Rˣ) {n : ℕ}
    (hn : n ≠ 0) (x : MullerSkein Surface.torusOrientation (∅ : Set (Circle × Circle)) R q) :
    IsQuantumBracelet Surface.torusOrientation ∅ R q
        (Finsupp.single {p : Circle × Circle | p.2 = 1} n) x ↔
      x = Polynomial.aeval (mk Surface.torusOrientation ∅ R q
          (linkTangle ∅ Unit isBandFamily_torus_loop)) (Polynomial.Chebyshev.C R n) :=
  isQuantumBracelet_torus_loop_iff Surface.torusOrientation R q hn x

/-- The values for the weights `1` and `2`: the loop `Circle × {1}` of the torus has the quantum
bracelet `⟨K⟩` with weight `1` and the quantum bracelet `⟨K⟩ ^ 2 - 2` with weight `2`, where
`K` is the vertical band over the loop: `Brac_2(L) = ⟨L⟩ ^ 2 - 2`, not `⟨L⟩ ^ 2`. -/
theorem isQuantumBracelet_torus_loop_one_two
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) (R : Type*) [CommRing R]
    (q : Rˣ) :
    IsQuantumBracelet o ∅ R q (Finsupp.single {p : Circle × Circle | p.2 = 1} 1)
        (mk o ∅ R q (linkTangle ∅ Unit isBandFamily_torus_loop)) ∧
      IsQuantumBracelet o ∅ R q (Finsupp.single {p : Circle × Circle | p.2 = 1} 2)
        (mk o ∅ R q (linkTangle ∅ Unit isBandFamily_torus_loop) *
          mk o ∅ R q (linkTangle ∅ Unit isBandFamily_torus_loop) - 2) := by
  constructor
  · rw [isQuantumBracelet_torus_loop_iff o R q one_ne_zero, Nat.cast_one,
      Polynomial.Chebyshev.C_one, Polynomial.aeval_X]
  · rw [isQuantumBracelet_torus_loop_iff o R q two_ne_zero, Nat.cast_ofNat,
      Polynomial.Chebyshev.C_two, map_sub, map_pow, Polynomial.aeval_X, sq, map_ofNat]

/-- **Something that fails: a circle that bounds a disc.**  The unit circle of the plane
without marked points, with any weight `n ≥ 1`, has no quantum bracelet: the circle bounds a
disc, so it is not an irreducible diagram and the collection is no integer lamination. -/
theorem not_isQuantumBracelet_circle (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (R : Type*)
    [CommRing R] (q : Rˣ) {n : ℕ} (hn : n ≠ 0) (x : MullerSkein o (∅ : Set ℂ) R q) :
    ¬ IsQuantumBracelet o ∅ R q (Finsupp.single (Metric.sphere (0 : ℂ) 1) n) x := fun h =>
  LaminationSanity.not_isIntegerLamination_trivial_loop
    ((LaminationSanity.isIntegerLamination_single_iff one_ne_zero).2
      ((LaminationSanity.isIntegerLamination_single_iff hn).1 h.2.1))

/-- **Something that fails: two parallel loops.**  The loops `Circle × {1}` and `Circle × {-1}`
of the torus, each with weight `1`, have no quantum bracelet: they are ambient isotopic, so the
collection is no integer lamination.  The lamination of these two curves is the loop
`Circle × {1}` with weight `2`, whose quantum bracelet is `⟨K⟩ ^ 2 - 2` and not the product
`⟨K⟩ ^ 2` of two parallel copies. -/
theorem not_isQuantumBracelet_parallel_loops
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) (R : Type*) [CommRing R]
    (q : Rˣ) (x : MullerSkein o (∅ : Set (Circle × Circle)) R q) :
    ¬ IsQuantumBracelet o ∅ R q
      (Finsupp.single {p : Circle × Circle | p.2 = 1} 1 +
        Finsupp.single {p : Circle × Circle | p.2 = -1} 1) x := fun h =>
  LaminationSanity.not_isIntegerLamination_parallel_loops h.2.1

/-- Something that is not a quantum bracelet: over a ring with a unit `q` such that
`q + q⁻¹ = 1`, the skein algebra of the half-plane with two marked points is not zero, and `0`
is not the quantum bracelet of the empty lamination. -/
theorem not_isQuantumBracelet_zero_zero {R : Type*} [CommRing R] [Nontrivial R] {q : Rˣ}
    (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1) :
    ¬ IsQuantumBracelet HalfPlaneBand.halfPlaneOrientation marks R q 0 0 := fun h =>
  not_isBracelet_zero_zero hq
    ((isQuantumBracelet_iff_isBracelet_of_loops _ _ R q h.1 (by simp) 0).1 h)

/-- **A real example: the quantum bracelet of an arc.**  In the half-plane with two marked
points on its boundary, the arc `t ↦ (t (1 - t), t)` between them with a weight `k ≥ 1` is an
integer lamination, and its quantum bracelet is the `k`-th power of the class of the U-turn
between the heights `2` and `0`; this is the `k`-th power of the class of every U-turn over the
arc, whatever the heights of its ends. -/
theorem isQuantumBracelet_uTurn_iff (R : Type*) [CommRing R] (q : Rˣ) {k : ℕ} (hk : k ≠ 0)
    (x : MullerSkein HalfPlaneBand.halfPlaneOrientation marks R q) :
    (IsQuantumBracelet HalfPlaneBand.halfPlaneOrientation marks R q
        (Finsupp.single (arch id '' Icc 0 1) k) x ↔
      x = mk HalfPlaneBand.halfPlaneOrientation marks R q (uTurn 2 0 (by norm_num)) ^ k) ∧
    ∀ (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|),
      IsQuantumBracelet HalfPlaneBand.halfPlaneOrientation marks R q
        (Finsupp.single (arch id '' Icc 0 1) k)
        (mk HalfPlaneBand.halfPlaneOrientation marks R q (uTurn h₀ h₁ hh) ^ k) := by
  have hmem0 : arch id 0 ∈ arch id '' Icc 0 1 ∩ marks :=
    ⟨⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, arch_mem_marks (Or.inl rfl) (Or.inl rfl)⟩
  have hmem1 : arch id 1 ∈ arch id '' Icc 0 1 ∩ marks :=
    ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, arch_mem_marks (Or.inr rfl) (Or.inr rfl)⟩
  have hne : arch id 0 ≠ arch id 1 := fun e => zero_ne_one (injective_arch_id e)
  have key : ∀ x, IsQuantumBracelet HalfPlaneBand.halfPlaneOrientation marks R q
      (Finsupp.single (arch id '' Icc 0 1) k) x ↔
      x = mk HalfPlaneBand.halfPlaneOrientation marks R q (uTurn 2 0 (by norm_num)) ^ k :=
    fun x => by
    rw [isQuantumBracelet_iff_isBracelet_of_exponent_eq_zero _ _ R q surfaceSetting_marks
      (fun _ _ h => exponent_eq_zero_of_isProduct _ _ R q marks_subset_boundary
        (fun D hD => by
          rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hD)]
          exact Or.inr ⟨_, hmem0, _, hmem1, hne⟩)
        (fun D hD D' hD' hDD' => absurd ((Finset.mem_singleton.1
          (Finsupp.support_single_subset hD)).trans (Finset.mem_singleton.1
            (Finsupp.support_single_subset hD')).symm) hDD') h) x]
    simp only [isBracelet_uTurn_iff R q hk]
    exact ⟨fun h => h.1, fun h => ⟨h, fun y hy => h.trans hy.symm⟩⟩
  exact ⟨key x, fun h₀ h₁ hh =>
    (key _).2 ((isBracelet_uTurn_iff R q hk _).1 (isBracelet_uTurn R q h₀ h₁ hh hk))⟩

/-- **A real example of a product with a non-zero exponent.**  The teardrop curve of the
half-plane leaves the marked point `(0, 0)` and comes back to it, and the teardrop is the
vertical band over it whose end is the higher.  For a weight `k ≥ 1`, the `k`-th power of the
class of the teardrop is a product of bracelet factors of the curve with the exponent `-k`:
each of the `k` copies has its higher end clockwise of its lower end. -/
theorem isProduct_teardrop (R : Type*) [CommRing R] (q : Rˣ) {k : ℕ} (hk : k ≠ 0) :
    IsQuantumBracelet.IsProduct HalfPlaneBand.halfPlaneOrientation marks R q
      (Finsupp.single (arch teardropCoord '' Icc 0 1) k) (-(k : ℤ))
      (mk HalfPlaneBand.halfPlaneOrientation marks R q teardrop ^ k) := by
  refine (isProduct_single_iff _ _ R q hk _ _).2 ⟨_, _, _, teardrop, rfl, isBandOver_teardrop,
    ?_, ?_⟩
  · rw [selfExponent_teardrop (by norm_num), mul_neg_one]
  · have hne : (arch teardropCoord '' Icc 0 1 ∩ marks).Nonempty :=
      ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, arch_teardropCoord_mem_marks.1⟩
    rw [if_neg (nonempty_iff_ne_empty.1 hne)]

/-- **The quantum bracelet of two arcs that end at one marked point.**  In the half-plane with
the three marked points, the near arc with weight `j` and the far arc with weight `k` form an
integer lamination, and its quantum bracelet is the element `q ^ ⌊j k / 2⌋ • b ^ k * a ^ j`,
for the classes `a` of the near arc and `b` of the far arc.  The two orders of the factors, and
all the bands over the two arcs, give this one element: the other order gives
`a ^ j * b ^ k = q ^ (j k) • b ^ k * a ^ j` with the exponent `-(j k)`. -/
theorem isQuantumBracelet_nearCurve_add_farCurve_iff (R : Type*) [CommRing R] (q : Rˣ)
    {j k : ℕ} (hj : j ≠ 0) (hk : k ≠ 0)
    (x : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q) :
    IsQuantumBracelet HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
        (Finsupp.single nearCurve j + Finsupp.single farCurve k) x ↔
      x = ((q ^ (j * k / 2) : Rˣ) : R) • (
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
            (farArc pt_mem_threeMarks) ^ k *
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
            (nearArc pt_mem_threeMarks) ^ j) := by
  have hcomm := EndOrder.pow_mul_pow_eq_smul
    (mk_nearArc_mul_mk_farArc pt_mem_threeMarks countable_threeMarks R q) j k
  have hprod : IsQuantumBracelet.IsProduct HalfPlaneBand.halfPlaneOrientation
      MullerSanity.threeMarks R q (Finsupp.single nearCurve j + Finsupp.single farCurve k)
      ((j * k : ℕ) : ℤ) (mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
            (farArc pt_mem_threeMarks) ^ k *
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
            (nearArc pt_mem_threeMarks) ^ j) :=
    (isProduct_nearCurve_add_farCurve_iff R q hj hk _ _).2 (Or.inr ⟨by push_cast; rfl, rfl⟩)
  constructor
  · rintro ⟨-, -, -, h⟩
    rw [h _ ((j * k / 2 : ℕ) : ℤ) _ hprod (by omega), zpow_natCast]
  · rintro rfl
    refine ⟨surfaceSetting_threeMarks, isIntegerLamination_nearCurve_add_farCurve hj hk, ⟨_, _, hprod⟩,
      fun n m y hy hnm => ?_⟩
    rw [isProduct_nearCurve_add_farCurve_iff R q hj hk] at hy
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hm : m + (j * k : ℕ) = ((j * k / 2 : ℕ) : ℤ) := by
        push_cast at hnm ⊢
        omega
      rw [hcomm, smul_smul, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
      congr 2
      rw [← zpow_natCast q (j * k), ← zpow_add, hm, zpow_natCast]
    · have hm : m = ((j * k / 2 : ℕ) : ℤ) := by
        push_cast at hnm ⊢
        omega
      rw [hm, zpow_natCast]

/-- **The quantum bracelet of two arcs at one marked point, with the weights `1`.**  The near
arc and the far arc of the half-plane with the three marked points, each with weight `1`, have
the quantum bracelet `b * a`, the product of the class of the far arc and the class of the near
arc. -/
theorem isQuantumBracelet_nearCurve_add_farCurve_one_iff (R : Type*) [CommRing R] (q : Rˣ)
    (x : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q) :
    IsQuantumBracelet HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
        (Finsupp.single nearCurve 1 + Finsupp.single farCurve 1) x ↔ x =
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
            (farArc pt_mem_threeMarks) *
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
            (nearArc pt_mem_threeMarks) := by
  rw [isQuantumBracelet_nearCurve_add_farCurve_iff R q one_ne_zero one_ne_zero]
  simp

/-- Something that fails: over the integers modulo `3` at `q = -1`, the product `a * b` of the
class of the near arc and the class of the far arc, in the other order, is not the quantum
bracelet of the two arcs with weight `1`: it is `q • b * a`, a different element. -/
theorem not_isQuantumBracelet_mk_nearArc_mul_mk_farArc :
    ¬ IsQuantumBracelet HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks (ZMod 3) (-1)
      (Finsupp.single nearCurve 1 + Finsupp.single farCurve 1)
      (mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks (ZMod 3) (-1)
          (nearArc pt_mem_threeMarks) *
        mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks (ZMod 3) (-1)
          (farArc pt_mem_threeMarks)) := by
  rw [isQuantumBracelet_nearCurve_add_farCurve_one_iff]
  have hne := mk_stack_nearArc_farArc_ne pt_mem_threeMarks countable_threeMarks
    (fun _ hy => hy.1) HalfPlaneBand.halfPlaneOrientation (R := ZMod 3) (q := -1) (by decide)
    (by decide)
  rw [← mk_mul_mk, ← mk_mul_mk] at hne
  exact hne

end LaminationExamples

/-! ### The specialisation of the quantum parameter -/

section Specialize

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) {R : Type*} [CommRing R] (a : Rˣ)

open MullerSkein MullerBraceletSanity

/-- The powers of the variable of the Laurent polynomials, as powers of a unit. -/
theorem val_unit_T_zpow (m : ℤ) :
    (((LaurentPolynomial.isUnit_T (R := R) 1).unit ^ m : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) =
      LaurentPolynomial.T m := by
  have hn : ∀ n : ℕ, (((LaurentPolynomial.isUnit_T (R := R) 1).unit ^ n : R[T;T⁻¹]ˣ) :
      R[T;T⁻¹]) = LaurentPolynomial.T n := by
    intro n
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, LaurentPolynomial.T_pow, mul_one]
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [zpow_natCast, hn]
  · rw [zpow_neg, zpow_natCast]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hn, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

/-- The specialisation of an ordered product of bracelet factors over the Laurent polynomials is
the product of the same factors, for the same bands, at `q = a`. -/
theorem specialize_prod_ofFn (μ : Set S →₀ ℕ) {k : ℕ} (C : Fin k → Set S)
    (T : Fin k → MarkedTangle I P) :
    specialize o P a (List.ofFn fun i => if C i ∩ P = ∅ then
        Polynomial.aeval (mk o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit (T i))
          (Polynomial.Chebyshev.C R[T;T⁻¹] (μ (C i)))
      else mk o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit (T i) ^ μ (C i)).prod =
    (List.ofFn fun i => if C i ∩ P = ∅ then
        Polynomial.aeval (mk o P R a (T i)) (Polynomial.Chebyshev.C R (μ (C i)))
      else mk o P R a (T i) ^ μ (C i)).prod := by
  classical
  have hprod : ∀ l' : List (MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit),
      specialize o P a l'.prod = (l'.map (specialize o P a)).prod := by
    intro l'
    induction l' with
    | nil => rw [List.prod_nil, List.map_nil, List.prod_nil, specialize_one]
    | cons y l' ih => rw [List.prod_cons, List.map_cons, List.prod_cons, specialize_mul, ih]
  rw [hprod, List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp_apply]
  split_ifs
  · rw [specialize_aeval, specialize_mk, Polynomial.Chebyshev.map_C]
  · have hpow : ∀ n : ℕ, specialize o P a
        (mk o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit (T i) ^ n) =
        mk o P R a (T i) ^ n := by
      intro n
      induction n with
      | zero => rw [pow_zero, pow_zero, specialize_one]
      | succ n ih => rw [pow_succ, pow_succ, specialize_mul, ih, specialize_mk]
    exact hpow _

/-- **The specialisation sends the quantum bracelet to the quantum bracelet.**  The image of the
quantum bracelet of a lamination `μ` over the Laurent polynomials, under the specialisation of
the variable to a unit `a`, is the quantum bracelet of `μ` in the skein algebra at `a`: every
product at `a` is the image of the product of the same bands over the Laurent polynomials, the
exponent of a product does not depend on the ring, and `q ^ m` goes to `a ^ m`. -/
theorem isQuantumBracelet_specialize {μ : Set S →₀ ℕ}
    {x : MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit}
    (hx : IsQuantumBracelet o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit μ x) :
    IsQuantumBracelet o P R a μ (specialize o P a x) := by
  obtain ⟨hPb, hμ, ⟨n, y, k, C, γ, η, r, T, hl, hT, hn, rfl⟩, h⟩ := hx
  refine ⟨hPb, hμ, ⟨n, _, k, C, γ, η, r, T, hl, hT, hn, rfl⟩, ?_⟩
  rintro n' m' y' ⟨k', C', γ', η', r', T', hl', hT', hn', rfl⟩ hnm'
  rw [h n' m' _ ⟨k', C', γ', η', r', T', hl', hT', hn', rfl⟩ hnm', val_unit_T_zpow,
    specialize_T_smul, specialize_prod_ofFn]

/-- **The specialisation at `q = 1`** sends the quantum bracelet of a lamination over the
Laurent polynomials to its only bracelet in the skein algebra at the parameter `1`, the plain
product of the factors `Brac_a(C)`. -/
theorem specialize_one_isQuantumBracelet {μ : Set S →₀ ℕ}
    {x : MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit}
    (hx : IsQuantumBracelet o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit μ x) :
    IsBracelet o P R 1 μ (specialize o P (1 : Rˣ) x) ∧
      ∀ y, IsBracelet o P R 1 μ y → specialize o P (1 : Rˣ) x = y :=
  (isQuantumBracelet_one_iff o P R hx.1 μ _).1 (isQuantumBracelet_specialize o P 1 hx)

end Specialize

/-! ### The class of Muller of a bracelet -/

section BraceletClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R] (v : Rˣ)

open MullerSkein

/-- A weighted collection of curves that is no integer lamination has no class. -/
theorem not_isBraceletClass_of_not_isIntegerLamination {μ : Set S →₀ ℕ}
    (hμ : ¬ MarkedSurface.IsIntegerLamination P μ) (x : MullerSkein o P R (v ^ 2)) :
    ¬ IsBraceletClass o P R v μ x := fun h => hμ h.2.1

/-- A marked surface with a marked point off the boundary, such as a puncture, is outside the
setting of Muller: no collection has a class or a quantum bracelet there, so no loop through a
puncture is taken for an arc. -/
theorem not_isBraceletClass_of_not_subset_boundary (hP : ¬ P ⊆ I.boundary S) (μ : Set S →₀ ℕ)
    (x : MullerSkein o P R (v ^ 2)) :
    ¬ IsBraceletClass o P R v μ x ∧ ¬ IsQuantumBracelet o P R (v ^ 2) μ x :=
  ⟨fun h => hP h.1.2.2, fun h => hP h.1.2.2⟩

/-- An instance: the plane with the one marked point `0` in its interior, where not even the
empty lamination has a class. -/
theorem not_isBraceletClass_puncturedPlane (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (R : Type*)
    [CommRing R] (v : Rˣ) (μ : Set ℂ →₀ ℕ) (x : MullerSkein o ({0} : Set ℂ) R (v ^ 2)) :
    ¬ IsBraceletClass o {0} R v μ x :=
  (not_isBraceletClass_of_not_subset_boundary o {0} R v (fun h => by
    have h0 := h (Set.mem_singleton (0 : ℂ))
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h0
    exact h0) μ x).1

/-- With infinitely many marked points the surface is outside the setting of Muller: no
collection has a class or a quantum bracelet.  An arc between two marked points of one interval
of marked points would otherwise get two products, for the two orders of the heights of its
ends, with one exponent. -/
theorem not_isBraceletClass_of_infinite (hP : P.Infinite) (μ : Set S →₀ ℕ)
    (x : MullerSkein o P R (v ^ 2)) :
    ¬ IsBraceletClass o P R v μ x ∧ ¬ IsQuantumBracelet o P R (v ^ 2) μ x :=
  ⟨fun h => hP h.1.2.1, fun h => hP h.1.2.1⟩

/-- An instance: the half-plane with all the points of its boundary line marked, where not even
the empty lamination has a class. -/
theorem not_isBraceletClass_boundaryLine
    (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)) (R : Type*) [CommRing R] (v : Rˣ)
    (μ : Set (EuclideanHalfSpace 2) →₀ ℕ)
    (x : MullerSkein o ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) R (v ^ 2)) :
    ¬ IsBraceletClass o ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) R v μ x :=
  (not_isBraceletClass_of_infinite o _ R v (Set.infinite_of_injective_forall_mem
    (f := fun t : ℝ => HalfPlaneBand.pt 0 t)
    (fun a b h => (HalfPlaneBand.pt_eq_iff.1 h).2)
    fun t => HalfPlaneBand.pt_mem_boundary_iff.2 le_rfl) μ x).1

/-- A manifold of a dimension other than two is outside the setting: on the real line without
marked points not even the empty lamination has a class. -/
theorem not_isBraceletClass_line (o : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ) (R : Type*) [CommRing R]
    (v : Rˣ) (μ : Set ℝ →₀ ℕ) (x : MullerSkein o (∅ : Set ℝ) R (v ^ 2)) :
    ¬ IsBraceletClass o (∅ : Set ℝ) R v μ x := fun h => by
  have h2 := h.1.1
  rw [Module.finrank_self] at h2
  omega

/-- **A collection of curves has at most one class of Muller.**  Nothing is chosen: neither the
order of the curves, nor the bands over them. -/
theorem isBraceletClass_unique {μ : Set S →₀ ℕ} {x x' : MullerSkein o P R (v ^ 2)}
    (hx : IsBraceletClass o P R v μ x) (hx' : IsBraceletClass o P R v μ x') : x = x' := by
  obtain ⟨-, -, ⟨n, y, hy⟩, h⟩ := hx
  rw [h n y hy, hx'.2.2.2 n y hy]

/-- **The empty lamination** has exactly one class, the unit. -/
theorem isBraceletClass_zero_iff
    (hPS : Module.finrank ℝ E = 2 ∧ P.Finite ∧ P ⊆ I.boundary S)
    (x : MullerSkein o P R (v ^ 2)) :
    IsBraceletClass o P R v 0 x ↔ x = 1 := by
  constructor
  · rintro ⟨-, -, -, h⟩
    rw [h 0 1 ((isProduct_zero_iff o P R (v ^ 2) 0 1).2 ⟨rfl, rfl⟩), zpow_zero, Units.val_one,
      one_smul]
  · rintro rfl
    refine ⟨hPS, LaminationSanity.isIntegerLamination_zero P,
      ⟨0, 1, (isProduct_zero_iff o P R (v ^ 2) 0 1).2 ⟨rfl, rfl⟩⟩, fun n y hy => ?_⟩
    obtain ⟨rfl, rfl⟩ := (isProduct_zero_iff o P R (v ^ 2) n y).1 hy
    rw [zpow_zero, Units.val_one, one_smul]

/-- The powers of `q = v ^ 2` are the even powers of `v`. -/
theorem sq_zpow_eq (m : ℤ) : (v ^ 2) ^ m = v ^ (m + m) := by
  rw [← zpow_natCast v 2, ← zpow_mul]
  congr 1
  push_cast
  ring

/-- **The class and the quantum bracelet.**  If a lamination has the class of Muller `x` and
the quantum bracelet `x'`, in the skein algebra at `q = v ^ 2`, then `x = x'` or `x = v • x'`:
the class is the quantum bracelet if the exponent of a product is even, and `v` times the
quantum bracelet if it is odd. -/
theorem eq_or_eq_smul_of_isBraceletClass {μ : Set S →₀ ℕ} {x x' : MullerSkein o P R (v ^ 2)}
    (hx : IsBraceletClass o P R v μ x) (hx' : IsQuantumBracelet o P R (v ^ 2) μ x') :
    x = x' ∨ x = (v : R) • x' := by
  obtain ⟨-, -, ⟨n, y, hy⟩, h⟩ := hx
  rcases (by omega : n = n / 2 + n / 2 ∨ n = 1 + n / 2 + n / 2) with hn | hn
  · left
    rw [h n y hy, hx'.2.2.2 n (n / 2) y hy (Or.inl hn), sq_zpow_eq, ← hn]
  · right
    rw [h n y hy, hx'.2.2.2 n (n / 2) y hy (Or.inr hn), smul_smul, ← Units.val_mul, sq_zpow_eq,
      ← zpow_one_add, ← add_assoc, ← hn]

/-- **With even exponents the class is the quantum bracelet.**  If all the products of bracelet
factors of a collection have an even exponent, an element is its class of Muller at `v` exactly
when it is its quantum bracelet at `q = v ^ 2`: no odd power of `v` enters. -/
theorem isBraceletClass_iff_isQuantumBracelet_of_even {μ : Set S →₀ ℕ}
    (he : ∀ n y, IsQuantumBracelet.IsProduct o P R (v ^ 2) μ n y → Even n)
    (x : MullerSkein o P R (v ^ 2)) :
    IsBraceletClass o P R v μ x ↔ IsQuantumBracelet o P R (v ^ 2) μ x := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h n m y hy hnm
    obtain ⟨c, hc⟩ := he n y hy
    have hm : n = m + m := by omega
    rw [h n y hy, sq_zpow_eq, ← hm]
  · intro h n y hy
    obtain ⟨c, hc⟩ := he n y hy
    rw [h n c y hy (Or.inl hc), sq_zpow_eq, ← hc]

/-- **With odd exponents the class is `v` times the quantum bracelet.**  If all the products of
bracelet factors of a collection have an odd exponent, an element `x` is its quantum bracelet
at `q = v ^ 2` exactly when `v • x` is its class of Muller at `v`. -/
theorem isBraceletClass_smul_iff_isQuantumBracelet_of_odd {μ : Set S →₀ ℕ}
    (ho : ∀ n y, IsQuantumBracelet.IsProduct o P R (v ^ 2) μ n y → Odd n)
    (x : MullerSkein o P R (v ^ 2)) :
    IsBraceletClass o P R v μ ((v : R) • x) ↔ IsQuantumBracelet o P R (v ^ 2) μ x := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h n m y hy hnm
    obtain ⟨c, hc⟩ := ho n y hy
    have hx : x = ((v⁻¹ : Rˣ) : R) • ((v : R) • x) := by
      rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rw [hx, h n y hy, smul_smul, ← Units.val_mul, sq_zpow_eq, ← zpow_neg_one, ← zpow_add]
    congr 3
    omega
  · intro h n y hy
    obtain ⟨c, hc⟩ := ho n y hy
    rw [h n c y hy (Or.inr (by omega)), smul_smul, ← Units.val_mul, sq_zpow_eq, ← zpow_one_add]
    congr 3
    omega

/-- **At `v = 1` the class is the quantum bracelet.**  In the skein algebra at `q = 1` an
element is the class of Muller of a collection at the square root `v = 1` exactly when it is
its quantum bracelet: both are the products of the bracelet factors, with no power of the
parameter, whatever the parity of the exponent. -/
theorem isBraceletClass_one_iff_isQuantumBracelet (μ : Set S →₀ ℕ)
    (x : MullerSkein o P R ((1 : Rˣ) ^ 2)) :
    IsBraceletClass o P R 1 μ x ↔ IsQuantumBracelet o P R ((1 : Rˣ) ^ 2) μ x := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h n m y hy _
    rw [h n y hy]
    simp only [one_pow, one_zpow]
  · intro h n y hy
    rw [h n (n / 2) y hy (by omega)]
    simp only [one_pow, one_zpow]

/-- **The class of a single loop** `C` with weight `k ≥ 1`: the loop has a class exactly when
it is an irreducible diagram and has a vertical band over it, and the class is `T_k(⟨C⟩)`, for
the class `⟨C⟩` of the vertical bands over `C`. -/
theorem isBraceletClass_single_loop_iff
    (hPS : Module.finrank ℝ E = 2 ∧ P.Finite ∧ P ⊆ I.boundary S)
    {C : Set S} (hC : C ∩ P = ∅) {k : ℕ} (hk : k ≠ 0)
    (x : MullerSkein o P R (v ^ 2)) :
    IsBraceletClass o P R v (Finsupp.single C k) x ↔
      (MarkedSurface.IsIrreducible P C ∧ IsConnected (C \ P)) ∧
        ∃ (γ : ℝ → S) (η : ℝ → ℝ) (r : ℝ) (T : MarkedTangle I P),
          γ '' Icc 0 1 = C ∧ IsQuantumBracelet.IsBandOver T γ η r ∧
          x = Polynomial.aeval (mk o P R (v ^ 2) T) (Polynomial.Chebyshev.C R k) := by
  rw [isBraceletClass_iff_isQuantumBracelet_of_even o P R v
    (fun n _ h => ⟨0, by
      rw [exponent_eq_zero_of_isProduct_of_loops o P R (v ^ 2) (fun D hD => by
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hD)]
        exact hC) h]
      rfl⟩), isQuantumBracelet_single_loop_iff o P R (v ^ 2) hPS hC hk]

end BraceletClass

/-! ### Examples of classes of loops -/

section ClassExamples

open MullerSkein MullerBraceletSanity

/-- **A real example: the class of a loop of the torus.**  On the torus without marked points,
for every `n ≥ 1` the loop `Circle × {1}` with weight `n` has the class of Muller `T_n(⟨K⟩)`,
the Chebyshev polynomial of the class of the vertical band `K` over the loop: a loop has no
ends, and no power of `v` enters. -/
theorem isBraceletClass_torus_loop_iff
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) (R : Type*) [CommRing R]
    (v : Rˣ) {n : ℕ} (hn : n ≠ 0) (x : MullerSkein o (∅ : Set (Circle × Circle)) R (v ^ 2)) :
    IsBraceletClass o ∅ R v (Finsupp.single {p : Circle × Circle | p.2 = 1} n) x ↔
      x = Polynomial.aeval (mk o ∅ R (v ^ 2) (linkTangle ∅ Unit isBandFamily_torus_loop))
        (Polynomial.Chebyshev.C R n) := by
  rw [isBraceletClass_iff_isQuantumBracelet_of_even o ∅ R v
    (fun n _ h => ⟨0, by
      rw [exponent_eq_zero_of_isProduct_of_loops o ∅ R (v ^ 2) (fun _ _ => inter_empty _) h]
      rfl⟩), isQuantumBracelet_torus_loop_iff o R (v ^ 2) hn]

/-- The same with nothing assumed: on the torus with its standard orientation
`Surface.torusOrientation`, the loop `Circle × {1}` with a weight `n ≥ 1` has the class of
Muller `T_n(⟨K⟩)`, for the vertical band `K` over the loop. -/
theorem isBraceletClass_torusOrientation_loop_iff (R : Type*) [CommRing R] (v : Rˣ) {n : ℕ}
    (hn : n ≠ 0)
    (x : MullerSkein Surface.torusOrientation (∅ : Set (Circle × Circle)) R (v ^ 2)) :
    IsBraceletClass Surface.torusOrientation ∅ R v
        (Finsupp.single {p : Circle × Circle | p.2 = 1} n) x ↔
      x = Polynomial.aeval (mk Surface.torusOrientation ∅ R (v ^ 2)
          (linkTangle ∅ Unit isBandFamily_torus_loop)) (Polynomial.Chebyshev.C R n) :=
  isBraceletClass_torus_loop_iff Surface.torusOrientation R v hn x

/-- **At `v = 1` the class lies in the skein algebra at the parameter `1`.**  Over `ℤ`, at the
square root `v = 1`, the parameter `v ^ 2` is `1`: the class of Muller of the loop `Circle × {1}`
of the torus with the weight `1` is an element of the skein algebra over `ℤ` at `q = 1`, and it
is the class of the vertical band over the loop. -/
theorem isBraceletClass_one_torus_loop_iff
    (x : MullerSkein Surface.torusOrientation (∅ : Set (Circle × Circle)) ℤ 1) :
    IsBraceletClass Surface.torusOrientation ∅ ℤ 1
        (Finsupp.single {p : Circle × Circle | p.2 = 1} 1) x ↔
      x = mk Surface.torusOrientation ∅ ℤ 1 (linkTangle ∅ Unit isBandFamily_torus_loop) := by
  refine (isBraceletClass_torusOrientation_loop_iff ℤ 1 one_ne_zero x).trans ?_
  rw [Nat.cast_one, Polynomial.Chebyshev.C_one, Polynomial.aeval_X]
  rfl

/-- **Something that fails: a circle that bounds a disc.**  The unit circle of the plane
without marked points, with any weight `n ≥ 1`, has no class of Muller: the circle bounds a
disc, so it is not an irreducible diagram and the collection is no integer lamination. -/
theorem not_isBraceletClass_circle (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (R : Type*)
    [CommRing R] (v : Rˣ) {n : ℕ} (hn : n ≠ 0) (x : MullerSkein o (∅ : Set ℂ) R (v ^ 2)) :
    ¬ IsBraceletClass o ∅ R v (Finsupp.single (Metric.sphere (0 : ℂ) 1) n) x := fun h =>
  LaminationSanity.not_isIntegerLamination_trivial_loop
    ((LaminationSanity.isIntegerLamination_single_iff one_ne_zero).2
      ((LaminationSanity.isIntegerLamination_single_iff hn).1 h.2.1))

end ClassExamples

/-! ### The class of Muller of two arcs that end at one marked point -/

section TwoArcsClass

open HalfPlaneBand HalfPlaneCrossing MullerSkein MullerBraceletSanity

/-- **The class of two arcs that end at one marked point.**  In the half-plane with the three
marked points, the near arc with weight `j` and the far arc with weight `k` have the class of
Muller `v ^ (j k) • b ^ k * a ^ j`, in the skein algebra at `q = v ^ 2`, for the classes `a` of
the near arc and `b` of the far arc: the two orders of the factors, and all the bands over the
two arcs, give this one element. -/
theorem isBraceletClass_nearCurve_add_farCurve_iff (R : Type*) [CommRing R] (v : Rˣ) {j k : ℕ}
    (hj : j ≠ 0) (hk : k ≠ 0)
    (x : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)) :
    IsBraceletClass HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R v
        (Finsupp.single nearCurve j + Finsupp.single farCurve k) x ↔
      x = ((v ^ (j * k) : Rˣ) : R) • (
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
            (farArc pt_mem_threeMarks) ^ k *
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
            (nearArc pt_mem_threeMarks) ^ j) := by
  have hcomm := EndOrder.pow_mul_pow_eq_smul
    (mk_nearArc_mul_mk_farArc pt_mem_threeMarks countable_threeMarks R (v ^ 2)) j k
  have hprod : IsQuantumBracelet.IsProduct HalfPlaneBand.halfPlaneOrientation
      MullerSanity.threeMarks R (v ^ 2) (Finsupp.single nearCurve j + Finsupp.single farCurve k)
      ((j * k : ℕ) : ℤ) (mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
            (farArc pt_mem_threeMarks) ^ k *
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
            (nearArc pt_mem_threeMarks) ^ j) :=
    (isProduct_nearCurve_add_farCurve_iff R (v ^ 2) hj hk _ _).2
      (Or.inr ⟨by push_cast; rfl, rfl⟩)
  constructor
  · rintro ⟨-, -, -, h⟩
    rw [h _ _ hprod, zpow_natCast]
  · rintro rfl
    refine ⟨surfaceSetting_threeMarks, isIntegerLamination_nearCurve_add_farCurve hj hk, ⟨_, _, hprod⟩, fun n y hy => ?_⟩
    rw [isProduct_nearCurve_add_farCurve_iff R (v ^ 2) hj hk] at hy
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hcomm, smul_smul, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
      congr 2
      rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add]
      congr 1
      push_cast
      ring
    · rw [← Nat.cast_mul, zpow_natCast]

/-- **The class does not depend on the order.**  The class of Muller of the near arc with
weight `j` and the far arc with weight `k` is also `v ^ (-(j k)) • a ^ j * b ^ k`: the two
orders of the factors give one element, the power of `v` of the one order being the inverse of
the power of `v` of the other. -/
theorem isBraceletClass_nearCurve_add_farCurve_iff' (R : Type*) [CommRing R] (v : Rˣ) {j k : ℕ}
    (hj : j ≠ 0) (hk : k ≠ 0)
    (x : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)) :
    IsBraceletClass HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R v
        (Finsupp.single nearCurve j + Finsupp.single farCurve k) x ↔
      x = (((v ^ (j * k))⁻¹ : Rˣ) : R) • (
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
            (nearArc pt_mem_threeMarks) ^ j *
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
            (farArc pt_mem_threeMarks) ^ k) := by
  rw [isBraceletClass_nearCurve_add_farCurve_iff R v hj hk, EndOrder.pow_mul_pow_eq_smul
    (mk_nearArc_mul_mk_farArc pt_mem_threeMarks countable_threeMarks R (v ^ 2)) j k, smul_smul,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  have h : (v ^ (j * k))⁻¹ * (v ^ 2) ^ (j * k) = v ^ (j * k) := by
    rw [← pow_mul, two_mul, pow_add, inv_mul_cancel_left]
  rw [h]

/-- **For two arcs with the weights `1` the class is `v` times the quantum bracelet**: the
exponents of the two products of the near arc and the far arc are `-1` and `1`, and the class
of Muller `v • b * a` of the two arcs is `v` times their quantum bracelet `b * a`. -/
theorem isBraceletClass_smul_iff_isQuantumBracelet_nearCurve_add_farCurve (R : Type*)
    [CommRing R] (v : Rˣ)
    (x : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)) :
    IsBraceletClass HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R v
        (Finsupp.single nearCurve 1 + Finsupp.single farCurve 1) ((v : R) • x) ↔
      IsQuantumBracelet HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
        (Finsupp.single nearCurve 1 + Finsupp.single farCurve 1) x :=
  isBraceletClass_smul_iff_isQuantumBracelet_of_odd _ _ R v (fun n y hy => by
    rw [isProduct_nearCurve_add_farCurve_iff R (v ^ 2) one_ne_zero one_ne_zero] at hy
    rcases hy with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩) x

/-- The unit `i` of the ring `(ℤ/3)[i]`, in which `i ^ 2 = -1` and `3 = 0`. -/
def gaussUnit : (QuadraticAlgebra (ZMod 3) (-1) 0)ˣ :=
  ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩

/-- Something that fails: over the ring `(ℤ/3)[i]` at `v = i`, where `q = -1`, the quantum
bracelet `b * a` of the near arc and the far arc with weight `1` is not their class of Muller:
the class is `i • b * a`, a different element. -/
theorem not_isBraceletClass_mk_farArc_mul_mk_nearArc :
    ¬ IsBraceletClass HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks
      (QuadraticAlgebra (ZMod 3) (-1) 0) gaussUnit
      (Finsupp.single nearCurve 1 + Finsupp.single farCurve 1) (
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks
            (QuadraticAlgebra (ZMod 3) (-1) 0) (gaussUnit ^ 2) (farArc pt_mem_threeMarks) *
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks
            (QuadraticAlgebra (ZMod 3) (-1) 0) (gaussUnit ^ 2) (nearArc pt_mem_threeMarks)) := by
  rw [isBraceletClass_nearCurve_add_farCurve_iff _ _ one_ne_zero one_ne_zero, mul_one, pow_one,
    pow_one, pow_one]
  intro h
  have hq : ((gaussUnit ^ 2 : (QuadraticAlgebra (ZMod 3) (-1) 0)ˣ) :
      QuadraticAlgebra (ZMod 3) (-1) 0) = -1 := by decide
  have hne := mk_stack_nearArc_farArc_ne pt_mem_threeMarks countable_threeMarks
    (fun _ hy => hy.1) HalfPlaneBand.halfPlaneOrientation
    (R := QuadraticAlgebra (ZMod 3) (-1) 0) (q := gaussUnit ^ 2) hq (by decide)
  rw [← mk_mul_mk, ← mk_mul_mk, mk_nearArc_mul_mk_farArc pt_mem_threeMarks countable_threeMarks
    (QuadraticAlgebra (ZMod 3) (-1) 0) (gaussUnit ^ 2), hq] at hne
  refine hne ?_
  have h2 : ((gaussUnit : (QuadraticAlgebra (ZMod 3) (-1) 0)ˣ) :
      QuadraticAlgebra (ZMod 3) (-1) 0) * gaussUnit = -1 := by decide
  conv_rhs => rw [h, h, smul_smul, h2]

end TwoArcsClass

/-! ### The class of Muller is invariant under the bar involution -/

section BarInvariance

open MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {P : Set S}

omit [FiniteDimensional ℝ E] in
/-- For two bands with end locus on the boundary the exponent of the ends of the lower against
those of the upper is opposite to that of the upper against those of the lower. -/
theorem crossExponent_swap (hPb : P ⊆ I.boundary S) {T T' : MarkedTangle I P} {γ γ' : ℝ → S}
    {η η' : ℝ → ℝ} {r r' : ℝ} (hT : IsQuantumBracelet.IsBandOver T γ η r)
    (hT' : IsQuantumBracelet.IsBandOver T' γ' η' r') :
    IsQuantumBracelet.crossExponent o P γ' γ = -IsQuantumBracelet.crossExponent o P γ γ' := by
  classical
  have hcont : ∀ {T : MarkedTangle I P} {δ : ℝ → S} {θ : ℝ → ℝ} {s : ℝ},
      IsQuantumBracelet.IsBandOver T δ θ s → ∀ b, IsQuantumBracelet.endGerm δ b 0 ∈ P →
      ContinuousOn (IsQuantumBracelet.endGerm δ b) (Icc 0 (1 / 2)) ∧
        ∀ u ∈ Ioc (0 : ℝ) (1 / 2),
          IsQuantumBracelet.endGerm δ b u ≠ IsQuantumBracelet.endGerm δ b 0 := by
    intro T δ θ s h b hb
    refine ⟨(continuousOn_endGerm (mem_and_continuousOn_of_isBandOver h ?_ hPb).2.2 b).mono
      (Icc_subset_Icc le_rfl (by norm_num)), fun u hu e => ?_⟩
    · cases b <;> simp_all [IsQuantumBracelet.endGerm]
    · exact (endGerm_mem_of_isBandOver hPb h b ⟨hu.1, by linarith [hu.2]⟩).2 (e.symm ▸ hb)
  simp only [IsQuantumBracelet.crossExponent]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b' _ => ?_
  by_cases h : IsQuantumBracelet.endGerm γ b 0 ∈ P ∧
      IsQuantumBracelet.endGerm γ b 0 = IsQuantumBracelet.endGerm γ' b' 0
  · obtain ⟨hm, he⟩ := h
    rw [if_pos ⟨he ▸ hm, he.symm⟩, if_pos ⟨hm, he⟩, ← he]
    have hc := hcont hT b hm
    have hc' := hcont hT' b' (he ▸ hm)
    exact endPairExponent_swap o (by norm_num) hc.1 hc'.1 rfl he.symm hc.2
      (fun u hu => he.symm ▸ hc'.2 u hu)
  · have h' : ¬ (IsQuantumBracelet.endGerm γ' b' 0 ∈ P ∧
        IsQuantumBracelet.endGerm γ' b' 0 = IsQuantumBracelet.endGerm γ b 0) :=
      fun h' => h ⟨h'.2 ▸ h'.1, h'.2.symm⟩
    rw [if_neg h, if_neg h', neg_zero]

omit [FiniteDimensional ℝ E] in
/-- Turning a band upside down changes the sign of the exponent of its two ends. -/
theorem selfExponent_neg (hPb : P ⊆ I.boundary S) {T : MarkedTangle I P} {γ : ℝ → S}
    {η : ℝ → ℝ} {r : ℝ} (hT : IsQuantumBracelet.IsBandOver T γ η r) :
    IsQuantumBracelet.selfExponent o P γ (fun t => -η t) =
      -IsQuantumBracelet.selfExponent o P γ η := by
  classical
  by_cases h : γ 0 ∈ P ∧ γ 1 = γ 0
  · have hne := height_ne_of_isBandOver hPb hT h.1 h.2
    have hc : ∀ b, ContinuousOn (IsQuantumBracelet.endGerm γ b) (Icc 0 (1 / 2)) ∧
        ∀ u ∈ Ioc (0 : ℝ) (1 / 2), IsQuantumBracelet.endGerm γ b u ≠ γ 0 := fun b =>
      ⟨(continuousOn_endGerm (mem_and_continuousOn_of_isBandOver hT (Or.inl h.1) hPb).2.2 b).mono
        (Icc_subset_Icc le_rfl (by norm_num)), fun u hu e =>
        (endGerm_mem_of_isBandOver hPb hT b ⟨hu.1, by linarith [hu.2]⟩).2 (e.symm ▸ h.1)⟩
    have hsw := endPairExponent_swap o (by norm_num : (0 : ℝ) < 1 / 2) (hc false).1 (hc true).1
      (endGerm_false γ 0) (by rw [endGerm_true, sub_zero, h.2]) (hc false).2 (hc true).2
    simp only [IsQuantumBracelet.selfExponent, if_pos h]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [if_pos (neg_lt_neg hlt), if_neg (not_lt.2 hlt.le), hsw, neg_neg]
    · rw [if_neg (not_lt.2 (neg_le_neg hlt.le)), if_pos hlt, hsw]
  · simp [IsQuantumBracelet.selfExponent, h]

/-- An additive map that reverses products, keeps `1` and is semilinear commutes with the
Chebyshev polynomials. -/
theorem map_aeval_chebyshevC {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {F : A →+ A}
    (hanti : ∀ x y, F (x * y) = F y * F x) (h1 : F 1 = 1) (a : A) (n : ℕ) :
    F (Polynomial.aeval a (Polynomial.Chebyshev.C R n)) =
      Polynomial.aeval (F a) (Polynomial.Chebyshev.C R n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.cast_zero, Polynomial.Chebyshev.C_zero, map_ofNat]
    rw [← one_add_one_eq_two, map_add, h1]
  | one => simp
  | more n ih ih' =>
    push_cast at ih' ⊢
    have e : F (Polynomial.aeval a (Polynomial.X : Polynomial R)) =
        Polynomial.aeval (F a) (Polynomial.X : Polynomial R) := by simp
    rw [Polynomial.Chebyshev.C_add_two, map_sub, map_mul, map_sub, hanti, ih', ih, e, ← map_mul,
      mul_comm, ← map_sub]

/-- **The class of Muller is bar-invariant.**  Let `σ` send `v` to `v⁻¹` and let `F` be the map
of the skein algebra that turns every tangle upside down, semilinear along `σ` and reversing
products.  Then `F` fixes the class of Muller of the bracelet of every integer lamination.  This
fixes the sign of the exponent: with the opposite sign the normalised products would not be
fixed. -/
theorem mirror_eq_self_of_isBraceletClass {R : Type*} [CommRing R] {v : Rˣ} {σ : R →+* R}
    (hv : σ (v : R) = ((v⁻¹ : Rˣ) : R))
    {F : MullerSkein o P R (v ^ 2) →+ MullerSkein o P R (v ^ 2)}
    (hmk : ∀ T, F (mk o P R (v ^ 2) T) = mk o P R (v ^ 2) T.reflect)
    (hsmul : ∀ (r : R) x, F (r • x) = σ r • F x) (hanti : ∀ x y, F (x * y) = F y * F x)
    (h1 : F 1 = 1) {μ : Set S →₀ ℕ} {x : MullerSkein o P R (v ^ 2)}
    (hx : IsBraceletClass o P R v μ x) : F x = x := by
  classical
  obtain ⟨⟨-, -, hPb⟩, -, ⟨n, y, hy⟩, hval⟩ := hx
  obtain ⟨k, C, γ, η, r, T, hl, hT, hn, hyeq⟩ := id hy
  have hpow : ∀ (a : MullerSkein o P R (v ^ 2)) (m : ℕ), F (a ^ m) = F a ^ m := fun a m => by
    induction m with
    | zero => simp [h1]
    | succ m ih => rw [pow_succ' a m, hanti, ih, ← pow_succ (F a) m]
  have hprod : ∀ l : List (MullerSkein o P R (v ^ 2)), F l.prod = (l.reverse.map F).prod := by
    intro l
    induction l with
    | nil => simp [h1]
    | cons a l ih => simp [hanti, ih]
  have hy' : IsQuantumBracelet.IsProduct o P R (v ^ 2) μ (-n) (F y) := by
    refine ⟨k, fun i => C i.rev, fun i => γ i.rev, fun i t => -η i.rev t, fun i => r i.rev,
      fun i => (T i.rev).reflect, ?_, fun i => ⟨(hT _).1, isBandOver_reflect (hT _).2⟩, ?_, ?_⟩
    · refine List.Perm.trans ?_ hl
      rw [show (List.ofFn fun i => C i.rev) = (List.ofFn C).reverse from
        List.ext_getElem (by simp) fun i h₁ h₂ => by
          simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
          congr 1
          exact Fin.ext (by simp [Fin.val_rev]; omega)]
      exact List.reverse_perm _
    · rw [hn]
      simp only [IsQuantumBracelet.exponent, Finset.sum_add_distrib, neg_add]
      congr 1
      · rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
        simp only [Fin.revPerm_apply, Fin.rev_rev, selfExponent_neg hPb (hT i).2, mul_neg]
      · rw [← Finset.sum_neg_distrib, Finset.sum_comm' (t' := Finset.univ)
          (s' := fun j => Finset.Iio j) (by simp)]
        simp only [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
        refine Finset.sum_nbij' Fin.rev Fin.rev (by simp [Fin.lt_rev_iff])
          (by simp [Fin.lt_rev_iff]) (by simp) (by simp) fun j _ => ?_
        simp only [Fin.revPerm_apply, Fin.rev_rev, crossExponent_swap hPb (hT j).2 (hT i).2]
        ring
    · rw [hyeq, hprod]
      congr 1
      apply List.ext_getElem (by simp)
      intro i h₁ h₂
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
      have e : (⟨k - 1 - i, by simp at h₂; omega⟩ : Fin k) =
          (⟨i, by simpa using h₂⟩ : Fin k).rev := Fin.ext (by simp [Fin.val_rev]; omega)
      rw [e]
      split_ifs
      · rw [map_aeval_chebyshevC hanti h1, hmk]
      · rw [hpow, hmk]
  have hσ : σ ((v ^ n : Rˣ) : R) = ((v ^ (-n) : Rˣ) : R) := by
    have h : Units.map (σ : R →* R) v = v⁻¹ := Units.ext hv
    have h2 := congrArg (fun u : Rˣ => ((u ^ n : Rˣ) : R)) h
    rw [zpow_neg, ← inv_zpow]
    simpa [← map_zpow] using h2
  rw [hval n y hy, hsmul, hσ, ← hval (-n) (F y) hy', hval n y hy]

/-- **The bar involution exists and fixes every class of Muller.**  For every endomorphism `σ` of
the ground ring with `σ v = v⁻¹` the skein algebra at `q = v ^ 2` has a semilinear map that
reverses products, turns tangles upside down and fixes the classes of Muller of all bracelets. -/
theorem exists_mirror_fixing_braceletClass {R : Type*} [CommRing R] {v : Rˣ} {σ : R →+* R}
    (hv : σ (v : R) = ((v⁻¹ : Rˣ) : R)) :
    ∃ F : MullerSkein o P R (v ^ 2) →+ MullerSkein o P R (v ^ 2),
      (∀ T, F (mk o P R (v ^ 2) T) = mk o P R (v ^ 2) T.reflect) ∧
      (∀ x y, F (x * y) = F y * F x) ∧
      ∀ (μ : Set S →₀ ℕ) x, IsBraceletClass o P R v μ x → F x = x := by
  have hq : σ ((v ^ 2 : Rˣ) : R) = (((v ^ 2)⁻¹ : Rˣ) : R) := by
    rw [Units.val_pow_eq_pow_val, map_pow, hv, ← Units.val_pow_eq_pow_val, inv_pow]
  obtain ⟨F, hmk, hsmul, hanti, h1⟩ := exists_mirror o P σ hq
  exact ⟨F, hmk, hanti, fun μ x hx =>
    mirror_eq_self_of_isBraceletClass hv hmk hsmul hanti h1 hx⟩

end BarInvariance

end QuantumBraceletSanity
