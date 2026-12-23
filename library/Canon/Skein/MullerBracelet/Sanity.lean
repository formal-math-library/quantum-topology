/-
Tests for lifts of curves, bracelets and the specialisation of the quantum parameter in the skein
algebra of a marked surface.
-/
import Canon.Skein.MullerBracelet
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.Lemmas.Skein.MullerBaseChange
import Canon.Lemmas.Skein.MullerEmptyBracelet
import Canon.Lemmas.Skein.MullerEnds
import Canon.Lemmas.Skein.MarkedHalfPlane
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Lemmas.Skein.HalfPlaneBall
import Canon.Lemmas.Skein.TorusSlopeBand
import Canon.Lemmas.Skein.TangleStack
import Canon.Lemmas.Skein.VerticalLoopLift
import Canon.Lemmas.Skein.VerticalArcLift
import Canon.Lemmas.Skein.StackCommute
import Canon.Lemmas.Skein.HalfPlaneArcsCommute
import Canon.Lemmas.Skein.HalfPlaneArcOrder
import Canon.Lemmas.MarkedSurface.HalfPlaneGraphArc
import Canon.Skein.Muller.Sanity
import Canon.MarkedSurface.Lamination.Sanity
import Canon.Surface.Torus
import Canon.Algebra.PositiveBasis.Sanity
import Mathlib.Topology.Separation.Connected

/-!
# Tests for lifts of curves, bracelets and the specialisation

Lifts of curves.

* Properties: the curve is the projection of its lift, so it is determined by the lift; a lift
  covers its curve once, the points of the tangle over a point outside the marked points forming
  an interval; the tangle of a vertical band over an arc, and the link tangle of a vertical band
  over a closed curve that is run through once, are lifts; a lift of a curve without marked
  points is isotopic to the tangle `C × [-1, 1]`, so that all the lifts of a loop have the same
  isotopy class; the same holds for the lifts of an arc between two different marked points on
  the boundary.
* Real examples: the U-turn over the arc `t ↦ (t (1 - t), t)` of the half-plane with two marked
  points; the teardrop, with two ends at different heights over one marked point; the cylinder
  over the unit circle of the plane; the vertical band over the loop `Circle × {1}` of the torus.
* Things that fail: the empty tangle, which is a lift of no curve; two tangles stacked over a
  common point outside the marked points, such as two copies of the cylinder over the unit
  circle.

Products of bracelet factors (`Skein.MullerSkein.IsBraceletProduct`), for every weighted
collection of curves, an integer lamination or not.

* Values: the empty collection has the product `1` only; a single arc with weight `k` has the
  products `⟨C⟩ ^ k`; a single loop with weight `1` has the products `⟨C⟩` and with weight `2`
  the products `⟨C⟩ ^ 2 - 2`; a loop with a weight has at most one product, the class of a loop
  being the same for all its lifts, and so has an arc between two different marked points on
  the boundary; the products of a loop with the weights `m > k ≥ 1` multiply to the sum of its
  products with the weights `m + k` and `m - k`, and the square of its product with the weight
  `m` is its product with the weight `2 m` plus `2`, as `T_m T_k = T_(m+k) + T_(m-k)`; the
  class of a loop commutes with the class of every tangle whose projection is disjoint from it,
  so a collection of pairwise disjoint loops has at most one product; when the marked points
  are finitely many, on the boundary, the classes of two tangles with disjoint projections
  commute, so a collection in which no marked point lies on two curves, and whose arcs join
  different marked points, has at most one product.
* Real examples: the powers of the U-turn, the only products of its arc, whatever the heights
  of the ends; the unit circle of the plane with weight `2`, whose only product is
  `⟨K⟩ ^ 2 - 2` for the cylinder `K` over the circle; the loop `Circle × {1}` of the torus with
  a weight `n ≥ 1`, whose only product is `T_n` of the class of its vertical band; the
  teardrop, whose products vanish; two arcs of the half-plane with one common marked point,
  each with weight `1`, whose classes `a` and `b` satisfy `a * b = q • (b * a)` and whose
  products are exactly `b * a` and `q • (b * a)`.
* Things that fail: `0` is not a product of the empty collection when the algebra is not zero;
  the empty set with a positive weight has no product.
* The choice left open: a collection with arcs may have several products, but only through the
  order of the arcs at a common marked point and the order of the two ends of an arc that
  returns to its marked point; in the example of the two arcs they differ by powers of `q`,
  and over the integers modulo `3` at `q = -1` they are two different elements.

Bracelets (`Skein.MullerSkein.IsBracelet`): the products of the bracelet factors of an integer
lamination.

* Values: the bracelets of an integer lamination are its products of bracelet factors, and a
  collection that is no integer lamination has no bracelet; the empty lamination has the
  bracelet `1` only; a single loop or arc with a weight has bracelets exactly when it is an
  irreducible diagram that is connected away from the marked points, and they are the elements
  `T_k(⟨C⟩)` for a loop and `⟨C⟩ ^ k` for an arc; the product rule
  `T_m T_k = T_(m+k) + T_(m-k)` for the bracelets of a loop; an integer lamination without
  arcs has at most one bracelet, and so has an integer lamination of a marked surface with its
  marked points on the boundary in which no marked point lies on two curves and whose arcs join
  different marked points.
* Real examples: the loop `Circle × {1}` of the torus with a weight `n ≥ 1` is an integer
  lamination whose only bracelet is `T_n` of the class of its vertical band, for every
  orientation of the torus and so for the standard one `Surface.torusOrientation`; for the
  weights `1` and `2` these are `⟨K⟩` and `⟨K⟩ ^ 2 - 2`; the arc `t ↦ (t (1 - t), t)` of the
  half-plane with two marked points on its boundary, with a weight `k ≥ 1`, is an integer
  lamination whose only bracelet is the `k`-th power of the class of a U-turn over it, whatever
  the heights of the ends of the U-turn; two arcs of the half-plane with one common marked
  point, each with weight `1`, form an integer lamination whose bracelets are exactly `b * a`
  and `q • (b * a)`, for the classes `a` and `b` of the two arcs.
* Things that fail: the unit circle of the plane, which bounds a disc, has no bracelet,
  although `⟨K⟩ ^ 2 - 2` is a product of its bracelet factors for the weight `2`; two parallel
  loops of the torus, each with weight `1`, have no bracelet; `0` is not a bracelet of the
  empty lamination when the algebra is not zero; the empty set with a positive weight has no
  bracelet.
* The choice left open: the two bracelets of the two arcs of the half-plane with one common
  marked point differ by a power of `q`; over the integers modulo `3` at `q = -1` they are
  two different elements, and at `q = 1` they are one element.  The bracelets of the integer
  laminations have a set of representatives modulo powers of `q`, and if one set of
  representatives is a positive basis over `ℤ[q, q⁻¹]` then so is every other one.

The specialisation: its value does not depend on the combination of tangles that represents an
element, because the relations at the variable `q` go to the relations at `a`; it is additive,
keeps the classes of tangles, evaluates the coefficients, sends `q` to `a` and kills the
multiples of `q - a`; it is a surjective homomorphism of rings, the only additive map with
these values; it commutes with polynomials and sends bracelets to bracelets.
Specialised to `q = ±1`, crossings need not be recorded: the crossing and the mirrored crossing
of two arcs of the half-plane, two tangles over one diagram whose classes differ by `q - q⁻¹`
times the difference of the two smoothings, have the same image under the specialisation at a
unit `a` with `a² = 1`.
-/

namespace MullerBraceletSanity

open scoped Manifold ContDiff LaurentPolynomial
open Set Skein

/-! ### Lifts of curves -/

section CurveLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- The curve under a lift is the projection of the tangle to the surface. -/
theorem image_fst_of_isCurveLift {T : StatedTangle I X L} {C : Set S} (h : T.IsCurveLift C) :
    Prod.fst '' T.1.1 = C := by
  obtain ⟨γ, η, r, hr, hC, -, hT, -⟩ := h
  rw [hT, ← hC, image_verticalBand_bandRect _ _ hr]
  ext z
  constructor
  · rintro ⟨p, ⟨t, ht, e, -⟩, rfl⟩
    exact ⟨t, ht, e.symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(γ t, η t), ⟨t, ht, rfl, by simp [hr.le]⟩, rfl⟩

/-- The curve under a lift is determined by the lift. -/
theorem isCurveLift_unique {T : StatedTangle I X L} {C C' : Set S} (h : T.IsCurveLift C)
    (h' : T.IsCurveLift C') : C = C' :=
  (image_fst_of_isCurveLift h).symm.trans (image_fst_of_isCurveLift h')

/-- A lift covers its curve once, without crossings: over every point of the surface outside
the end locus, the points of the tangle form an interval of the vertical line. -/
theorem ordConnected_of_isCurveLift {T : StatedTangle I X L} {C : Set S} (h : T.IsCurveLift C)
    {z : S} (hz : z ∉ X) : {k : ℝ | (z, k) ∈ T.1.1}.OrdConnected := by
  obtain ⟨γ, η, r, hr, -, hinj, hT, hp⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hends : γ 0 = γ 1 → z = γ 0 → η 0 = η 1 := by
    intro e ez
    rcases hp with hloop | harc
    · have := VerticalBandFamily.periodic_height hloop.1.1 0
      rw [zero_add] at this
      exact this.symm
    · have hX : (verticalBand γ η r (0, 0)).1 ∈ X :=
        (harc.2.1 0 0 (by simp) 0 ⟨by norm_num, by norm_num⟩).1
      exact absurd (ez ▸ hX) hz
  rw [hT, image_verticalBand_bandRect _ _ hr]
  by_cases hex : ∃ t ∈ Icc (0 : ℝ) 1, z = γ t
  · obtain ⟨t, ht, rfl⟩ := hex
    have : {k : ℝ | (γ t, k) ∈ {p : S × ℝ | ∃ t ∈ Icc (0 : ℝ) 1, p.1 = γ t ∧ |p.2 - η t| ≤ r}} =
        Icc (η t - r) (η t + r) := by
      ext k
      simp only [mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨t', ht', e, hk⟩
        have hη : η t = η t' := by
          rcases hinj t ht t' ht' e with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact hends e rfl
          · exact (hends e.symm e).symm
        rw [abs_le, ← hη] at hk
        constructor <;> linarith [hk.1, hk.2]
      · rintro ⟨hk1, hk2⟩
        exact ⟨t, ht, rfl, abs_le.2 ⟨by linarith, by linarith⟩⟩
    rw [this]
    exact ordConnected_Icc
  · have : {k : ℝ | (z, k) ∈ {p : S × ℝ | ∃ t ∈ Icc (0 : ℝ) 1, p.1 = γ t ∧ |p.2 - η t| ≤ r}} =
        ∅ := by
      ext k
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨t, ht, e, -⟩
      exact hex ⟨t, ht, e⟩
    rw [this]
    exact ordConnected_empty

/-- The empty tangle is not a lift of any curve: a lift has one component. -/
theorem not_isCurveLift_empty (C : Set S) : ¬ (StatedTangle.empty I X L).IsCurveLift C := by
  rintro ⟨γ, η, r, -, -, -, hT, -⟩
  have hmem : verticalBand γ η r (0, 0) ∈ (StatedTangle.empty I X L).1.1 := by
    rw [hT]
    exact ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩
  exact hmem

/-- Two tangles stacked on each other are not a lift of any curve, if both have a point over
the same point of the surface outside the end locus: parallel copies of a curve, or two curves
that cross, are not covered once. -/
theorem not_isCurveLift_stack {T₁ T₂ : StatedTangle I X L} {z : S} (hz : z ∉ X)
    (h₁ : z ∈ Prod.fst '' T₁.1.1) (h₂ : z ∈ Prod.fst '' T₂.1.1) (C : Set S) :
    ¬ (T₁.stack T₂).IsCurveLift C := by
  intro h
  obtain ⟨⟨z₁, a⟩, ha, rfl⟩ := h₁
  obtain ⟨⟨z₂, b⟩, hb, e⟩ := h₂
  simp only at e
  subst e
  have hup : Height.up a ∈ {h : ℝ | (z₂, h) ∈ (T₁.stack T₂).1.1} :=
    Or.inl ⟨(z₂, a), ha, rfl⟩
  have hdown : Height.down b ∈ {h : ℝ | (z₂, h) ∈ (T₁.stack T₂).1.1} :=
    Or.inr ⟨(z₂, b), hb, rfl⟩
  have h0 : (0 : ℝ) ∈ {h : ℝ | (z₂, h) ∈ (T₁.stack T₂).1.1} :=
    (ordConnected_of_isCurveLift h hz).out hdown hup
      ⟨(Height.down_neg b).le, (Height.up_pos a).le⟩
  rcases h0 with ⟨p, -, e⟩ | ⟨p, -, e⟩
  · exact (Height.up_pos p.2).ne' (congrArg Prod.snd e)
  · exact (Height.down_neg p.2).ne (congrArg Prod.snd e)

/-- The tangle of one vertical band over an arc `γ` that passes through no point twice, except
that its two end points may coincide, is a lift of the arc. -/
theorem isCurveLift_arcTangle {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r))
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ t = γ t' →
      t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0))
    (ε₁ ε₂ : L) : (arcTangle h ε₁ ε₂).IsCurveLift (γ '' Icc 0 1) :=
  ⟨γ, η, r, hr, rfl, hinj, arcTangle_bands h ε₁ ε₂, Or.inr h⟩

/-- The link tangle of one vertical band over a closed curve `γ` that is run through once is a
lift of the curve. -/
theorem isCurveLift_linkTangle {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ η r))
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) :
    (linkTangle X L hb).IsCurveLift (range γ) :=
  ⟨γ, η, r, hr, image_Icc_eq_range_of_periodic (VerticalBandFamily.periodic_curve hb),
    fun _ ht _ ht' e => eq_or_ends_of_exists_int hinj ht ht' e,
    bandSet_verticalBand_eq_image hr (VerticalBandFamily.periodic_curve hb)
      (VerticalBandFamily.periodic_height hb),
    Or.inl (isTangleParam_of_isBandFamily hb _)⟩

/-- **The lifts of a loop are all isotopic to one tangle.**  A lift of a curve `C` that misses
the end locus is isotopic to the tangle without ends whose points are those of `C × [-1, 1]`:
the height function and the width chosen for the lift do not matter, nor does the
parametrisation of the curve. -/
theorem exists_isotopic_prod_Icc_of_isCurveLift {T : StatedTangle I X L} {C : Set S}
    (h : T.IsCurveLift C) (hC : C ∩ X = ∅) :
    ∃ U : StatedTangle I X L, U.1.1 = C ×ˢ Icc (-1 : ℝ) 1 ∧ (∀ l, U.1.2 l = ∅) ∧
      T.IsotopicB U := by
  obtain ⟨γ, η, r, hr, hγC, hinj, hT, hloop | harc⟩ := h
  · have hb := hloop.1.1
    have hγp := VerticalBandFamily.periodic_curve hb
    have hηp := VerticalBandFamily.periodic_height hb
    obtain ⟨hb', hiso⟩ := StatedTangle.isotopic_linkTangle_of_verticalBand (X := X) (L := L)
      (T := T) hr hb (fun t t' e => exists_int_of_periodic_of_eq hγp hinj e)
      (hT.trans (bandSet_verticalBand_eq_image hr hγp hηp).symm)
    refine ⟨linkTangle X L hb', ?_, fun l => rfl, hiso⟩
    change bandSet _ = _
    rw [bandSet_verticalBand_zero_one, ← image_Icc_eq_range_of_periodic hγp, hγC]
  · have hX : (verticalBand γ η r (0, 0)).1 ∈ X :=
      (harc.2.1 0 0 (by simp) 0 ⟨by norm_num, by norm_num⟩).1
    have hmem : γ 0 ∈ C ∩ X :=
      ⟨hγC ▸ mem_image_of_mem γ (left_mem_Icc.2 zero_le_one), hX⟩
    rw [hC] at hmem
    exact hmem.elim

/-- Two lifts of a curve that misses the end locus have the same isotopy class. -/
theorem class_eq_of_isCurveLift {T U : StatedTangle I X L} {C : Set S} (hT : T.IsCurveLift C)
    (hU : U.IsCurveLift C) (hC : C ∩ X = ∅) :
    (Quot.mk _ T : StatedTangle.Class I X L) = Quot.mk _ U := by
  obtain ⟨T', hT1, hT2, hTi⟩ := exists_isotopic_prod_Icc_of_isCurveLift hT hC
  obtain ⟨U', hU1, hU2, hUi⟩ := exists_isotopic_prod_Icc_of_isCurveLift hU hC
  have e : T' = U' := Subtype.ext (Prod.ext (hT1.trans hU1.symm)
    (funext fun l => (hT2 l).trans (hU2 l).symm))
  exact (Quot.sound hTi).trans ((congrArg (Quot.mk _) e).trans (Quot.sound hUi).symm)

/-- **The lifts of an arc between two different marked points are all isotopic to one tangle.**
Let the end locus lie on the boundary of the surface, and let the curve `C` contain two points
of the end locus that lie in different connected components of it: for a finite end locus, two
different marked points.  Then a lift of `C` is isotopic to the tangle whose points are those of
`C × [-1, 1]`: the heights chosen for the arc do not matter, nor does its parametrisation. -/
theorem exists_isotopic_prod_Icc_of_isCurveLift_arc (hXb : X ⊆ I.boundary S)
    {T : StatedTangle I X Unit} {C : Set S} (h : T.IsCurveLift C) {a b : S} (ha : a ∈ C ∩ X)
    (hb : b ∈ C ∩ X) (hab : connectedComponentIn X a ≠ connectedComponentIn X b) :
    ∃ U : StatedTangle I X Unit, U.1.1 = C ×ˢ Icc (-1 : ℝ) 1 ∧ T.IsotopicB U := by
  obtain ⟨γ, η, r, hr, hγC, hinj, hT, hloop | harc⟩ := h
  · obtain ⟨t, -, e⟩ : a ∈ γ '' Icc 0 1 := hγC ▸ ha.1
    have hint := VerticalBandFamily.isInteriorPoint_curve hloop.1.1 t
    rw [e] at hint
    exact absurd (hXb ha.2) ((I.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint)
  · have hend : ∀ x ∈ C ∩ X, x = γ 0 ∨ x = γ 1 := by
      rintro x ⟨hxC, hxX⟩
      obtain ⟨t, ht, rfl⟩ : x ∈ γ '' Icc 0 1 := hγC ▸ hxC
      rcases (VerticalArcTangle.curve_mem_boundary_iff harc ht).1 (hXb hxX) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hcomp : connectedComponentIn X (γ 0) ≠ connectedComponentIn X (γ 1) := by
      rcases hend a ha with rfl | rfl <;> rcases hend b hb with rfl | rfl
      · exact absurd rfl hab
      · exact hab
      · exact hab.symm
      · exact absurd rfl hab
    have hne : γ 0 ≠ γ 1 := fun e => hcomp (by rw [e])
    have hinj' : InjOn γ (Icc 0 1) := by
      intro t ht t' ht' e
      rcases hinj t ht t' ht' e with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact absurd e hne
      · exact absurd e.symm hne
    obtain ⟨h', hiso⟩ := isotopic_arcTangle_verticalBand_zero_one hr harc hinj' hcomp () ()
    have hTe : T = arcTangle harc () () :=
      StatedTangle.ext_of_fst_eq (hT.trans (arcTangle_bands harc () ()).symm)
    refine ⟨arcTangle h' () (), ?_, hTe ▸ hiso⟩
    rw [arcTangle_bands, image_verticalBand_zero_one, hγC]

end CurveLift


/-! ### Examples of lifts -/

section Examples

open MarkedHalfPlane

/-- A real example: the U-turn, the vertical arc over the arc `t ↦ (t (1 - t), t)` of the
half-plane that joins the two marked points, is a lift of this arc. -/
theorem isCurveLift_uTurn (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) :
    (uTurn h₀ h₁ hh).IsCurveLift (arch id '' Icc 0 1) :=
  isCurveLift_arcTangle (by norm_num) _
    (fun _ _ _ _ e => Or.inl (injective_arch_id e)) () ()

/-- A real example with two ends over one marked point: the teardrop, the vertical arc over the
closed curve `t ↦ (t (1 - t), t (1 - t) (1 - 2 t))` that leaves the marked point `(0, 0)` and
comes back to it at another height, is a lift of this curve. -/
theorem isCurveLift_teardrop :
    teardrop.IsCurveLift (arch teardropCoord '' Icc 0 1) :=
  isCurveLift_arcTangle (by norm_num) _ (fun _ ht _ ht' e => arch_teardropCoord_eq ht ht' e) () ()

/-- The unit circle of the plane is the curve `t ↦ exp (2πit)`. -/
theorem range_circleCurve : range CircleBand.curve = Metric.sphere (0 : ℂ) 1 := by
  rw [CircleBand.range_curve]
  ext z
  simp

/-- A real example of a loop: the cylinder of half-height `1` over the unit circle of the plane
is a lift of the unit circle. -/
theorem isCurveLift_circle (X : Set ℂ) :
    (linkTangle X Unit CircleBand.isBandFamily_band).IsCurveLift (Metric.sphere (0 : ℂ) 1) := by
  rw [← range_circleCurve]
  exact isCurveLift_linkTangle (γ := CircleBand.curve) (η := fun _ => 0) one_pos
    CircleBand.isBandFamily_band fun _ _ e => CircleBand.curve_eq_imp e

/-- Two copies of the cylinder over the unit circle, stacked on each other, are not a lift of
the unit circle: they cover it twice. -/
theorem not_isCurveLift_stack_circle :
    ¬ ((linkTangle (∅ : Set ℂ) Unit CircleBand.isBandFamily_band).stack
      (linkTangle (∅ : Set ℂ) Unit CircleBand.isBandFamily_band)).IsCurveLift
        (Metric.sphere (0 : ℂ) 1) := by
  have h1 : (1 : ℂ) ∈
      Prod.fst '' (linkTangle (∅ : Set ℂ) Unit CircleBand.isBandFamily_band).1.1 := by
    rw [image_fst_of_isCurveLift (isCurveLift_circle ∅)]
    simp
  exact not_isCurveLift_stack (notMem_empty _) h1 h1 _

/-- The vertical band of height `0` and half-width `1` over the loop `Circle × {1}` of the torus,
run through once by `Torus.slopeParam 1 0`, is a family of one band. -/
theorem isBandFamily_torus_loop :
    IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => verticalBand (Torus.slopeParam 1 0) (fun _ => 0) 1) :=
  isBandFamily_verticalBand_fin_one one_pos (Torus.contMDiff_slopeParam 1 0) contDiff_const
    (Torus.periodic_slopeParam 1 0) (fun _ => rfl)
    (fun t => Torus.mfderiv_slopeParam_ne_zero (Or.inl one_ne_zero) t)
    (fun _ _ e => Or.inl ((Torus.slopeParam_eq_iff isCoprime_one_left).1 e))
    (fun _ => BoundarylessManifold.isInteriorPoint)

/-- A real example on a closed surface: the vertical band over the loop `Circle × {1}` of the
torus is a lift of this loop. -/
theorem isCurveLift_torus_loop :
    (linkTangle (∅ : Set (Circle × Circle)) Unit isBandFamily_torus_loop).IsCurveLift
      {q : Circle × Circle | q.2 = 1} := by
  have hC : range (Torus.slopeParam 1 0) = {q : Circle × Circle | q.2 = 1} := by
    rw [range_slopeParam_eq_torusCurve]
    ext q
    simp only [torusCurve, mem_range, zpow_one, zpow_zero, mem_ofPred_eq]
    constructor
    · rintro ⟨z, rfl⟩
      rfl
    · intro h
      exact ⟨q.1, Prod.ext rfl h.symm⟩
  rw [← hC]
  exact isCurveLift_linkTangle one_pos isBandFamily_torus_loop
    fun _ _ e => (Torus.slopeParam_eq_iff isCoprime_one_left).1 e

end Examples


/-! ### Products of bracelet factors -/

section Bracelet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R] (q : Rˣ)

/-- The empty collection of curves has exactly one bracelet product, the unit. -/
theorem isBraceletProduct_zero_iff (x : MullerSkein o P R q) :
    MullerSkein.IsBraceletProduct o P R q 0 x ↔ x = 1 := by
  constructor
  · rintro ⟨l, T, hl, -, rfl⟩
    rw [Finsupp.support_zero, Finset.toList_empty, List.perm_nil] at hl
    rw [hl, List.map_nil, List.prod_nil]
  · rintro rfl
    exact ⟨[], fun _ => StatedTangle.empty I P Unit, by simp, by simp, by simp⟩

/-- The bracelet products of a single curve `C` with weight `k ≥ 1`: the elements `T_k(⟨C⟩)` if `C`
is a loop, and the elements `⟨C⟩ ^ k` if `C` is an arc, where `⟨C⟩` runs over the classes of the
lifts of `C`. -/
theorem isBraceletProduct_single_iff {C : Set S} {k : ℕ} (hk : k ≠ 0) (x : MullerSkein o P R q) :
    MullerSkein.IsBraceletProduct o P R q (Finsupp.single C k) x ↔
      ∃ T : MarkedTangle I P, T.IsCurveLift C ∧
        ((C ∩ P = ∅ ∧ x = Polynomial.aeval (MullerSkein.mk o P R q T)
            (Polynomial.Chebyshev.C R k)) ∨
          ((C ∩ P).Nonempty ∧ x = MullerSkein.mk o P R q T ^ k)) := by
  classical
  have hs : (Finsupp.single C k).support.toList = [C] := by
    rw [Finsupp.support_single _ hk, Finset.toList_singleton]
  constructor
  · rintro ⟨l, T, hl, hT, rfl⟩
    rw [hs, List.perm_singleton] at hl
    subst hl
    refine ⟨T C, hT C (List.mem_singleton_self C), ?_⟩
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Finsupp.single_eq_same]
    by_cases hC : C ∩ P = ∅
    · exact Or.inl ⟨hC, by rw [if_pos hC]⟩
    · exact Or.inr ⟨nonempty_iff_ne_empty.2 hC, by rw [if_neg hC]⟩
  · rintro ⟨T, hT, h⟩
    refine ⟨[C], fun _ => T, by rw [hs], fun C' hC' => ?_, ?_⟩
    · rw [List.mem_singleton.1 hC']
      exact hT
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Finsupp.single_eq_same]
      rcases h with ⟨hC, rfl⟩ | ⟨hC, rfl⟩
      · rw [if_pos hC]
      · rw [if_neg (nonempty_iff_ne_empty.1 hC)]

/-- The bracelet products of an arc with weight `k ≥ 1` are the `k`-th powers of the classes of its
lifts. -/
theorem isBraceletProduct_single_arc_iff {C : Set S} (hC : (C ∩ P).Nonempty) {k : ℕ} (hk : k ≠ 0)
    (x : MullerSkein o P R q) :
    MullerSkein.IsBraceletProduct o P R q (Finsupp.single C k) x ↔
      ∃ T : MarkedTangle I P, T.IsCurveLift C ∧ x = MullerSkein.mk o P R q T ^ k := by
  rw [isBraceletProduct_single_iff o P R q hk]
  constructor
  · rintro ⟨T, hT, ⟨h, -⟩ | ⟨-, h⟩⟩
    · exact absurd h (nonempty_iff_ne_empty.1 hC)
    · exact ⟨T, hT, h⟩
  · rintro ⟨T, hT, h⟩
    exact ⟨T, hT, Or.inr ⟨hC, h⟩⟩

/-- The bracelet products of a collection of two different arcs, each with weight `1`: the products
`⟨C⟩ ⟨C'⟩` and `⟨C'⟩ ⟨C⟩` of the classes of lifts of the two arcs, in the two orders. -/
theorem isBraceletProduct_two_arcs_iff {C C' : Set S} (hne : C ≠ C') (hC : (C ∩ P).Nonempty)
    (hC' : (C' ∩ P).Nonempty) (x : MullerSkein o P R q) :
    MullerSkein.IsBraceletProduct o P R q (Finsupp.single C 1 + Finsupp.single C' 1) x ↔
      ∃ T T' : MarkedTangle I P, T.IsCurveLift C ∧ T'.IsCurveLift C' ∧
        (x = MullerSkein.mk o P R q T * MullerSkein.mk o P R q T' ∨
          x = MullerSkein.mk o P R q T' * MullerSkein.mk o P R q T) := by
  classical
  have hμC : (Finsupp.single C 1 + Finsupp.single C' 1 : Set S →₀ ℕ) C = 1 := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero]
  have hμC' : (Finsupp.single C 1 + Finsupp.single C' 1 : Set S →₀ ℕ) C' = 1 := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, zero_add]
  have hsupp : ∀ D, D ∈ (Finsupp.single C 1 + Finsupp.single C' 1 : Set S →₀ ℕ).support ↔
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
        exact one_ne_zero
      · rw [← Finsupp.add_apply, hμC']
        exact one_ne_zero
  have hf : ∀ (T : Set S → MarkedTangle I P) (D : Set S), D = C ∨ D = C' →
      (if D ∩ P = ∅ then Polynomial.aeval (MullerSkein.mk o P R q (T D))
          (Polynomial.Chebyshev.C R
            ((Finsupp.single C 1 + Finsupp.single C' 1 : Set S →₀ ℕ) D))
        else MullerSkein.mk o P R q (T D) ^
          (Finsupp.single C 1 + Finsupp.single C' 1 : Set S →₀ ℕ) D) =
        MullerSkein.mk o P R q (T D) := by
    rintro T D (rfl | rfl)
    · rw [if_neg (nonempty_iff_ne_empty.1 hC), hμC, pow_one]
    · rw [if_neg (nonempty_iff_ne_empty.1 hC'), hμC', pow_one]
  constructor
  · rintro ⟨l, T, hl, hT, rfl⟩
    have hmem : ∀ D, D ∈ l ↔ D = C ∨ D = C' := fun D => by
      rw [hl.mem_iff, Finset.mem_toList, hsupp]
    have hnd : l.Nodup := hl.nodup_iff.2 (Finset.nodup_toList _)
    have hlen : l.length = 2 := by
      have hs : (Finsupp.single C 1 + Finsupp.single C' 1 : Set S →₀ ℕ).support = {C, C'} := by
        ext D
        rw [hsupp, Finset.mem_insert, Finset.mem_singleton]
      rw [hl.length_eq, Finset.length_toList, hs, Finset.card_pair hne]
    obtain ⟨D, D', rfl⟩ := List.length_eq_two.1 hlen
    have hD := (hmem D).1 (by simp)
    have hD' := (hmem D').1 (by simp)
    have hDD' : D ≠ D' := by
      intro e
      rw [e] at hnd
      simp at hnd
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [hf T D hD, hf T D' hD']
    rcases hD with rfl | rfl <;> rcases hD' with rfl | rfl
    · exact absurd rfl hDD'
    · exact ⟨T D, T D', hT D (by simp), hT D' (by simp), Or.inl rfl⟩
    · exact ⟨T D', T D, hT D' (by simp), hT D (by simp), Or.inr rfl⟩
    · exact absurd rfl hDD'
  · rintro ⟨T, T', hT, hT', h⟩
    have hperm : ∀ l : List (Set S), l.Nodup → (∀ D, D ∈ l ↔ D = C ∨ D = C') →
        l.Perm (Finsupp.single C 1 + Finsupp.single C' 1 : Set S →₀ ℕ).support.toList :=
      fun l hnd hmem => (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).2 fun D => by
        rw [hmem, Finset.mem_toList, hsupp]
    obtain ⟨T₀, hT₀C, hT₀C'⟩ : ∃ T₀ : Set S → MarkedTangle I P, T₀ C = T ∧ T₀ C' = T' :=
      ⟨fun D => if D = C then T else T', if_pos rfl, if_neg hne.symm⟩
    have hlift : ∀ D, D = C ∨ D = C' → (T₀ D).IsCurveLift D := by
      rintro D (rfl | rfl)
      · rw [hT₀C]
        exact hT
      · rw [hT₀C']
        exact hT'
    rcases h with rfl | rfl
    · refine ⟨[C, C'], T₀, hperm _ (by simp [hne]) (by simp),
        fun D hD => hlift D (by simpa using hD), ?_⟩
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [hf T₀ C (Or.inl rfl), hf T₀ C' (Or.inr rfl), hT₀C, hT₀C']
    · refine ⟨[C', C], T₀, hperm _ (by simp [hne.symm]) (by simp [or_comm]),
        fun D hD => hlift D (by simpa [or_comm] using hD), ?_⟩
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [hf T₀ C (Or.inl rfl), hf T₀ C' (Or.inr rfl), hT₀C, hT₀C']

/-- The bracelet products of a loop with weight `1` are the classes of its lifts: `T_1 = z`. -/
theorem isBraceletProduct_single_loop_one_iff {C : Set S} (hC : C ∩ P = ∅)
    (x : MullerSkein o P R q) :
    MullerSkein.IsBraceletProduct o P R q (Finsupp.single C 1) x ↔
      ∃ T : MarkedTangle I P, T.IsCurveLift C ∧ x = MullerSkein.mk o P R q T := by
  rw [isBraceletProduct_single_iff o P R q one_ne_zero]
  have h1 : ∀ T : MarkedTangle I P, Polynomial.aeval (MullerSkein.mk o P R q T)
      (Polynomial.Chebyshev.C R ((1 : ℕ) : ℤ)) = MullerSkein.mk o P R q T := fun T => by
    rw [Nat.cast_one, Polynomial.Chebyshev.C_one, Polynomial.aeval_X]
  constructor
  · rintro ⟨T, hT, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact ⟨T, hT, h.trans (h1 T)⟩
    · exact absurd hC (nonempty_iff_ne_empty.1 h)
  · rintro ⟨T, hT, h⟩
    exact ⟨T, hT, Or.inl ⟨hC, h.trans (h1 T).symm⟩⟩

/-- The bracelet products of a loop with weight `2` are the elements `⟨C⟩ ^ 2 - 2`, for the classes
`⟨C⟩` of its lifts: `T_2 = z ^ 2 - 2`. -/
theorem isBraceletProduct_single_loop_two_iff {C : Set S} (hC : C ∩ P = ∅)
    (x : MullerSkein o P R q) :
    MullerSkein.IsBraceletProduct o P R q (Finsupp.single C 2) x ↔
      ∃ T : MarkedTangle I P, T.IsCurveLift C ∧
        x = MullerSkein.mk o P R q T * MullerSkein.mk o P R q T - 2 := by
  rw [isBraceletProduct_single_iff o P R q two_ne_zero]
  have h2 : ∀ T : MarkedTangle I P, Polynomial.aeval (MullerSkein.mk o P R q T)
      (Polynomial.Chebyshev.C R ((2 : ℕ) : ℤ)) =
        MullerSkein.mk o P R q T * MullerSkein.mk o P R q T - 2 := fun T => by
    rw [Nat.cast_ofNat, Polynomial.Chebyshev.C_two, map_sub, map_pow, Polynomial.aeval_X, sq,
      map_ofNat]
  constructor
  · rintro ⟨T, hT, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact ⟨T, hT, h.trans (h2 T)⟩
    · exact absurd hC (nonempty_iff_ne_empty.1 h)
  · rintro ⟨T, hT, h⟩
    exact ⟨T, hT, Or.inl ⟨hC, h.trans (h2 T).symm⟩⟩

/-- Something that has no bracelet product: the empty set, taken as a curve with a positive weight.
It has no lift, a lift being a tangle with one component. -/
theorem not_isBraceletProduct_single_empty {k : ℕ} (hk : k ≠ 0) (x : MullerSkein o P R q) :
    ¬ MullerSkein.IsBraceletProduct o P R q (Finsupp.single ∅ k) x := by
  rw [isBraceletProduct_single_iff o P R q hk]
  rintro ⟨T, hT, -⟩
  have h1 := image_fst_of_isCurveLift hT
  obtain ⟨γ, η, r, -, -, -, hB, -⟩ := hT
  have hmem : verticalBand γ η r (0, 0) ∈ T.1.1 := by
    rw [hB]
    exact ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩
  have : (verticalBand γ η r (0, 0)).1 ∈ (∅ : Set S) := h1 ▸ mem_image_of_mem Prod.fst hmem
  exact this

/-- Two lifts of a loop, a curve without marked points, have the same class in the skein
algebra: the class `⟨C⟩` of a loop does not depend on the lift. -/
theorem mk_eq_of_isCurveLift {T U : MarkedTangle I P} {C : Set S} (hT : T.IsCurveLift C)
    (hU : U.IsCurveLift C) (hC : C ∩ P = ∅) :
    MullerSkein.mk o P R q T = MullerSkein.mk o P R q U := by
  obtain ⟨T', hT1, hT2, hTi⟩ := exists_isotopic_prod_Icc_of_isCurveLift hT hC
  obtain ⟨U', hU1, hU2, hUi⟩ := exists_isotopic_prod_Icc_of_isCurveLift hU hC
  have e : T' = U' := Subtype.ext (Prod.ext (hT1.trans hU1.symm)
    (funext fun l => (hT2 l).trans (hU2 l).symm))
  rw [MullerSkein.mk_eq_of_isotopic o P R q hTi, MullerSkein.mk_eq_of_isotopic o P R q hUi, e]

/-- **A loop with a weight has at most one bracelet product**: for a curve `C` without marked
points, two bracelet products of `C` with weight `k` are equal.  Nothing is chosen for a single
loop. -/
theorem isBraceletProduct_single_loop_unique {C : Set S} (hC : C ∩ P = ∅) (k : ℕ)
    {x y : MullerSkein o P R q}
    (hx : MullerSkein.IsBraceletProduct o P R q (Finsupp.single C k) x)
    (hy : MullerSkein.IsBraceletProduct o P R q (Finsupp.single C k) y) : x = y := by
  by_cases hk : k = 0
  · subst hk
    rw [Finsupp.single_zero, isBraceletProduct_zero_iff] at hx hy
    rw [hx, hy]
  · rw [isBraceletProduct_single_iff o P R q hk] at hx hy
    obtain ⟨T, hT, ⟨-, rfl⟩ | ⟨hne, -⟩⟩ := hx
    · obtain ⟨U, hU, ⟨-, rfl⟩ | ⟨hne, -⟩⟩ := hy
      · rw [mk_eq_of_isCurveLift o P R q hT hU hC]
      · exact absurd hC (nonempty_iff_ne_empty.1 hne)
    · exact absurd hC (nonempty_iff_ne_empty.1 hne)

/-- **The product rule for the bracelet products of a loop**, `T_m T_k = T_(m+k) + T_(m-k)` for
`m > k ≥ 1`: the product of the bracelet products of a loop `C` with the weights `m` and `k` is the
sum of its bracelet products with the weights `m + k` and `m - k`. -/
theorem isBraceletProduct_single_loop_mul {C : Set S} (hC : C ∩ P = ∅) {m k : ℕ} (hk : k ≠ 0)
    (hkm : k < m) {x y : MullerSkein o P R q}
    (hx : MullerSkein.IsBraceletProduct o P R q (Finsupp.single C m) x)
    (hy : MullerSkein.IsBraceletProduct o P R q (Finsupp.single C k) y) :
    ∃ z w, MullerSkein.IsBraceletProduct o P R q (Finsupp.single C (m + k)) z ∧
      MullerSkein.IsBraceletProduct o P R q (Finsupp.single C (m - k)) w ∧ x * y = z + w := by
  have hm : m ≠ 0 := (Nat.zero_lt_of_lt hkm).ne'
  rw [isBraceletProduct_single_iff o P R q hm] at hx
  rw [isBraceletProduct_single_iff o P R q hk] at hy
  obtain ⟨T, hT, ⟨-, rfl⟩ | ⟨hne, -⟩⟩ := hx
  · obtain ⟨U, hU, ⟨-, rfl⟩ | ⟨hne, -⟩⟩ := hy
    · refine ⟨Polynomial.aeval (MullerSkein.mk o P R q T)
          (Polynomial.Chebyshev.C R ((m + k : ℕ) : ℤ)),
        Polynomial.aeval (MullerSkein.mk o P R q T)
          (Polynomial.Chebyshev.C R ((m - k : ℕ) : ℤ)), ?_, ?_, ?_⟩
      · exact (isBraceletProduct_single_iff o P R q (by omega) _).2 ⟨T, hT, Or.inl ⟨hC, rfl⟩⟩
      · exact (isBraceletProduct_single_iff o P R q (by omega) _).2 ⟨T, hT, Or.inl ⟨hC, rfl⟩⟩
      · rw [← mk_eq_of_isCurveLift o P R q hT hU hC, ← map_mul, ← map_add,
          Polynomial.Chebyshev.C_mul_C, Nat.cast_add, Nat.cast_sub hkm.le]
    · exact absurd hC (nonempty_iff_ne_empty.1 hne)
  · exact absurd hC (nonempty_iff_ne_empty.1 hne)

/-- The product rule for equal weights, `T_m T_m = T_(2m) + 2`: the square of the bracelet product
of a loop `C` with the weight `m ≥ 1` is its bracelet product with the weight `2 m`, plus `2`.  The
term `2` is `T_0`; it is not a bracelet product, the bracelet product of the empty collection being
`1`. -/
theorem isBraceletProduct_single_loop_mul_self {C : Set S} (hC : C ∩ P = ∅) {m : ℕ} (hm : m ≠ 0)
    {x y : MullerSkein o P R q}
    (hx : MullerSkein.IsBraceletProduct o P R q (Finsupp.single C m) x)
    (hy : MullerSkein.IsBraceletProduct o P R q (Finsupp.single C m) y) :
    ∃ z, MullerSkein.IsBraceletProduct o P R q (Finsupp.single C (m + m)) z ∧ x * y = z + 2 := by
  rw [isBraceletProduct_single_iff o P R q hm] at hx hy
  obtain ⟨T, hT, ⟨-, rfl⟩ | ⟨hne, -⟩⟩ := hx
  · obtain ⟨U, hU, ⟨-, rfl⟩ | ⟨hne, -⟩⟩ := hy
    · refine ⟨Polynomial.aeval (MullerSkein.mk o P R q T)
          (Polynomial.Chebyshev.C R ((m + m : ℕ) : ℤ)), ?_, ?_⟩
      · exact (isBraceletProduct_single_iff o P R q (by omega) _).2 ⟨T, hT, Or.inl ⟨hC, rfl⟩⟩
      · rw [← mk_eq_of_isCurveLift o P R q hT hU hC, ← map_mul,
          Polynomial.Chebyshev.C_mul_C, sub_self, Polynomial.Chebyshev.C_zero, map_add,
          map_ofNat, Nat.cast_add]
    · exact absurd hC (nonempty_iff_ne_empty.1 hne)
  · exact absurd hC (nonempty_iff_ne_empty.1 hne)

/-- Two lifts of an arc between two different marked points have the same class in the skein
algebra, when the marked points lie on the boundary: the class `⟨C⟩` of such an arc does not
depend on the lift. -/
theorem mk_eq_of_isCurveLift_arc (hPb : P ⊆ I.boundary S) {T U : MarkedTangle I P}
    {C : Set S} (hT : T.IsCurveLift C) (hU : U.IsCurveLift C) {a b : S} (ha : a ∈ C ∩ P)
    (hb : b ∈ C ∩ P) (hab : connectedComponentIn P a ≠ connectedComponentIn P b) :
    MullerSkein.mk o P R q T = MullerSkein.mk o P R q U := by
  obtain ⟨T', hT1, hTi⟩ := exists_isotopic_prod_Icc_of_isCurveLift_arc hPb hT ha hb hab
  obtain ⟨U', hU1, hUi⟩ := exists_isotopic_prod_Icc_of_isCurveLift_arc hPb hU ha hb hab
  rw [MullerSkein.mk_eq_of_isotopic o P R q hTi, MullerSkein.mk_eq_of_isotopic o P R q hUi,
    StatedTangle.ext_of_fst_eq (hT1.trans hU1.symm)]

/-- **An arc between two different marked points, with a weight, has at most one bracelet product**,
when the marked points lie on the boundary.  What remains free in a bracelet product is the order of
the factors and, for an arc that returns to its marked point, the order of the heights of its two
ends. -/
theorem isBraceletProduct_single_arc_unique (hPb : P ⊆ I.boundary S) {C : Set S} {a b : S}
    (ha : a ∈ C ∩ P) (hb : b ∈ C ∩ P)
    (hab : connectedComponentIn P a ≠ connectedComponentIn P b) (k : ℕ)
    {x y : MullerSkein o P R q}
    (hx : MullerSkein.IsBraceletProduct o P R q (Finsupp.single C k) x)
    (hy : MullerSkein.IsBraceletProduct o P R q (Finsupp.single C k) y) : x = y := by
  by_cases hk : k = 0
  · subst hk
    rw [Finsupp.single_zero, isBraceletProduct_zero_iff] at hx hy
    rw [hx, hy]
  · rw [isBraceletProduct_single_arc_iff o P R q ⟨a, ha⟩ hk] at hx hy
    obtain ⟨T, hT, rfl⟩ := hx
    obtain ⟨U, hU, rfl⟩ := hy
    rw [mk_eq_of_isCurveLift_arc o P R q hPb hT hU ha hb hab]

/-- The class of a lift of a loop commutes with the class of every tangle whose projection
to the surface is disjoint from the loop: the two can pass through each other's heights. -/
theorem commute_mk_of_isCurveLift {T U : MarkedTangle I P} {C : Set S}
    (hT : T.IsCurveLift C) (hC : C ∩ P = ∅) (hd : Disjoint C (Prod.fst '' U.1.1)) :
    Commute (MullerSkein.mk o P R q T) (MullerSkein.mk o P R q U) := by
  have hfst := image_fst_of_isCurveLift hT
  have hint : ∀ p ∈ T.1.1, p ∉ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
    obtain ⟨γ, η, r, hr, hγC, -, hB, hloop | harc⟩ := hT
    · rw [hB, ← bandSet_verticalBand_eq_image hr (VerticalBandFamily.periodic_curve hloop.1.1)
        (VerticalBandFamily.periodic_height hloop.1.1)]
      rintro _ ⟨i, s, t, ht, rfl⟩
      exact ((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hloop.1.1.2.2.2.2 i s t ht)
    · have hX : (verticalBand γ η r (0, 0)).1 ∈ P :=
        (harc.2.1 0 0 (by simp) 0 ⟨by norm_num, by norm_num⟩).1
      have hmem : γ 0 ∈ C ∩ P :=
        ⟨hγC ▸ mem_image_of_mem γ (left_mem_Icc.2 zero_le_one), hX⟩
      rw [hC] at hmem
      exact hmem.elim
  have hiso := StatedTangle.stack_comm_isotopic T U (hfst.symm ▸ hd) hint
  change MullerSkein.mk o P R q T * MullerSkein.mk o P R q U =
    MullerSkein.mk o P R q U * MullerSkein.mk o P R q T
  rw [MullerSkein.mk_mul_mk, MullerSkein.mk_mul_mk, MullerSkein.mk_eq_of_isotopic o P R q hiso]

/-- **A collection of pairwise disjoint loops has at most one bracelet product**: neither the lifts
nor the order of the factors matter.  In particular, on a surface without marked points the bracelet
product of a collection of pairwise disjoint curves is unique. -/
theorem isBraceletProduct_unique_of_loops {μ : Set S →₀ ℕ} (hμ : ∀ C ∈ μ.support, C ∩ P = ∅)
    (hd : ∀ C ∈ μ.support, ∀ C' ∈ μ.support, C ≠ C' → Disjoint C C')
    {x y : MullerSkein o P R q} (hx : MullerSkein.IsBraceletProduct o P R q μ x)
    (hy : MullerSkein.IsBraceletProduct o P R q μ y) : x = y := by
  classical
  obtain ⟨l, T, hl, hT, rfl⟩ := hx
  obtain ⟨l', T', hl', hT', rfl⟩ := hy
  have hmem : ∀ C ∈ l, C ∈ μ.support := fun C hC => Finset.mem_toList.1 (hl.subset hC)
  have hll' : l.Perm l' := hl.trans hl'.symm
  have hcongr : (l'.map fun C => if C ∩ P = ∅ then
        Polynomial.aeval (MullerSkein.mk o P R q (T' C)) (Polynomial.Chebyshev.C R (μ C))
      else MullerSkein.mk o P R q (T' C) ^ μ C) =
      l'.map fun C => if C ∩ P = ∅ then
        Polynomial.aeval (MullerSkein.mk o P R q (T C)) (Polynomial.Chebyshev.C R (μ C))
      else MullerSkein.mk o P R q (T C) ^ μ C := by
    refine List.map_congr_left fun C hC => ?_
    have hCl : C ∈ l := hll'.symm.subset hC
    rw [mk_eq_of_isCurveLift o P R q (hT' C hC) (hT C hCl) (hμ C (hmem C hCl))]
  rw [hcongr]
  refine List.Perm.prod_eq' (hll'.map _) ?_
  rw [List.pairwise_map]
  have hnd : l.Nodup := hl.nodup_iff.2 (Finset.nodup_toList _)
  refine hnd.imp_of_mem fun {C C'} hC hC' hne => ?_
  rw [if_pos (hμ C (hmem C hC)), if_pos (hμ C' (hmem C' hC'))]
  have hcomm : Commute (MullerSkein.mk o P R q (T C)) (MullerSkein.mk o P R q (T C')) :=
    commute_mk_of_isCurveLift o P R q (hT C hC) (hμ C (hmem C hC))
      ((image_fst_of_isCurveLift (hT C' hC')).symm ▸
        hd C (hmem C hC) C' (hmem C' hC') hne)
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  exact Commute.sum_left _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
    ((hcomm.pow_pow a b).smul_left _).smul_right _

/-- When every marked point is a connected component of `P`, as for finitely many marked
points, the classes of two tangles with disjoint projections commute: no end of the one stands
over the marked point of an end of the other, so the two can pass through each other's
heights. -/
theorem commute_mk_of_disjoint_fst (hP : ∀ x ∈ P, connectedComponentIn P x = {x})
    {T U : MarkedTangle I P} (hd : Disjoint (Prod.fst '' T.1.1) (Prod.fst '' U.1.1)) :
    Commute (MullerSkein.mk o P R q T) (MullerSkein.mk o P R q U) := by
  have hmem : ∀ (V : MarkedTangle I P) (p : S × ℝ), p ∈ V.1.1 →
      p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) → p.1 ∈ P := by
    intro V p hp hb
    obtain ⟨n, m, c, a, σ, ht, hB, -⟩ := V.2
    obtain ⟨j, t, ht', s, hs, rfl⟩ := ht.exists_end_of_mem_boundary (hB ▸ hp) hb
    exact (ht.2.1 j t ht' s hs).1
  have hiso := StatedTangle.stack_comm_isotopic_of_ends T U hd fun p hp p' hp' hb hb' h => by
    rw [hP _ (hmem T p hp hb), hP _ (hmem U p' hp' hb')] at h
    exact disjoint_left.1 hd (mem_image_of_mem Prod.fst hp)
      (singleton_eq_singleton_iff.1 h ▸ mem_image_of_mem Prod.fst hp')
  change MullerSkein.mk o P R q T * MullerSkein.mk o P R q U =
    MullerSkein.mk o P R q U * MullerSkein.mk o P R q T
  rw [MullerSkein.mk_mul_mk, MullerSkein.mk_mul_mk, MullerSkein.mk_eq_of_isotopic o P R q hiso]

/-- **A collection of pairwise disjoint curves, whose arcs join different marked points, has at most
one bracelet product**, when the marked points lie on the boundary and each of them is a connected
component of `P`: neither the lifts nor the order of the factors matter.  So two bracelet products
of one collection can differ only if two of its arcs meet in a marked point or one of its arcs
returns to its marked point. -/
theorem isBraceletProduct_unique_of_disjoint (hPb : P ⊆ I.boundary S)
    (hP : ∀ x ∈ P, connectedComponentIn P x = {x}) {μ : Set S →₀ ℕ}
    (hμ : ∀ C ∈ μ.support, C ∩ P = ∅ ∨ ∃ a ∈ C ∩ P, ∃ b ∈ C ∩ P, a ≠ b)
    (hd : ∀ C ∈ μ.support, ∀ C' ∈ μ.support, C ≠ C' → Disjoint C C')
    {x y : MullerSkein o P R q} (hx : MullerSkein.IsBraceletProduct o P R q μ x)
    (hy : MullerSkein.IsBraceletProduct o P R q μ y) : x = y := by
  classical
  obtain ⟨l, T, hl, hT, rfl⟩ := hx
  obtain ⟨l', T', hl', hT', rfl⟩ := hy
  have hmem : ∀ C ∈ l, C ∈ μ.support := fun C hC => Finset.mem_toList.1 (hl.subset hC)
  have hll' : l.Perm l' := hl.trans hl'.symm
  have hmk : ∀ C ∈ l', MullerSkein.mk o P R q (T' C) = MullerSkein.mk o P R q (T C) := by
    intro C hC
    have hCl : C ∈ l := hll'.symm.subset hC
    rcases hμ C (hmem C hCl) with h | ⟨a, ha, b, hb, hab⟩
    · exact mk_eq_of_isCurveLift o P R q (hT' C hC) (hT C hCl) h
    · refine mk_eq_of_isCurveLift_arc o P R q hPb (hT' C hC) (hT C hCl) ha hb ?_
      rw [hP a ha.2, hP b hb.2]
      exact fun h => hab (singleton_eq_singleton_iff.1 h)
  have hcongr : (l'.map fun C => if C ∩ P = ∅ then
        Polynomial.aeval (MullerSkein.mk o P R q (T' C)) (Polynomial.Chebyshev.C R (μ C))
      else MullerSkein.mk o P R q (T' C) ^ μ C) =
      l'.map fun C => if C ∩ P = ∅ then
        Polynomial.aeval (MullerSkein.mk o P R q (T C)) (Polynomial.Chebyshev.C R (μ C))
      else MullerSkein.mk o P R q (T C) ^ μ C :=
    List.map_congr_left fun C hC => by rw [hmk C hC]
  rw [hcongr]
  refine List.Perm.prod_eq' (hll'.map _) ?_
  rw [List.pairwise_map]
  have hnd : l.Nodup := hl.nodup_iff.2 (Finset.nodup_toList _)
  refine hnd.imp_of_mem fun {C C'} hC hC' hne => ?_
  have hcomm : Commute (MullerSkein.mk o P R q (T C)) (MullerSkein.mk o P R q (T C')) :=
    commute_mk_of_disjoint_fst o P R q hP
      ((image_fst_of_isCurveLift (hT C hC)).symm ▸ (image_fst_of_isCurveLift (hT C' hC')).symm ▸
        hd C (hmem C hC) C' (hmem C' hC') hne)
  have hpoly : ∀ (f g : Polynomial R), Commute
      (Polynomial.aeval (MullerSkein.mk o P R q (T C)) f)
      (Polynomial.aeval (MullerSkein.mk o P R q (T C')) g) := fun f g => by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
    exact Commute.sum_left _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
      ((hcomm.pow_pow a b).smul_left _).smul_right _
  have hpowl : ∀ (k : ℕ) (g : Polynomial R), Commute (MullerSkein.mk o P R q (T C) ^ k)
      (Polynomial.aeval (MullerSkein.mk o P R q (T C')) g) := fun k g => by
    have h := hpoly (Polynomial.X ^ k) g
    rwa [map_pow, Polynomial.aeval_X] at h
  have hpowr : ∀ (f : Polynomial R) (k : ℕ), Commute
      (Polynomial.aeval (MullerSkein.mk o P R q (T C)) f)
      (MullerSkein.mk o P R q (T C') ^ k) := fun f k => by
    have h := hpoly f (Polynomial.X ^ k)
    rwa [map_pow, Polynomial.aeval_X] at h
  split_ifs
  · exact hpoly _ _
  · exact hpowr _ _
  · exact hpowl _ _
  · exact hcomm.pow_pow _ _

/-- **An integer lamination in which no marked point lies on two curves, and whose arcs join
different marked points, has at most one bracelet product**, for a marked surface with its marked
points on the boundary.  So the quantum bracelet product of an integer lamination is determined,
except for the order of the arcs at a common marked point and the order of the two ends of an arc
that returns to its marked point. -/
theorem isBraceletProduct_unique_of_isIntegerLamination_of_disjoint [T2Space S]
    [SecondCountableTopology S] (hSP : MarkedSurface.IsMarkedSurface I S P)
    (hPb : P ⊆ I.boundary S) {μ : Set S →₀ ℕ} (hμ : MarkedSurface.IsIntegerLamination P μ)
    (harc : ∀ C ∈ μ.support, C ∩ P = ∅ ∨ ∃ a ∈ C ∩ P, ∃ b ∈ C ∩ P, a ≠ b)
    (hd : ∀ C ∈ μ.support, ∀ C' ∈ μ.support, C ≠ C' → C ∩ C' ∩ P = ∅)
    {x y : MullerSkein o P R q} (hx : MullerSkein.IsBraceletProduct o P R q μ x)
    (hy : MullerSkein.IsBraceletProduct o P R q μ y) : x = y := by
  refine isBraceletProduct_unique_of_disjoint o P R q hPb (fun z hz => ?_) harc
    (fun C hC C' hC' hne => ?_) hx hy
  · have hK : (connectedComponentIn P z).Subsingleton := by
      by_contra h
      exact IsPreconnected.infinite_of_nontrivial isPreconnected_connectedComponentIn
        (Set.not_subsingleton_iff.1 h) (hSP.finite.subset (connectedComponentIn_subset P z))
    exact hK.eq_singleton_of_mem (mem_connectedComponentIn hz)
  · rw [Set.disjoint_iff_inter_eq_empty, ← subset_empty_iff, ← hd C hC C' hC' hne]
    exact subset_inter subset_rfl (hμ.2 C hC C' hC' hne).1

/-- **An integer lamination without arcs has at most one bracelet product.**  If no curve of an
integer lamination of `(S, P)` contains a marked point, two bracelet products of the lamination are
equal; so on a surface without marked points the bracelet product of an integer lamination is
unique. -/
theorem isBraceletProduct_unique_of_isIntegerLamination {μ : Set S →₀ ℕ}
    (hμ : MarkedSurface.IsIntegerLamination P μ) (hloops : ∀ C ∈ μ.support, C ∩ P = ∅)
    {x y : MullerSkein o P R q} (hx : MullerSkein.IsBraceletProduct o P R q μ x)
    (hy : MullerSkein.IsBraceletProduct o P R q μ y) : x = y := by
  refine isBraceletProduct_unique_of_loops o P R q hloops (fun C hC C' hC' hne => ?_) hx hy
  rw [Set.disjoint_iff_inter_eq_empty, ← subset_empty_iff, ← hloops C hC]
  exact subset_inter inter_subset_left (hμ.2 C hC C' hC' hne).1

end Bracelet


/-! ### Examples of products of bracelet factors -/

section BraceletExamples

open MarkedHalfPlane HalfPlaneBand

/-- A real example of an arc: in the half-plane with two marked points, the `k`-th power of the
class of the U-turn is a bracelet product of the arc `t ↦ (t (1 - t), t)` with weight `k`. -/
theorem isBraceletProduct_uTurn (R : Type*) [CommRing R] (q : Rˣ) (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|)
    {k : ℕ} (hk : k ≠ 0) :
    MullerSkein.IsBraceletProduct HalfPlaneBand.halfPlaneOrientation marks R q
      (Finsupp.single (arch id '' Icc 0 1) k)
      (MullerSkein.mk HalfPlaneBand.halfPlaneOrientation marks R q (uTurn h₀ h₁ hh) ^ k) := by
  have hC : ((arch id '' Icc 0 1) ∩ marks).Nonempty :=
    ⟨arch id 0, ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩, arch_mem_marks (Or.inl rfl) (Or.inl rfl)⟩
  exact (isBraceletProduct_single_arc_iff _ _ R q hC hk _).2 ⟨_, isCurveLift_uTurn h₀ h₁ hh, rfl⟩

/-- The arc `t ↦ (t (1 - t), t)` with a weight `k ≥ 1` has exactly one bracelet product, the `k`-th
power of the class of the U-turn between the heights `2` and `0`: all the U-turns over this arc,
whatever the heights of their ends, have the same class. -/
theorem isBraceletProduct_uTurn_iff (R : Type*) [CommRing R] (q : Rˣ) {k : ℕ} (hk : k ≠ 0)
    (x : MullerSkein HalfPlaneBand.halfPlaneOrientation marks R q) :
    MullerSkein.IsBraceletProduct HalfPlaneBand.halfPlaneOrientation marks R q
        (Finsupp.single (arch id '' Icc 0 1) k) x ↔
      x = MullerSkein.mk HalfPlaneBand.halfPlaneOrientation marks R q
        (uTurn 2 0 (by norm_num)) ^ k := by
  have h0 : arch id 0 ∈ (arch id '' Icc 0 1) ∩ marks :=
    ⟨⟨0, left_mem_Icc.2 zero_le_one, rfl⟩, arch_mem_marks (Or.inl rfl) (Or.inl rfl)⟩
  have h1 : arch id 1 ∈ (arch id '' Icc 0 1) ∩ marks :=
    ⟨⟨1, right_mem_Icc.2 zero_le_one, rfl⟩, arch_mem_marks (Or.inr rfl) (Or.inr rfl)⟩
  constructor
  · intro hx
    exact isBraceletProduct_single_arc_unique HalfPlaneBand.halfPlaneOrientation marks R q
      marks_subset_boundary h0 h1 connectedComponentIn_marks_ne k hx
      (isBraceletProduct_uTurn R q 2 0 (by norm_num) hk)
  · rintro rfl
    exact isBraceletProduct_uTurn R q 2 0 (by norm_num) hk

/-- An arc that bounds a disc: the teardrop curve leaves a marked point, returns to it and bounds a
disc, so the class of its lift is zero, and zero is a bracelet product of the curve with any weight
`k ≥ 1`. -/
theorem isBraceletProduct_teardrop_zero (R : Type*) [CommRing R] (q : Rˣ) {k : ℕ} (hk : k ≠ 0) :
    MullerSkein.IsBraceletProduct HalfPlaneBand.halfPlaneOrientation marks R q
      (Finsupp.single (arch teardropCoord '' Icc 0 1) k) 0 := by
  have hC : ((arch teardropCoord '' Icc 0 1) ∩ marks).Nonempty :=
    ⟨arch teardropCoord 0, ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩,
      arch_mem_marks (Or.inl rfl) (Or.inl (by simp [teardropCoord]))⟩
  refine (isBraceletProduct_single_arc_iff _ _ R q hC hk _).2 ⟨_, isCurveLift_teardrop, ?_⟩
  rw [MullerSkein.mk_contractibleArc HalfPlaneBand.halfPlaneOrientation marks R q
    (T := StatedTangle.empty (𝓡∂ 2) marks Unit) exists_teardrop_disc, zero_pow hk]

/-- A real example of a loop: in the plane, for the cylinder `K` over the unit circle, the element
`⟨K⟩ ^ 2 - 2` is a bracelet product of the unit circle with weight `2`. -/
theorem isBraceletProduct_circle_two (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (R : Type*) [CommRing R]
    (q : Rˣ) :
    MullerSkein.IsBraceletProduct o ∅ R q (Finsupp.single (Metric.sphere (0 : ℂ) 1) 2)
      (MullerSkein.mk o ∅ R q (linkTangle ∅ Unit CircleBand.isBandFamily_band) *
        MullerSkein.mk o ∅ R q (linkTangle ∅ Unit CircleBand.isBandFamily_band) - 2) :=
  (isBraceletProduct_single_loop_two_iff o ∅ R q (inter_empty _) _).2 ⟨_, isCurveLift_circle ∅, rfl⟩

/-- The unit circle of the plane with weight `2` has exactly one bracelet product, the element
`⟨K⟩ ^ 2 - 2` for the cylinder `K` over the circle: the value of `T_2 = z ^ 2 - 2` at the class of
the loop. -/
theorem isBraceletProduct_circle_two_iff (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (R : Type*)
    [CommRing R] (q : Rˣ) (x : MullerSkein o (∅ : Set ℂ) R q) :
    MullerSkein.IsBraceletProduct o ∅ R q (Finsupp.single (Metric.sphere (0 : ℂ) 1) 2) x ↔
      x = MullerSkein.mk o ∅ R q (linkTangle ∅ Unit CircleBand.isBandFamily_band) *
        MullerSkein.mk o ∅ R q (linkTangle ∅ Unit CircleBand.isBandFamily_band) - 2 := by
  constructor
  · intro hx
    exact isBraceletProduct_single_loop_unique o ∅ R q (inter_empty _) 2 hx
      (isBraceletProduct_circle_two o R q)
  · rintro rfl
    exact isBraceletProduct_circle_two o R q

/-- A real example on a closed surface: on the torus, for every `n ≥ 1` the loop `Circle × {1}` with
weight `n` has exactly one bracelet product, the Chebyshev polynomial `T_n` of the class of the
vertical band over the loop. -/
theorem isBraceletProduct_torus_loop_iff
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) (R : Type*) [CommRing R]
    (q : Rˣ) {n : ℕ} (hn : n ≠ 0) (x : MullerSkein o (∅ : Set (Circle × Circle)) R q) :
    MullerSkein.IsBraceletProduct o ∅ R q (Finsupp.single {p : Circle × Circle | p.2 = 1} n) x ↔
      x = Polynomial.aeval (MullerSkein.mk o ∅ R q (linkTangle ∅ Unit isBandFamily_torus_loop))
        (Polynomial.Chebyshev.C R n) := by
  have hb : MullerSkein.IsBraceletProduct o ∅ R q (Finsupp.single {p : Circle × Circle | p.2 = 1} n)
      (Polynomial.aeval (MullerSkein.mk o ∅ R q (linkTangle ∅ Unit isBandFamily_torus_loop))
        (Polynomial.Chebyshev.C R n)) :=
    (isBraceletProduct_single_iff o ∅ R q hn _).2
      ⟨_, isCurveLift_torus_loop, Or.inl ⟨inter_empty _, rfl⟩⟩
  constructor
  · intro hx
    exact isBraceletProduct_single_loop_unique o ∅ R q (inter_empty _) n hx hb
  · rintro rfl
    exact hb

/-- The same with nothing assumed: on the torus with its standard orientation
`Surface.torusOrientation`, for every `n ≥ 1` the loop `Circle × {1}` with weight `n` has exactly
one bracelet product, the Chebyshev polynomial `T_n` of the class of the vertical band over the
loop. -/
theorem isBraceletProduct_torusOrientation_loop_iff (R : Type*) [CommRing R] (q : Rˣ) {n : ℕ}
    (hn : n ≠ 0) (x : MullerSkein Surface.torusOrientation (∅ : Set (Circle × Circle)) R q) :
    MullerSkein.IsBraceletProduct Surface.torusOrientation ∅ R q
        (Finsupp.single {p : Circle × Circle | p.2 = 1} n) x ↔
      x = Polynomial.aeval (MullerSkein.mk Surface.torusOrientation ∅ R q
          (linkTangle ∅ Unit isBandFamily_torus_loop)) (Polynomial.Chebyshev.C R n) :=
  isBraceletProduct_torus_loop_iff Surface.torusOrientation R q hn x

/-- Something that is not a bracelet product: over a ring with a unit `q` such that `q + q⁻¹ = 1`,
the skein algebra of the half-plane with two marked points is not zero, and `0` is not a bracelet
product of the empty collection. -/
theorem not_isBraceletProduct_zero_zero {R : Type*} [CommRing R] [Nontrivial R] {q : Rˣ}
    (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1) :
    ¬ MullerSkein.IsBraceletProduct HalfPlaneBand.halfPlaneOrientation marks R q 0 0 := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  rw [isBraceletProduct_zero_iff, MullerSkein.one_def]
  exact (MullerSkein.mk_ne_zero_of_hasSimpleEnds HalfPlaneBand.halfPlaneOrientation marks hq
    (StatedTangle.hasSimpleEnds_of_forall_eq_empty fun _ => rfl)).symm

end BraceletExamples

/-! ### Two arcs that end at one marked point -/

section TwoArcs

open HalfPlaneBand HalfPlaneCrossing

/-- The three marked points `(0, -10)`, `(0, -8)`, `(0, 9)` of the half-plane contain the end
points of the near arc and of the far arc. -/
theorem pt_mem_threeMarks :
    pt 0 (-8) ∈ MullerSanity.threeMarks ∧ pt 0 9 ∈ MullerSanity.threeMarks ∧
      pt 0 (-10) ∈ MullerSanity.threeMarks ∧ pt 0 9 ∈ MullerSanity.threeMarks := by
  simp [MullerSanity.threeMarks, pt_val_zero, pt_val_one]

/-- The second coordinates of the three marked points take finitely many values. -/
theorem countable_threeMarks :
    ((fun y : EuclideanHalfSpace 2 => y.val 1) '' MullerSanity.threeMarks).Countable := by
  refine (Set.Finite.subset (s := ({-10, -8, 9} : Set ℝ)) (Set.toFinite _) ?_).countable
  rintro _ ⟨y, hy, rfl⟩
  rcases hy.2 with h | h | h <;> simp [h]

/-- The three marked points lie on the boundary of the half-plane. -/
theorem threeMarks_subset_boundary :
    MullerSanity.threeMarks ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  intro x hx
  rw [eq_pt x, pt_mem_boundary_iff, hx.1]

/-- The near arc of the half-plane, as a curve: the graph
`x₀ = exp (-smoothAbs x₁) * cut (-8) 9 x₁` over `-8 ≤ x₁ ≤ 9`, from the marked point `(0, -8)`
to the marked point `(0, 9)`. -/
def nearCurve : Set (EuclideanHalfSpace 2) :=
  curve (fun w => Real.exp (-smoothAbs w)) (fun w => w) (-8) 9 '' Icc 0 1

/-- The far arc of the half-plane, as a curve: the graph
`x₀ = exp (smoothAbs x₁) * cut (-10) 9 x₁` over `-10 ≤ x₁ ≤ 9`, from the marked point `(0, -10)`
to the marked point `(0, 9)`. -/
def farCurve : Set (EuclideanHalfSpace 2) :=
  curve (fun w => Real.exp (smoothAbs w)) (fun w => w) (-10) 9 '' Icc 0 1

/-- The near arc starts at the marked point `(0, -8)`. -/
theorem pt_neg_eight_mem_nearCurve : pt 0 (-8) ∈ nearCurve :=
  ⟨0, left_mem_Icc.2 zero_le_one, curve_zero _ _ _ _⟩

/-- The near arc ends at the marked point `(0, 9)`. -/
theorem pt_nine_mem_nearCurve : pt 0 9 ∈ nearCurve :=
  ⟨1, right_mem_Icc.2 zero_le_one, curve_one _ _ _ _⟩

/-- The far arc starts at the marked point `(0, -10)`. -/
theorem pt_neg_ten_mem_farCurve : pt 0 (-10) ∈ farCurve :=
  ⟨0, left_mem_Icc.2 zero_le_one, curve_zero _ _ _ _⟩

/-- The far arc ends at the marked point `(0, 9)`. -/
theorem pt_nine_mem_farCurve : pt 0 9 ∈ farCurve :=
  ⟨1, right_mem_Icc.2 zero_le_one, curve_one _ _ _ _⟩

/-- The two arcs meet only in their common end point, the marked point `(0, 9)`. -/
theorem nearCurve_inter_farCurve : nearCurve ∩ farCurve = {pt 0 9} := by
  ext x
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, t', ht', e⟩
    have e0 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 0) e
    have e1 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
    simp only [curve_val_zero (fun w => (Real.exp_pos _).le), curve_val_one] at e0 e1
    have hw := param_mem_Icc (p := -8) (q := 9) (by norm_num) ht
    rw [e1] at e0
    generalize param (-8) 9 t = w at e0 e1 hw
    have hc : cut (-10) 9 w = Real.smoothTransition (9 - w) := by
      rw [cut, Real.smoothTransition.one_of_one_le (by linarith [hw.1]), one_mul]
    have hc' : cut (-8) 9 w ≤ Real.smoothTransition (9 - w) := by
      rw [cut]
      exact mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)
    have hw9 : w = 9 := by
      by_contra hne
      have hlt : w < 9 := lt_of_le_of_ne hw.2 hne
      have hpos : 0 < Real.smoothTransition (9 - w) :=
        Real.smoothTransition.pos_of_pos (by linarith)
      have h1 := one_le_smoothAbs w
      have h2 : Real.exp (-smoothAbs w) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      have h3 : 1 < Real.exp (smoothAbs w) := Real.one_lt_exp_iff.2 (by linarith)
      rw [hc] at e0
      nlinarith [Real.exp_pos (smoothAbs w), Real.exp_pos (-smoothAbs w)]
    have ht1 : t' = 1 := by
      have : param (-10) 9 t' = param (-10) 9 1 := by rw [e1, hw9, param_one]
      exact param_injective (by norm_num) this
    rw [mem_singleton_iff, ← e, ht1, curve_one]
  · rintro rfl
    exact ⟨pt_nine_mem_nearCurve, pt_nine_mem_farCurve⟩

/-- The near arc and the far arc are different curves. -/
theorem nearCurve_ne_farCurve : nearCurve ≠ farCurve := by
  intro e
  have h : pt 0 (-8) ∈ nearCurve ∩ farCurve := ⟨pt_neg_eight_mem_nearCurve, e ▸
    pt_neg_eight_mem_nearCurve⟩
  rw [nearCurve_inter_farCurve, mem_singleton_iff, pt_eq_iff] at h
  norm_num at h

/-- The tangle `Skein.HalfPlaneCrossing.nearArc` is a lift of the near arc. -/
theorem isCurveLift_nearArc : (nearArc pt_mem_threeMarks).IsCurveLift nearCurve :=
  isCurveLift_arcTangle (γ := curve (fun w => Real.exp (-smoothAbs w)) (fun w => w) (-8) 9)
    (η := fun t => smoothAbs (param (-8) 9 t)) (r := 1 / 4) (by norm_num) _
    (fun _ ht _ ht' e => Or.inl (injOn_curve_graph (by norm_num) ht ht' e)) () ()

/-- The tangle `Skein.HalfPlaneCrossing.farArc` is a lift of the far arc. -/
theorem isCurveLift_farArc : (farArc pt_mem_threeMarks).IsCurveLift farCurve :=
  isCurveLift_arcTangle (γ := curve (fun w => Real.exp (smoothAbs w)) (fun w => w) (-10) 9)
    (η := fun t => -smoothAbs (param (-10) 9 t)) (r := 1 / 4) (by norm_num) _
    (fun _ ht _ ht' e => Or.inl (injOn_curve_graph (by norm_num) ht ht' e)) () ()

/-- **Two arcs that end at one marked point.**  In the half-plane with the three marked points
`(0, -10)`, `(0, -8)`, `(0, 9)` on its boundary line, the near arc from `(0, -8)` to `(0, 9)` and
the far arc from `(0, -10)` to `(0, 9)` meet only in `(0, 9)`.  The collection of the two arcs, each
with weight `1`, has exactly the bracelet products `b a` and `q b a`, where `a` is the class of the
lift `nearArc` of the near arc and `b` the class of the lift `farArc` of the far arc: the lifts do
not matter, and the two orders of the factors give `b a` and `a b = q b a`. -/
theorem isBraceletProduct_nearCurve_add_farCurve_iff (R : Type*) [CommRing R] (q : Rˣ)
    (x : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q) :
    MullerSkein.IsBraceletProduct HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
        (Finsupp.single nearCurve 1 + Finsupp.single farCurve 1) x ↔
      x = MullerSkein.mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
            (farArc pt_mem_threeMarks) *
          MullerSkein.mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
            (nearArc pt_mem_threeMarks) ∨
        x = (q : R) •
          (MullerSkein.mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
              (farArc pt_mem_threeMarks) *
            MullerSkein.mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
              (nearArc pt_mem_threeMarks)) := by
  have hne8 : connectedComponentIn MullerSanity.threeMarks (pt 0 (-8)) ≠
      connectedComponentIn MullerSanity.threeMarks (pt 0 9) := fun e => by
    have := eq_of_connectedComponentIn_pt_eq countable_threeMarks pt_mem_threeMarks.2.1 e
    norm_num at this
  have hne10 : connectedComponentIn MullerSanity.threeMarks (pt 0 (-10)) ≠
      connectedComponentIn MullerSanity.threeMarks (pt 0 9) := fun e => by
    have := eq_of_connectedComponentIn_pt_eq countable_threeMarks pt_mem_threeMarks.2.1 e
    norm_num at this
  have hnear : ∀ T : StatedTangle (𝓡∂ 2) MullerSanity.threeMarks Unit, T.IsCurveLift nearCurve →
      MullerSkein.mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q T =
        MullerSkein.mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
          (nearArc pt_mem_threeMarks) := fun T hT =>
    mk_eq_of_isCurveLift_arc _ _ R q threeMarks_subset_boundary hT isCurveLift_nearArc
      ⟨pt_neg_eight_mem_nearCurve, pt_mem_threeMarks.1⟩
      ⟨pt_nine_mem_nearCurve, pt_mem_threeMarks.2.1⟩ hne8
  have hfar : ∀ T : StatedTangle (𝓡∂ 2) MullerSanity.threeMarks Unit, T.IsCurveLift farCurve →
      MullerSkein.mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q T =
        MullerSkein.mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
          (farArc pt_mem_threeMarks) := fun T hT =>
    mk_eq_of_isCurveLift_arc _ _ R q threeMarks_subset_boundary hT isCurveLift_farArc
      ⟨pt_neg_ten_mem_farCurve, pt_mem_threeMarks.2.2.1⟩
      ⟨pt_nine_mem_farCurve, pt_mem_threeMarks.2.1⟩ hne10
  have hcomm := mk_nearArc_mul_mk_farArc pt_mem_threeMarks countable_threeMarks R q
  rw [isBraceletProduct_two_arcs_iff _ _ R q nearCurve_ne_farCurve
    ⟨_, pt_nine_mem_nearCurve, pt_mem_threeMarks.2.1⟩
    ⟨_, pt_nine_mem_farCurve, pt_mem_threeMarks.2.1⟩]
  constructor
  · rintro ⟨T, T', hT, hT', h | h⟩
    · right
      rw [h, hnear T hT, hfar T' hT', hcomm]
    · left
      rw [h, hnear T hT, hfar T' hT']
  · rintro (rfl | rfl)
    · exact ⟨_, _, isCurveLift_nearArc, isCurveLift_farArc, Or.inr rfl⟩
    · exact ⟨_, _, isCurveLift_nearArc, isCurveLift_farArc, Or.inl hcomm.symm⟩

/-- **Two bracelet products of two arcs at one marked point differ by a power of `q`.**  For the
collection of the near arc and the far arc of the half-plane with three marked points, any two
bracelet products `x` and `y` satisfy `y = q ^ n • x` for an integer `n`: the order of the factors,
which a bracelet product does not prescribe, changes it by a power of `q` only. -/
theorem exists_zpow_smul_eq_of_isBraceletProduct_nearCurve_add_farCurve (R : Type*) [CommRing R]
    (q : Rˣ) {x y : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q}
    (hx : MullerSkein.IsBraceletProduct HalfPlaneBand.halfPlaneOrientation
      MullerSanity.threeMarks R q (Finsupp.single nearCurve 1 + Finsupp.single farCurve 1) x)
    (hy : MullerSkein.IsBraceletProduct HalfPlaneBand.halfPlaneOrientation
      MullerSanity.threeMarks R q (Finsupp.single nearCurve 1 + Finsupp.single farCurve 1) y) :
    ∃ n : ℤ, y = ((q ^ n : Rˣ) : R) • x := by
  rw [isBraceletProduct_nearCurve_add_farCurve_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact ⟨0, by rw [zpow_zero, Units.val_one, one_smul]⟩
  · exact ⟨1, by rw [zpow_one]⟩
  · exact ⟨-1, by rw [zpow_neg_one, smul_smul, Units.inv_mul, one_smul]⟩
  · exact ⟨0, by rw [zpow_zero, Units.val_one, one_smul]⟩

/-- **The two bracelet products of the two arcs are different elements.**  Over the integers modulo
`3` at `q = -1`, the collection of the near arc and the far arc, each with weight `1`, has two
different bracelet products, `b a` and `a b = q b a`: a collection of arcs with a common marked
point does not determine its bracelet product. -/
theorem exists_isBraceletProduct_nearCurve_add_farCurve_ne :
    ∃ x y : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks (ZMod 3) (-1),
      MullerSkein.IsBraceletProduct HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks
        (ZMod 3) (-1) (Finsupp.single nearCurve 1 + Finsupp.single farCurve 1) x ∧
      MullerSkein.IsBraceletProduct HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks
        (ZMod 3) (-1) (Finsupp.single nearCurve 1 + Finsupp.single farCurve 1) y ∧ x ≠ y := by
  refine ⟨_, _, (isBraceletProduct_nearCurve_add_farCurve_iff (ZMod 3) (-1) _).2 (Or.inl rfl),
    (isBraceletProduct_nearCurve_add_farCurve_iff (ZMod 3) (-1) _).2 (Or.inr rfl), fun h => ?_⟩
  have hne := mk_stack_nearArc_farArc_ne pt_mem_threeMarks countable_threeMarks
    (fun _ hy => hy.1) HalfPlaneBand.halfPlaneOrientation (R := ZMod 3) (q := -1) (by decide)
    (by decide)
  rw [← MullerSkein.mk_mul_mk, ← MullerSkein.mk_mul_mk,
    mk_nearArc_mul_mk_farArc pt_mem_threeMarks countable_threeMarks (ZMod 3) (-1)] at hne
  exact hne h.symm

end TwoArcs


/-! ### Bracelets of integer laminations -/

section LaminationBracelet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R] (q : Rˣ)

/-- The bracelets of an integer lamination are its bracelet products: for an integer
lamination the general product is given back. -/
theorem isBracelet_iff_of_isIntegerLamination {μ : Set S →₀ ℕ}
    (hμ : MarkedSurface.IsIntegerLamination P μ) (x : MullerSkein o P R q) :
    MullerSkein.IsBracelet o P R q μ x ↔ MullerSkein.IsBraceletProduct o P R q μ x :=
  and_iff_right hμ

/-- A weighted collection of curves that is no integer lamination has no bracelet. -/
theorem not_isBracelet_of_not_isIntegerLamination {μ : Set S →₀ ℕ}
    (hμ : ¬ MarkedSurface.IsIntegerLamination P μ) (x : MullerSkein o P R q) :
    ¬ MullerSkein.IsBracelet o P R q μ x := fun h => hμ h.1

/-- The empty lamination has exactly one bracelet, the unit. -/
theorem isBracelet_zero_iff (x : MullerSkein o P R q) :
    MullerSkein.IsBracelet o P R q 0 x ↔ x = 1 := by
  rw [isBracelet_iff_of_isIntegerLamination o P R q (LaminationSanity.isIntegerLamination_zero P),
    isBraceletProduct_zero_iff]

/-- The bracelets of a single loop `C` with weight `k ≥ 1`: the loop has bracelets exactly when
it is an irreducible diagram, and they are the elements `T_k(⟨C⟩)`, where `⟨C⟩` runs over the
classes of the lifts of `C`. -/
theorem isBracelet_single_loop_iff {C : Set S} (hC : C ∩ P = ∅) {k : ℕ} (hk : k ≠ 0)
    (x : MullerSkein o P R q) :
    MullerSkein.IsBracelet o P R q (Finsupp.single C k) x ↔
      (MarkedSurface.IsIrreducible P C ∧ IsConnected (C \ P)) ∧
        ∃ T : MarkedTangle I P, T.IsCurveLift C ∧
          x = Polynomial.aeval (MullerSkein.mk o P R q T) (Polynomial.Chebyshev.C R k) := by
  rw [MullerSkein.IsBracelet, LaminationSanity.isIntegerLamination_single_iff hk,
    isBraceletProduct_single_iff o P R q hk]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨T, hT, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact ⟨T, hT, h⟩
    · exact absurd hC (nonempty_iff_ne_empty.1 h)
  · rintro ⟨T, hT, h⟩
    exact ⟨T, hT, Or.inl ⟨hC, h⟩⟩

/-- The bracelets of a single arc `C` with weight `k ≥ 1`: the arc has bracelets exactly when
it is an irreducible diagram that is connected away from the marked points, and they are the
`k`-th powers of the classes of its lifts. -/
theorem isBracelet_single_arc_iff {C : Set S} (hC : (C ∩ P).Nonempty) {k : ℕ} (hk : k ≠ 0)
    (x : MullerSkein o P R q) :
    MullerSkein.IsBracelet o P R q (Finsupp.single C k) x ↔
      (MarkedSurface.IsIrreducible P C ∧ IsConnected (C \ P)) ∧
        ∃ T : MarkedTangle I P, T.IsCurveLift C ∧ x = MullerSkein.mk o P R q T ^ k := by
  rw [MullerSkein.IsBracelet, LaminationSanity.isIntegerLamination_single_iff hk,
    isBraceletProduct_single_arc_iff o P R q hC hk]

/-- **The product rule for the bracelets of a loop**, `T_m T_k = T_(m+k) + T_(m-k)` for
`m > k ≥ 1`: the product of the bracelets of a loop `C` with the weights `m` and `k` is the sum
of its bracelets with the weights `m + k` and `m - k`. -/
theorem isBracelet_single_loop_mul {C : Set S} (hC : C ∩ P = ∅) {m k : ℕ} (hk : k ≠ 0)
    (hkm : k < m) {x y : MullerSkein o P R q}
    (hx : MullerSkein.IsBracelet o P R q (Finsupp.single C m) x)
    (hy : MullerSkein.IsBracelet o P R q (Finsupp.single C k) y) :
    ∃ z w, MullerSkein.IsBracelet o P R q (Finsupp.single C (m + k)) z ∧
      MullerSkein.IsBracelet o P R q (Finsupp.single C (m - k)) w ∧ x * y = z + w := by
  have hl := (LaminationSanity.isIntegerLamination_single_iff hk).1 hy.1
  obtain ⟨z, w, hz, hw, e⟩ := isBraceletProduct_single_loop_mul o P R q hC hk hkm hx.2 hy.2
  exact ⟨z, w, ⟨(LaminationSanity.isIntegerLamination_single_iff (by omega)).2 hl, hz⟩,
    ⟨(LaminationSanity.isIntegerLamination_single_iff (by omega)).2 hl, hw⟩, e⟩

/-- **An integer lamination without arcs has at most one bracelet.**  If no curve of an integer
lamination of `(S, P)` contains a marked point, two bracelets of the lamination are equal; so on
a surface without marked points the bracelet of an integer lamination is unique. -/
theorem isBracelet_unique_of_loops {μ : Set S →₀ ℕ} (hloops : ∀ C ∈ μ.support, C ∩ P = ∅)
    {x y : MullerSkein o P R q} (hx : MullerSkein.IsBracelet o P R q μ x)
    (hy : MullerSkein.IsBracelet o P R q μ y) : x = y :=
  isBraceletProduct_unique_of_isIntegerLamination o P R q hx.1 hloops hx.2 hy.2

/-- **An integer lamination in which no marked point lies on two curves, and whose arcs join
different marked points, has at most one bracelet**, for a marked surface with its marked
points on the boundary.  So the bracelet of an integer lamination is determined, except for the
order of the arcs at a common marked point and the order of the two ends of an arc that returns
to its marked point. -/
theorem isBracelet_unique_of_disjoint [T2Space S] [SecondCountableTopology S]
    (hSP : MarkedSurface.IsMarkedSurface I S P) (hPb : P ⊆ I.boundary S) {μ : Set S →₀ ℕ}
    (harc : ∀ C ∈ μ.support, C ∩ P = ∅ ∨ ∃ a ∈ C ∩ P, ∃ b ∈ C ∩ P, a ≠ b)
    (hd : ∀ C ∈ μ.support, ∀ C' ∈ μ.support, C ≠ C' → C ∩ C' ∩ P = ∅)
    {x y : MullerSkein o P R q} (hx : MullerSkein.IsBracelet o P R q μ x)
    (hy : MullerSkein.IsBracelet o P R q μ y) : x = y :=
  isBraceletProduct_unique_of_isIntegerLamination_of_disjoint o P R q hSP hPb hx.1 harc hd
    hx.2 hy.2

/-- Something that has no bracelet: the empty set, taken as a curve with a positive weight. -/
theorem not_isBracelet_single_empty {k : ℕ} (hk : k ≠ 0) (x : MullerSkein o P R q) :
    ¬ MullerSkein.IsBracelet o P R q (Finsupp.single ∅ k) x := fun h =>
  not_isBraceletProduct_single_empty o P R q hk x h.2

end LaminationBracelet

/-! ### Examples of bracelets of integer laminations -/

section LaminationBraceletExamples

open MarkedHalfPlane HalfPlaneBand HalfPlaneCrossing MarkedSurface.HalfPlaneGraphArc

/-- **A real example: the bracelets of a loop of the torus.**  On the torus without marked
points, for every `n ≥ 1` the loop `Circle × {1}` with weight `n` is an integer lamination, and
it has exactly one bracelet, the Chebyshev polynomial `T_n` of the class of the vertical band
over the loop; this holds for every orientation of the torus. -/
theorem isBracelet_torus_loop_iff (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (R : Type*) [CommRing R] (q : Rˣ) {n : ℕ} (hn : n ≠ 0)
    (x : MullerSkein o (∅ : Set (Circle × Circle)) R q) :
    MullerSkein.IsBracelet o ∅ R q (Finsupp.single {p : Circle × Circle | p.2 = 1} n) x ↔
      x = Polynomial.aeval (MullerSkein.mk o ∅ R q (linkTangle ∅ Unit isBandFamily_torus_loop))
        (Polynomial.Chebyshev.C R n) := by
  rw [isBracelet_iff_of_isIntegerLamination o ∅ R q
    (LaminationSanity.isIntegerLamination_torus_loop hn), isBraceletProduct_torus_loop_iff o R q hn]

/-- The same for the standard orientation `Surface.torusOrientation` of the torus. -/
theorem isBracelet_torusOrientation_loop_iff (R : Type*) [CommRing R] (q : Rˣ) {n : ℕ}
    (hn : n ≠ 0) (x : MullerSkein Surface.torusOrientation (∅ : Set (Circle × Circle)) R q) :
    MullerSkein.IsBracelet Surface.torusOrientation ∅ R q
        (Finsupp.single {p : Circle × Circle | p.2 = 1} n) x ↔
      x = Polynomial.aeval (MullerSkein.mk Surface.torusOrientation ∅ R q
          (linkTangle ∅ Unit isBandFamily_torus_loop)) (Polynomial.Chebyshev.C R n) :=
  isBracelet_torus_loop_iff Surface.torusOrientation R q hn x

/-- The values for the weights `1` and `2`: the loop `Circle × {1}` of the torus has the
bracelet `⟨K⟩` with weight `1` and the bracelet `⟨K⟩ ^ 2 - 2` with weight `2`, where `K` is the
vertical band over the loop: `Brac_2(L) = ⟨L⟩ ^ 2 - 2`, not `⟨L⟩ ^ 2`. -/
theorem isBracelet_torus_loop_one_two
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) (R : Type*) [CommRing R]
    (q : Rˣ) :
    MullerSkein.IsBracelet o ∅ R q (Finsupp.single {p : Circle × Circle | p.2 = 1} 1)
        (MullerSkein.mk o ∅ R q (linkTangle ∅ Unit isBandFamily_torus_loop)) ∧
      MullerSkein.IsBracelet o ∅ R q (Finsupp.single {p : Circle × Circle | p.2 = 1} 2)
        (MullerSkein.mk o ∅ R q (linkTangle ∅ Unit isBandFamily_torus_loop) *
          MullerSkein.mk o ∅ R q (linkTangle ∅ Unit isBandFamily_torus_loop) - 2) := by
  constructor
  · rw [isBracelet_torus_loop_iff o R q one_ne_zero, Nat.cast_one, Polynomial.Chebyshev.C_one,
      Polynomial.aeval_X]
  · rw [isBracelet_torus_loop_iff o R q two_ne_zero, Nat.cast_ofNat, Polynomial.Chebyshev.C_two,
      map_sub, map_pow, Polynomial.aeval_X, sq, map_ofNat]

/-- **Something that fails: a circle that bounds a disc.**  The unit circle of the plane
without marked points, with any weight `n ≥ 1`, has no bracelet: it is a simple loop, and for
the weight `2` the element `⟨K⟩ ^ 2 - 2` is a product of its bracelet factors
(`isBraceletProduct_circle_two`), but the circle bounds a disc, so it is not an irreducible
diagram and the collection is no integer lamination. -/
theorem not_isBracelet_circle (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (R : Type*) [CommRing R]
    (q : Rˣ) {n : ℕ} (hn : n ≠ 0) (x : MullerSkein o (∅ : Set ℂ) R q) :
    ¬ MullerSkein.IsBracelet o ∅ R q (Finsupp.single (Metric.sphere (0 : ℂ) 1) n) x := fun h =>
  LaminationSanity.not_isIntegerLamination_trivial_loop
    ((LaminationSanity.isIntegerLamination_single_iff one_ne_zero).2
      ((LaminationSanity.isIntegerLamination_single_iff hn).1 h.1))

/-- **Something that fails: two parallel loops.**  The loops `Circle × {1}` and `Circle × {-1}`
of the torus, each with weight `1`, have no bracelet: they are ambient isotopic, so the
collection is no integer lamination.  The lamination of these two curves is the loop
`Circle × {1}` with weight `2`, whose bracelet is `⟨K⟩ ^ 2 - 2` and not the product `⟨K⟩ ^ 2`
of two parallel copies. -/
theorem not_isBracelet_parallel_loops
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) (R : Type*) [CommRing R]
    (q : Rˣ) (x : MullerSkein o (∅ : Set (Circle × Circle)) R q) :
    ¬ MullerSkein.IsBracelet o ∅ R q
      (Finsupp.single {p : Circle × Circle | p.2 = 1} 1 +
        Finsupp.single {p : Circle × Circle | p.2 = -1} 1) x := fun h =>
  LaminationSanity.not_isIntegerLamination_parallel_loops h.1

/-- Something that is not a bracelet: over a ring with a unit `q` such that `q + q⁻¹ = 1`, the
skein algebra of the half-plane with two marked points is not zero, and `0` is not a bracelet of
the empty lamination. -/
theorem not_isBracelet_zero_zero {R : Type*} [CommRing R] [Nontrivial R] {q : Rˣ}
    (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1) :
    ¬ MullerSkein.IsBracelet HalfPlaneBand.halfPlaneOrientation marks R q 0 0 := fun h =>
  not_isBraceletProduct_zero_zero hq h.2

/-- In the half-plane with the two marked points `(0, 0)` and `(0, 1)` of its boundary, the arc
`t ↦ (t (1 - t), t)` between them, with any weight `k ≥ 1`, is an integer lamination: a simple
arc, irreducible and connected away from its ends. -/
theorem isIntegerLamination_arch {k : ℕ} (hk : k ≠ 0) :
    MarkedSurface.IsIntegerLamination marks (Finsupp.single (arch id '' Icc 0 1) k) := by
  have hM : ∀ x ∈ graphArc (fun w : ℝ => max (w * (1 - w)) 0) 0 1,
      x ∈ marks ↔ x.val 1 = 0 ∨ x.val 1 = 1 := by
    rintro x ⟨-, -, h3⟩
    have h3' : x.val 0 = max (x.val 1 * (1 - x.val 1)) 0 := h3
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with h | h <;> rw [h3', h] <;> norm_num
  rw [arch_image_eq_graphArc]
  exact (LaminationSanity.isIntegerLamination_single_iff hk).2
    ⟨isIrreducible_graphArc isBump_arch hM, isConnected_graphArc_diff isBump_arch hM⟩

/-- **A real example: the bracelets of an arc.**  In the half-plane with two marked points on
its boundary, the arc `t ↦ (t (1 - t), t)` between them with a weight `k ≥ 1` is an integer
lamination, and the `k`-th power of the class of every U-turn over the arc, whatever the
heights of its ends, is a bracelet of it. -/
theorem isBracelet_uTurn (R : Type*) [CommRing R] (q : Rˣ) (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|)
    {k : ℕ} (hk : k ≠ 0) :
    MullerSkein.IsBracelet HalfPlaneBand.halfPlaneOrientation marks R q
      (Finsupp.single (arch id '' Icc 0 1) k)
      (MullerSkein.mk HalfPlaneBand.halfPlaneOrientation marks R q (uTurn h₀ h₁ hh) ^ k) :=
  ⟨isIntegerLamination_arch hk, isBraceletProduct_uTurn R q h₀ h₁ hh hk⟩

/-- The arc `t ↦ (t (1 - t), t)` with a weight `k ≥ 1` has exactly one bracelet, the `k`-th
power of the class of the U-turn between the heights `2` and `0`: the bracelet of an arc
between two different marked points is determined. -/
theorem isBracelet_uTurn_iff (R : Type*) [CommRing R] (q : Rˣ) {k : ℕ} (hk : k ≠ 0)
    (x : MullerSkein HalfPlaneBand.halfPlaneOrientation marks R q) :
    MullerSkein.IsBracelet HalfPlaneBand.halfPlaneOrientation marks R q
        (Finsupp.single (arch id '' Icc 0 1) k) x ↔
      x = MullerSkein.mk HalfPlaneBand.halfPlaneOrientation marks R q
        (uTurn 2 0 (by norm_num)) ^ k := by
  rw [isBracelet_iff_of_isIntegerLamination _ _ R q (isIntegerLamination_arch hk),
    isBraceletProduct_uTurn_iff R q hk]

/-- The near arc is the graph of the function `w ↦ exp (-smoothAbs w) * cut (-8) 9 w` over
`[-8, 9]`. -/
theorem nearCurve_eq_graphArc :
    nearCurve = graphArc (fun w => Real.exp (-smoothAbs w) * cut (-8) 9 w) (-8) 9 :=
  curve_image_eq_graphArc (fun _ => Real.exp_pos _) (by norm_num)

/-- The far arc is the graph of the function `w ↦ exp (smoothAbs w) * cut (-10) 9 w` over
`[-10, 9]`. -/
theorem farCurve_eq_graphArc :
    farCurve = graphArc (fun w => Real.exp (smoothAbs w) * cut (-10) 9 w) (-10) 9 :=
  curve_image_eq_graphArc (fun _ => Real.exp_pos _) (by norm_num)

/-- **Two arcs with a common marked point form an integer lamination.**  In the half-plane with
the three marked points `(0, -10)`, `(0, -8)`, `(0, 9)`, the near arc from `(0, -8)` to `(0, 9)`
and the far arc from `(0, -10)` to `(0, 9)`, with any positive weights, form an integer
lamination: each is an irreducible arc between two marked points, they meet only in the marked
point `(0, 9)`, and they are not isotopic, because their other ends are different marked
points. -/
theorem isIntegerLamination_nearCurve_add_farCurve {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    MarkedSurface.IsIntegerLamination MullerSanity.threeMarks
      (Finsupp.single nearCurve a + Finsupp.single farCurve b) := by
  have hbn : IsBump (fun w => Real.exp (-smoothAbs w) * cut (-8) 9 w) (-8) 9 :=
    isBump_mul_cut (Real.continuous_exp.comp contDiff_smoothAbs.continuous.neg)
      (fun _ => Real.exp_pos _) (by norm_num)
  have hbf : IsBump (fun w => Real.exp (smoothAbs w) * cut (-10) 9 w) (-10) 9 :=
    isBump_mul_cut (Real.continuous_exp.comp contDiff_smoothAbs.continuous)
      (fun _ => Real.exp_pos _) (by norm_num)
  have hMn : ∀ x ∈ graphArc (fun w => Real.exp (-smoothAbs w) * cut (-8) 9 w) (-8) 9,
      x ∈ MullerSanity.threeMarks ↔ x.val 1 = -8 ∨ x.val 1 = 9 := by
    rintro x ⟨h1, h2, h3⟩
    have h3' : x.val 0 = Real.exp (-smoothAbs (x.val 1)) * cut (-8) 9 (x.val 1) := h3
    constructor
    · rintro ⟨-, h | h | h⟩
      · rw [h] at h1
        norm_num at h1
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨by rw [h3', h, cut_eq_zero_iff.2 (Or.inl le_rfl), mul_zero], Or.inr (Or.inl h)⟩
      · exact ⟨by rw [h3', h, cut_eq_zero_iff.2 (Or.inr le_rfl), mul_zero], Or.inr (Or.inr h)⟩
  have hMf : ∀ x ∈ graphArc (fun w => Real.exp (smoothAbs w) * cut (-10) 9 w) (-10) 9,
      x ∈ MullerSanity.threeMarks ↔ x.val 1 = -10 ∨ x.val 1 = 9 := by
    rintro x ⟨h1, h2, h3⟩
    have h3' : x.val 0 = Real.exp (smoothAbs (x.val 1)) * cut (-10) 9 (x.val 1) := h3
    constructor
    · rintro ⟨h0, h | h | h⟩
      · exact Or.inl h
      · exfalso
        rw [h3', h] at h0
        have hc : cut (-10) 9 (-8) ≠ 0 := fun e => by
          rcases cut_eq_zero_iff.1 e with h' | h' <;> norm_num at h'
        exact mul_ne_zero (Real.exp_pos _).ne' hc h0
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨by rw [h3', h, cut_eq_zero_iff.2 (Or.inl le_rfl), mul_zero], Or.inl h⟩
      · exact ⟨by rw [h3', h, cut_eq_zero_iff.2 (Or.inr le_rfl), mul_zero], Or.inr (Or.inr h)⟩
  refine (LaminationSanity.isIntegerLamination_pair_iff nearCurve_ne_farCurve ha hb).2
    ⟨?_, ?_, ?_, fun hiso => ?_⟩
  · rw [nearCurve_eq_graphArc]
    exact ⟨isIrreducible_graphArc hbn hMn, isConnected_graphArc_diff hbn hMn⟩
  · rw [farCurve_eq_graphArc]
    exact ⟨isIrreducible_graphArc hbf hMf, isConnected_graphArc_diff hbf hMf⟩
  · rw [nearCurve_inter_farCurve, singleton_subset_iff]
    exact pt_mem_threeMarks.2.1
  · have hmem : pt 0 (-8) ∈ nearCurve ∩ MullerSanity.threeMarks :=
      ⟨pt_neg_eight_mem_nearCurve, pt_mem_threeMarks.1⟩
    rw [hiso.inter_marked_eq] at hmem
    have h2 : pt 0 (-8) ∈ nearCurve ∩ farCurve := ⟨pt_neg_eight_mem_nearCurve, hmem.1⟩
    rw [nearCurve_inter_farCurve, mem_singleton_iff, pt_eq_iff] at h2
    norm_num at h2

/-- **A real example: the bracelets of two arcs with a common marked point.**  In the half-plane
with three marked points, the integer lamination of the near arc and the far arc, each with
weight `1`, has exactly the bracelets `b a` and `q b a`, where `a` is the class of the lift
`nearArc` of the near arc and `b` the class of the lift `farArc` of the far arc: the two orders
of the factors give `b a` and `a b = q b a`. -/
theorem isBracelet_nearCurve_add_farCurve_iff (R : Type*) [CommRing R] (q : Rˣ)
    (x : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q) :
    MullerSkein.IsBracelet HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
        (Finsupp.single nearCurve 1 + Finsupp.single farCurve 1) x ↔
      x = MullerSkein.mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
            (farArc pt_mem_threeMarks) *
          MullerSkein.mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
            (nearArc pt_mem_threeMarks) ∨
        x = (q : R) •
          (MullerSkein.mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
              (farArc pt_mem_threeMarks) *
            MullerSkein.mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
              (nearArc pt_mem_threeMarks)) := by
  rw [isBracelet_iff_of_isIntegerLamination _ _ R q
    (isIntegerLamination_nearCurve_add_farCurve one_ne_zero one_ne_zero),
    isBraceletProduct_nearCurve_add_farCurve_iff]

/-- **At `q = 1` the two arcs have one bracelet.**  In the skein algebra at the parameter `1`
the integer lamination of the near arc and the far arc, each with weight `1`, has exactly one
bracelet, the product `b a` of the classes of the two arcs: the order of the factors does not
matter there, and the single element `Brac(μ)` of the skein algebra at `q = 1` is given
back. -/
theorem isBracelet_nearCurve_add_farCurve_one_iff (R : Type*) [CommRing R]
    (x : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R 1) :
    MullerSkein.IsBracelet HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R 1
        (Finsupp.single nearCurve 1 + Finsupp.single farCurve 1) x ↔
      x = MullerSkein.mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R 1
            (farArc pt_mem_threeMarks) *
          MullerSkein.mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R 1
            (nearArc pt_mem_threeMarks) := by
  rw [isBracelet_nearCurve_add_farCurve_iff, Units.val_one, one_smul, or_self]

/-- **Two bracelets of two arcs at one marked point differ by a power of `q`.**  For the
integer lamination of the near arc and the far arc of the half-plane with three marked points,
any two bracelets `x` and `y` satisfy `y = q ^ n • x` for an integer `n`: the order of the
factors, which the product of the source does not prescribe, changes a bracelet by a power of
`q` only. -/
theorem exists_zpow_smul_eq_of_isBracelet_nearCurve_add_farCurve (R : Type*) [CommRing R]
    (q : Rˣ) {x y : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q}
    (hx : MullerSkein.IsBracelet HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
      (Finsupp.single nearCurve 1 + Finsupp.single farCurve 1) x)
    (hy : MullerSkein.IsBracelet HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
      (Finsupp.single nearCurve 1 + Finsupp.single farCurve 1) y) :
    ∃ n : ℤ, y = ((q ^ n : Rˣ) : R) • x :=
  exists_zpow_smul_eq_of_isBraceletProduct_nearCurve_add_farCurve R q hx.2 hy.2

/-- **An integer lamination with two different bracelets.**  Over the integers modulo `3` at
`q = -1`, the integer lamination of the near arc and the far arc, each with weight `1`, has two
different bracelets, `b a` and `a b = q b a`: an integer lamination with two arcs at one marked
point does not determine its bracelet, only its bracelets up to powers of `q`. -/
theorem exists_isBracelet_nearCurve_add_farCurve_ne :
    ∃ x y : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks (ZMod 3) (-1),
      MullerSkein.IsBracelet HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks
        (ZMod 3) (-1) (Finsupp.single nearCurve 1 + Finsupp.single farCurve 1) x ∧
      MullerSkein.IsBracelet HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks
        (ZMod 3) (-1) (Finsupp.single nearCurve 1 + Finsupp.single farCurve 1) y ∧ x ≠ y := by
  obtain ⟨x, y, hx, hy, hne⟩ := exists_isBraceletProduct_nearCurve_add_farCurve_ne
  exact ⟨x, y,
    ⟨isIntegerLamination_nearCurve_add_farCurve one_ne_zero one_ne_zero, hx⟩,
    ⟨isIntegerLamination_nearCurve_add_farCurve one_ne_zero one_ne_zero, hy⟩, hne⟩

end LaminationBraceletExamples

/-! ### Representatives of the bracelets modulo powers of `q` -/

section Representatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S)

/-- **The bracelets have representatives modulo powers of `q`.**  There is a set `B` of
bracelets of integer laminations that contains, for every bracelet `x` of every integer
lamination, exactly one element `y` with `x = q ^ n • y` for some integer `n`: choose one
element in each class of the bracelets for the relation `x = q ^ n • y`. -/
theorem exists_bracelet_representatives :
    ∃ B : Set (MullerSkein o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit),
      (∀ x ∈ B, ∃ μ,
        MullerSkein.IsBracelet o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit μ x) ∧
      ∀ μ x,
        MullerSkein.IsBracelet o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit μ x →
          ∃! y, y ∈ B ∧ ∃ n : ℤ, x = (LaurentPolynomial.T n : ℤ[T;T⁻¹]) • y := by
  classical
  let A := MullerSkein o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit
  let 𝔅 : Set A := {x | ∃ μ,
    MullerSkein.IsBracelet o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit μ x}
  let s : Setoid 𝔅 :=
    { r := fun x y => ∃ n : ℤ, (x : A) = (LaurentPolynomial.T n : ℤ[T;T⁻¹]) • (y : A)
      iseqv :=
        ⟨fun x => ⟨0, by rw [LaurentPolynomial.T_zero, one_smul]⟩,
          fun {x y} ⟨n, h⟩ => ⟨-n, by
            rw [h, smul_smul, ← LaurentPolynomial.T_add, neg_add_cancel,
              LaurentPolynomial.T_zero, one_smul]⟩,
          fun {x y z} ⟨n, h⟩ ⟨m, h'⟩ => ⟨n + m, by
            rw [h, h', smul_smul, ← LaurentPolynomial.T_add]⟩⟩ }
  refine ⟨range fun c : Quotient s => ((Quotient.out c : 𝔅) : A), ?_, fun μ x hx => ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact (Quotient.out c).2
  · let x' : 𝔅 := ⟨x, μ, hx⟩
    obtain ⟨n, hn⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk s x'))
    refine ⟨_, ⟨⟨Quotient.mk s x', rfl⟩, -n, ?_⟩, ?_⟩
    · change x = _ • ((Quotient.out (Quotient.mk s x') : 𝔅) : A)
      rw [hn, smul_smul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
        one_smul]
    · rintro _ ⟨⟨c, rfl⟩, m, hm⟩
      have : Quotient.mk s x' = c := by
        rw [← Quotient.out_eq c]
        exact Quotient.sound ⟨m, hm⟩
      rw [this]

/-- **Positivity does not depend on the representatives.**  If one set of representatives of
the bracelets modulo powers of `q` is a positive basis of the skein algebra over
`ℤ[q, q⁻¹]`, then so is every other one: the members of the second are the members of the
first multiplied by powers of `q`. -/
theorem isLaurentPositiveBasis_of_bracelet_representatives
    {B B' : Set (MullerSkein o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)}
    (hB : ∀ x ∈ B, ∃ μ,
      MullerSkein.IsBracelet o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit μ x)
    (hB₁ : ∀ μ x,
      MullerSkein.IsBracelet o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit μ x →
        ∃! y, y ∈ B ∧ ∃ n : ℤ, x = (LaurentPolynomial.T n : ℤ[T;T⁻¹]) • y)
    (hB' : ∀ x ∈ B', ∃ μ,
      MullerSkein.IsBracelet o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit μ x)
    (hB'₁ : ∀ μ x,
      MullerSkein.IsBracelet o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit μ x →
        ∃! y, y ∈ B' ∧ ∃ n : ℤ, x = (LaurentPolynomial.T n : ℤ[T;T⁻¹]) • y)
    (h : Algebra.IsLaurentPositiveBasis ℤ
      (fun b : B => (b : MullerSkein o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit))) :
    Algebra.IsLaurentPositiveBasis ℤ
      (fun b : B' => (b : MullerSkein o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)) := by
  classical
  have hinv : ∀ {x y : MullerSkein o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit} {n : ℤ},
      x = (LaurentPolynomial.T n : ℤ[T;T⁻¹]) • y →
        y = (LaurentPolynomial.T (-n) : ℤ[T;T⁻¹]) • x := fun {x y n} e => by
    rw [e, smul_smul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
      one_smul]
  have hex : ∀ b' : B', ∃ b : B, ∃ n : ℤ,
      (b' : MullerSkein o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) =
        (LaurentPolynomial.T n : ℤ[T;T⁻¹]) • (b : MullerSkein o P ℤ[T;T⁻¹] _) := by
    intro b'
    obtain ⟨μ, hx⟩ := hB' b' b'.2
    obtain ⟨y, ⟨hy, n, hn⟩, -⟩ := hB₁ μ b' hx
    exact ⟨⟨y, hy⟩, n, hn⟩
  choose f n hf using hex
  have hinj : Function.Injective f := by
    intro b₁ b₂ e
    obtain ⟨μ, hx⟩ := hB' b₁ b₁.2
    have h1 := hf b₁
    have h2 := hf b₂
    rw [e] at h1
    refine Subtype.ext ((hB'₁ μ b₁ hx).unique ⟨b₁.2, 0, ?_⟩ ⟨b₂.2, n b₁ - n b₂, ?_⟩)
    · rw [LaurentPolynomial.T_zero, one_smul]
    · rw [h1, h2, smul_smul, ← LaurentPolynomial.T_add, sub_add_cancel]
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨μ, hx⟩ := hB b b.2
    obtain ⟨y, ⟨hy, m, hm⟩, -⟩ := hB'₁ μ b hx
    refine ⟨⟨y, hy⟩, Subtype.ext ((hB₁ μ b hx).unique ⟨(f ⟨y, hy⟩).2, m + n ⟨y, hy⟩, ?_⟩
      ⟨b.2, 0, ?_⟩)⟩
    · have e : y = (LaurentPolynomial.T (n ⟨y, hy⟩) : ℤ[T;T⁻¹]) • (f ⟨y, hy⟩ : MullerSkein o P
          ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) := hf ⟨y, hy⟩
      rw [hm]
      conv_lhs => rw [e]
      rw [smul_smul, ← LaurentPolynomial.T_add]
    · rw [LaurentPolynomial.T_zero, one_smul]
  have key := PositiveBasisSanity.isLaurentPositiveBasis_T_smul
    (PositiveBasisSanity.isLaurentPositiveBasis_comp_equiv (Equiv.ofBijective f ⟨hinj, hsurj⟩) h)
    n
  have hfun : (fun b : B' => (b : MullerSkein o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)) =
      fun b' => (LaurentPolynomial.T (n b') : ℤ[T;T⁻¹]) •
        ((fun b : B => (b : MullerSkein o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)) ∘
          Equiv.ofBijective f ⟨hinj, hsurj⟩) b' := funext hf
  rw [hfun]
  exact key

/-- **The positivity conjecture does not depend on the representatives.**  That every set of
representatives of the bracelets modulo powers of `q` is a positive basis of the skein algebra
over `ℤ[q, q⁻¹]` is equivalent to that some set of representatives is one. -/
theorem forall_isLaurentPositiveBasis_iff_exists :
    (∀ B : Set (MullerSkein o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit),
      (∀ x ∈ B, ∃ μ,
        MullerSkein.IsBracelet o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit μ x) →
      (∀ μ x,
        MullerSkein.IsBracelet o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit μ x →
          ∃! y, y ∈ B ∧ ∃ n : ℤ, x = (LaurentPolynomial.T n : ℤ[T;T⁻¹]) • y) →
      Algebra.IsLaurentPositiveBasis ℤ
        (fun b : B => (b : MullerSkein o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit))) ↔
    ∃ B : Set (MullerSkein o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit),
      (∀ x ∈ B, ∃ μ,
        MullerSkein.IsBracelet o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit μ x) ∧
      (∀ μ x,
        MullerSkein.IsBracelet o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit μ x →
          ∃! y, y ∈ B ∧ ∃ n : ℤ, x = (LaurentPolynomial.T n : ℤ[T;T⁻¹]) • y) ∧
      Algebra.IsLaurentPositiveBasis ℤ
        (fun b : B => (b : MullerSkein o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)) := by
  constructor
  · intro h
    obtain ⟨B, hB, hB₁⟩ := exists_bracelet_representatives o P
    exact ⟨B, hB, hB₁, h B hB hB₁⟩
  · rintro ⟨B, hB, hB₁, h⟩ B' hB' hB'₁
    exact isLaurentPositiveBasis_of_bracelet_representatives o P hB hB₁ hB' hB'₁ h

end Representatives

/-! ### The specialisation of the quantum parameter -/

section Specialize

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) {R : Type*} [CommRing R] (a : Rˣ)

/-- The specialisation does not depend on the combination of tangles that represents an
element: the class of every combination `c` with coefficients in the Laurent polynomials is sent
to the class of the combination of the same tangles with the coefficients evaluated at `q = a`.
Indeed the evaluation sends the skein relation, the trivial loop relation and the trivial arc
relation at the variable `q` to the same relations at `a`. -/
theorem specialize_quotient_mk (c : StatedTangle.Class I P Unit →₀ R[T;T⁻¹]) :
    MullerSkein.specialize o P a (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk
        (Finsupp.mapRange (LaurentPolynomial.eval₂ (RingHom.id R) a) (map_zero _) c) := by
  rfl

/-- The specialisation sends zero to zero. -/
theorem specialize_zero :
    MullerSkein.specialize o P a
      (0 : MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) = 0 := by
  have h := specialize_quotient_mk o P a 0
  rwa [Finsupp.mapRange_zero] at h

/-- The specialisation is additive. -/
theorem specialize_add (x y : MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) :
    MullerSkein.specialize o P a (x + y) =
      MullerSkein.specialize o P a x + MullerSkein.specialize o P a y := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective
    (mullerSubmodule o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) x
  obtain ⟨c', rfl⟩ := Submodule.Quotient.mk_surjective
    (mullerSubmodule o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) y
  have h := specialize_quotient_mk o P a (c + c')
  rw [Finsupp.mapRange_add (map_add _)] at h
  rw [specialize_quotient_mk, specialize_quotient_mk]
  exact h

/-- The specialisation keeps the tangles: it sends the class of a tangle over the Laurent
polynomials to the class of the same tangle at `q = a`. -/
theorem specialize_mk (K : MarkedTangle I P) :
    MullerSkein.specialize o P a
        (MullerSkein.mk o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit K) =
      MullerSkein.mk o P R a K := by
  refine (specialize_quotient_mk o P a _).trans ?_
  refine congrArg (Submodule.Quotient.mk (p := mullerSubmodule o P R a)) ?_
  exact (Finsupp.mapRange_single (f := LaurentPolynomial.eval₂ (RingHom.id R) a)
    (hf := map_zero _)).trans (congrArg (Finsupp.single _) (map_one _))

/-- The specialisation evaluates the coefficients at `q = a`: it is semilinear with respect to
the evaluation of Laurent polynomials at `a`. -/
theorem specialize_smul (r : R[T;T⁻¹])
    (x : MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) :
    MullerSkein.specialize o P a (r • x) =
      LaurentPolynomial.eval₂ (RingHom.id R) a r • MullerSkein.specialize o P a x := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective
    (mullerSubmodule o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) x
  have h := specialize_quotient_mk o P a (r • c)
  have hr : Finsupp.mapRange (LaurentPolynomial.eval₂ (RingHom.id R) a) (map_zero _) (r • c) =
      LaurentPolynomial.eval₂ (RingHom.id R) a r •
        Finsupp.mapRange (LaurentPolynomial.eval₂ (RingHom.id R) a) (map_zero _) c :=
    (Finsupp.mapRange.linearMap
      (LaurentPolynomial.eval₂ (RingHom.id R) a).toSemilinearMap).map_smulₛₗ r c
  rw [hr] at h
  rw [specialize_quotient_mk]
  exact h

/-- The specialisation sends the variable `q` to `a`: a power `q ^ n` acts after specialisation
as `a ^ n`. -/
theorem specialize_T_smul (n : ℤ)
    (x : MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) :
    MullerSkein.specialize o P a ((LaurentPolynomial.T n : R[T;T⁻¹]) • x) =
      ((a ^ n : Rˣ) : R) • MullerSkein.specialize o P a x := by
  rw [specialize_smul, LaurentPolynomial.eval₂_T]

/-- The specialisation is linear over the constants. -/
theorem specialize_C_smul (r : R)
    (x : MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) :
    MullerSkein.specialize o P a ((LaurentPolynomial.C r : R[T;T⁻¹]) • x) =
      r • MullerSkein.specialize o P a x := by
  rw [specialize_smul, LaurentPolynomial.eval₂_C, RingHom.id_apply]

/-- The multiples of `q - a` are sent to zero. -/
theorem specialize_sub_smul (x : MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) :
    MullerSkein.specialize o P a
      ((LaurentPolynomial.T 1 - LaurentPolynomial.C (a : R) : R[T;T⁻¹]) • x) = 0 := by
  rw [specialize_smul, map_sub, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C, zpow_one,
    RingHom.id_apply, sub_self, zero_smul]

/-- The specialisation sends the unit to the unit. -/
theorem specialize_one :
    MullerSkein.specialize o P a
      (1 : MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) = 1 := by
  rw [MullerSkein.one_def, specialize_mk, ← MullerSkein.one_def]

/-- The specialisation is multiplicative: it is a homomorphism of rings. -/
theorem specialize_mul (x y : MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) :
    MullerSkein.specialize o P a (x * y) =
      MullerSkein.specialize o P a x * MullerSkein.specialize o P a y := by
  induction x using MullerSkein.induction_on with
  | hmk K =>
    induction y using MullerSkein.induction_on with
    | hmk K' =>
      rw [MullerSkein.mk_mul_mk, specialize_mk, specialize_mk, specialize_mk,
        MullerSkein.mk_mul_mk]
    | hzero => rw [mul_zero, specialize_zero, mul_zero]
    | hadd y y' hy hy' => rw [mul_add, specialize_add, specialize_add, mul_add, hy, hy']
    | hsmul r y hy => rw [mul_smul_comm, specialize_smul, specialize_smul, mul_smul_comm, hy]
  | hzero => rw [zero_mul, specialize_zero, zero_mul]
  | hadd x x' hx hx' => rw [add_mul, specialize_add, specialize_add, add_mul, hx, hx']
  | hsmul r x hx => rw [smul_mul_assoc, specialize_smul, specialize_smul, smul_mul_assoc, hx]

/-- The specialisation is surjective. -/
theorem specialize_surjective : Function.Surjective (MullerSkein.specialize o P a) := by
  intro y
  induction y using MullerSkein.induction_on with
  | hmk K => exact ⟨_, specialize_mk o P a K⟩
  | hzero => exact ⟨0, specialize_zero o P a⟩
  | hadd y y' hy hy' =>
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨x', rfl⟩ := hy'
    exact ⟨x + x', specialize_add o P a x x'⟩
  | hsmul r y hy =>
    obtain ⟨x, rfl⟩ := hy
    exact ⟨(LaurentPolynomial.C r : R[T;T⁻¹]) • x, specialize_C_smul o P a r x⟩

/-- The specialisation is the only additive map that sends a multiple `r • ⟨K⟩` of the class of
a tangle to the multiple of the class of `K` by the value of `r` at `q = a`. -/
theorem eq_specialize
    (ψ : MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit →+ MullerSkein o P R a)
    (hψ : ∀ (r : R[T;T⁻¹]) (K : MarkedTangle I P),
      ψ (r • MullerSkein.mk o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit K) =
        LaurentPolynomial.eval₂ (RingHom.id R) a r • MullerSkein.mk o P R a K)
    (x : MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) :
    ψ x = MullerSkein.specialize o P a x := by
  have key : ∀ r : R[T;T⁻¹], ψ (r • x) = MullerSkein.specialize o P a (r • x) := by
    induction x using MullerSkein.induction_on with
    | hmk K =>
      intro r
      rw [hψ, specialize_smul, specialize_mk]
    | hzero =>
      intro r
      rw [smul_zero, map_zero, specialize_zero]
    | hadd x x' hx hx' =>
      intro r
      rw [smul_add, map_add, specialize_add, hx, hx']
    | hsmul s x hx =>
      intro r
      rw [smul_smul, hx]
  simpa using key 1

/-- **The specialisation is the quotient by `q - a`.**  An element is sent to zero exactly when
it is a multiple of `q - a`. -/
theorem specialize_eq_zero_iff
    (x : MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) :
    MullerSkein.specialize o P a x = 0 ↔
      ∃ y, x = (LaurentPolynomial.T 1 - LaurentPolynomial.C (a : R) : R[T;T⁻¹]) • y := by
  constructor
  · intro h
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1
      ((MullerSkein.ker_baseChange_eval₂ a o P).le (LinearMap.mem_ker.2 h))
    exact ⟨y, hy.symm⟩
  · rintro ⟨y, rfl⟩
    exact specialize_sub_smul o P a y

/-- Two elements have the same specialisation exactly when they differ by a multiple of
`q - a`: the skein algebra at `a` is the generic one modulo `q - a`. -/
theorem specialize_eq_specialize_iff
    (x x' : MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) :
    MullerSkein.specialize o P a x = MullerSkein.specialize o P a x' ↔
      ∃ y, x - x' = (LaurentPolynomial.T 1 - LaurentPolynomial.C (a : R) : R[T;T⁻¹]) • y := by
  have h := specialize_add o P a (x - x') x'
  rw [sub_add_cancel] at h
  rw [← specialize_eq_zero_iff o P a, h, add_eq_right]

/-- The trivial loop has the value `-(a² + a⁻²)` after specialisation, so `-2` at `q = 1`. -/
theorem specialize_loop {T T' : MarkedTangle I P}
    (h : StatedTangle.IsTrivialLoopUnion o T T') :
    MullerSkein.specialize o P a
        (MullerSkein.mk o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit T') =
      -(((a : R) * (a : R) + ((a⁻¹ : Rˣ) : R) * ((a⁻¹ : Rˣ) : R)) • MullerSkein.mk o P R a T) := by
  rw [specialize_mk, MullerSkein.mk_trivialLoop o P R a h]

/-- The specialisation commutes with the evaluation of polynomials. -/
theorem specialize_aeval (x : MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)
    (p : Polynomial R[T;T⁻¹]) :
    MullerSkein.specialize o P a (Polynomial.aeval x p) =
      Polynomial.aeval (MullerSkein.specialize o P a x)
        (p.map (LaurentPolynomial.eval₂ (RingHom.id R) a)) := by
  have hpow : ∀ n : ℕ, MullerSkein.specialize o P a (x ^ n) =
      MullerSkein.specialize o P a x ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, specialize_one]
    | succ n ih => rw [pow_succ, pow_succ, specialize_mul, ih]
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => rw [map_add, specialize_add, Polynomial.map_add, map_add, hp, hp']
  | monomial n r =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_mul_assoc, one_mul, specialize_smul, hpow]

/-- The specialisation of a bracelet product is a bracelet product of the same collection of curves:
the quantum bracelet products specialise to the bracelet products at `q = a`. -/
theorem isBraceletProduct_specialize {μ : Set S →₀ ℕ}
    {x : MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit}
    (hx : MullerSkein.IsBraceletProduct o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit μ x) :
    MullerSkein.IsBraceletProduct o P R a μ (MullerSkein.specialize o P a x) := by
  classical
  obtain ⟨l, K, hl, hK, rfl⟩ := hx
  refine ⟨l, K, hl, hK, ?_⟩
  have hprod : ∀ l' : List (MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit),
      MullerSkein.specialize o P a l'.prod = (l'.map (MullerSkein.specialize o P a)).prod := by
    intro l'
    induction l' with
    | nil => rw [List.prod_nil, List.map_nil, List.prod_nil, specialize_one]
    | cons y l' ih => rw [List.prod_cons, List.map_cons, List.prod_cons, specialize_mul, ih]
  rw [hprod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun C _ => ?_)
  simp only [Function.comp_apply]
  split_ifs
  · rw [specialize_aeval, specialize_mk, Polynomial.Chebyshev.map_C]
  · have hpow : ∀ n : ℕ, MullerSkein.specialize o P a
        (MullerSkein.mk o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit (K C) ^ n) =
        MullerSkein.mk o P R a (K C) ^ n := by
      intro n
      induction n with
      | zero => rw [pow_zero, pow_zero, specialize_one]
      | succ n ih => rw [pow_succ, pow_succ, specialize_mul, ih, specialize_mk]
    exact hpow _

/-- The specialisation of a bracelet of an integer lamination is a bracelet of the same
lamination: the quantum bracelets specialise to the bracelets at `q = a`. -/
theorem isBracelet_specialize {μ : Set S →₀ ℕ}
    {x : MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit}
    (hx : MullerSkein.IsBracelet o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit μ x) :
    MullerSkein.IsBracelet o P R a μ (MullerSkein.specialize o P a x) :=
  ⟨hx.1, isBraceletProduct_specialize o P a hx.2⟩

end Specialize

/-- **The specialisation at `q = 1` forgets the parameter.**  On the surface without points the
elements `q • 1` and `1` differ over `ℤ[q, q⁻¹]` and have the same image at `q = 1`, so the
specialisation is no bijection of skein algebras. -/
theorem specialize_not_injective :
    ¬ Function.Injective (MullerSkein.specialize MullerSkein.noPoints
      (∅ : Set MullerSkein.NoPoints) (1 : ℤˣ)) := by
  intro h
  have e := h (a₁ := (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • 1) (a₂ := 1)
    (by rw [specialize_T_smul, specialize_one, one_zpow, Units.val_one]; exact one_smul ℤ _)
  have e' := MullerSkein.smul_one_injective_of_isEmpty MullerSkein.noPoints ∅ _ _
    (e.trans (one_smul ℤ[T;T⁻¹] _).symm)
  have e'' := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)) e'
  rw [LaurentPolynomial.eval₂_T, map_one, zpow_one] at e''
  exact absurd e'' (by decide)

/-! ### Crossings need not be recorded at `q = ±1` -/

section CrossingChange

open HalfPlaneBand HalfPlaneCrossing

variable {Z : Set (EuclideanHalfSpace 2)} {r : ℝ} (h9 : 9 ≤ r) (h10 : 1 / 2 < |r - 10|)
  (hZ : pt 0 (-8) ∈ Z ∧ pt 0 r ∈ Z ∧ pt 0 (-10) ∈ Z ∧ pt 0 9 ∈ Z)

/-- The projection of a ribbon to the half-plane is the curve under it, whatever its heights. -/
theorem image_fst_ribbon (X Y H : ℝ → ℝ) (p q : ℝ) :
    Prod.fst '' ribbon X Y H p q =
      {y | ∃ w ∈ Icc p q, y.val 0 = X w * cut p q w ∧ y.val 1 = Y w} := by
  ext y
  constructor
  · rintro ⟨x, ⟨w, hw, h0, h1, -⟩, rfl⟩
    exact ⟨w, hw, h0, h1⟩
  · rintro ⟨w, hw, h0, h1⟩
    exact ⟨(y, H w), ⟨w, hw, h0, h1, by rw [sub_self, abs_zero]; norm_num⟩, rfl⟩

/-- **One diagram, the crossing changed.**  The crossing
`Skein.HalfPlaneCrossing.crossingTangle` and the mirrored crossing
`Skein.HalfPlaneCrossing.mirrorTangle` of the half-plane have the same projection to the
half-plane, the union of the curves `x₀ = exp x₁` and `x₀ = exp (-x₁)` cut off at their ends,
and the same ends.  They differ in the heights next to the crossing point `(1, 0)`: over a point
`(exp u, u)`, `u ≠ 0`, of the first curve the crossing is at the heights within `1/4` of
`hill u - u` and the mirrored crossing within `1/4` of `-hill u - u`; over a point
`(exp (-v), v)`, `v ≠ 0`, of the second curve the crossing is at the heights within `1/4` of
`-hill v + v` and the mirrored crossing within `1/4` of `hill v + v`.  So the strand over the
first curve passes above the other one in the crossing and below it in the mirrored
crossing. -/
theorem crossingTangle_mirrorTangle_crossing_change :
    Prod.fst '' (crossingTangle h9 h10 hZ () () () ()).1.1 =
        Prod.fst '' (mirrorTangle h9 h10 hZ () () () ()).1.1 ∧
      (crossingTangle h9 h10 hZ () () () ()).1.2 = (mirrorTangle h9 h10 hZ () () () ()).1.2 ∧
      (∀ (u : ℝ) (x : EuclideanHalfSpace 2 × ℝ), u ≠ 0 → |u| ≤ 3 → x.1.val 0 = Real.exp u →
        x.1.val 1 = u → |x.2 + u| ≤ 3 →
        (x ∈ (crossingTangle h9 h10 hZ () () () ()).1.1 ↔ |x.2 - (hill u - u)| ≤ 1 / 4) ∧
        (x ∈ (mirrorTangle h9 h10 hZ () () () ()).1.1 ↔ |x.2 - (-hill u - u)| ≤ 1 / 4)) ∧
      (∀ (v : ℝ) (x : EuclideanHalfSpace 2 × ℝ), v ≠ 0 → |v| ≤ 3 →
        x.1.val 0 = Real.exp (-v) → x.1.val 1 = v → |x.2 - v| ≤ 3 →
        (x ∈ (crossingTangle h9 h10 hZ () () () ()).1.1 ↔ |x.2 - (-hill v + v)| ≤ 1 / 4) ∧
        (x ∈ (mirrorTangle h9 h10 hZ () () () ()).1.1 ↔ |x.2 - (hill v + v)| ≤ 1 / 4)) := by
  have a0 : |(0 : ℝ)| ≤ 3 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [crossingTangle_fst, mirrorTangle_fst, image_union, image_union, strandOver, strandUnder,
      mirrorLow, mirrorHigh, image_fst_ribbon, image_fst_ribbon, image_fst_ribbon,
      image_fst_ribbon]
  · rw [crossingTangle_snd, mirrorTangle_snd]
  · intro u x hu hu3 h0 h1 hz
    have e0 : x.1.val 0 = Real.exp (u - 0) := by rw [h0, sub_zero]
    have e1 : x.1.val 1 = u + 0 := by rw [h1, add_zero]
    have hz' : |x.2 - (0 - u)| ≤ 3 := by rwa [zero_sub, sub_neg_eq_add]
    rw [mem_crossingTangle_iff h9 h10 hZ () () () () hu3 a0 hz' e0 e1,
      mem_mirrorTangle_iff h9 h10 hZ () () () () hu3 a0 hz' e0 e1]
    simp only [hu, false_and, or_false, true_and]
    constructor
    · rw [show x.2 - (0 - u) - hill u = x.2 - (hill u - u) by ring]
    · rw [show x.2 - (0 - u) + hill u = x.2 - (-hill u - u) by ring]
  · intro v x hv hv3 h0 h1 hz
    have e0 : x.1.val 0 = Real.exp (0 - v) := by rw [h0, zero_sub]
    have e1 : x.1.val 1 = 0 + v := by rw [h1, zero_add]
    have hz' : |x.2 - (v - 0)| ≤ 3 := by rwa [sub_zero]
    rw [mem_crossingTangle_iff h9 h10 hZ () () () () a0 hv3 hz' e0 e1,
      mem_mirrorTangle_iff h9 h10 hZ () () () () a0 hv3 hz' e0 e1]
    simp only [hv, false_and, false_or, true_and]
    constructor
    · rw [show x.2 - (v - 0) + hill v = x.2 - (-hill v + v) by ring]
    · rw [show x.2 - (v - 0) - hill v = x.2 - (hill v + v) by ring]

/-- The classes of the crossing and of the mirrored crossing differ by `q - q⁻¹` times the
difference of the classes of the two smoothings, in the skein algebra of the half-plane over any
ring at any unit `q`. -/
theorem mk_crossingTangle_sub_mk_mirrorTangle (R : Type*) [CommRing R] (q : Rˣ) :
    MullerSkein.mk HalfPlaneBand.halfPlaneOrientation Z R q
          (crossingTangle h9 h10 hZ () () () ()) -
        MullerSkein.mk HalfPlaneBand.halfPlaneOrientation Z R q
          (mirrorTangle h9 h10 hZ () () () ()) =
      ((q : R) - ((q⁻¹ : Rˣ) : R)) •
        (MullerSkein.mk HalfPlaneBand.halfPlaneOrientation Z R q
            (zeroTangle h9 h10 hZ () () () ()) -
          MullerSkein.mk HalfPlaneBand.halfPlaneOrientation Z R q
            (inftyTangle h9 h10 hZ () () () ())) := by
  rw [MullerSkein.mk_skein _ _ R q (isSkeinTriple_crossingTangle h9 h10 hZ () () () ()),
    MullerSkein.mk_skein _ _ R q (isSkeinTriple_mirrorTangle h9 h10 hZ () () () ()), sub_smul,
    smul_sub, smul_sub]
  abel

/-- At a unit `q` with `q² = 1` the crossing and the mirrored crossing have the same class. -/
theorem mk_crossingTangle_eq_mk_mirrorTangle (R : Type*) [CommRing R] {q : Rˣ}
    (hq : q * q = 1) :
    MullerSkein.mk HalfPlaneBand.halfPlaneOrientation Z R q
        (crossingTangle h9 h10 hZ () () () ()) =
      MullerSkein.mk HalfPlaneBand.halfPlaneOrientation Z R q
        (mirrorTangle h9 h10 hZ () () () ()) := by
  have hinv : q⁻¹ = q := inv_eq_of_mul_eq_one_left hq
  rw [← sub_eq_zero, mk_crossingTangle_sub_mk_mirrorTangle, hinv, sub_self, zero_smul]

/-- **Specialised to `q = ±1`, crossings need not be recorded.**  For a unit `a` with `a² = 1`
the specialisation at `q = a` sends the class of the crossing and the class of the mirrored
crossing, two tangles over one diagram that differ by a change of the crossing, to the same
element. -/
theorem specialize_mk_crossingTangle {R : Type*} [CommRing R] {a : Rˣ} (ha : a * a = 1) :
    MullerSkein.specialize HalfPlaneBand.halfPlaneOrientation Z a
        (MullerSkein.mk HalfPlaneBand.halfPlaneOrientation Z R[T;T⁻¹]
          (LaurentPolynomial.isUnit_T 1).unit (crossingTangle h9 h10 hZ () () () ())) =
      MullerSkein.specialize HalfPlaneBand.halfPlaneOrientation Z a
        (MullerSkein.mk HalfPlaneBand.halfPlaneOrientation Z R[T;T⁻¹]
          (LaurentPolynomial.isUnit_T 1).unit (mirrorTangle h9 h10 hZ () () () ())) := by
  rw [specialize_mk, specialize_mk, mk_crossingTangle_eq_mk_mirrorTangle h9 h10 hZ R ha]

end CrossingChange

end MullerBraceletSanity
