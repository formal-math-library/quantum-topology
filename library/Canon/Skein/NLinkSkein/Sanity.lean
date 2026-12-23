/-
Tests for the skein module of a marked 3-manifold.
-/
import Canon.Skein.NLinkSkein
import Canon.Lemmas.Skein.NLinkSkein
import Canon.Lemmas.Skein.HalfSpaceTeardrop
import Canon.Lemmas.Skein.NLinkCurl
import Canon.Lemmas.Skein.NLinkLinking
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.GridAnalysis
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `Skein.NLinkSkein`

* **`N`-isotopy.**  It is reflexive and symmetric, and only the empty `N`-link is `N`-isotopic to
  the empty `N`-link.
* **Relations.**  `N`-isotopic `N`-links have the same class; the skein relation, the trivial
  loop relation and the trivial arc relation hold between classes; a kink is removed at the cost
  of the factor `-q³`, or `-q⁻³` for the other kink; a crossing one of whose smoothings has a
  trivial arc is removed at the cost of the factor `q` or `q⁻¹`, which is how the skein relation
  and the trivial arc relation reorder two strands that end next to each other on the marking.
* **Universal property.**  The classes of `N`-links span the module, and a function on `N`-links
  which respects `N`-isotopy and the three relations extends to a unique linear map.
* **The pictures.**  The three `N`-links of a skein triple are pairwise different and have the
  same points on the marking; a trivial loop is a new component away from the marking, and its
  ribbon is the vertical band over the circle of radius `3/2`, which in the Kauffman bracket
  skein module of the oriented 3-manifold has the value of the flat trivial knot; a trivial arc
  is a component of the larger `N`-link only, its two end points are different points of one
  connected component of the marking, and there is no trivial arc without marking.
* **Values.**  An oriented coordinate ball carries an unknotted loop, whose class is
  `-(q² + q⁻²)` times the class of the empty `N`-link; it is the band of height `1` over the
  circle of radius `3/2`, given by its parametrisation.  When `q + q⁻¹ = 1` a linear functional
  is `1` on the `N`-links with at most one end on each component of the marking and `0` on the
  others; so these `N`-links, the empty one among them, have non-zero classes over a non-zero
  ring.  Around every interior point there is a skein triple, a curl with one crossing and its
  two smoothings; and when moreover `2q ≠ 1` the class of such a crossing is not
  `q L_A + q L_B`, so that the two smoothings do not have the same weight.  A skein triple has
  an oriented coordinate ball in which the upper strand passes over the origin, `L_A` passes
  through `(-1/2, 1/2, 0)` and `L_B` through `(1/2, 1/2, 0)`, and `L = q L_A + q⁻¹ L_B`: the
  weight `q` belongs to the smoothing that turns clockwise from the upper strand.  Over the ground
  ring `ℤ[q^{±1/8}]` of the source, the Laurent polynomials in a variable `T = q^{1/8}`, at
  `q = T⁸`: the relations read `L = T⁸ L_A + T⁻⁸ L_B` and `L' ⊔ O = -(T¹⁶ + T⁻¹⁶) L'`, and the
  same `N`-links have non-zero classes.
* **Real examples**, in the closed half-space marked by the segments at the heights `0` and `1`
  of its boundary plane, the `N`-links being given by explicit sets of points.  The straight arc
  joining the two segments has a non-zero class when `q + q⁻¹ = 1`, for instance over the
  integers modulo `3` at `q = -1`; it can be slid along the marking by an `N`-isotopy, so that
  different `N`-links, the straight arcs at `1 / 2` and at `3 / 8`, have one non-zero class; it
  is not a trivial arc.  The teardrop, an arc which leaves the first segment and comes back to
  it, is a trivial arc, so its class is zero; it is not `N`-isotopic to the straight arc.  Every
  marked half-space has a curl `L` with smoothings `L_A`, `L_B`; over the integers modulo `7`
  at `q = 3` its class is `3 L_A + 5 L_B` and is not `3 L_A + 3 L_B`.
* **The skein relation tells `q` from `q⁻¹`**, in the half-space without marking at a primitive
  twelfth root of unity `q`.  The number of components and the total self-linking number of the
  bands in `ℝ³` give a linear functional which is a unit on every `N`-link and opposite on the
  two smoothings of every skein triple; so no skein triple has `L = q⁻¹ L_A + q L_B`.  The
  upright curl of the thickened plane and its two smoothings, given by their sets of points,
  form a skein triple in this order.  Over the integers modulo `13` at `q = 2`:
  `L = 2 L_A + 7 L_B` and `L ≠ 7 L_A + 2 L_B` for every skein triple, and no `N`-link has the
  class zero.
-/

namespace Skein.NLinkSkeinSanity

open scoped Manifold ContDiff LaurentPolynomial
open Set

/-! ### Properties -/

section Properties

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {N : Set M}
  (S : MarkedThreeManifold M N) (R : Type*) [CommRing R] (q : Rˣ)

/-- Every `N`-link is `N`-isotopic to itself. -/
theorem isotopic_refl (L : NLink S) : L.Isotopic L := by
  obtain ⟨n, m, c, a, hP, hL⟩ := L.exists_bands
  exact ⟨n, m, fun _ => c, fun _ => a,
    HalfPlaneBand.isSmoothBandDeformation_const hP.1.1.1 hP.1.2.1, fun _ _ => hP, hL, hL⟩

/-- `N`-isotopy is symmetric: a deformation can be run backwards. -/
theorem isotopic_symm {L L' : NLink S} (h : L.Isotopic L') : L'.Isotopic L := by
  obtain ⟨n, m, c, a, hsm, hP, h0, h1⟩ := h
  refine ⟨n, m, fun u => c (1 - u), fun u => a (1 - u),
    HalfPlaneBand.isSmoothBandDeformation_reverse hsm,
    fun u hu => hP (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_, ?_⟩
  · simpa using h1
  · simpa using h0

/-- Only the empty `N`-link is `N`-isotopic to the empty `N`-link: a deformation keeps the number
of components. -/
theorem carrier_eq_empty_iff_of_isotopic {L L' : NLink S} (h : L.Isotopic L') :
    L.carrier = ∅ ↔ L'.carrier = ∅ := by
  obtain ⟨n, m, c, a, -, -, h0, h1⟩ := h
  rw [h0, h1, HalfPlaneBand.bandSystemSet_eq_empty_iff, HalfPlaneBand.bandSystemSet_eq_empty_iff]

/-- `N`-isotopic `N`-links have the same class. -/
theorem mk_eq_of_isotopic {L L' : NLink S} (h : L.Isotopic L') :
    NLinkSkein.mk S R q L = NLinkSkein.mk S R q L' :=
  NLinkSkein.mk_eq_of_isotopic S R q h

/-- The skein relation `L = q L_A + q⁻¹ L_B` holds between the classes of a skein triple. -/
theorem skein_relation {L LA LB : NLink S} (h : NLink.IsSkeinTriple S L LA LB) :
    NLinkSkein.mk S R q L =
      (q : R) • NLinkSkein.mk S R q LA + ((q⁻¹ : Rˣ) : R) • NLinkSkein.mk S R q LB :=
  NLinkSkein.mk_skein S R q h

/-- The trivial loop relation `L' ⊔ O = -(q² + q⁻²) L'` holds between classes. -/
theorem trivial_loop_relation {L' L : NLink S} (h : NLink.IsTrivialLoopUnion S L' L) :
    NLinkSkein.mk S R q L =
      -(((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) • NLinkSkein.mk S R q L') :=
  NLinkSkein.mk_trivialLoop S R q h

/-- The trivial arc relation: the class of an `N`-link with a trivial arc is zero. -/
theorem trivial_arc_relation {L' L : NLink S} (h : NLink.IsTrivialArcUnion S L' L) :
    NLinkSkein.mk S R q L = 0 :=
  NLinkSkein.mk_trivialArc S R q h

/-- The framing relation: a kink is removed at the cost of the factor `-q³`.  If `L`, `L_A`,
`L_B` form a skein triple and `L_A` is the union of a trivial loop and an `N`-link which is
`N`-isotopic to `L_B`, then the class of `L` is `-q³` times the class of `L_B`. -/
theorem mk_eq_neg_pow_three_smul {L LA LB L₀ : NLink S} (h : NLink.IsSkeinTriple S L LA LB)
    (hO : NLink.IsTrivialLoopUnion S L₀ LA) (hT : L₀.Isotopic LB) :
    NLinkSkein.mk S R q L = -((q : R) ^ 3 • NLinkSkein.mk S R q LB) := by
  have hq : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
  rw [skein_relation S R q h, trivial_loop_relation S R q hO, mk_eq_of_isotopic S R q hT,
    smul_neg, smul_smul, ← neg_smul, ← add_smul, ← neg_smul]
  congr 1
  linear_combination (-((q⁻¹ : Rˣ) : R)) * hq

/-- The framing relation for the other kink: if `L`, `L_A`, `L_B` form a skein triple and `L_B`
is the union of a trivial loop and an `N`-link which is `N`-isotopic to `L_A`, then the class of
`L` is `-q⁻³` times the class of `L_A`. -/
theorem mk_eq_neg_inv_pow_three_smul {L LA LB L₀ : NLink S} (h : NLink.IsSkeinTriple S L LA LB)
    (hO : NLink.IsTrivialLoopUnion S L₀ LB) (hT : L₀.Isotopic LA) :
    NLinkSkein.mk S R q L = -(((q⁻¹ : Rˣ) : R) ^ 3 • NLinkSkein.mk S R q LA) := by
  have hq : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
  rw [skein_relation S R q h, trivial_loop_relation S R q hO, mk_eq_of_isotopic S R q hT,
    smul_neg, smul_smul, ← neg_smul, ← add_smul, ← neg_smul]
  congr 1
  linear_combination (-(q : R)) * hq

/-- A crossing whose `B`-smoothing has a trivial arc is removed at the cost of the factor `q`:
the class of `L` is `q` times the class of `L_A`.  With the next statement this is how two
strands ending next to each other on the marking are reordered. -/
theorem mk_eq_smul_of_isTrivialArcUnion_right {L LA LB L₀ : NLink S}
    (h : NLink.IsSkeinTriple S L LA LB) (hB : NLink.IsTrivialArcUnion S L₀ LB) :
    NLinkSkein.mk S R q L = (q : R) • NLinkSkein.mk S R q LA := by
  rw [skein_relation S R q h, trivial_arc_relation S R q hB, smul_zero, add_zero]

/-- A crossing whose `A`-smoothing has a trivial arc is removed at the cost of the factor `q⁻¹`:
the class of `L` is `q⁻¹` times the class of `L_B`. -/
theorem mk_eq_smul_of_isTrivialArcUnion_left {L LA LB L₀ : NLink S}
    (h : NLink.IsSkeinTriple S L LA LB) (hA : NLink.IsTrivialArcUnion S L₀ LA) :
    NLinkSkein.mk S R q L = ((q⁻¹ : Rˣ) : R) • NLinkSkein.mk S R q LB := by
  rw [skein_relation S R q h, trivial_arc_relation S R q hA, smul_zero, zero_add]

/-- The classes of `N`-links span the skein module. -/
theorem span_range_mk : Submodule.span R (Set.range (NLinkSkein.mk S R q)) = ⊤ :=
  NLinkSkein.span_range_mk S R q

/-- Two linear maps on the skein module which agree on the classes of `N`-links are equal. -/
theorem hom_ext {P : Type*} [AddCommGroup P] [Module R P] {F G : NLinkSkein S R q →ₗ[R] P}
    (h : ∀ L, F (NLinkSkein.mk S R q L) = G (NLinkSkein.mk S R q L)) : F = G :=
  LinearMap.ext_on_range (span_range_mk S R q) h

/-- The universal property of the skein module of a marked 3-manifold: a function on `N`-links
with values in an `R`-module which respects `N`-isotopy, the skein relation, the trivial loop
relation and the trivial arc relation extends to a linear map on the skein module. -/
theorem exists_lift {P : Type*} [AddCommGroup P] [Module R P] (f : NLink S → P)
    (hiso : ∀ L L' : NLink S, L.Isotopic L' → f L = f L')
    (hskein : ∀ L LA LB : NLink S, NLink.IsSkeinTriple S L LA LB →
      f L = (q : R) • f LA + ((q⁻¹ : Rˣ) : R) • f LB)
    (hloop : ∀ L' L : NLink S, NLink.IsTrivialLoopUnion S L' L →
      f L = -(((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) • f L'))
    (harc : ∀ L' L : NLink S, NLink.IsTrivialArcUnion S L' L → f L = 0) :
    ∃ F : NLinkSkein S R q →ₗ[R] P, ∀ L, F (NLinkSkein.mk S R q L) = f L :=
  NLinkSkein.exists_lift S R q f hiso hskein hloop harc

end Properties

/-! ### The pictures -/

section Pictures

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {N : Set M}
  {S : MarkedThreeManifold M N}

/-- The three `N`-links of a skein triple have the same points on the marking: the skein
relation does not touch the ends. -/
theorem inter_marking_eq_of_isSkeinTriple {L LA LB : NLink S}
    (h : NLink.IsSkeinTriple S L LA LB) :
    L.carrier ∩ N = LA.carrier ∩ N ∧ L.carrier ∩ N = LB.carrier ∩ N :=
  h.inter_marking_eq

/-- The three `N`-links of a skein triple are pairwise different: over the centre of the
picture, the crossing has a point at height `1` and the smoothings have none; and the
`A`-smoothing passes through the point `(-1/2, 1/2, 0)`, which is not on the `B`-smoothing. -/
theorem carrier_ne_of_isSkeinTriple {L LA LB : NLink S} (h : NLink.IsSkeinTriple S L LA LB) :
    L.carrier ≠ LA.carrier ∧ L.carrier ≠ LB.carrier ∧ LA.carrier ≠ LB.carrier := by
  obtain ⟨φ, hφ, -, hL, hA, hB, -, -⟩ := h
  have key : ∀ (X Y : Set (EuclideanSpace ℝ (Fin 3))) (P : EuclideanSpace ℝ (Fin 3)),
      P ∈ X → P ∈ standardBall → P ∉ Y →
      φ '' (X ∩ standardBall) ≠ φ '' (Y ∩ standardBall) := by
    intro X Y P hPX hPb hPY e
    have hmem : φ P ∈ φ '' (Y ∩ standardBall) := e ▸ mem_image_of_mem φ ⟨hPX, hPb⟩
    obtain ⟨Q, ⟨hQY, hQb⟩, hQ⟩ := hmem
    exact hPY (hφ.2.2 hQb hPb hQ ▸ hQY)
  have hP0 : (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ ribbonCrossing := by
    refine Or.inl ⟨by simp, ?_⟩
    simp [Real.smoothTransition.one_of_one_le le_rfl]
  have hP0b : (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
    intro k
    fin_cases k <;> simp
  have hP0A : (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∉ ribbonASmoothing := by
    rintro ⟨h1, -⟩
    have h2 : |(1 : ℝ)| ≤ 1 / 4 := h1
    norm_num at h2
  have hP0B : (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∉ ribbonBSmoothing := by
    rintro ⟨h1, -⟩
    have h2 : |(1 : ℝ)| ≤ 1 / 4 := h1
    norm_num at h2
  have hsa : smoothAbs 0 = 1 := by
    unfold smoothAbs
    rw [mul_zero, sub_zero, zero_add, Real.smoothTransition.one_of_one_le (by norm_num),
      Real.sqrt_one]
  have hQ0 : (!₂[-1 / 2, 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈ ribbonASmoothing := by
    refine ⟨by simp, ?_⟩
    show |(1 / 2 : ℝ) - -1 / 2| = smoothAbs (-1 / 2 + 1 / 2)
    norm_num [hsa]
  have hQ0b : (!₂[-1 / 2, 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
    intro k
    fin_cases k <;> simp <;> norm_num
  have hQ0B : (!₂[-1 / 2, 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∉ ribbonBSmoothing := by
    rintro ⟨-, h2⟩
    have h3 : |(-1 / 2 : ℝ) + 1 / 2| = smoothAbs (1 / 2 - -1 / 2) := h2
    have h4 := smoothAbs_pos (1 / 2 - -1 / 2)
    rw [← h3] at h4
    norm_num at h4
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · exact key _ _ _ hP0 hP0b hP0A (by rw [← hL, ← hA, e])
  · exact key _ _ _ hP0 hP0b hP0B (by rw [← hL, ← hB, e])
  · exact key _ _ _ hQ0 hQ0b hQ0B (by rw [← hA, ← hB, e])

/-- The standard loop lies in the standard ball, together with the flat disc that it bounds. -/
theorem ribbonLoop_subset_standardBall :
    ribbonLoop ⊆ standardBall ∧
      {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 ≤ 9 / 4 ∧ p 2 = 0} ⊆ standardBall := by
  have key : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 * p 0 + p 1 * p 1 ≤ 9 / 4 → |p 2| ≤ 1 / 2 →
      p ∈ standardBall := by
    intro p h1 h2 k
    fin_cases k
    · show |p 0| ≤ 3
      exact abs_le.2 ⟨by nlinarith [mul_self_nonneg (p 1)], by nlinarith [mul_self_nonneg (p 1)]⟩
    · show |p 1| ≤ 3
      exact abs_le.2 ⟨by nlinarith [mul_self_nonneg (p 0)], by nlinarith [mul_self_nonneg (p 0)]⟩
    · show |p 2| ≤ 3
      linarith
  exact ⟨fun p hp => key p hp.1.le hp.2, fun p hp => key p hp.1 (by rw [hp.2]; norm_num)⟩

/-- The standard loop is swept out by the vertical band over the circle of radius `3/2`: the
band `Skein.tiltedBand (π / 2)`, which a rotation of its cross-sections joins to the standard
flat annulus. -/
theorem ribbonLoop_eq_bandSet :
    ribbonLoop = bandSet (fun _ : Fin 1 => tiltedBand (Real.pi / 2)) :=
  bandSet_tiltedBand_pi_div_two.symm

/-- The middle circle of the standard loop lies on it, its centre does not, and the ribbon stops
at the height `1/2`. -/
theorem mem_ribbonLoop_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ ribbonLoop ↔ p 0 * p 0 + p 1 * p 1 = 9 / 4 ∧ -(1 / 2) ≤ p 2 ∧ p 2 ≤ 1 / 2 := by
  show p 0 * p 0 + p 1 * p 1 = 9 / 4 ∧ |p 2| ≤ 1 / 2 ↔ _
  rw [abs_le]

/-- A trivial loop does not touch the marking: an `N`-link and its union with a trivial loop
have the same points on the marking. -/
theorem inter_marking_eq_of_isTrivialLoopUnion {L' L : NLink S}
    (h : NLink.IsTrivialLoopUnion S L' L) : L.carrier ∩ N = L'.carrier ∩ N :=
  h.inter_marking_eq

/-- A trivial loop is a new component: the smaller `N`-link is contained in the larger one and
is not equal to it. -/
theorem ssubset_of_isTrivialLoopUnion {L' L : NLink S} (h : NLink.IsTrivialLoopUnion S L' L) :
    L'.carrier ⊂ L.carrier := by
  obtain ⟨φ, -, hdisj, hL⟩ := h
  rw [hL]
  refine ⟨subset_union_left, fun hsub => ?_⟩
  have hp : (!₂[3 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ ribbonLoop := by
    refine ⟨?_, by simp⟩
    show (3 / 2 : ℝ) * (3 / 2) + 0 * 0 = 9 / 4
    norm_num
  exact Set.disjoint_left.1 hdisj
    (mem_image_of_mem φ (ribbonLoop_subset_standardBall.1 hp))
    (hsub (Or.inr (mem_image_of_mem φ hp)))

/-- The loop of the trivial loop relation is a trivial framed knot of the oriented 3-manifold:
in the Kauffman bracket skein module `Skein.SkeinModule` of the oriented 3-manifold, which is
defined with the flat annulus, a framed link which is the image of the standard loop under an
oriented coordinate ball has the class `-(A² + A⁻²)` times the class of the empty link. -/
theorem skeinModule_mk_ribbonLoop (R : Type*) [CommRing R] (A : Rˣ)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall S.orientation φ)
    (K : FramedLink (𝓡∂ 3) M) (hK : (K : Set M) = φ '' ribbonLoop) :
    SkeinModule.mk S.orientation R A K =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk S.orientation R A ∅) := by
  refine SkeinModule.mk_tiltedBand S.orientation R A hφ (Real.pi / 2) ?_
  rw [hK, ribbonLoop_eq_bandSet]
  exact (bandSet_comp φ fun _ : Fin 1 => tiltedBand (Real.pi / 2)).symm

/-- The `N`-link without the trivial arc is contained in the `N`-link with it. -/
theorem carrier_subset_of_isTrivialArcUnion {L' L : NLink S}
    (h : NLink.IsTrivialArcUnion S L' L) : L'.carrier ⊆ L.carrier := by
  obtain ⟨n, m, c, a, j, D, -, hL, hL', -⟩ := h
  rw [hL, hL']
  exact sdiff_subset

/-- No `N`-link is the union of itself with a trivial arc: the arc is a component of the larger
`N`-link and not of the smaller one. -/
theorem not_isTrivialArcUnion_self (L : NLink S) : ¬NLink.IsTrivialArcUnion S L L := by
  rintro ⟨n, m, c, a, j, D, -, hL, hL', -⟩
  have hp : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
  have h1 : a j (0, 0) ∈ L.carrier := by
    rw [hL]
    exact HalfPlaneBand.arc_mem_bandSystemSet c a j hp
  rw [hL'] at h1
  exact h1.2 ⟨(0, 0), hp, rfl⟩

/-- Without marking there is no trivial arc: an arc ends on the marking. -/
theorem not_isTrivialArcUnion_of_empty (S₀ : MarkedThreeManifold M ∅) (L' L : NLink S₀) :
    ¬NLink.IsTrivialArcUnion S₀ L' L := by
  rintro ⟨n, m, c, a, j, D, hP, -⟩
  obtain ⟨h, -⟩ := hP.2 j 0 (by simp) 0 ⟨by norm_num, by norm_num⟩
  exact h

/-- The two end points of a trivial arc are different points of the larger `N`-link, they are
not on the smaller one, and they lie on one connected component of the marking. -/
theorem exists_mem_connectedComponentIn_of_isTrivialArcUnion {L' L : NLink S}
    (h : NLink.IsTrivialArcUnion S L' L) :
    ∃ x ∈ L.carrier ∩ N, ∃ y ∈ L.carrier ∩ N, x ≠ y ∧ x ∉ L'.carrier ∧ y ∉ L'.carrier ∧
      y ∈ connectedComponentIn N x := by
  obtain ⟨n, m, c, a, j, D, hP, hL, hL', hD, htop, hside, -, -⟩ := h
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨z0, hz⟩
  have hp1 : ((1 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨z1, hz⟩
  obtain ⟨hN0, -⟩ := hP.2 j 0 (by simp) 0 hz
  obtain ⟨hN1, -⟩ := hP.2 j 1 (by simp) 0 hz
  have hcont : ContinuousOn (fun t : ℝ => D (t, 0)) (Icc 0 1) :=
    hD.comp (f := fun t : ℝ => ((t, (0 : ℝ)) : ℝ × ℝ))
      (Continuous.prodMk continuous_id continuous_const).continuousOn fun t ht => ⟨ht, z0⟩
  have hsub : (fun t : ℝ => D (t, 0)) '' Icc 0 1 ⊆ N := by
    rintro _ ⟨t, ht, rfl⟩
    exact (htop t ht).2
  have hmem := (isPreconnected_Icc.image _ hcont).subset_connectedComponentIn
    (mem_image_of_mem _ z0) hsub (mem_image_of_mem _ z1)
  simp only [(hside 0 z0).1, (hside 0 z0).2] at hmem
  refine ⟨a j (0, 0), ⟨?_, hN0⟩, a j (1, 0), ⟨?_, hN1⟩, ?_, ?_, ?_, hmem⟩
  · rw [hL]
    exact HalfPlaneBand.arc_mem_bandSystemSet c a j hp0
  · rw [hL]
    exact HalfPlaneBand.arc_mem_bandSystemSet c a j hp1
  · intro e
    have := (hP.1.2.2.2.1 j j (0, 0) hp0 (1, 0) hp1 e).2
    exact zero_ne_one (congrArg Prod.fst this)
  · rw [hL']
    exact fun h => h.2 ⟨(0, 0), hp0, rfl⟩
  · rw [hL']
    exact fun h => h.2 ⟨(1, 0), hp1, rfl⟩

/-- An `N`-link with a trivial arc has two ends on one connected component of the marking: it
does not meet every component of the marking in a connected set. -/
theorem not_forall_isPreconnected_of_isTrivialArcUnion {L' L : NLink S}
    (h : NLink.IsTrivialArcUnion S L' L) :
    ¬∀ x, IsPreconnected (L.carrier ∩ connectedComponentIn N x) :=
  h.not_hasSimpleEnds

/-- `N`-isotopic `N`-links have at most one end on each component of the marking at the same
time: the ends slide along the marking and do not leave their component. -/
theorem forall_isPreconnected_iff_of_isotopic {L L' : NLink S} (h : L.Isotopic L') :
    (∀ x, IsPreconnected (L.carrier ∩ connectedComponentIn N x)) ↔
      ∀ x, IsPreconnected (L'.carrier ∩ connectedComponentIn N x) :=
  h.hasSimpleEnds_iff

end Pictures

/-! ### Values -/

section Values

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {N : Set M}
  (S : MarkedThreeManifold M N) (R : Type*) [CommRing R] (q : Rˣ)

/-- **The unknotted loop.**  The image of the standard loop under an oriented coordinate ball is
an `N`-link, it is the union of the empty `N`-link with a trivial loop, and its class is
`-(q² + q⁻²)` times the class of the empty `N`-link. -/
theorem exists_mk_loop {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsOrientedBall S.orientation φ) :
    ∃ L₀ L : NLink S, L₀.carrier = ∅ ∧ L.carrier = φ '' ribbonLoop ∧
      NLink.IsTrivialLoopUnion S L₀ L ∧
      NLinkSkein.mk S R q L =
        -(((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) •
          NLinkSkein.mk S R q L₀) := by
  obtain ⟨L₀, h₀⟩ := NLink.exists_carrier_eq_empty S
  obtain ⟨L, hL⟩ := NLink.exists_carrier_eq_image_tiltedBand S hφ
  have hL' : L.carrier = φ '' ribbonLoop := by rw [hL, ribbonLoop_eq_bandSet]
  have htriv : NLink.IsTrivialLoopUnion S L₀ L :=
    ⟨φ, hφ, by rw [h₀]; exact disjoint_empty _, by rw [h₀, empty_union, hL']⟩
  exact ⟨L₀, L, h₀, hL', htriv, trivial_loop_relation S R q htriv⟩

/-- **The unknotted loop as a band.**  Let `φ` be an oriented coordinate ball.  The points
`φ (3/2 cos 2πs, 3/2 sin 2πs, t/2)` with `|t| ≤ 1`, the image of the vertical ribbon of height
`1` over the circle of radius `3/2`, form an `N`-link; it is the image of the standard loop, and
its class is `-(q² + q⁻²)` times the class of the empty `N`-link. -/
theorem exists_mk_loop_band {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsOrientedBall S.orientation φ) :
    ∃ L₀ L : NLink S, L₀.carrier = ∅ ∧
      L.carrier = {x | ∃ s t : ℝ, |t| ≤ 1 ∧
        x = φ !₂[3 / 2 * Real.cos (2 * Real.pi * s), 3 / 2 * Real.sin (2 * Real.pi * s), t / 2]} ∧
      L.carrier = φ '' ribbonLoop ∧
      NLinkSkein.mk S R q L =
        -(((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) •
          NLinkSkein.mk S R q L₀) := by
  obtain ⟨L₀, L, h₀, hL, -, h⟩ := exists_mk_loop S R q hφ
  refine ⟨L₀, L, h₀, ?_, hL, h⟩
  rw [hL, ribbonLoop_eq_bandSet]
  ext x
  constructor
  · rintro ⟨-, ⟨-, s, t, ht, rfl⟩, rfl⟩
    exact ⟨s, t, ht, congrArg φ (tiltedBand_pi_div_two (s, t))⟩
  · rintro ⟨s, t, ht, rfl⟩
    exact ⟨_, ⟨0, s, t, ht, rfl⟩, congrArg φ (tiltedBand_pi_div_two (s, t))⟩

/-- Around every interior point of a marked 3-manifold there is an unknotted loop, whose class
is `-(q² + q⁻²)` times the class of the empty `N`-link. -/
theorem exists_mk_loop_of_isInteriorPoint {x : M} (hx : (𝓡∂ 3).IsInteriorPoint x) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (L₀ L : NLink S), IsOrientedBall S.orientation φ ∧
      φ 0 = x ∧ L₀.carrier = ∅ ∧ L.carrier = φ '' ribbonLoop ∧
      NLinkSkein.mk S R q L =
        -(((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) •
          NLinkSkein.mk S R q L₀) := by
  obtain ⟨φ, hφ, h0, -⟩ := exists_isOrientedBall S.orientation (by simp) hx Filter.univ_mem
  obtain ⟨L₀, L, h₀, hL, -, h⟩ := exists_mk_loop S R q hφ
  exact ⟨φ, L₀, L, hφ, h0, h₀, hL, h⟩

/-- **The functional of the ends.**  When `q + q⁻¹ = 1` there is a linear functional on the
skein module whose value on the class of an `N`-link is `1` if the `N`-link meets every
connected component of the marking in a connected set, that is, if it has at most one end on
each component, and `0` if not. -/
theorem exists_functional (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1) :
    ∃ F : NLinkSkein S R q →ₗ[R] R, ∀ L : NLink S,
      ((∀ x, IsPreconnected (L.carrier ∩ connectedComponentIn N x)) →
        F (NLinkSkein.mk S R q L) = 1) ∧
      ((¬∀ x, IsPreconnected (L.carrier ∩ connectedComponentIn N x)) →
        F (NLinkSkein.mk S R q L) = 0) :=
  NLinkSkein.exists_simpleEndsFunctional S R q (1 : R) (by rw [smul_eq_mul, mul_one, hq])

/-- When `q + q⁻¹ = 1` and the ring is not zero, an `N`-link with at most one end on each
component of the marking has a non-zero class. -/
theorem mk_ne_zero_of_forall_isPreconnected [Nontrivial R]
    (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1) (L : NLink S)
    (hL : ∀ x, IsPreconnected (L.carrier ∩ connectedComponentIn N x)) :
    NLinkSkein.mk S R q L ≠ 0 := by
  obtain ⟨F, hF⟩ := exists_functional S R q hq
  intro h
  have h1 := (hF L).1 hL
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- When `q + q⁻¹ = 1` and the ring is not zero, the class of the empty `N`-link is not zero:
the skein module is not the zero module. -/
theorem mk_ne_zero_of_carrier_eq_empty [Nontrivial R] (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1)
    (L₀ : NLink S) (h₀ : L₀.carrier = ∅) : NLinkSkein.mk S R q L₀ ≠ 0 :=
  mk_ne_zero_of_forall_isPreconnected S R q hq L₀ fun x => by
    rw [h₀, empty_inter]
    exact isPreconnected_empty

/-- When `q + q⁻¹ = 1` the unknotted loop has the class of the empty `N`-link, since then
`-(q² + q⁻²) = 1`; it is not zero over a non-zero ring. -/
theorem mk_loop_eq_mk_empty (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall S.orientation φ) (L₀ L : NLink S)
    (h₀ : L₀.carrier = ∅) (hL : L.carrier = φ '' ribbonLoop) :
    NLinkSkein.mk S R q L = NLinkSkein.mk S R q L₀ := by
  have hqq : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
  have htriv : NLink.IsTrivialLoopUnion S L₀ L :=
    ⟨φ, hφ, by rw [h₀]; exact disjoint_empty _, by rw [h₀, empty_union, hL]⟩
  have e : -((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) = 1 := by
    linear_combination (-((q : R) + ((q⁻¹ : Rˣ) : R) + 1)) * hq + 2 * hqq
  rw [trivial_loop_relation S R q htriv, ← neg_smul, e, one_smul]

/-- **Skein triples exist.**  Around every interior point of a marked 3-manifold there are three
`N`-links forming a skein triple: a curl with one crossing, which does not meet the marking, and
its two smoothings.  So the skein relation is a relation between classes of actual `N`-links. -/
theorem exists_isSkeinTriple_of_isInteriorPoint {x : M} (hx : (𝓡∂ 3).IsInteriorPoint x) :
    ∃ L LA LB : NLink S, NLink.IsSkeinTriple S L LA LB ∧ L.carrier ∩ N = ∅ ∧
      NLinkSkein.mk S R q L =
        (q : R) • NLinkSkein.mk S R q LA + ((q⁻¹ : Rˣ) : R) • NLinkSkein.mk S R q LB := by
  obtain ⟨φ, L, LA, LB, hφ, hpar, e1, e2, e3, e4, e5, hN⟩ := NLink.exists_curl_triple S hx
  have h : NLink.IsSkeinTriple S L LA LB := ⟨φ, hφ, hpar, e1, e2, e3, e4, e5⟩
  exact ⟨L, LA, LB, h, hN, skein_relation S R q h⟩

/-- **The skein relation and its pictures.**  A skein triple has an oriented coordinate ball `φ`
in which, with coordinates `(x, y, z)`: the ribbon of `L` over the `x`-axis passes over the
origin at the height `1`, the ribbon over the `y`-axis passes under it at the height `-1`, and
the origin is not on `L`; `L_A` passes through the point `(-1/2, 1/2, 0)`, between the negative
`x`-axis and the positive `y`-axis, and not through `(1/2, 1/2, 0)`; `L_B` passes through
`(1/2, 1/2, 0)`, between the positive `x`-axis and the positive `y`-axis, and not through
`(-1/2, 1/2, 0)`.  So, seen from above with the framing pointing to the viewer, `L_A` joins each
end of the upper strand to the end of the lower strand that comes next clockwise, and it is
`L_A` which has the weight `q` in the relation `L = q L_A + q⁻¹ L_B`. -/
theorem exists_isOrientedBall_of_isSkeinTriple {L LA LB : NLink S}
    (h : NLink.IsSkeinTriple S L LA LB) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall S.orientation φ ∧
      φ !₂[0, 0, 1] ∈ L.carrier ∧ φ !₂[0, 0, -1] ∈ L.carrier ∧ φ !₂[0, 0, 0] ∉ L.carrier ∧
      φ !₂[-1 / 2, 1 / 2, 0] ∈ LA.carrier ∧ φ !₂[1 / 2, 1 / 2, 0] ∉ LA.carrier ∧
      φ !₂[1 / 2, 1 / 2, 0] ∈ LB.carrier ∧ φ !₂[-1 / 2, 1 / 2, 0] ∉ LB.carrier ∧
      NLinkSkein.mk S R q L =
        (q : R) • NLinkSkein.mk S R q LA + ((q⁻¹ : Rˣ) : R) • NLinkSkein.mk S R q LB := by
  have hrel := skein_relation S R q h
  obtain ⟨φ, hφ, -, hL, hA, hB, -, -⟩ := h
  have hmem : ∀ (C : Set M) (X : Set (EuclideanSpace ℝ (Fin 3))) (P : EuclideanSpace ℝ (Fin 3)),
      C ∩ φ '' standardBall = φ '' (X ∩ standardBall) → P ∈ X → P ∈ standardBall →
      φ P ∈ C := by
    intro C X P hC hPX hPb
    have h1 : φ P ∈ C ∩ φ '' standardBall := hC ▸ mem_image_of_mem φ ⟨hPX, hPb⟩
    exact h1.1
  have hnot : ∀ (C : Set M) (X : Set (EuclideanSpace ℝ (Fin 3))) (P : EuclideanSpace ℝ (Fin 3)),
      C ∩ φ '' standardBall = φ '' (X ∩ standardBall) → P ∉ X → P ∈ standardBall →
      φ P ∉ C := by
    intro C X P hC hPX hPb hPC
    have h1 : φ P ∈ C ∩ φ '' standardBall := ⟨hPC, mem_image_of_mem φ hPb⟩
    rw [hC] at h1
    obtain ⟨Q, ⟨hQX, hQb⟩, hQ⟩ := h1
    exact hPX (hφ.2.2 hQb hPb hQ ▸ hQX)
  have hball : ∀ x y z : ℝ, |x| ≤ 3 → |y| ≤ 3 → |z| ≤ 3 →
      (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
    intro x y z hx hy hz k
    fin_cases k
    · exact hx
    · exact hy
    · exact hz
  have hst : Real.smoothTransition (1 - (0 : ℝ) * 0) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have hsa : smoothAbs 0 = 1 := by
    unfold smoothAbs
    rw [mul_zero, sub_zero, zero_add, Real.smoothTransition.one_of_one_le (by norm_num),
      Real.sqrt_one]
  have hover : (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ ribbonCrossing := by
    refine Or.inl ⟨rfl, ?_⟩
    show |(1 : ℝ) - Real.smoothTransition (1 - 0 * 0)| ≤ 1 / 4
    rw [hst]
    norm_num
  have hunder : (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) ∈ ribbonCrossing := by
    refine Or.inr ⟨rfl, ?_⟩
    show |(-1 : ℝ) + Real.smoothTransition (1 - 0 * 0)| ≤ 1 / 4
    rw [hst]
    norm_num
  have horigin : (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉ ribbonCrossing := by
    rintro (⟨-, h1⟩ | ⟨-, h1⟩)
    · have h2 : |(0 : ℝ) - Real.smoothTransition (1 - 0 * 0)| ≤ 1 / 4 := h1
      rw [hst] at h2
      norm_num at h2
    · have h2 : |(0 : ℝ) + Real.smoothTransition (1 - 0 * 0)| ≤ 1 / 4 := h1
      rw [hst] at h2
      norm_num at h2
  have hnwA : (!₂[-1 / 2, 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈ ribbonASmoothing := by
    refine ⟨by simp, ?_⟩
    show |(1 / 2 : ℝ) - -1 / 2| = smoothAbs (-1 / 2 + 1 / 2)
    norm_num [hsa]
  have hneA : (!₂[1 / 2, 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∉ ribbonASmoothing := by
    rintro ⟨-, h2⟩
    have h3 : |(1 / 2 : ℝ) - 1 / 2| = smoothAbs (1 / 2 + 1 / 2) := h2
    have h4 := smoothAbs_pos (1 / 2 + 1 / 2)
    rw [← h3] at h4
    norm_num at h4
  have hneB : (!₂[1 / 2, 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈ ribbonBSmoothing := by
    refine ⟨by simp, ?_⟩
    show |(1 / 2 : ℝ) + 1 / 2| = smoothAbs (1 / 2 - 1 / 2)
    norm_num [hsa]
  have hnwB : (!₂[-1 / 2, 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∉ ribbonBSmoothing := by
    rintro ⟨-, h2⟩
    have h3 : |(-1 / 2 : ℝ) + 1 / 2| = smoothAbs (1 / 2 - -1 / 2) := h2
    have h4 := smoothAbs_pos (1 / 2 - -1 / 2)
    rw [← h3] at h4
    norm_num at h4
  have b1 := hball 0 0 1 (by norm_num) (by norm_num) (by norm_num)
  have b2 := hball 0 0 (-1) (by norm_num) (by norm_num) (by norm_num)
  have b3 := hball 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  have b4 := hball (-1 / 2) (1 / 2) 0 (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num)
  have b5 := hball (1 / 2) (1 / 2) 0 (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num)
  exact ⟨φ, hφ, hmem _ _ _ hL hover b1, hmem _ _ _ hL hunder b2, hnot _ _ _ hL horigin b3,
    hmem _ _ _ hA hnwA b4, hnot _ _ _ hA hneA b5, hmem _ _ _ hB hneB b5,
    hnot _ _ _ hB hnwB b4, hrel⟩

/-- **The two smoothings do not have the same weight.**  Let `q + q⁻¹ = 1` and `2q ≠ 1`.  For a
skein triple whose `N`-links have at most one end on each component of the marking, the class of
the crossing is not `q L_A + q L_B`: the weight of the `B`-smoothing is `q⁻¹` and not `q`. -/
theorem mk_ne_smul_add_smul_of_isSkeinTriple (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1)
    (h2 : (q : R) + (q : R) ≠ 1) {L LA LB : NLink S} (h : NLink.IsSkeinTriple S L LA LB)
    (hL : ∀ x, IsPreconnected (L.carrier ∩ connectedComponentIn N x)) :
    NLinkSkein.mk S R q L ≠
      (q : R) • NLinkSkein.mk S R q LA + (q : R) • NLinkSkein.mk S R q LB := by
  obtain ⟨F, hF⟩ := exists_functional S R q hq
  have hA := (forall_isPreconnected_inter_congr h.inter_marking_eq.1).1 hL
  have hB := (forall_isPreconnected_inter_congr h.inter_marking_eq.2).1 hL
  intro heq
  have e := congrArg F heq
  rw [map_add, map_smul, map_smul, (hF L).1 hL, (hF LA).1 hA, (hF LB).1 hB, smul_eq_mul,
    mul_one] at e
  exact h2 e.symm

/-- In the ring of Laurent polynomials, the inverse of the unit `q = T⁸` is `T⁻⁸`. -/
theorem laurent_inv_eq (q : ℤ[T;T⁻¹]ˣ) (hq : (q : ℤ[T;T⁻¹]) = LaurentPolynomial.T 8) :
    ((q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T (-8) := by
  have h := q.inv_mul
  have h1 : (LaurentPolynomial.T 8 : ℤ[T;T⁻¹]) * LaurentPolynomial.T (-8) = 1 := by
    rw [← LaurentPolynomial.T_add]
    exact LaurentPolynomial.T_zero
  calc ((q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])
      = ((q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * (LaurentPolynomial.T 8 * LaurentPolynomial.T (-8)) := by
        rw [h1, mul_one]
    _ = LaurentPolynomial.T (-8) := by rw [← mul_assoc, ← hq, h, one_mul]

/-- **The ground ring of the source.**  Over the Laurent polynomials `ℤ[T;T⁻¹]` in the variable
`T = q^{1/8}`, at the unit `q = T⁸`, the skein relation reads `L = T⁸ L_A + T⁻⁸ L_B`. -/
theorem laurent_skein_relation (q : ℤ[T;T⁻¹]ˣ) (hq : (q : ℤ[T;T⁻¹]) = LaurentPolynomial.T 8)
    {L LA LB : NLink S} (h : NLink.IsSkeinTriple S L LA LB) :
    NLinkSkein.mk S ℤ[T;T⁻¹] q L =
      (LaurentPolynomial.T 8 : ℤ[T;T⁻¹]) • NLinkSkein.mk S ℤ[T;T⁻¹] q LA +
        (LaurentPolynomial.T (-8) : ℤ[T;T⁻¹]) • NLinkSkein.mk S ℤ[T;T⁻¹] q LB := by
  rw [skein_relation S ℤ[T;T⁻¹] q h, hq, laurent_inv_eq q hq]

/-- Over the Laurent polynomials at `q = T⁸`, the trivial loop relation reads
`L' ⊔ O = -(T¹⁶ + T⁻¹⁶) L'`. -/
theorem laurent_trivial_loop_relation (q : ℤ[T;T⁻¹]ˣ)
    (hq : (q : ℤ[T;T⁻¹]) = LaurentPolynomial.T 8) {L' L : NLink S}
    (h : NLink.IsTrivialLoopUnion S L' L) :
    NLinkSkein.mk S ℤ[T;T⁻¹] q L =
      -((LaurentPolynomial.T 16 + LaurentPolynomial.T (-16) : ℤ[T;T⁻¹]) •
        NLinkSkein.mk S ℤ[T;T⁻¹] q L') := by
  rw [trivial_loop_relation S ℤ[T;T⁻¹] q h, hq, laurent_inv_eq q hq,
    ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
  norm_num

/-- Over the Laurent polynomials at `q = T⁸`, an `N`-link with at most one end on each component
of the marking has a non-zero class, and so has the empty `N`-link: the functional of the ends
takes its values in the integers modulo `97`, where `T` is sent to `25` and `q` to `36`, a root
of `q + q⁻¹ = 1`. -/
theorem laurent_mk_ne_zero (q : ℤ[T;T⁻¹]ˣ) (hq : (q : ℤ[T;T⁻¹]) = LaurentPolynomial.T 8)
    (L : NLink S) (hL : ∀ x, IsPreconnected (L.carrier ∩ connectedComponentIn N x)) :
    NLinkSkein.mk S ℤ[T;T⁻¹] q L ≠ 0 := by
  let u : (ZMod 97)ˣ := ⟨25, 66, by decide, by decide⟩
  let ψ : ℤ[T;T⁻¹] →+* ZMod 97 := LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 97)) u
  let _ : Module ℤ[T;T⁻¹] (ZMod 97) := Module.compHom (ZMod 97) ψ
  have hsmul : ∀ (r : ℤ[T;T⁻¹]) (v : ZMod 97), r • v = ψ r * v := fun r v => rfl
  have hψq : ψ (q : ℤ[T;T⁻¹]) = 36 := by
    rw [hq]
    show LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 97)) u (LaurentPolynomial.T ((8 : ℕ) : ℤ))
      = 36
    rw [LaurentPolynomial.eval₂_T_n]
    decide
  have hψqi : ψ ((q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = 62 := by
    rw [laurent_inv_eq q hq]
    show LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 97)) u
      (LaurentPolynomial.T (-((8 : ℕ) : ℤ))) = 62
    rw [LaurentPolynomial.eval₂_T_neg_n]
    decide
  obtain ⟨F, hF⟩ := NLinkSkein.exists_simpleEndsFunctional S ℤ[T;T⁻¹] q (1 : ZMod 97) (by
    rw [hsmul, map_add, hψq, hψqi]
    decide)
  intro h
  have h1 := (hF L).1 hL
  rw [h, map_zero] at h1
  exact absurd h1 (by decide)

end Values

/-! ### Real examples in the half-space -/

section HalfSpace

open Skein.HalfSpaceSegment Skein.HalfSpaceBand

attribute [local instance] t2Space_halfSpace secondCountableTopology_halfSpace

variable {N : Set (EuclideanHalfSpace 3)}

/-- Mark the closed half-space by segments of its boundary plane, directed by the increasing
second coordinate, among them the segments at the heights `0` and `1`.  For `1/4 < y < 3/4` the
straight band at `y`, which joins these two segments, is an `N`-link. -/
theorem exists_carrier_eq_arcBand (S : MarkedThreeManifold (EuclideanHalfSpace 3) N)
    (h0 : segment 0 0 ⊆ N) (h1 : segment 0 1 ⊆ N) (hS : ∀ x, S.direction x = ray x) {y : ℝ}
    (hy : y ∈ Ioo (1 / 4 : ℝ) (3 / 4)) : ∃ L : NLink S, L.carrier = arcBand y '' bandRect :=
  ⟨⟨_, 0, 1, Fin.elim0, fun _ => arcBand y, isNLinkParam_arcBand S h0 h1 hS hy,
    (HalfPlaneBand.bandSystemSet_single _).symm⟩, rfl⟩

/-- The teardrop, a band which leaves the marked segment at the height `0` and comes back to
it, is an `N`-link. -/
theorem exists_carrier_eq_teardrop (S : MarkedThreeManifold (EuclideanHalfSpace 3) N)
    (h0 : segment 0 0 ⊆ N) (hS : ∀ x, S.direction x = ray x) :
    ∃ L : NLink S, L.carrier = teardrop '' bandRect :=
  ⟨⟨_, 0, 1, Fin.elim0, fun _ => teardrop, isNLinkParam_teardrop S h0 hS,
    (HalfPlaneBand.bandSystemSet_single _).symm⟩, rfl⟩

/-- **A real trivial arc.**  The teardrop is the union of the empty `N`-link and a trivial arc:
its middle line and the piece of the marked segment between its two end points bound the disc
`teardropDisc`. -/
theorem isTrivialArcUnion_teardrop (S : MarkedThreeManifold (EuclideanHalfSpace 3) N)
    (h0 : segment 0 0 ⊆ N) (hS : ∀ x, S.direction x = ray x) (L₀ L : NLink S)
    (h₀ : L₀.carrier = ∅) (hL : L.carrier = teardrop '' bandRect) :
    NLink.IsTrivialArcUnion S L₀ L := by
  refine ⟨0, 1, Fin.elim0, fun _ => teardrop, 0, teardropDisc, isNLinkParam_teardrop S h0 hS,
    ?_, ?_, continuous_teardropDisc.continuousOn,
    fun t ht => ⟨teardropDisc_top t, h0 (teardropDisc_bot_mem ht)⟩,
    fun r _ => ⟨teardropDisc_left r, teardropDisc_right r⟩,
    fun p hp p' hp' h => teardropDisc_eq_imp hp hp' h, ?_⟩
  · rw [hL, HalfPlaneBand.bandSystemSet_single]
  · rw [h₀, HalfPlaneBand.bandSystemSet_single, sdiff_self]
  · rw [h₀]
    exact disjoint_empty _

/-- The class of the teardrop is zero, over every ring and at every `q`. -/
theorem exists_mk_teardrop_eq_zero (R : Type) [CommRing R] (q : Rˣ)
    (S : MarkedThreeManifold (EuclideanHalfSpace 3) N) (h0 : segment 0 0 ⊆ N)
    (hS : ∀ x, S.direction x = ray x) :
    ∃ L : NLink S, L.carrier = teardrop '' bandRect ∧ NLinkSkein.mk S R q L = 0 := by
  obtain ⟨L₀, h₀⟩ := NLink.exists_carrier_eq_empty S
  obtain ⟨L, hL⟩ := exists_carrier_eq_teardrop S h0 hS
  exact ⟨L, hL, trivial_arc_relation S R q (isTrivialArcUnion_teardrop S h0 hS L₀ L h₀ hL)⟩

/-- **The straight arc is not zero.**  In the half-space marked by the segments at the heights
`0` and `1`, the class of the straight arc which joins the two segments is not zero, over every
non-zero ring in which `q + q⁻¹ = 1`. -/
theorem exists_mk_arcBand_ne_zero (R : Type) [CommRing R] [Nontrivial R] (q : Rˣ)
    (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1)
    (S : MarkedThreeManifold (EuclideanHalfSpace 3) (segment 0 0 ∪ segment 0 1))
    (hS : ∀ x, S.direction x = ray x) :
    ∃ L : NLink S, L.carrier = arcBand (1 / 2) '' bandRect ∧ NLinkSkein.mk S R q L ≠ 0 := by
  have hy : (1 / 2 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := ⟨by norm_num, by norm_num⟩
  obtain ⟨L, hL⟩ := exists_carrier_eq_arcBand S subset_union_left subset_union_right hS hy
  refine ⟨L, hL, mk_ne_zero_of_forall_isPreconnected S R q hq L fun x => ?_⟩
  rw [hL]
  exact isPreconnected_arcBand_inter S hS hy x

/-- Over the integers modulo `3` at `q = -1`, where `q + q⁻¹ = 1`: there is a marked half-space
in which the class of the straight arc is not zero. -/
theorem exists_mk_arcBand_ne_zero_zmod_three :
    ∃ (S : MarkedThreeManifold (EuclideanHalfSpace 3) (segment 0 0 ∪ segment 0 1))
      (L : NLink S), L.carrier = arcBand (1 / 2) '' bandRect ∧
        NLinkSkein.mk S (ZMod 3) (-1) L ≠ 0 := by
  obtain ⟨S, hS⟩ := HalfSpaceMarking.exists_two_segments
  obtain ⟨L, hL, h⟩ := exists_mk_arcBand_ne_zero (ZMod 3) (-1) (by decide) S hS
  exact ⟨S, L, hL, h⟩

/-- In the half-space marked by the segments at the heights `0` and `1`, the class of the empty
`N`-link is not zero, over every non-zero ring in which `q + q⁻¹ = 1`. -/
theorem mk_ne_zero_of_carrier_eq_empty_halfSpace (R : Type) [CommRing R] [Nontrivial R]
    (q : Rˣ) (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1)
    (S : MarkedThreeManifold (EuclideanHalfSpace 3) (segment 0 0 ∪ segment 0 1))
    (L₀ : NLink S) (h₀ : L₀.carrier = ∅) : NLinkSkein.mk S R q L₀ ≠ 0 :=
  mk_ne_zero_of_carrier_eq_empty S R q hq L₀ h₀

/-- **The ends slide along the marking.**  The straight arcs at `y` and at `y'`, whose end
points are different points of the marked segments, are `N`-isotopic; so they have the same
class. -/
theorem isotopic_arcBand (S : MarkedThreeManifold (EuclideanHalfSpace 3) N)
    (h0 : segment 0 0 ⊆ N) (h1 : segment 0 1 ⊆ N) (hS : ∀ x, S.direction x = ray x) {y y' : ℝ}
    (hy : y ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (hy' : y' ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (L L' : NLink S)
    (hL : L.carrier = arcBand y '' bandRect) (hL' : L'.carrier = arcBand y' '' bandRect) :
    L.Isotopic L' := by
  refine ⟨0, 1, fun _ => Fin.elim0, fun u _ => arcBand (y + u * (y' - y)),
    isSmoothBandDeformation_arcBand (y := fun u => y + u * (y' - y)) (by fun_prop),
    fun u hu => isNLinkParam_arcBand S h0 h1 hS ?_, ?_, ?_⟩
  · rcases le_total y y' with h | h
    · have e1 := mul_nonneg hu.1 (sub_nonneg.2 h)
      have e2 := mul_le_of_le_one_left (sub_nonneg.2 h) hu.2
      exact ⟨by linarith [hy.1], by linarith [hy'.2]⟩
    · have e1 := mul_nonneg hu.1 (sub_nonneg.2 h)
      have e2 := mul_le_of_le_one_left (sub_nonneg.2 h) hu.2
      exact ⟨by linarith [hy'.1], by linarith [hy.2]⟩
  · rw [hL, HalfPlaneBand.bandSystemSet_single, zero_mul, add_zero]
  · rw [hL', HalfPlaneBand.bandSystemSet_single, one_mul, add_sub_cancel]

/-- **Different `N`-links with one class.**  For `y ≠ y'` the straight arcs at `y` and at `y'`
are different `N`-links, with different end points on the marked segments, and they have the
same class in the skein module: the class does not change when the ends slide along the
marking. -/
theorem mk_arcBand_eq_mk_arcBand (R : Type) [CommRing R] (q : Rˣ)
    (S : MarkedThreeManifold (EuclideanHalfSpace 3) N)
    (h0 : segment 0 0 ⊆ N) (h1 : segment 0 1 ⊆ N) (hS : ∀ x, S.direction x = ray x) {y y' : ℝ}
    (hy : y ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (hy' : y' ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (hne : y ≠ y')
    (L L' : NLink S) (hL : L.carrier = arcBand y '' bandRect)
    (hL' : L'.carrier = arcBand y' '' bandRect) :
    L.carrier ≠ L'.carrier ∧ NLinkSkein.mk S R q L = NLinkSkein.mk S R q L' := by
  refine ⟨fun e => ?_, mk_eq_of_isotopic S R q (isotopic_arcBand S h0 h1 hS hy hy' L L' hL hL')⟩
  have key : ∀ {u v : ℝ}, u < v → arcBand u '' bandRect ≠ arcBand v '' bandRect := by
    intro u v huv e'
    have hmem : arcBand u (0, -1) ∈ arcBand v '' bandRect :=
      e' ▸ mem_image_of_mem _ ⟨⟨le_rfl, zero_le_one⟩, le_rfl, by norm_num⟩
    obtain ⟨⟨t, r⟩, ⟨-, hr, -⟩, he⟩ := hmem
    have h2 : v + r / 4 = u + -1 / 4 := congrArg (fun p : EuclideanHalfSpace 3 => p.1 1) he
    have hr' : (-1 : ℝ) ≤ r := hr
    linarith
  rw [hL, hL'] at e
  rcases lt_or_gt_of_ne hne with h | h
  · exact key h e
  · exact key h e.symm

/-- Over the integers modulo `3` at `q = -1`: there is a marked half-space with two different
`N`-links, the straight arcs at `1 / 2` and at `3 / 8`, which have the same class in the skein
module, and this class is not zero. -/
theorem exists_carrier_ne_mk_eq_mk_zmod_three :
    ∃ (S : MarkedThreeManifold (EuclideanHalfSpace 3) (segment 0 0 ∪ segment 0 1))
      (L L' : NLink S), L.carrier = arcBand (1 / 2) '' bandRect ∧
        L'.carrier = arcBand (3 / 8) '' bandRect ∧ L.carrier ≠ L'.carrier ∧
        NLinkSkein.mk S (ZMod 3) (-1) L = NLinkSkein.mk S (ZMod 3) (-1) L' ∧
        NLinkSkein.mk S (ZMod 3) (-1) L ≠ 0 := by
  obtain ⟨S, hS⟩ := HalfSpaceMarking.exists_two_segments
  have hy : (1 / 2 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := ⟨by norm_num, by norm_num⟩
  have hy' : (3 / 8 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := ⟨by norm_num, by norm_num⟩
  obtain ⟨L, hL, h⟩ := exists_mk_arcBand_ne_zero (ZMod 3) (-1) (by decide) S hS
  obtain ⟨L', hL'⟩ := exists_carrier_eq_arcBand S subset_union_left subset_union_right hS hy'
  obtain ⟨hne, he⟩ := mk_arcBand_eq_mk_arcBand (ZMod 3) (-1) S subset_union_left
    subset_union_right hS hy hy' (by norm_num) L L' hL hL'
  exact ⟨S, L, L', hL, hL', hne, he, h⟩

/-- The straight arc which joins the two marked segments is not a trivial arc: no `N`-link with
these points is the union of an `N`-link and a trivial arc. -/
theorem not_isTrivialArcUnion_arcBand
    (S : MarkedThreeManifold (EuclideanHalfSpace 3) (segment 0 0 ∪ segment 0 1))
    (hS : ∀ x, S.direction x = ray x) (L' L : NLink S)
    (hL : L.carrier = arcBand (1 / 2) '' bandRect) : ¬NLink.IsTrivialArcUnion S L' L := by
  intro h
  refine not_forall_isPreconnected_of_isTrivialArcUnion h fun x => ?_
  rw [hL]
  exact isPreconnected_arcBand_inter S hS ⟨by norm_num, by norm_num⟩ x

/-- The straight arc and the teardrop are not `N`-isotopic: the straight arc ends on both marked
segments, the teardrop on one only, and an end does not leave its segment. -/
theorem not_isotopic_arcBand_teardrop
    (S : MarkedThreeManifold (EuclideanHalfSpace 3) (segment 0 0 ∪ segment 0 1))
    (hS : ∀ x, S.direction x = ray x) (L L' : NLink S)
    (hL : L.carrier = arcBand (1 / 2) '' bandRect) (hL' : L'.carrier = teardrop '' bandRect) :
    ¬L.Isotopic L' := by
  intro h
  have h1 := (forall_isPreconnected_iff_of_isotopic h).1 fun x => by
    rw [hL]
    exact isPreconnected_arcBand_inter S hS ⟨by norm_num, by norm_num⟩ x
  rw [hL'] at h1
  exact not_isPreconnected_teardrop_inter S subset_union_left hS h1

/-- The straight arc and the teardrop have different classes, over every non-zero ring in which
`q + q⁻¹ = 1`: the class of the teardrop is zero and the class of the straight arc is not. -/
theorem mk_arcBand_ne_mk_teardrop (R : Type) [CommRing R] [Nontrivial R] (q : Rˣ)
    (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1)
    (S : MarkedThreeManifold (EuclideanHalfSpace 3) (segment 0 0 ∪ segment 0 1))
    (hS : ∀ x, S.direction x = ray x) (L L' : NLink S)
    (hL : L.carrier = arcBand (1 / 2) '' bandRect) (hL' : L'.carrier = teardrop '' bandRect) :
    NLinkSkein.mk S R q L ≠ NLinkSkein.mk S R q L' := by
  obtain ⟨L₀, h₀⟩ := NLink.exists_carrier_eq_empty S
  rw [trivial_arc_relation S R q
    (isTrivialArcUnion_teardrop S subset_union_left hS L₀ L' h₀ hL')]
  refine mk_ne_zero_of_forall_isPreconnected S R q hq L fun x => ?_
  rw [hL]
  exact isPreconnected_arcBand_inter S hS ⟨by norm_num, by norm_num⟩ x

/-- **A real unknotted loop.**  In every marked half-space there are an oriented coordinate ball
and an `N`-link which is the image of the standard loop, and its class is `-(q² + q⁻²)` times
the class of the empty `N`-link. -/
theorem exists_mk_loop_halfSpace (R : Type) [CommRing R] (q : Rˣ)
    (S : MarkedThreeManifold (EuclideanHalfSpace 3) N) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanHalfSpace 3) (L₀ L : NLink S),
      IsOrientedBall S.orientation φ ∧ L₀.carrier = ∅ ∧ L.carrier = φ '' ribbonLoop ∧
      NLinkSkein.mk S R q L =
        -(((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) •
          NLinkSkein.mk S R q L₀) := by
  have hx : (𝓡∂ 3).IsInteriorPoint (pt 1 0 0) :=
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h =>
      one_ne_zero ((pt_mem_boundary_iff 1 0 0).1 h)
  obtain ⟨φ, L₀, L, hφ, -, h₀, hL, h⟩ := exists_mk_loop_of_isInteriorPoint S R q hx
  exact ⟨φ, L₀, L, hφ, h₀, hL, h⟩

/-- **A real crossing.**  In every marked half-space there is a skein triple of `N`-links, a
curl with one crossing and its two smoothings.  When `q + q⁻¹ = 1` and `2q ≠ 1`, the class of
the curl is `q L_A + q⁻¹ L_B` and it is not `q L_A + q L_B`. -/
theorem exists_isSkeinTriple_halfSpace (R : Type) [CommRing R] (q : Rˣ)
    (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1) (h2 : (q : R) + (q : R) ≠ 1)
    (S : MarkedThreeManifold (EuclideanHalfSpace 3) N) :
    ∃ L LA LB : NLink S, NLink.IsSkeinTriple S L LA LB ∧
      NLinkSkein.mk S R q L =
        (q : R) • NLinkSkein.mk S R q LA + ((q⁻¹ : Rˣ) : R) • NLinkSkein.mk S R q LB ∧
      NLinkSkein.mk S R q L ≠
        (q : R) • NLinkSkein.mk S R q LA + (q : R) • NLinkSkein.mk S R q LB := by
  have hx : (𝓡∂ 3).IsInteriorPoint (pt 1 0 0) :=
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h =>
      one_ne_zero ((pt_mem_boundary_iff 1 0 0).1 h)
  obtain ⟨L, LA, LB, h, hN, hrel⟩ := exists_isSkeinTriple_of_isInteriorPoint S R q hx
  refine ⟨L, LA, LB, h, hrel, mk_ne_smul_add_smul_of_isSkeinTriple S R q hq h2 h fun x => ?_⟩
  have hsub : L.carrier ∩ connectedComponentIn N x ⊆ L.carrier ∩ N :=
    inter_subset_inter_right _ (connectedComponentIn_subset N x)
  rw [hN, subset_empty_iff] at hsub
  rw [hsub]
  exact isPreconnected_empty

/-- Over the integers modulo `7` at `q = 3`, where `q⁻¹ = 5`, `q + q⁻¹ = 1` and `2q = 6`: the
half-space without marking has a curl `L` with smoothings `L_A` and `L_B` such that
`L = 3 L_A + 5 L_B` and `L ≠ 3 L_A + 3 L_B`. -/
theorem exists_isSkeinTriple_zmod_seven (q : (ZMod 7)ˣ) (hq : (q : ZMod 7) = 3)
    (S : MarkedThreeManifold (EuclideanHalfSpace 3) ∅) :
    ∃ L LA LB : NLink S, NLink.IsSkeinTriple S L LA LB ∧
      NLinkSkein.mk S (ZMod 7) q L =
        (3 : ZMod 7) • NLinkSkein.mk S (ZMod 7) q LA +
          (5 : ZMod 7) • NLinkSkein.mk S (ZMod 7) q LB ∧
      NLinkSkein.mk S (ZMod 7) q L ≠
        (3 : ZMod 7) • NLinkSkein.mk S (ZMod 7) q LA +
          (3 : ZMod 7) • NLinkSkein.mk S (ZMod 7) q LB := by
  have hinv : ((q⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 5 := by
    have h1 : (q : ZMod 7) * ((q⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1 := q.mul_inv
    rw [hq] at h1
    calc ((q⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 5 * (3 * ((q⁻¹ : (ZMod 7)ˣ) : ZMod 7)) := by
          rw [← mul_assoc, show (5 : ZMod 7) * 3 = 1 from by decide, one_mul]
      _ = 5 := by rw [h1, mul_one]
  obtain ⟨L, LA, LB, h, hrel, hne⟩ := exists_isSkeinTriple_halfSpace (ZMod 7) q
    (by rw [hq, hinv]; decide) (by rw [hq]; decide) S
  rw [hq, hinv] at hrel
  rw [hq] at hne
  exact ⟨L, LA, LB, h, hrel, hne⟩

/-- **The linking functional.**  In the closed half-space without marking, with any orientation,
let `q⁴ - q² + 1 = 0`, so that `q` is a twelfth root of unity.  There is a linear functional on
the skein module which is `1` on the class of the empty `N`-link, a unit on the class of every
`N`-link, and opposite on the two smoothings of every skein triple.  The proof takes the value
`(-1) ^ c * (-q³) ^ σ` on an `N`-link with `c` components whose bands have the total
self-linking number `σ` in `ℝ³`. -/
theorem exists_linkingFunctional (R : Type) [CommRing R] (q : Rˣ)
    (hq : (q : R) ^ 4 - (q : R) ^ 2 + 1 = 0)
    (S : MarkedThreeManifold (EuclideanHalfSpace 3) ∅) :
    ∃ F : NLinkSkein S R q →ₗ[R] R,
      (∀ L : NLink S, IsUnit (F (NLinkSkein.mk S R q L))) ∧
      (∀ L : NLink S, L.carrier = ∅ → F (NLinkSkein.mk S R q L) = 1) ∧
      ∀ L LA LB : NLink S, NLink.IsSkeinTriple S L LA LB →
        F (NLinkSkein.mk S R q LB) = -F (NLinkSkein.mk S R q LA) := by
  obtain ⟨ι, hι, hinj, ho⟩ := NLinkLinking.exists_embedding_halfSpace S.orientation
  exact NLinkLinking.exists_linearMap_of_primitive S hι hinj ho R q hq

/-- **The skein relation tells `q` from `q⁻¹`.**  In the closed half-space without marking, let
`q` be a primitive twelfth root of unity of the ring: `q⁴ - q² + 1 = 0` and `q⁶ ≠ 1`.  Then the
relation with the weights of the two smoothings exchanged fails for every skein triple: the
class of the crossing is not `q⁻¹ L_A + q L_B`. -/
theorem mk_ne_inv_smul_add_smul_of_isSkeinTriple (R : Type) [CommRing R] (q : Rˣ)
    (hq : (q : R) ^ 4 - (q : R) ^ 2 + 1 = 0) (h6 : (q : R) ^ 6 ≠ 1)
    (S : MarkedThreeManifold (EuclideanHalfSpace 3) ∅) {L LA LB : NLink S}
    (h : NLink.IsSkeinTriple S L LA LB) :
    NLinkSkein.mk S R q L ≠
      ((q⁻¹ : Rˣ) : R) • NLinkSkein.mk S R q LA + (q : R) • NLinkSkein.mk S R q LB := by
  obtain ⟨ι, hι, hinj, ho⟩ := NLinkLinking.exists_embedding_halfSpace S.orientation
  exact NLinkLinking.mk_ne_inv_smul_add_smul S hι hinj ho R q hq h6 h

/-- **The upright curl.**  The closed half-space without marking contains a copy of the
thickened plane, the image of a smooth injective orientation-preserving map `j`, in which the
upright curl `RibbonCurl.curlLink` of the thickened plane, a loop with one crossing, and its two
smoothings `RibbonCurl.zeroLink` and `RibbonCurl.inftyLink` are `N`-links `L`, `L_A`, `L_B`.
They form a skein triple in this order, so that `L = q L_A + q⁻¹ L_B`; and at a primitive
twelfth root of unity `L ≠ q⁻¹ L_A + q L_B`.  The three `N`-links are given by their sets of
points: which smoothing of this curl has the weight `q` is fixed by the orientation. -/
theorem exists_curl_halfSpace (R : Type) [CommRing R] (q : Rˣ)
    (S : MarkedThreeManifold (EuclideanHalfSpace 3) ∅) :
    ∃ (j : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanHalfSpace 3) (L LA LB : NLink S),
      ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ j ∧ Function.Injective j ∧
      (thickenedOrientation (Manifold.Orientation.euclidean 2)).Preserves S.orientation j ∧
      L.carrier = j '' (RibbonCurl.curlLink : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ∧
      LA.carrier = j '' (RibbonCurl.zeroLink : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ∧
      LB.carrier = j '' (RibbonCurl.inftyLink : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ∧
      NLink.IsSkeinTriple S L LA LB ∧
      NLinkSkein.mk S R q L =
        (q : R) • NLinkSkein.mk S R q LA + ((q⁻¹ : Rˣ) : R) • NLinkSkein.mk S R q LB ∧
      ((q : R) ^ 4 - (q : R) ^ 2 + 1 = 0 → (q : R) ^ 6 ≠ 1 →
        NLinkSkein.mk S R q L ≠
          ((q⁻¹ : Rˣ) : R) • NLinkSkein.mk S R q LA + (q : R) • NLinkSkein.mk S R q LB) := by
  have hx : (𝓡∂ 3).IsInteriorPoint (pt 1 0 0) :=
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h =>
      one_ne_zero ((pt_mem_boundary_iff 1 0 0).1 h)
  obtain ⟨j, hj, hinj, ho⟩ := S.exists_thickenedPlane hx
  obtain ⟨L, hL⟩ := NLink.exists_carrier_eq_image S hj hinj ho RibbonCurl.curlLink
  obtain ⟨LA, hLA⟩ := NLink.exists_carrier_eq_image S hj hinj ho RibbonCurl.zeroLink
  obtain ⟨LB, hLB⟩ := NLink.exists_carrier_eq_image S hj hinj ho RibbonCurl.inftyLink
  obtain ⟨φ, hφ, hpar, e1, e2, e3, e4, e5, -⟩ := NLink.curl_triple S hj hinj ho hL hLA hLB
  have h : NLink.IsSkeinTriple S L LA LB := ⟨φ, hφ, hpar, e1, e2, e3, e4, e5⟩
  exact ⟨j, L, LA, LB, hj, hinj, ho, hL, hLA, hLB, h, skein_relation S R q h,
    fun hq h6 => mk_ne_inv_smul_add_smul_of_isSkeinTriple R q hq h6 S h⟩

/-- Over the integers modulo `13` at `q = 2`, a primitive twelfth root of unity with `q⁻¹ = 7`:
in the half-space without marking every skein triple has `L = 2 L_A + 7 L_B` and
`L ≠ 7 L_A + 2 L_B`; and the upright curl with its two smoothings is such a triple. -/
theorem exists_isSkeinTriple_zmod_thirteen (q : (ZMod 13)ˣ) (hq : (q : ZMod 13) = 2)
    (S : MarkedThreeManifold (EuclideanHalfSpace 3) ∅) :
    (∃ L LA LB : NLink S, NLink.IsSkeinTriple S L LA LB) ∧
      ∀ L LA LB : NLink S, NLink.IsSkeinTriple S L LA LB →
        NLinkSkein.mk S (ZMod 13) q L =
            (2 : ZMod 13) • NLinkSkein.mk S (ZMod 13) q LA +
              (7 : ZMod 13) • NLinkSkein.mk S (ZMod 13) q LB ∧
          NLinkSkein.mk S (ZMod 13) q L ≠
            (7 : ZMod 13) • NLinkSkein.mk S (ZMod 13) q LA +
              (2 : ZMod 13) • NLinkSkein.mk S (ZMod 13) q LB := by
  have hinv : ((q⁻¹ : (ZMod 13)ˣ) : ZMod 13) = 7 := by
    have h1 : (q : ZMod 13) * ((q⁻¹ : (ZMod 13)ˣ) : ZMod 13) = 1 := q.mul_inv
    rw [hq] at h1
    calc ((q⁻¹ : (ZMod 13)ˣ) : ZMod 13) = 7 * (2 * ((q⁻¹ : (ZMod 13)ˣ) : ZMod 13)) := by
          rw [← mul_assoc, show (7 : ZMod 13) * 2 = 1 from by decide, one_mul]
      _ = 7 := by rw [h1, mul_one]
  obtain ⟨j, L, LA, LB, -, -, -, -, -, -, h, -, -⟩ := exists_curl_halfSpace (ZMod 13) q S
  refine ⟨⟨L, LA, LB, h⟩, fun L LA LB h => ⟨?_, ?_⟩⟩
  · have hrel := skein_relation S (ZMod 13) q h
    rwa [hq, hinv] at hrel
  · have hne := mk_ne_inv_smul_add_smul_of_isSkeinTriple (ZMod 13) q
      (by rw [hq]; decide) (by rw [hq]; decide) S h
    rwa [hq, hinv] at hne

/-- The closed half-space without marking is a marked 3-manifold, and over the integers modulo
`13` at `q = 2` none of its `N`-links has the class zero in the skein module; the empty
`N`-link is one of them. -/
theorem exists_halfSpace_forall_mk_ne_zero (q : (ZMod 13)ˣ) (hq : (q : ZMod 13) = 2) :
    ∃ S : MarkedThreeManifold (EuclideanHalfSpace 3) ∅,
      (∃ L₀ : NLink S, L₀.carrier = ∅) ∧ ∀ L : NLink S, NLinkSkein.mk S (ZMod 13) q L ≠ 0 := by
  obtain ⟨S⟩ := HalfSpaceMarking.exists_empty
  obtain ⟨F, hF, -, -⟩ := exists_linkingFunctional (ZMod 13) q (by rw [hq]; decide) S
  refine ⟨S, NLink.exists_carrier_eq_empty S, fun L h => ?_⟩
  obtain ⟨u, hu⟩ := hF L
  have h1 : (u : ZMod 13) * ((u⁻¹ : (ZMod 13)ˣ) : ZMod 13) = 1 := u.mul_inv
  rw [hu, h, map_zero, zero_mul] at h1
  exact absurd h1 (by decide)

end HalfSpace

end Skein.NLinkSkeinSanity
