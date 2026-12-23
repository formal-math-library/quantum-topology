/-
Tests for simple skeins, the classes of simple diagrams.
-/
import Canon.Skein.SimpleDiagramSkein
import Canon.Skein.Framing
import Canon.Skein.Stated
import Canon.Lemmas.Skein.MulticurveBasis
import Canon.Lemmas.Skein.ThreadedComb
import Canon.Lemmas.Skein.ThreadedIndependent
import Canon.Lemmas.Skein.ChartCircle
import Canon.Lemmas.Skein.HalfPlaneBall
import Canon.Lemmas.Surface.SmoothLoop
import Canon.Lemmas.SurfaceDiagram.PlaneChart
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.Surface.SmoothMulticurve
import Canon.Lemmas.Surface.SmoothMulticurveExamples
import Canon.Lemmas.Surface.SmoothMulticurveTwoPunctures
import Mathlib.Algebra.Field.Rat

/-!
# Tests for `Skein.IsSimpleDiagramSkein`

* A simple skein is the class of a framed link which stands vertically over a smooth multicurve
  of the surface, and is a framing of the copy of the multicurve at the height `0`; the class of
  the vertical band over every smooth multicurve is a simple skein.  The unit, the class of the
  empty multicurve, is simple.
* The simple skeins are exactly the vectors of the basis of the skein algebra formed by the
  multicurves: they are linearly independent and span the skein algebra.  So, over a nontrivial
  ring, zero is not simple, a scalar multiple `r • 1` of the unit is simple only for `r = 1`,
  and the sum of two different simple skeins is not simple.
* The simple skeins are exactly the monomials in the classes of the curves of a primitive
  diagram; among them are the powers of the class of a curve that bounds no disc.
* A curve that bounds a disc: the class of the circle of a coordinate square is `-(A² + A⁻²)`
  times the unit, which is simple only if `A² + A⁻² = -1`.  In the half-plane at `A = 1` over
  the rational numbers it is not simple.
* Examples on the half-plane without one or two points: the class of the circle about a
  puncture is simple, it differs from the unit, and the circles about two punctures have
  different simple classes whose sum is not simple.
-/

namespace Skein.SimpleDiagramSkeinSanity

open scoped Manifold ContDiff
open Surface Skein.SurfaceDiagram

section General

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F] (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ)

/-! ### Representatives -/

/-- The class of the vertical band over a smooth multicurve is a simple skein. -/
theorem isSimpleDiagramSkein_curveClass {C : Set F} (hC : IsSmoothMulticurve C) :
    IsSimpleDiagramSkein o R A (curveClass o R A C) :=
  ⟨C, hC, rfl⟩

/-- The class of the empty set of curves is the unit of the skein algebra. -/
theorem curveClass_empty : curveClass o R A (∅ : Set F) = 1 := by
  rw [curveClass_of_forall_isInteriorPoint o R A (fun x hx => absurd hx (Set.notMem_empty x)),
    Set.empty_prod, FramedLink.ofSet_empty]
  rfl

/-- The unit of the skein algebra is a simple skein: the class of the empty multicurve. -/
theorem isSimpleDiagramSkein_one : IsSimpleDiagramSkein o R A 1 :=
  ⟨∅, isSmoothMulticurve_empty, curveClass_empty o R A⟩

/-- A simple skein is the class of a framed link of the thickened surface which stands
vertically over a smooth multicurve `C`: its underlying set is the product of `C` with the
segment of heights `[-1, 1]`, and it is a framing of the copy of `C` at the height `0`. -/
theorem exists_framedLink_of_isSimpleDiagramSkein {x : SkeinModule (thickenedOrientation o) R A}
    (hx : IsSimpleDiagramSkein o R A x) :
    ∃ (C : Set F) (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)), IsSmoothMulticurve C ∧
      (L : Set (F × ℝ)) = C ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      L.IsFramingOf ((fun y : F => (y, (0 : ℝ))) '' C) ∧
      SkeinModule.mk (thickenedOrientation o) R A L = x := by
  obtain ⟨C, hC, rfl⟩ := hx
  obtain ⟨n, c, hc, hd, rfl⟩ := hC
  obtain ⟨L, hL, hfr⟩ := exists_framedLink_isFramingOf_prod_Icc (fun i => (hc i).1) hd
  exact ⟨_, L, ⟨n, c, hc, hd, rfl⟩, hL, hfr, (curveClass_eq_mk_of_coe_eq o R A hL).symm⟩

/-- The curves of a simple skein are not unique, but only up to isotopy of the surface: smoothly
isotopic multicurves give the same simple skein. -/
theorem curveClass_eq_of_smoothIsotopic {C D : Set F} (hC : IsSmoothMulticurve C)
    (h : SmoothIsotopic C D) : curveClass o R A C = curveClass o R A D := by
  obtain ⟨n, c, hc, hd, rfl⟩ := hC
  exact Skein.curveClass_eq_of_smoothIsotopic o R A (fun i => (hc i).1) hd h

/-! ### The basis of simple skeins -/

/-- **The simple skeins form a basis.**  The skein algebra of the surface has a basis, indexed
by the isotopy classes of smooth multicurves, whose vectors are exactly the simple skeins. -/
theorem exists_basis_range_eq :
    ∃ b : Module.Basis (SmoothMulticurveClass F) R (SkeinModule (thickenedOrientation o) R A),
      Set.range b = {x | IsSimpleDiagramSkein o R A x} ∧
        ∀ c, ∀ C ∈ c, b c = curveClass o R A C := by
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o R A
  refine ⟨b, ?_, hb⟩
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨C, hC⟩ := c.exists_mem
    exact ⟨C, SmoothMulticurveClass.isSmoothMulticurve_of_mem hC, (hb c C hC).symm⟩
  · rintro ⟨C, hC, rfl⟩
    exact ⟨SmoothMulticurveClass.mk C hC, hb _ C ⟨hC, rfl⟩⟩

/-- The simple skeins span the skein algebra. -/
theorem span_isSimpleDiagramSkein :
    Submodule.span R {x | IsSimpleDiagramSkein o R A x} = ⊤ := by
  obtain ⟨b, hb, -⟩ := exists_basis_range_eq o R A
  rw [← hb]
  exact b.span_eq

/-- The simple skeins are linearly independent. -/
theorem linearIndepOn_isSimpleDiagramSkein :
    LinearIndepOn R id {x | IsSimpleDiagramSkein o R A x} := by
  obtain ⟨b, hb, -⟩ := exists_basis_range_eq o R A
  rw [← hb]
  exact b.linearIndependent.linearIndepOn_id

/-- Over a nontrivial ring, zero is not a simple skein. -/
theorem not_isSimpleDiagramSkein_zero [Nontrivial R] : ¬ IsSimpleDiagramSkein o R A 0 := by
  obtain ⟨b, hb, -⟩ := exists_basis_range_eq o R A
  intro h
  obtain ⟨c, hc⟩ : (0 : SkeinModule (thickenedOrientation o) R A) ∈ Set.range b := hb ▸ h
  exact b.ne_zero c hc

/-- Over a nontrivial ring, two smooth multicurves have the same simple skein only if they are
smoothly isotopic. -/
theorem smoothIsotopic_of_curveClass_eq [Nontrivial R] {C D : Set F} (hC : IsSmoothMulticurve C)
    (hD : IsSmoothMulticurve D) (h : curveClass o R A C = curveClass o R A D) :
    SmoothIsotopic C D := by
  obtain ⟨b, -, hb⟩ := exists_basis_range_eq o R A
  have e : b (SmoothMulticurveClass.mk C hC) = b (SmoothMulticurveClass.mk D hD) := by
    rw [hb _ C ⟨hC, rfl⟩, hb _ D ⟨hD, rfl⟩, h]
  exact (SmoothMulticurveClass.mk_eq_mk_iff hC hD).1 (b.injective e)

/-- Over a nontrivial ring, a scalar multiple `r • 1` of the unit is a simple skein only for
`r = 1`. -/
theorem isSimpleDiagramSkein_smul_one_iff [Nontrivial R] (r : R) :
    IsSimpleDiagramSkein o R A (r • (1 : SkeinModule (thickenedOrientation o) R A)) ↔ r = 1 := by
  constructor
  · intro h
    obtain ⟨b, hb, hbc⟩ := exists_basis_range_eq o R A
    obtain ⟨c, hc⟩ : r • (1 : SkeinModule (thickenedOrientation o) R A) ∈ Set.range b := hb ▸ h
    have h1 : b (SmoothMulticurveClass.mk ∅ isSmoothMulticurve_empty) = 1 := by
      rw [hbc _ ∅ ⟨isSmoothMulticurve_empty, rfl⟩, curveClass_empty]
    rw [← h1] at hc
    have e := congrArg (fun y => b.repr y c) hc
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul] at e
    by_cases hcc : SmoothMulticurveClass.mk ∅ isSmoothMulticurve_empty = c
    · rw [hcc, Finsupp.single_eq_same, mul_one] at e
      exact e.symm
    · rw [Finsupp.single_eq_of_ne (Ne.symm hcc), mul_zero] at e
      exact absurd e.symm zero_ne_one
  · rintro rfl
    rw [one_smul]
    exact isSimpleDiagramSkein_one o R A

/-- Over a nontrivial ring, the sum of two different simple skeins is not a simple skein. -/
theorem not_isSimpleDiagramSkein_add [Nontrivial R] {x y : SkeinModule (thickenedOrientation o) R A}
    (hx : IsSimpleDiagramSkein o R A x) (hy : IsSimpleDiagramSkein o R A y) (hxy : x ≠ y) :
    ¬ IsSimpleDiagramSkein o R A (x + y) := by
  obtain ⟨b, hb, -⟩ := exists_basis_range_eq o R A
  intro h
  obtain ⟨c, rfl⟩ : x ∈ Set.range b := hb ▸ hx
  obtain ⟨c', rfl⟩ : y ∈ Set.range b := hb ▸ hy
  obtain ⟨c'', hc''⟩ : b c + b c' ∈ Set.range b := hb ▸ h
  have hcc : c ≠ c' := fun e => hxy (e ▸ rfl)
  have e1 := congrArg (fun z => b.repr z c) hc''
  have e2 := congrArg (fun z => b.repr z c') hc''
  simp only [map_add, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hcc, Finsupp.single_eq_of_ne hcc.symm, add_zero, zero_add] at e1 e2
  by_cases h1 : c'' = c
  · rw [h1, Finsupp.single_eq_of_ne hcc.symm] at e2
    exact zero_ne_one e2
  · rw [Finsupp.single_eq_of_ne (Ne.symm h1)] at e1
    exact zero_ne_one e1

/-! ### Monomials -/

/-- The monomials in the classes of the curves of a primitive diagram are simple skeins: the
product of the powers is the class of parallel copies of the curves. -/
theorem isSimpleDiagramSkein_monomial (w : ThreadedDiagram F) :
    IsSimpleDiagramSkein o R A (w.monomial o R A) := by
  obtain ⟨b, -, -, hmc, hcl⟩ := ThreadedDiagram.exists_pushoff_monomial o R A w
  exact ⟨_, hmc, hcl⟩

/-- Every simple skein is a monomial in the classes of the curves of a primitive diagram, with
positive exponents. -/
theorem exists_monomial_of_isSimpleDiagramSkein {x : SkeinModule (thickenedOrientation o) R A}
    (hx : IsSimpleDiagramSkein o R A x) :
    ∃ w : ThreadedDiagram F, (∀ i, 1 ≤ w.colour i) ∧ w.monomial o R A = x := by
  obtain ⟨C, hC, rfl⟩ := hx
  exact ThreadedDiagram.exists_monomial_eq_curveClass o R A hC

/-! ### A curve that bounds a disc -/

/-- The class of the circle of a coordinate square, a curve that bounds a disc, is a simple
skein only if `A² + A⁻² = -1`, over a nontrivial ring: it is `-(A² + A⁻²)` times the unit. -/
theorem isSimpleDiagramSkein_curveClass_chartCircle_iff [Nontrivial R]
    {ψ : EuclideanSpace ℝ (Fin 2) → F} (hψ : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) (𝓡∂ 2) ψ x))
    (hinj : Set.InjOn ψ {x | ∀ k, |x k| ≤ 3}) :
    IsSimpleDiagramSkein o R A (curveClass o R A (Set.range (chartCircle ψ hψ.continuous))) ↔
      (A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R) = -1 := by
  rw [curveClass_range_chartCircle o R A hψ hbij hinj, ← neg_smul,
    isSimpleDiagramSkein_smul_one_iff, neg_eq_iff_eq_neg]

end General

section Disc

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The circle of a coordinate square in the interior of the surface is a smooth simple closed
curve, and it is homotopic to `0`. -/
theorem isSmoothSimpleClosedCurve_range_chartCircle {ψ : EuclideanSpace ℝ (Fin 2) → F}
    (hψ : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) (𝓡∂ 2) ψ x))
    (hinj : Set.InjOn ψ {x | ∀ k, |x k| ≤ 3}) (hint : ∀ x, (𝓡∂ 2).IsInteriorPoint (ψ x)) :
    IsSmoothSimpleClosedCurve (Set.range (chartCircle ψ hψ.continuous)) ∧
      (chartCircle ψ hψ.continuous).Nullhomotopic := by
  refine ⟨isSmoothSimpleClosedCurve_iff_isSmoothLoop.2 ⟨?_, ?_⟩,
    nullhomotopic_chartCircle ψ hψ.continuous⟩
  · have h := isSmoothLoop_range_of_periodic (contMDiff_chartCircle_exp hψ)
      (fun t => by simp only [Circle.exp_add, Circle.exp_two_pi, mul_one])
      (mfderiv_chartCircle_exp_ne_zero hψ hbij) (fun s t hst => by
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (chartCircle_injective hψ.continuous hinj hst)
        exact ⟨k, by linarith⟩)
    have hr : Set.range (fun t : ℝ => chartCircle ψ hψ.continuous (Circle.exp t)) =
        Set.range (chartCircle ψ hψ.continuous) :=
      Circle.exp_surjective.range_comp _
    rwa [hr] at h
  · rintro x ⟨z, rfl⟩
    exact hint _

end Disc

section HalfPlane

attribute [local instance] PuncturedPlane.t2Space_halfSpace

open HalfPlaneBand

/-- The differential of the chart `(u, v) ↦ (exp u, v)` of the half-plane is bijective. -/
theorem bijective_mfderiv_halfPlaneChart (x : EuclideanSpace ℝ (Fin 2)) :
    Function.Bijective (mfderiv (𝓡 2) (𝓡∂ 2) halfPlaneChart x) := by
  rw [mfderiv_halfPlaneChart]
  have hdet := det_planeMap_exp x
  exact (LinearMap.equivOfDetNeZero _ (hdet ▸ (Real.exp_pos _).ne')).bijective

/-- The chart `(u, v) ↦ (exp u, v)` of the half-plane takes its values in the interior. -/
theorem isInteriorPoint_halfPlaneChart (x : EuclideanSpace ℝ (Fin 2)) :
    (𝓡∂ 2).IsInteriorPoint (halfPlaneChart x) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, isBoundaryPoint_halfSpace_iff,
    HalfPlaneBand.halfPlaneChart, pt_val_zero, max_eq_left (Real.exp_pos _).le]
  exact (Real.exp_pos _).ne'

/-- The circle of the coordinate square `(u, v) ↦ (exp u, v)` of the closed half-plane is a
smooth simple closed curve, and it is homotopic to `0`. -/
theorem isSmoothSimpleClosedCurve_halfPlane_circle :
    IsSmoothSimpleClosedCurve
        (Set.range (chartCircle halfPlaneChart contMDiff_halfPlaneChart.continuous)) ∧
      (chartCircle halfPlaneChart contMDiff_halfPlaneChart.continuous).Nullhomotopic :=
  isSmoothSimpleClosedCurve_range_chartCircle contMDiff_halfPlaneChart
    bijective_mfderiv_halfPlaneChart injective_halfPlaneChart.injOn isInteriorPoint_halfPlaneChart

/-- In the closed half-plane, at `A = 1` over the rational numbers, the class of the circle of
the coordinate square `(u, v) ↦ (exp u, v)`, which is `-2`, is not a simple skein, for any
orientation: the circle is homotopic to `0`. -/
theorem not_isSimpleDiagramSkein_halfPlane_circle
    (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)) :
    ¬ IsSimpleDiagramSkein o ℚ 1 (curveClass o ℚ 1
      (Set.range (chartCircle halfPlaneChart contMDiff_halfPlaneChart.continuous))) := by
  rw [isSimpleDiagramSkein_curveClass_chartCircle_iff o ℚ 1 contMDiff_halfPlaneChart
    bijective_mfderiv_halfPlaneChart injective_halfPlaneChart.injOn]
  norm_num

end HalfPlane

section Punctures

/-- On the half-plane without a point, the class of the circle about the puncture is a simple
skein, for every orientation, over every ring and at every unit. -/
theorem isSimpleDiagramSkein_core (o : Manifold.Orientation (𝓡∂ 2) PuncturedPlane.surface)
    (R : Type*) [CommRing R] (A : Rˣ) :
    IsSimpleDiagramSkein o R A (curveClass o R A (Subtype.val ⁻¹' Circle.circle 0)) :=
  isSimpleDiagramSkein_curveClass o R A isSmoothMulticurve_core

/-- On the half-plane without a point, the class of the two parallel circles of radii `1` and
`1 / 2` about the puncture is a simple skein: the components of a simple diagram may be
parallel. -/
theorem isSimpleDiagramSkein_core_union_halfCircle
    (o : Manifold.Orientation (𝓡∂ 2) PuncturedPlane.surface) (R : Type*) [CommRing R] (A : Rˣ) :
    IsSimpleDiagramSkein o R A (curveClass o R A ((Subtype.val ⁻¹' Circle.circle 0) ∪
      {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4})) :=
  isSimpleDiagramSkein_curveClass o R A isSmoothMulticurve_core_union_halfCircle

/-- Over a nontrivial ring, the simple skein of the circle about the puncture is not the
unit. -/
theorem curveClass_core_ne_one (o : Manifold.Orientation (𝓡∂ 2) PuncturedPlane.surface)
    (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ) :
    curveClass o R A (Subtype.val ⁻¹' Circle.circle 0 : Set PuncturedPlane.surface) ≠ 1 := by
  intro h
  rw [← curveClass_empty o R A] at h
  have h2 := smoothIsotopic_empty_right_iff.1
    (smoothIsotopic_of_curveClass_eq o R A isSmoothMulticurve_core isSmoothMulticurve_empty h)
  rw [← PuncturedPlane.range_loop] at h2
  exact (Set.range_nonempty _).ne_empty h2

/-- The half-plane without a point has an orientation, and for it a simple skein other than
the unit, at `A = 1` over the rational numbers. -/
theorem exists_isSimpleDiagramSkein_ne_one :
    ∃ (o : Manifold.Orientation (𝓡∂ 2) PuncturedPlane.surface)
      (x : SkeinModule (thickenedOrientation o) ℚ 1), IsSimpleDiagramSkein o ℚ 1 x ∧ x ≠ 1 :=
  ⟨HalfPlaneBand.halfPlaneOrientation.restrictOpens PuncturedPlane.surface, _,
    isSimpleDiagramSkein_core _ ℚ 1, curveClass_core_ne_one _ ℚ 1⟩

/-- On the half-plane without two points, the class of the two circles about the punctures
together is a simple skein. -/
theorem isSimpleDiagramSkein_cores (o : Manifold.Orientation (𝓡∂ 2) TwoPunctures.surface)
    (R : Type*) [CommRing R] (A : Rˣ) :
    IsSimpleDiagramSkein o R A
      (curveClass o R A (Subtype.val ⁻¹' (Circle.circle 0 ∪ Circle.circle 3))) :=
  isSimpleDiagramSkein_curveClass o R A TwoPunctures.isSmoothMulticurve_cores

/-- On the half-plane without two points, over a nontrivial ring, the sum of the simple skeins
of the circles about the two punctures is not a simple skein. -/
theorem not_isSimpleDiagramSkein_add_cores (o : Manifold.Orientation (𝓡∂ 2) TwoPunctures.surface)
    (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ) :
    ¬ IsSimpleDiagramSkein o R A (curveClass o R A (Subtype.val ⁻¹' Circle.circle 0) +
      curveClass o R A (Subtype.val ⁻¹' Circle.circle 3)) := by
  have h0 := TwoPunctures.isSmoothSimpleClosedCurve_core_zero.isSmoothMulticurve
    TwoPunctures.not_boundsSmoothDisk_core_zero
  have h3 := TwoPunctures.isSmoothSimpleClosedCurve_core_three.isSmoothMulticurve
    TwoPunctures.not_boundsSmoothDisk_core_three
  exact not_isSimpleDiagramSkein_add o R A (isSimpleDiagramSkein_curveClass o R A h0)
    (isSimpleDiagramSkein_curveClass o R A h3) fun h =>
      TwoPunctures.not_smoothIsotopic_cores (smoothIsotopic_of_curveClass_eq o R A h0 h3 h)

end Punctures

end Skein.SimpleDiagramSkeinSanity
