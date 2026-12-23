/-
Tests for the stacking product on the skein module of a thickened surface at `A = -1`.
-/
import Canon.Skein.StackingProductNegOne
import Canon.Skein.Algebra.Sanity
import Canon.Lemmas.Skein.AlgebraCharacters
import Canon.Lemmas.Skein.BilinearOfLinks
import Canon.Lemmas.Skein.StackingProductNegOne
import Canon.Lemmas.Skein.TorusThreaded

/-!
# Tests for `Skein.SkeinAlgebra.stackingProductNegOne`

* Links: the product of the classes of `γ` and `δ` is the class of `γ` on top of `δ`, so that a
  bilinear map with these values exists; this is the class of a framed link whose underlying set
  is a copy of `γ` at positive heights together with a copy of `δ` at negative heights, every
  point of the first higher than every point of the second; it is the class of the stack of `γ`
  above `δ` of the skein algebra;
  with the line replaced by the interval `(0, 1)`, it is the class of a link made of a copy of
  `γ` in the upper half `F × (1/2, 1)` and a copy of `δ` in the lower half `F × (0, 1/2)`; when
  `γ` already lies above `δ` it is the class of their union.  The stacking product is the only
  bilinear map with these values on links.
* Algebra: it is the product `Skein.SkeinAlgebra.mul` at `A = -1` over the complex numbers and
  the multiplication of the skein algebra; the class of the empty link is a unit on both sides;
  the product is associative; links over disjoint parts of the surface commute.
* Values at `A = -1`.  A trivial loop of the thickened plane acts as the scalar `-2`.  On a
  Hausdorff surface the linear form with value `(-2) ^ k` on a link with `k` components is
  multiplicative, so the stacking product is not zero.  On the torus, the product of the two
  curves of slopes `(1, 0)` and `(0, 1)`, in either order, is minus the sum of the classes of
  the curves of slopes `(1, 1)` and `(1, -1)`: the relation `tr a · tr b = tr (ab) + tr (ab⁻¹)`
  of traces in `SL₂`, a knot standing for minus the trace.
-/

namespace Skein.StackingProductNegOneSanity

open scoped Manifold ContDiff
open Skein.AlgebraSanity

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F)

/-! ### The product of two links -/

/-- The stacking product at `A = -1` is the product `Skein.SkeinAlgebra.mul` of the skein algebra
of the surface, taken over the complex numbers at the parameter `-1`. -/
theorem stackingProductNegOne_eq [T2Space F] :
    SkeinAlgebra.stackingProductNegOne o = SkeinAlgebra.mul o ℂ (-1) :=
  SkeinAlgebra.stackingProductNegOne_eq_mul o

/-- **The values on links.**  The stacking product of the classes of two framed links `γ` and
`δ` is the class of the framed link built from the union of the copy of `γ` at positive heights
and of the copy of `δ` at negative heights: a bilinear map with these values exists. -/
theorem stackingProductNegOne_mk_mk_ofSet [T2Space F] (γ δ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    SkeinAlgebra.stackingProductNegOne o (SkeinModule.mk (thickenedOrientation o) ℂ (-1) γ)
        (SkeinModule.mk (thickenedOrientation o) ℂ (-1) δ) =
      SkeinModule.mk (thickenedOrientation o) ℂ (-1)
        (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ))
          ((fun p : F × ℝ => (p.1, Real.exp p.2)) '' (γ : Set (F × ℝ)) ∪
            (fun p : F × ℝ => (p.1, -Real.exp (-p.2))) '' (δ : Set (F × ℝ)))) := by
  rw [stackingProductNegOne_eq, FramedLink.ofSet_exp_union_neg_exp]
  exact SkeinAlgebra.mk_mul_mk o ℂ (-1) γ δ

/-- **The link on top is a link.**  The stacking product of the classes of two framed links `γ`
and `δ` is the class of a framed link whose underlying set is the union of the copy of `γ` at
positive heights and of the copy of `δ` at negative heights: this union is a framed link, and
the default value of the construction of a framed link from a set is not reached. -/
theorem exists_stackingProductNegOne_mk_mk_coe [T2Space F]
    (γ δ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) =
          (fun p : F × ℝ => (p.1, Real.exp p.2)) '' (γ : Set (F × ℝ)) ∪
            (fun p : F × ℝ => (p.1, -Real.exp (-p.2))) '' (δ : Set (F × ℝ)) ∧
        SkeinAlgebra.stackingProductNegOne o (SkeinModule.mk (thickenedOrientation o) ℂ (-1) γ)
            (SkeinModule.mk (thickenedOrientation o) ℂ (-1) δ) =
          SkeinModule.mk (thickenedOrientation o) ℂ (-1) L :=
  ⟨_, congrArg (fun L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) => (L : Set (F × ℝ)))
    (FramedLink.ofSet_exp_union_neg_exp γ δ), stackingProductNegOne_mk_mk_ofSet o γ δ⟩

/-- **Which link is on top.**  The stacking product of the classes of two framed links `γ` and
`δ` is the class of a framed link in which every point of the copy of `γ` is higher than every
point of the copy of `δ`: a point of the link at a positive height comes from `γ`, a point at a
negative height comes from `δ`, and the link has no point at height `0`. -/
theorem exists_stackingProductNegOne_mk_mk_mem_iff [T2Space F]
    (γ δ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (∀ (x : F) (t : ℝ), (x, t) ∈ (L : Set (F × ℝ)) ↔
          (0 < t ∧ (x, Real.log t) ∈ (γ : Set (F × ℝ))) ∨
            (t < 0 ∧ (x, -Real.log (-t)) ∈ (δ : Set (F × ℝ)))) ∧
        SkeinAlgebra.stackingProductNegOne o (SkeinModule.mk (thickenedOrientation o) ℂ (-1) γ)
            (SkeinModule.mk (thickenedOrientation o) ℂ (-1) δ) =
          SkeinModule.mk (thickenedOrientation o) ℂ (-1) L := by
  obtain ⟨L, hL, h⟩ := exists_stackingProductNegOne_mk_mk_coe o γ δ
  refine ⟨L, fun x t => ?_, h⟩
  rw [hL]
  constructor
  · rintro (⟨⟨y, s⟩, hy, e⟩ | ⟨⟨y, s⟩, hy, e⟩)
    · rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact Or.inl ⟨Real.exp_pos s, by rwa [Real.log_exp]⟩
    · rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine Or.inr ⟨neg_lt_zero.2 (Real.exp_pos _), ?_⟩
      rwa [neg_neg, Real.log_exp, neg_neg]
  · rintro (⟨ht, h⟩ | ⟨ht, h⟩)
    · exact Or.inl ⟨(x, Real.log t), h, by simp [Real.exp_log ht]⟩
    · refine Or.inr ⟨(x, -Real.log (-t)), h, ?_⟩
      show (x, -Real.exp (-(-Real.log (-t)))) = (x, t)
      rw [neg_neg, Real.exp_log (neg_pos.2 ht), neg_neg]

/-- **No choice is made.**  The stacking product is the only bilinear map on the skein module
whose value on the classes of two framed links `γ` and `δ` is the class of the framed link built
from the union of the copy of `γ` at positive heights and of the copy of `δ` at negative
heights. -/
theorem eq_stackingProductNegOne_of_forall [T2Space F]
    (μ : SkeinAlgebra o ℂ (-1) →ₗ[ℂ] SkeinAlgebra o ℂ (-1) →ₗ[ℂ] SkeinAlgebra o ℂ (-1))
    (h : ∀ γ δ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      μ (SkeinModule.mk (thickenedOrientation o) ℂ (-1) γ)
        (SkeinModule.mk (thickenedOrientation o) ℂ (-1) δ) =
      SkeinModule.mk (thickenedOrientation o) ℂ (-1)
        (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ))
          ((fun p : F × ℝ => (p.1, Real.exp p.2)) '' (γ : Set (F × ℝ)) ∪
            (fun p : F × ℝ => (p.1, -Real.exp (-p.2))) '' (δ : Set (F × ℝ))))) :
    μ = SkeinAlgebra.stackingProductNegOne o :=
  SkeinAlgebra.bilinear_ext o ℂ (-1) fun γ δ =>
    (h γ δ).trans (stackingProductNegOne_mk_mk_ofSet o γ δ).symm

/-- The stacking product of the classes of two framed links is the class of the first stacked
above the second. -/
theorem stackingProductNegOne_mk_mk [T2Space F] (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    SkeinAlgebra.stackingProductNegOne o (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L₁)
        (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L₂) =
      SkeinModule.mk (thickenedOrientation o) ℂ (-1) (L₁.stack L₂) := by
  rw [stackingProductNegOne_eq]
  exact SkeinAlgebra.mk_mul_mk o ℂ (-1) L₁ L₂

/-- The product as the source describes it, with the interval `(0, 1)` of heights: the stacking
product of the classes of `γ` and `δ` is the class of a framed link inside `F × (0, 1)` which
consists of a copy of `γ` in the upper half `F × (1/2, 1)` and a copy of `δ` in the lower half
`F × (0, 1/2)`, the copies being the images of the two links under increasing changes of
height. -/
theorem exists_stackingProductNegOne_mk_mk_eq_halves [T2Space F]
    (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ∃ (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (h₁ h₂ : ℝ → ℝ),
      SkeinAlgebra.stackingProductNegOne o (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L₁)
          (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L₂) =
        SkeinModule.mk (thickenedOrientation o) ℂ (-1) L ∧
      StrictMono h₁ ∧ StrictMono h₂ ∧ Set.range h₁ = Set.Ioo (1 / 2) 1 ∧
        Set.range h₂ = Set.Ioo 0 (1 / 2) ∧
      (L : Set (F × ℝ)) = Prod.map id h₁ '' (L₁ : Set (F × ℝ)) ∪
        Prod.map id h₂ '' (L₂ : Set (F × ℝ)) := by
  rw [stackingProductNegOne_eq]
  exact mul_mk_mk_interval o ℂ (-1) L₁ L₂

/-- The stacking product of the classes of two framed links of which the first lies above the
second, wherever both lie over the same point of the surface, is the class of their union. -/
theorem stackingProductNegOne_mk_mk_of_above [T2Space F]
    {L₁ L₂ U : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hd : ∀ p ∈ (L₁ : Set (F × ℝ)), ∀ q ∈ (L₂ : Set (F × ℝ)), p.1 = q.1 → q.2 < p.2)
    (hU : (U : Set (F × ℝ)) = (L₁ : Set (F × ℝ)) ∪ (L₂ : Set (F × ℝ))) :
    SkeinAlgebra.stackingProductNegOne o (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L₁)
        (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L₂) =
      SkeinModule.mk (thickenedOrientation o) ℂ (-1) U := by
  rw [stackingProductNegOne_eq]
  exact mul_mk_mk_of_above o ℂ (-1) hd hU

/-- The stacking product is the only bilinear map on the skein module whose value on the classes
of two framed links is the class of the first stacked above the second: the classes of the
framed links span the skein module. -/
theorem eq_stackingProductNegOne [T2Space F]
    (μ : SkeinAlgebra o ℂ (-1) →ₗ[ℂ] SkeinAlgebra o ℂ (-1) →ₗ[ℂ] SkeinAlgebra o ℂ (-1))
    (h : ∀ L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      μ (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L₁)
        (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L₂) =
      SkeinModule.mk (thickenedOrientation o) ℂ (-1) (L₁.stack L₂)) :
    μ = SkeinAlgebra.stackingProductNegOne o := by
  refine LinearMap.ext_on (SkeinModule.span_range_mk (thickenedOrientation o) ℂ (-1)) ?_
  rintro _ ⟨L₁, rfl⟩
  refine LinearMap.ext_on (SkeinModule.span_range_mk (thickenedOrientation o) ℂ (-1)) ?_
  rintro _ ⟨L₂, rfl⟩
  exact (h L₁ L₂).trans (stackingProductNegOne_mk_mk o L₁ L₂).symm

/-! ### The algebra structure -/

/-- The stacking product at `A = -1` is the product `Skein.SkeinAlgebra.mul` of the skein algebra
of the surface, taken over the complex numbers at the parameter `-1`, and the multiplication of
the ring structure of the skein algebra. -/
theorem stackingProductNegOne_eq_mul [T2Space F] (x y : SkeinAlgebra o ℂ (-1)) :
    SkeinAlgebra.stackingProductNegOne o = SkeinAlgebra.mul o ℂ (-1) ∧
      SkeinAlgebra.stackingProductNegOne o x y = x * y := by
  rw [stackingProductNegOne_eq]
  exact ⟨rfl, rfl⟩

/-- The class of the empty link is a unit for the stacking product, on both sides. -/
theorem stackingProductNegOne_mk_empty [T2Space F] (x : SkeinAlgebra o ℂ (-1)) :
    SkeinAlgebra.stackingProductNegOne o (SkeinModule.mk (thickenedOrientation o) ℂ (-1) ∅) x =
        x ∧
      SkeinAlgebra.stackingProductNegOne o x (SkeinModule.mk (thickenedOrientation o) ℂ (-1) ∅) =
        x := by
  rw [stackingProductNegOne_eq]
  exact ⟨one_mul x, mul_one x⟩

/-- The stacking product is associative. -/
theorem stackingProductNegOne_assoc [T2Space F] (x y z : SkeinAlgebra o ℂ (-1)) :
    SkeinAlgebra.stackingProductNegOne o (SkeinAlgebra.stackingProductNegOne o x y) z =
      SkeinAlgebra.stackingProductNegOne o x (SkeinAlgebra.stackingProductNegOne o y z) := by
  rw [stackingProductNegOne_eq]
  exact mul_assoc x y z

/-- The classes of two framed links lying over disjoint parts of the surface commute. -/
theorem stackingProductNegOne_comm_of_disjoint [T2Space F]
    {L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hd : Disjoint (Prod.fst '' (L₁ : Set (F × ℝ))) (Prod.fst '' (L₂ : Set (F × ℝ)))) :
    SkeinAlgebra.stackingProductNegOne o (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L₁)
        (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L₂) =
      SkeinAlgebra.stackingProductNegOne o (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L₂)
        (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L₁) := by
  rw [stackingProductNegOne_eq]
  exact mul_mk_mk_comm_of_disjoint o ℂ (-1) hd

/-! ### Values at `A = -1` -/

/-- On a Hausdorff surface, the linear form on the skein module at `A = -1` with value `(-2) ^ k`
on the class of a framed link with `k` components is multiplicative for the stacking product, and
its value on the class of the empty link is `1`.  It is the value of the trace functions at the
trivial representation, a knot standing for minus the trace. -/
theorem exists_linearMap_stackingProductNegOne [T2Space F] :
    ∃ ε : SkeinAlgebra o ℂ (-1) →ₗ[ℂ] ℂ,
      (∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        ε (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L) = (-2 : ℂ) ^ L.numComponentsB) ∧
      ε (SkeinModule.mk (thickenedOrientation o) ℂ (-1) ∅) = 1 ∧
      ∀ x y : SkeinAlgebra o ℂ (-1),
        ε (SkeinAlgebra.stackingProductNegOne o x y) = ε x * ε y := by
  have hA : (((-1 : ℂˣ) : ℂˣ) : ℂ) ^ 3 = -1 := by norm_num
  have hval : (((-1 : ℂˣ) : ℂˣ) : ℂ) + ((((-1 : ℂˣ))⁻¹ : ℂˣ) : ℂ) = -2 := by norm_num
  refine ⟨(SkeinAlgebra.componentAugmentation o ℂ (-1) hA).toLinearMap, fun L => ?_, ?_,
    fun x y => ?_⟩
  rotate_left 2
  · rw [stackingProductNegOne_eq]
    exact map_mul (SkeinAlgebra.componentAugmentation o ℂ (-1) hA) x y
  · exact (SkeinAlgebra.componentAugmentation_mk o ℂ (-1) hA L).trans (by rw [hval])
  · exact map_one (SkeinAlgebra.componentAugmentation o ℂ (-1) hA)

/-- On a Hausdorff surface the stacking product is not the zero map. -/
theorem stackingProductNegOne_ne_zero [T2Space F] : SkeinAlgebra.stackingProductNegOne o ≠ 0 := by
  obtain ⟨ε, -, hε, hmul⟩ := exists_linearMap_stackingProductNegOne o
  intro h
  have h1 := hmul (SkeinModule.mk (thickenedOrientation o) ℂ (-1) ∅)
    (SkeinModule.mk (thickenedOrientation o) ℂ (-1) ∅)
  rw [h, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, hε, mul_one] at h1
  exact zero_ne_one h1

end General

/-- A trivial loop acts as the scalar `-2`.  In the thickened plane `(ℝ × ℝ) × ℝ`, for any
orientation of the plane, some framed link has the round cylinder over the unit circle between
the heights `-1` and `1` as its underlying set, and the stacking product of its class with any
element `x` is `-2 x`. -/
theorem exists_stackingProductNegOne_mk_roundCylinder
    (o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :
    ∃ L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ),
      (L : Set ((ℝ × ℝ) × ℝ)) = {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 = 1} ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      ∀ x : SkeinAlgebra o ℂ (-1),
        SkeinAlgebra.stackingProductNegOne o
          (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L) x = (-2 : ℂ) • x := by
  obtain ⟨L, hL, h⟩ := exists_mul_mk_roundCylinder o ℂ (-1)
  rw [stackingProductNegOne_eq]
  refine ⟨L, hL, fun x => (h x).trans ?_⟩
  rw [← neg_smul]
  congr 1
  norm_num

/-- Two curves of the torus crossing once.  At `A = -1` the class of the curve of slope `(1, 0)`
times the class of the curve of slope `(0, 1)`, in either order, is minus the class of the curve
of slope `(1, 1)` minus the class of the curve of slope `(1, -1)`, where the class of a curve is
the class of the vertical annulus over it between the heights `-1` and `1`. -/
theorem stackingProductNegOne_curveClass_torus :
    SkeinAlgebra.stackingProductNegOne Surface.torusOrientation
        (curveClass Surface.torusOrientation ℂ (-1) (torusCurve 1 0))
        (curveClass Surface.torusOrientation ℂ (-1) (torusCurve 0 1)) =
      -curveClass Surface.torusOrientation ℂ (-1) (torusCurve 1 1) -
        curveClass Surface.torusOrientation ℂ (-1) (torusCurve 1 (-1)) ∧
    SkeinAlgebra.stackingProductNegOne Surface.torusOrientation
        (curveClass Surface.torusOrientation ℂ (-1) (torusCurve 0 1))
        (curveClass Surface.torusOrientation ℂ (-1) (torusCurve 1 0)) =
      -curveClass Surface.torusOrientation ℂ (-1) (torusCurve 1 1) -
        curveClass Surface.torusOrientation ℂ (-1) (torusCurve 1 (-1)) := by
  have e : ∀ u v : SkeinModule (thickenedOrientation Surface.torusOrientation) ℂ (-1),
      (((-1 : ℂˣ) : ℂˣ) : ℂ) • u + ((((-1 : ℂˣ))⁻¹ : ℂˣ) : ℂ) • v = -u - v := fun u v => by
    rw [show (((-1 : ℂˣ) : ℂˣ) : ℂ) = -1 by norm_num,
      show ((((-1 : ℂˣ))⁻¹ : ℂˣ) : ℂ) = -1 by norm_num, neg_one_smul, neg_one_smul,
      sub_eq_add_neg]
  have h1 := curveClass_torusCurve_mul_of_det_eq_one ℂ (-1)
    (p := 1) (q := 0) (r := 0) (s := 1) (by norm_num)
  have h2 := curveClass_torusCurve_mul_of_det_eq_one ℂ (-1)
    (p := 0) (q := 1) (r := -1) (s := 0) (by norm_num)
  have e1 : torusCurve (-1) 0 = torusCurve 1 0 := by
    have := torusCurve_neg_neg 1 0
    rwa [neg_zero] at this
  have e2 : torusCurve (-1) 1 = torusCurve 1 (-1) := by
    have := torusCurve_neg_neg 1 (-1)
    rwa [neg_neg] at this
  norm_num at h1 h2
  rw [e1, e2] at h2
  rw [SkeinAlgebra.stackingProductNegOne_apply, SkeinAlgebra.stackingProductNegOne_apply]
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · rw [sub_eq_add_neg]
  · abel

end Skein.StackingProductNegOneSanity
