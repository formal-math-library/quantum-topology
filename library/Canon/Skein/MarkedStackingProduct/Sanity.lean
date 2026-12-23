/-
Tests for the stacking product on the skein module of a marked surface.
-/
import Canon.Skein.MarkedStackingProduct
import Canon.Skein.MarkedSkein.Sanity
import Canon.Lemmas.Skein.MarkedOrder
import Canon.Lemmas.Skein.MarkedOrderSkein

/-!
# Tests for `Skein.MarkedSkeinModule.stackingProduct`

* The stacked set: the copy of the first set lies at the negative heights, the copy of the
  second at the positive heights; for two links it is the set of points of the stack
  `Skein.MarkedLink.stack`.
* Links: exactly one bilinear map has the defining values; the product of the classes of two
  links is the class of the second stacked on top of the first; in the words of the source, it
  is the class of a link which is the union of a copy of the first in `F × (0, 1/2)` and a copy
  of the second in `F × (1/2, 1)`.  The stacking product is the only bilinear map with these
  values on links.
* Algebra: the stacking product is the multiplication of the skein algebra; the class of the
  empty link is a unit on both sides; the product is associative; the multiples of the unit act
  as the scalars.
* Values.  When `A + A⁻¹ = 1` the linear functional with value `1` on every link is
  multiplicative.  When `A ^ 4 = -1` the stacking product is not zero.  In the half-plane with
  two marked points: the product of two semicircular bands is the class of two bands at the
  heights `-exp (-z₁)` and `exp z₂`, and the product with a trivial framed knot is the multiple
  by `-(A² + A⁻²)`.
* The order of the factors.  In the half-plane with three marked points, the products of the
  classes of two bands ending over the same marked point, taken in the two orders, are the
  classes of two links which are not isotopic.
* The product is not commutative.  The thickened half-plane is a marked manifold of dimension
  three, for which the skein module has no relations.  There the products of the classes of two
  bands ending over the same marked point, taken in the two orders, are different elements of
  the skein module, and the product of `L₁` and `L₂` is only the class of links in which `L₁`
  arrives over the common marked point below `L₂`.
-/

namespace Skein.MarkedStackingProductSanity

open scoped Manifold ContDiff
open Set HalfPlaneBand Skein.MarkedSkeinSanity

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {B : Set F} (o : Manifold.Orientation I F)
  (R : Type*) [CommRing R] (A : Rˣ)

/-! ### The stacked set -/

omit [TopologicalSpace F] in
/-- **Lower and upper half.**  In the stacked set every point of the copy of `S₂` is higher than
every point of the copy of `S₁`: a point at a negative height comes from `S₁`, a point at a
positive height comes from `S₂`, and there is no point at height `0`. -/
theorem mem_stacked_iff (S₁ S₂ : Set (F × ℝ)) (x : F) (t : ℝ) :
    (x, t) ∈ MarkedSkeinModule.stackingProduct.stacked S₁ S₂ ↔
      (t < 0 ∧ (x, -Real.log (-t)) ∈ S₁) ∨ (0 < t ∧ (x, Real.log t) ∈ S₂) := by
  constructor
  · rintro (⟨⟨y, s⟩, hy, e⟩ | ⟨⟨y, s⟩, hy, e⟩)
    · rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine Or.inl ⟨neg_lt_zero.2 (Real.exp_pos _), ?_⟩
      rwa [neg_neg, Real.log_exp, neg_neg]
    · rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact Or.inr ⟨Real.exp_pos s, by rwa [Real.log_exp]⟩
  · rintro (⟨ht, h⟩ | ⟨ht, h⟩)
    · refine Or.inl ⟨(x, -Real.log (-t)), h, ?_⟩
      show (x, -Real.exp (-(-Real.log (-t)))) = (x, t)
      rw [neg_neg, Real.exp_log (neg_pos.2 ht), neg_neg]
    · exact Or.inr ⟨(x, Real.log t), h, by simp [Real.exp_log ht]⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- For two links the stacked set is the set of points of their stack
`Skein.MarkedLink.stack`, the second link on top of the first. -/
theorem stacked_eq_stack (L₁ L₂ : MarkedLink I B) :
    MarkedSkeinModule.stackingProduct.stacked L₁.1 L₂.1 = (L₁.stack L₂).1 := by
  show _ = Prod.map id Height.up '' L₂.1 ∪ Prod.map id Height.down '' L₁.1
  rw [union_comm]
  rfl

/-! ### The product of two links -/

/-- Exactly one bilinear map has the values which define the stacking product: it sends the
classes of `L₁` and `L₂` to the class of every link whose set of points is the stacked set of
`L₁` and `L₂`. -/
theorem existsUnique_bilinear_mk_mk_eq :
    ∃! μ : MarkedSkeinModule o B R A →ₗ[R] MarkedSkeinModule o B R A →ₗ[R]
        MarkedSkeinModule o B R A,
      ∀ L₁ L₂ L : MarkedLink I B, L.1 = MarkedSkeinModule.stackingProduct.stacked L₁.1 L₂.1 →
        μ (MarkedSkeinModule.mk o R A L₁) (MarkedSkeinModule.mk o R A L₂) =
          MarkedSkeinModule.mk o R A L :=
  MarkedSkeinModule.existsUnique_bilinear_stacked o B R A

/-- **The values on links.**  The stacking product of the classes of two links `L₁` and `L₂` is
the class of every link whose points are those of a copy of `L₁` in the lower half and of a copy
of `L₂` in the upper half. -/
theorem stackingProduct_mk_mk_of_eq (L₁ L₂ L : MarkedLink I B)
    (hL : L.1 = MarkedSkeinModule.stackingProduct.stacked L₁.1 L₂.1) :
    MarkedSkeinModule.stackingProduct o B R A (MarkedSkeinModule.mk o R A L₁)
        (MarkedSkeinModule.mk o R A L₂) = MarkedSkeinModule.mk o R A L :=
  (MarkedSkeinModule.existsUnique_bilinear_stacked o B R A).exists.choose_spec L₁ L₂ L hL

/-- The stacking product of the classes of two links is the class of the second stacked on top
of the first. -/
theorem stackingProduct_mk_mk (L₁ L₂ : MarkedLink I B) :
    MarkedSkeinModule.stackingProduct o B R A (MarkedSkeinModule.mk o R A L₁)
        (MarkedSkeinModule.mk o R A L₂) = MarkedSkeinModule.mk o R A (L₁.stack L₂) :=
  stackingProduct_mk_mk_of_eq o R A L₁ L₂ _ (stacked_eq_stack L₁ L₂).symm

/-- The product as the source describes it: the stacking product of the classes of `L₁` and
`L₂` is the class of a link which is the union of a copy of `L₁` in `F × (0, 1/2)` and a copy of
`L₂` in `F × (1/2, 1)`, each copy being the image of the link under an increasing change of
heights. -/
theorem exists_stackingProduct_mk_mk_eq_halves (L₁ L₂ : MarkedLink I B) :
    ∃ (L : MarkedLink I B) (k₁ k₂ : ℝ → ℝ),
      MarkedSkeinModule.stackingProduct o B R A (MarkedSkeinModule.mk o R A L₁)
        (MarkedSkeinModule.mk o R A L₂) = MarkedSkeinModule.mk o R A L ∧
      L.1 = Prod.map id k₁ '' L₁.1 ∪ Prod.map id k₂ '' L₂.1 ∧ StrictMono k₁ ∧ StrictMono k₂ ∧
      (∀ t, k₁ t ∈ Ioo (0 : ℝ) (1 / 2)) ∧ ∀ t, k₂ t ∈ Ioo (1 / 2 : ℝ) 1 := by
  obtain ⟨L, k₁, k₂, hiso, hL, h₁, h₂, h₁', h₂'⟩ := MarkedLink.exists_isotopic_stack_halves L₁ L₂
  exact ⟨L, k₁, k₂, (stackingProduct_mk_mk o R A L₁ L₂).trans (mk_eq_mk_of_isotopic o R A hiso),
    hL, h₁, h₂, h₁', h₂'⟩

/-- The stacking product is the only bilinear map on the skein module whose value on the classes
of two links is the class of the second stacked on top of the first: the classes of the links
span the skein module. -/
theorem eq_stackingProduct
    (μ : MarkedSkeinModule o B R A →ₗ[R] MarkedSkeinModule o B R A →ₗ[R]
      MarkedSkeinModule o B R A)
    (h : ∀ L₁ L₂ : MarkedLink I B, μ (MarkedSkeinModule.mk o R A L₁)
      (MarkedSkeinModule.mk o R A L₂) = MarkedSkeinModule.mk o R A (L₁.stack L₂)) :
    μ = MarkedSkeinModule.stackingProduct o B R A := by
  refine LinearMap.ext_on (span_range_mk o R A) ?_
  rintro _ ⟨L₁, rfl⟩
  refine LinearMap.ext_on (span_range_mk o R A) ?_
  rintro _ ⟨L₂, rfl⟩
  exact (h L₁ L₂).trans (stackingProduct_mk_mk o R A L₁ L₂).symm

/-! ### The algebra structure -/

/-- The stacking product is the multiplication of the skein algebra of the marked surface. -/
theorem stackingProduct_apply (x y : MarkedSkeinModule o B R A) :
    MarkedSkeinModule.stackingProduct o B R A x y = x * y := by
  have h : LinearMap.mk₂ R (fun x y : MarkedSkeinModule o B R A => x * y)
      (fun x x' y => add_mul x x' y) (fun r x y => smul_mul_assoc r x y)
      (fun x y y' => mul_add x y y') (fun r x y => mul_smul_comm r x y) =
      MarkedSkeinModule.stackingProduct o B R A :=
    eq_stackingProduct o R A _ fun L₁ L₂ => mk_mul_mk o R A L₁ L₂
  rw [← h]
  rfl

/-- The class of the empty link is a unit for the stacking product, on both sides. -/
theorem stackingProduct_mk_empty (x : MarkedSkeinModule o B R A) :
    MarkedSkeinModule.stackingProduct o B R A
        (MarkedSkeinModule.mk o R A (MarkedLink.empty I B)) x = x ∧
      MarkedSkeinModule.stackingProduct o B R A x
        (MarkedSkeinModule.mk o R A (MarkedLink.empty I B)) = x := by
  rw [stackingProduct_apply, stackingProduct_apply]
  exact ⟨one_mul x, mul_one x⟩

/-- The stacking product is associative. -/
theorem stackingProduct_assoc (x y z : MarkedSkeinModule o B R A) :
    MarkedSkeinModule.stackingProduct o B R A (MarkedSkeinModule.stackingProduct o B R A x y) z =
      MarkedSkeinModule.stackingProduct o B R A x
        (MarkedSkeinModule.stackingProduct o B R A y z) := by
  simp only [stackingProduct_apply]
  exact mul_assoc x y z

/-- The multiples of the class of the empty link act as the scalars, on both sides. -/
theorem stackingProduct_smul_mk_empty (r : R) (x : MarkedSkeinModule o B R A) :
    MarkedSkeinModule.stackingProduct o B R A
        (r • MarkedSkeinModule.mk o R A (MarkedLink.empty I B)) x = r • x ∧
      MarkedSkeinModule.stackingProduct o B R A x
        (r • MarkedSkeinModule.mk o R A (MarkedLink.empty I B)) = r • x := by
  constructor
  · rw [map_smul, LinearMap.smul_apply, (stackingProduct_mk_empty o R A x).1]
  · rw [map_smul, (stackingProduct_mk_empty o R A x).2]

/-! ### Values -/

/-- When `A + A⁻¹ = 1` the linear functional on the skein module with value `1` on the class of
every link is multiplicative for the stacking product. -/
theorem exists_augmentation_stackingProduct (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    ∃ ε : MarkedSkeinModule o B R A →ₗ[R] R,
      (∀ L : MarkedLink I B, ε (MarkedSkeinModule.mk o R A L) = 1) ∧
      ∀ x y : MarkedSkeinModule o B R A,
        ε (MarkedSkeinModule.stackingProduct o B R A x y) = ε x * ε y := by
  obtain ⟨ε, hε⟩ := exists_augmentation o R A (B := B) hA
  refine ⟨ε, hε, fun x y => ?_⟩
  have key : (MarkedSkeinModule.stackingProduct o B R A).compr₂ ε =
      (LinearMap.mul R R).compl₁₂ ε ε := by
    refine LinearMap.ext_on (span_range_mk o R A) ?_
    rintro _ ⟨L₁, rfl⟩
    refine LinearMap.ext_on (span_range_mk o R A) ?_
    rintro _ ⟨L₂, rfl⟩
    rw [LinearMap.compr₂_apply, stackingProduct_mk_mk, hε, LinearMap.compl₁₂_apply, hε, hε,
      LinearMap.mul_apply', mul_one]
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) y

/-- When `A ^ 4 = -1` and the ground ring is not trivial, the stacking product is not the zero
map: the product of the class of the empty link with itself is not zero. -/
theorem stackingProduct_ne_zero [Nontrivial R] (hA : (A : R) ^ 4 = -1) :
    MarkedSkeinModule.stackingProduct o B R A ≠ 0 := by
  obtain ⟨ε, hε, -⟩ := exists_emptyCoefficient o R A (B := B) hA
  intro h
  have h1 : MarkedSkeinModule.stackingProduct o B R A
      (MarkedSkeinModule.mk o R A (MarkedLink.empty I B))
      (MarkedSkeinModule.mk o R A (MarkedLink.empty I B)) =
      (1 : MarkedSkeinModule o B R A) := (stackingProduct_mk_empty o R A _).1
  rw [h, LinearMap.zero_apply, LinearMap.zero_apply] at h1
  rw [← h1, map_zero] at hε
  exact zero_ne_one hε

end General

/-! ### The half-plane with two marked points -/

/-- The stacking product of the classes of the semicircular bands at heights `z₁` and `z₂` is
the class of a link which consists of the semicircular bands at heights `-exp (-z₁)` and
`exp z₂`: the second factor lies on top of the first. -/
theorem exists_stackingProduct_mk_arcLink (R : Type*) [CommRing R] (A : Rˣ) (z₁ z₂ : ℝ) :
    ∃ L : MarkedLink (𝓡∂ 2) markedPair,
      MarkedSkeinModule.stackingProduct halfPlaneOrientation markedPair R A
        (MarkedSkeinModule.mk halfPlaneOrientation R A (arcLink z₁))
        (MarkedSkeinModule.mk halfPlaneOrientation R A (arcLink z₂)) =
          MarkedSkeinModule.mk halfPlaneOrientation R A L ∧
      L.1 = arc (-Real.exp (-z₁)) ∪ arc (Real.exp z₂) :=
  ⟨_, (stackingProduct_apply _ R A _ _).trans (mk_arcLink_mul_mk_arcLink R A z₁ z₂).1,
    (mk_arcLink_mul_mk_arcLink R A z₁ z₂).2⟩

/-- The stacking product with the class of a trivial framed knot is the multiplication by
`-(A² + A⁻²)`. -/
theorem stackingProduct_mk_loopLink (R : Type*) [CommRing R] (A : Rˣ)
    (x : MarkedSkeinModule halfPlaneOrientation markedPair R A) :
    MarkedSkeinModule.stackingProduct halfPlaneOrientation markedPair R A
        (MarkedSkeinModule.mk halfPlaneOrientation R A loopLink) x =
      -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • x := by
  rw [mk_loopLink, map_smul, LinearMap.smul_apply, stackingProduct_apply, one_mul]

/-! ### The order of the factors -/

/-- In the half-plane with three marked points, for the semicircular bands `L₁` and `L₂` of
scales `1` and `3/2`, which end over the same marked point: the stacking products of their
classes in the two orders are the classes of the two stacks `L₁.stack L₂` and `L₂.stack L₁`,
and these two links are not isotopic.  In the first the band `L₂` arrives at the common marked
point above the band `L₁`, in the second below. -/
theorem stackingProduct_mk_mk_arcBand (R : Type*) [CommRing R] (A : Rˣ) {z₁ z₂ : ℝ}
    (L₁ L₂ : MarkedLink (𝓡∂ 2) markedThree) (h₁ : L₁.1 = (arcBand 1 fun _ => z₁) '' bandRect)
    (h₂ : L₂.1 = (arcBand (3 / 2) fun _ => z₂) '' bandRect) :
    MarkedSkeinModule.stackingProduct halfPlaneOrientation markedThree R A
        (MarkedSkeinModule.mk halfPlaneOrientation R A L₁)
        (MarkedSkeinModule.mk halfPlaneOrientation R A L₂) =
          MarkedSkeinModule.mk halfPlaneOrientation R A (L₁.stack L₂) ∧
      MarkedSkeinModule.stackingProduct halfPlaneOrientation markedThree R A
        (MarkedSkeinModule.mk halfPlaneOrientation R A L₂)
        (MarkedSkeinModule.mk halfPlaneOrientation R A L₁) =
          MarkedSkeinModule.mk halfPlaneOrientation R A (L₂.stack L₁) ∧
      ¬(L₁.stack L₂).IsotopicB (L₂.stack L₁) :=
  ⟨stackingProduct_mk_mk _ R A L₁ L₂, stackingProduct_mk_mk _ R A L₂ L₁, fun h =>
    MarkedLinkClass.mk_mul_mk_ne_of_arcBand L₁ L₂ h₁ h₂ (Quot.sound h)⟩

/-! ### The product is not commutative -/

/-- **The product is not commutative.**  The thickened half-plane, with the three marked points
`((0, -3/4), 0)`, `((0, -3/2), 0)` and `((0, 1), 0)` on its boundary, is a marked manifold of
dimension three: its skein module has no relations, and two links have the same class in it only
if they are isotopic.  The bands `L₁` and `L₂` of scales `1` and `3/2` are links of it which end
over the same marked point, and over a nontrivial ring their stacking products in the two orders
are different elements of the skein module. -/
theorem exists_stackingProduct_mk_mk_ne (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ)
    (o : Manifold.Orientation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :
    ∃ L₁ L₂ : MarkedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) thickMarkedThree,
      L₁.1 = thickBand 1 0 '' bandRect ∧ L₂.1 = thickBand (3 / 2) 0 '' bandRect ∧
      MarkedSkeinModule.stackingProduct o thickMarkedThree R A (MarkedSkeinModule.mk o R A L₁)
          (MarkedSkeinModule.mk o R A L₂) ≠
        MarkedSkeinModule.stackingProduct o thickMarkedThree R A (MarkedSkeinModule.mk o R A L₂)
          (MarkedSkeinModule.mk o R A L₁) := by
  obtain ⟨L₁, h₁⟩ : ∃ L : MarkedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) thickMarkedThree,
      L.1 = thickBand 1 0 '' bandRect :=
    ⟨⟨_, isMarkedLink_thickBand one_pos 0
      fun _ ht => existsUnique_arcBand_one_end_markedThree _ ht⟩, rfl⟩
  obtain ⟨L₂, h₂⟩ : ∃ L : MarkedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) thickMarkedThree,
      L.1 = thickBand (3 / 2) 0 '' bandRect :=
    ⟨⟨_, isMarkedLink_thickBand (by norm_num) 0
      fun _ ht => existsUnique_arcBand_three_halves_end_markedThree _ ht⟩, rfl⟩
  refine ⟨L₁, L₂, h₁, h₂, ?_⟩
  rw [stackingProduct_mk_mk, stackingProduct_mk_mk]
  exact MarkedSkeinModule.mk_stack_ne_of_thickBand o R A L₁ L₂ h₁ h₂

/-- **Which factor lies below, read in the skein module.**  In the thickened half-plane with its
three marked points, let `L₁` and `L₂` be the bands of scales `1` and `3/2`, at any heights;
`L₁` joins `((0, -3/4), 0)` to `((0, 1), 0)` and `L₂` joins `((0, -3/2), 0)` to `((0, 1), 0)`.
Over a nontrivial ring, whenever the stacking product of the classes of `L₁` and `L₂` is the
class of a link `L`, the piece of `L` from `((0, -3/4), 0)` arrives over `((0, 1), 0)` below the
piece from `((0, -3/2), 0)`: the first factor is the lower one.  The product in the other order
is not the class of such a link. -/
theorem arrivesBelowAt_of_stackingProduct_mk_mk_eq (R : Type*) [CommRing R] [Nontrivial R]
    (A : Rˣ) (o : Manifold.Orientation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))
    {z₁ z₂ : ℝ} (L₁ L₂ L : MarkedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) thickMarkedThree)
    (h₁ : L₁.1 = thickBand 1 z₁ '' bandRect) (h₂ : L₂.1 = thickBand (3 / 2) z₂ '' bandRect) :
    (MarkedSkeinModule.stackingProduct o thickMarkedThree R A (MarkedSkeinModule.mk o R A L₁)
        (MarkedSkeinModule.mk o R A L₂) = MarkedSkeinModule.mk o R A L →
      ArrivesBelowAt ((pt 0 1, (0 : ℝ)) : EuclideanHalfSpace 2 × ℝ) (pt 0 (-(3 / 4)), 0)
        (pt 0 (-(3 / 2)), 0) L.1) ∧
    (MarkedSkeinModule.stackingProduct o thickMarkedThree R A (MarkedSkeinModule.mk o R A L₂)
        (MarkedSkeinModule.mk o R A L₁) = MarkedSkeinModule.mk o R A L →
      ¬ArrivesBelowAt ((pt 0 1, (0 : ℝ)) : EuclideanHalfSpace 2 × ℝ) (pt 0 (-(3 / 4)), 0)
        (pt 0 (-(3 / 2)), 0) L.1) := by
  have hfree := fun L' : MarkedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) thickMarkedThree =>
    (MarkedSkeinModule.mk_eq_mk_iff_of_finrank_ne finrank_thick_ne_two o R A (L := L')
      (L' := L)).1
  constructor
  · intro h
    rw [stackingProduct_mk_mk] at h
    exact (MarkedLinkClass.arrivesBelowAt_thick_iff_of_mk_eq (hfree _ h)).1
      (arrivesBelowAt_stack_of_thickBand L₁ L₂ h₁ h₂).1
  · intro h hL
    rw [stackingProduct_mk_mk] at h
    exact (arrivesBelowAt_stack_of_thickBand L₁ L₂ h₁ h₂).2
      ((MarkedLinkClass.arrivesBelowAt_thick_iff_of_mk_eq (hfree _ h)).2 hL)

end Skein.MarkedStackingProductSanity
