/-
Tests for the stacking of links of a marked surface and for their skein relations.
-/
import Canon.Skein.MarkedLinkMonoid
import Canon.Lemmas.Skein.HalfPlaneDisc
import Canon.Lemmas.Skein.HalfPlaneInclusion
import Canon.Lemmas.Skein.MarkedClosed
import Canon.Lemmas.Skein.MarkedCrossing
import Canon.Lemmas.Skein.MarkedOrder
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Skein.RelatorFunctional
import Mathlib.Data.ZMod.Basic

/-!
# Tests for stacking and for the skein relations of a marked surface

* Stacking: a point of a stack belongs to the first link when its height is negative and to the
  second when it is positive; the stack lies over the union of the two projections; it is the
  stack of framed links, taken in the other order, when there are no ends; the stack of two
  semicircular bands of the half-plane is computed; stacking with the empty link is an isotopy,
  stacking is associative and compatible with isotopy, up to isotopy; up to isotopy the stack
  is the union of copies of the two links in `F × (0, 1/2)` and in `F × (1/2, 1)`, as the
  product of the source.
* The monoid of isotopy classes: products of classes, the unit, and no class other than the
  unit has an inverse on either side; without marked points it is the opposite of the monoid
  of isotopy classes of framed links of the thickened surface; the monoid of the half-plane
  with three marked points is not commutative, for two bands ending over the same marked point
  cannot be exchanged: their two stacks are not isotopic.
* The skein relations: the three links of a skein triple are not empty and are three
  different sets; a trivial union is
  strictly larger than the link; without marked points the relations are those of framed links
  of the thickened surface; a closed band in the interior of the thickened half-plane, alone
  or next to the semicircular band, gives an explicit skein relation, and so does a kink with
  its two smoothings, an explicit skein triple; two arcs of the half-plane with four marked
  points which cross once form a skein triple with their two smoothings, each of the three
  links having an end over every marked point; the relations are
  compatible with the value `1` on every link when `A + A⁻¹ = 1`, so that no single link is a
  combination of relations, and with the coefficient of the empty link when `A ^ 4 = -1`, so
  that the empty link is not one either.
* Which smoothing carries `A`: modulo the relations the kink whose outer turn passes over its
  inner turn is `A³ (A² + A⁻²)` times the empty link; at a primitive twelfth root of unity, for
  every skein triple of the half-plane without marked points, the expression with `A` and
  `A⁻¹` exchanged is not a combination of relations.
-/

namespace Skein.MarkedLinkMonoidSanity

open scoped Manifold ContDiff
open Set HalfPlaneBand

section Stacking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {B : Set F}

/-- A point belongs to the stack of two links exactly when its height is negative and it comes
from the first link, or its height is positive and it comes from the second: the second link
lies on top of the first. -/
theorem mem_stack_iff (L₁ L₂ : MarkedLink I B) (p : F × ℝ) :
    p ∈ (L₁.stack L₂).1 ↔ (p.2 < 0 ∧ (p.1, -Real.log (-p.2)) ∈ L₁.1) ∨
      (0 < p.2 ∧ (p.1, Real.log p.2) ∈ L₂.1) := by
  constructor
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · refine Or.inr ⟨Real.exp_pos _, ?_⟩
      have : (Prod.map id Height.up q).2 = Real.exp q.2 := rfl
      rw [this, Real.log_exp]
      exact hq
    · refine Or.inl ⟨neg_lt_zero.2 (Real.exp_pos _), ?_⟩
      have : (Prod.map id Height.down q).2 = -Real.exp (-q.2) := rfl
      rw [this, neg_neg, Real.log_exp, neg_neg]
      exact hq
  · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
    · refine Or.inr ⟨_, h, ?_⟩
      refine Prod.ext rfl ?_
      show -Real.exp (- -Real.log (-p.2)) = p.2
      rw [neg_neg, Real.exp_log (neg_pos.2 hp), neg_neg]
    · refine Or.inl ⟨_, h, ?_⟩
      refine Prod.ext rfl ?_
      exact Real.exp_log hp

/-- A link stacked below the empty link lies at negative heights. -/
theorem stack_empty_neg (L : MarkedLink I B) :
    ∀ p ∈ (L.stack (MarkedLink.empty I B)).1, p.2 < 0 := by
  intro p hp
  rcases (mem_stack_iff L _ p).1 hp with h | h
  · exact h.1
  · exact h.2.elim

/-- A link stacked on top of the empty link lies at positive heights. -/
theorem empty_stack_pos (L : MarkedLink I B) :
    ∀ p ∈ ((MarkedLink.empty I B).stack L).1, 0 < p.2 := by
  intro p hp
  rcases (mem_stack_iff _ L p).1 hp with h | h
  · exact h.2.elim
  · exact h.1

/-- The stack of two links lies over the union of their projections to the surface: stacking
does not move the points of the surface. -/
theorem fst_image_stack (L₁ L₂ : MarkedLink I B) :
    Prod.fst '' (L₁.stack L₂).1 = Prod.fst '' L₁.1 ∪ Prod.fst '' L₂.1 := by
  show Prod.fst '' (Prod.map id Height.up '' L₂.1 ∪ Prod.map id Height.down '' L₁.1) = _
  rw [image_union, image_image, image_image, union_comm]
  rfl

/-- Stacking links of a marked surface is stacking framed links of the thickened surface in the
other order: if two links are the sets of points of two framed links, their stack, the second
on top of the first, is the set of points of the stack of the framed links with the second as
first factor, the first factor of a stack of framed links being the upper one. -/
theorem stack_eq_framedLink_stack (L₁ L₂ : MarkedLink I B)
    (K₁ K₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (h₁ : (K₁ : Set (F × ℝ)) = L₁.1)
    (h₂ : (K₂ : Set (F × ℝ)) = L₂.1) :
    (L₁.stack L₂).1 = ((K₂.stack K₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) := by
  rw [FramedLink.coe_stack, h₁, h₂]
  rfl

/-- The stack of two links is empty only when both are. -/
theorem stack_eq_empty_iff (L₁ L₂ : MarkedLink I B) :
    (L₁.stack L₂).1 = ∅ ↔ L₁.1 = ∅ ∧ L₂.1 = ∅ := by
  show Prod.map id Height.up '' L₂.1 ∪ Prod.map id Height.down '' L₁.1 = ∅ ↔ _
  rw [union_empty_iff, image_eq_empty, image_eq_empty, and_comm]

/-- Stacking a link below the empty link gives a link isotopic to it. -/
theorem isotopic_stack_empty (L : MarkedLink I B) :
    (L.stack (MarkedLink.empty I B)).IsotopicB L :=
  MarkedLink.isotopic_stack_empty_left L

/-- Stacking a link on top of the empty link gives a link isotopic to it. -/
theorem isotopic_empty_stack (L : MarkedLink I B) :
    ((MarkedLink.empty I B).stack L).IsotopicB L :=
  MarkedLink.isotopic_stack_empty_right L

/-- Stacking is associative up to isotopy. -/
theorem isotopic_stack_stack (L₁ L₂ L₃ : MarkedLink I B) :
    (L₁.stack (L₂.stack L₃)).IsotopicB ((L₁.stack L₂).stack L₃) :=
  MarkedLink.isotopic_stack_assoc L₃ L₂ L₁

/-- Stacking isotopic links below a link gives isotopic links. -/
theorem isotopic_stack_of_isotopic_left {L₁ L₁' : MarkedLink I B} (h : L₁.IsotopicB L₁')
    (L₂ : MarkedLink I B) : (L₁.stack L₂).IsotopicB (L₁'.stack L₂) :=
  h.stack_right L₂

/-- Stacking isotopic links on top of a link gives isotopic links. -/
theorem isotopic_stack_of_isotopic_right (L₁ : MarkedLink I B) {L₂ L₂' : MarkedLink I B}
    (h : L₂.IsotopicB L₂') : (L₁.stack L₂).IsotopicB (L₁.stack L₂') :=
  h.stack_left L₁

/-- The product of the classes of two links is the class of the second stacked on top of the
first. -/
theorem mk_mul_mk (L₁ L₂ : MarkedLink I B) :
    MarkedLinkClass.mk L₁ * MarkedLinkClass.mk L₂ = MarkedLinkClass.mk (L₁.stack L₂) :=
  rfl

/-- The unit of the monoid of classes is the class of the empty link. -/
theorem one_eq_mk_empty :
    (1 : MarkedLinkClass I B) = MarkedLinkClass.mk (MarkedLink.empty I B) :=
  rfl

/-- Isotopic links have the same class. -/
theorem mk_eq_mk_of_isotopic {L L' : MarkedLink I B} (h : L.IsotopicB L') :
    MarkedLinkClass.mk L = MarkedLinkClass.mk L' :=
  Quot.sound h

/-- Every class is the class of a link. -/
theorem mk_surjective :
    Function.Surjective (MarkedLinkClass.mk : MarkedLink I B → MarkedLinkClass I B) :=
  Quot.mk_surjective

/-- The class of a link is the unit exactly when the link is empty. -/
theorem mk_eq_one_iff (L : MarkedLink I B) : MarkedLinkClass.mk L = 1 ↔ L.1 = ∅ := by
  constructor
  · intro h
    have key : ∀ x y : MarkedLink I B, x.IsotopicB y → (x.1 = ∅) = (y.1 = ∅) := by
      rintro x y ⟨n, m, c, a, -, -, h0, h1⟩
      rw [h0, h1, bandSystemSet_eq_empty_iff, bandSystemSet_eq_empty_iff]
    have h' := congrArg (Quot.lift (fun x : MarkedLink I B => x.1 = ∅) key) h
    exact h'.mpr rfl
  · intro h
    have : L = MarkedLink.empty I B := Subtype.ext h
    rw [this]
    rfl

/-- The class of a stack is the unit only when both links are empty: no class other than the
unit has an inverse on either side. -/
theorem mk_stack_eq_one_iff (L₁ L₂ : MarkedLink I B) :
    MarkedLinkClass.mk (L₁.stack L₂) = 1 ↔ L₁.1 = ∅ ∧ L₂.1 = ∅ := by
  rw [mk_eq_one_iff, stack_eq_empty_iff]

/-- The product as the source describes it: the stack of `L₁` and `L₂` is isotopic to a link
which is the union of a copy of `L₁` in `F × (0, 1/2)` and a copy of `L₂` in `F × (1/2, 1)`,
each copy being the image of the link under an increasing change of heights. -/
theorem exists_isotopic_stack_halves (L₁ L₂ : MarkedLink I B) :
    ∃ (L : MarkedLink I B) (k₁ k₂ : ℝ → ℝ), (L₁.stack L₂).IsotopicB L ∧
      L.1 = Prod.map id k₁ '' L₁.1 ∪ Prod.map id k₂ '' L₂.1 ∧ StrictMono k₁ ∧ StrictMono k₂ ∧
      (∀ t, k₁ t ∈ Ioo (0 : ℝ) (1 / 2)) ∧ ∀ t, k₂ t ∈ Ioo (1 / 2 : ℝ) 1 :=
  MarkedLink.exists_isotopic_stack_halves L₁ L₂

/-- Without marked points the monoid of isotopy classes of links is the opposite of the monoid
of isotopy classes of framed links of the thickened surface: an isomorphism of monoids onto
the opposite monoid sends the class of every link to the class of a framed link with the same
points.  In a product of classes of links of a marked surface the second factor lies on top,
in a product of classes of framed links the first. -/
theorem exists_mulEquiv_linkClass_mulOpposite [T2Space F] [IsManifold I ∞ F] :
    ∃ e : MarkedLinkClass I (∅ : Set F) ≃* (LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))ᵐᵒᵖ,
      ∀ L : MarkedLink I (∅ : Set F), ∃ K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        (K : Set (F × ℝ)) = L.1 ∧ e (MarkedLinkClass.mk L) = MulOpposite.op
          (Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) K) := by
  obtain ⟨e, he⟩ := MarkedLinkClass.exists_mulEquiv_linkClass (I := I) (F := F)
  exact ⟨e, fun L => ⟨L.toFramedLink, L.coe_toFramedLink, he L _ L.coe_toFramedLink⟩⟩

end Stacking

section HalfPlaneLinks

/-- The semicircular band at height `z` in the thickened closed half-plane, in coordinates: the
points at height `z` over the points `(r sin (π t), -r cos (π t))` of the half-plane with
`r = 7 / 8 + s / 4`, for `0 ≤ t ≤ 1` and `-1 ≤ s ≤ 1`.  It is a band around a half-circle of
radius `1` from the boundary point `(0, -1)` to the boundary point `(0, 1)`. -/
def arc (z : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {q | q.2 = z ∧ ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
    q.1.val 0 = (7 / 8 + s / 4) * Real.sin (Real.pi * t) ∧
    q.1.val 1 = -((7 / 8 + s / 4) * Real.cos (Real.pi * t))}

/-- A closed band at height `0` in the interior of the thickened closed half-plane, in
coordinates: the points at height `0` over the points `(exp u, v)` of the half-plane with
`1 ≤ u² + v² ≤ 4`. -/
def loop : Set (EuclideanHalfSpace 2 × ℝ) :=
  {q | q.2 = 0 ∧ ∃ u v : ℝ, 1 ≤ u * u + v * v ∧ u * u + v * v ≤ 4 ∧
    q.1.val 0 = Real.exp u ∧ q.1.val 1 = v}

theorem arc_eq (z : ℝ) : arc z = (arcBand 1 fun _ => z) '' bandRect := by
  rw [image_arcBand_bandRect one_pos]
  simp only [arc, one_mul]

theorem loop_eq : loop = halfPlaneBall '' standardAnnulus :=
  image_halfPlaneBall_standardAnnulus.symm

theorem isMarkedLink_arc (z : ℝ) : IsMarkedLink (𝓡∂ 2) markedPair (arc z) := by
  rw [arc_eq]
  exact isMarkedLink_arcBand_markedPair z

theorem isMarkedLink_loop : IsMarkedLink (𝓡∂ 2) markedPair loop := by
  rw [loop_eq]
  exact isOrientedBall_halfPlaneBall.isMarkedLink_image_standardAnnulus

theorem disjoint_ball_arc : Disjoint (halfPlaneBall '' standardBall) (arc 5) :=
  disjoint_image_standardBall fun q hq => by
    rw [hq.1]
    norm_num

theorem isMarkedLink_arc_union_loop : IsMarkedLink (𝓡∂ 2) markedPair (arc 5 ∪ loop) := by
  refine (isMarkedLink_arc 5).union isMarkedLink_loop ?_
  rw [loop_eq]
  exact (disjoint_ball_arc.mono_left (image_mono standardAnnulus_subset_standardBall)).symm

/-- The semicircular band at height `z`, as a link of the half-plane with the two marked points
`(0, -1)` and `(0, 1)`. -/
def arcLink (z : ℝ) : MarkedLink (𝓡∂ 2) markedPair :=
  ⟨arc z, isMarkedLink_arc z⟩

/-- The closed band `loop`, as a link of the half-plane with two marked points. -/
def loopLink : MarkedLink (𝓡∂ 2) markedPair :=
  ⟨loop, isMarkedLink_loop⟩

/-- The semicircular band at height `5` together with the closed band `loop`, as a link of the
half-plane with two marked points. -/
def arcLoopLink : MarkedLink (𝓡∂ 2) markedPair :=
  ⟨arc 5 ∪ loop, isMarkedLink_arc_union_loop⟩

/-- The stack of the semicircular band at height `z₁` and the semicircular band at height `z₂`
consists of the semicircular bands at heights `-exp (-z₁)` and `exp z₂`: the second lies on
top. -/
theorem stack_arcLink (z₁ z₂ : ℝ) :
    (MarkedLink.stack (arcLink z₁) (arcLink z₂)).1 =
      arc (-Real.exp (-z₁)) ∪ arc (Real.exp z₂) := by
  show Prod.map id Height.up '' arc z₂ ∪ Prod.map id Height.down '' arc z₁ = _
  rw [arc_eq, arc_eq, arc_eq, arc_eq, image_image, image_image, union_comm]
  rfl

/-- The semicircular band at height `0` stacked with the empty link as second factor lies at
negative heights: in a stack the first link is the lower one. -/
theorem stack_arcBand_empty_neg
    (h : IsMarkedLink (𝓡∂ 2) markedPair ((arcBand 1 fun _ => 0) '' bandRect)) :
    ∀ p ∈ (MarkedLink.stack (⟨_, h⟩ : MarkedLink (𝓡∂ 2) markedPair)
      (MarkedLink.empty (𝓡∂ 2) markedPair)).1, p.2 < 0 :=
  stack_empty_neg _

/-- The stack of the empty link and the semicircular band at height `0` is the semicircular
band at height `1`: in a stack the second link is the upper one. -/
theorem stack_empty_arcLink :
    (MarkedLink.stack (MarkedLink.empty (𝓡∂ 2) markedPair) (arcLink 0)).1 = arc 1 := by
  show Prod.map id Height.up '' arc 0 ∪ Prod.map id Height.down '' ∅ = _
  rw [image_empty, union_empty, arc_eq, arc_eq, image_image]
  have h : (fun _ : ℝ × ℝ => Real.exp (0 : ℝ)) = fun _ => (1 : ℝ) := by simp
  rw [← h]
  rfl

/-- The class of the semicircular band is not the unit of the monoid of classes, and neither is
the class of the stack of two semicircular bands. -/
theorem mk_arcLink_ne_one (z : ℝ) :
    MarkedLinkClass.mk (arcLink z) ≠ 1 ∧
      MarkedLinkClass.mk (MarkedLink.stack (arcLink z) (arcLink z)) ≠ 1 := by
  have hne : (arcLink z).1 ≠ ∅ := by
    show arc z ≠ ∅
    rw [arc_eq]
    exact (Set.Nonempty.image _ ⟨_, mk_half_mem_bandRect (t := 0) (by simp)⟩).ne_empty
  exact ⟨fun h => hne ((mk_eq_one_iff _).1 h),
    fun h => hne ((stack_eq_empty_iff _ _).1 ((mk_eq_one_iff _).1 h)).1⟩

end HalfPlaneLinks

section NotCommutative

/-- The three marked points `(0, -3/4)`, `(0, -3/2)` and `(0, 1)` on the boundary line of the
closed half-plane, in coordinates. -/
def threePoints : Set (EuclideanHalfSpace 2) :=
  {b | b.val 0 = 0 ∧ (b.val 1 = -(3 / 4) ∨ b.val 1 = -(3 / 2) ∨ b.val 1 = 1)}

/-- The semicircular band of scale `lam` at height `0` in the thickened closed half-plane, in
coordinates: the points at height `0` over the points `(r sin (π t), -r cos (π t))` of the
half-plane with `r = lam * (7 / 8 + s / 4)`, for `0 ≤ t ≤ 1` and `-1 ≤ s ≤ 1`.  For `lam = 1`
it runs from the marked point `(0, -3/4)` to the marked point `(0, 1)`, for `lam = 3 / 2` from
`(0, -3/2)` to `(0, 1)`. -/
def wideArc (lam : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {q | q.2 = 0 ∧ ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
    q.1.val 0 = lam * (7 / 8 + s / 4) * Real.sin (Real.pi * t) ∧
    q.1.val 1 = -(lam * (7 / 8 + s / 4) * Real.cos (Real.pi * t))}

theorem threePoints_eq : threePoints = markedThree := by
  ext b
  have hb : b = pt (b.val 0) (b.val 1) := by
    apply EuclideanHalfSpace.ext
    rw [pt_val, max_eq_left b.property]
    ext i
    fin_cases i <;> rfl
  simp only [threePoints, markedThree, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨h0, h1 | h1 | h1⟩
    · exact Or.inl (by rw [hb, h0, h1])
    · exact Or.inr (Or.inl (by rw [hb, h0, h1]))
    · exact Or.inr (Or.inr (by rw [hb, h0, h1]))
  · rintro (h | h | h) <;> rw [h, pt_val_zero, pt_val_one] <;> simp

theorem wideArc_eq {lam : ℝ} (hlam : 0 < lam) :
    wideArc lam = (arcBand lam fun _ => 0) '' bandRect :=
  (image_arcBand_bandRect hlam 0).symm

/-- The two semicircular bands are links of the half-plane with the three marked points. -/
theorem isMarkedLink_wideArc :
    IsMarkedLink (𝓡∂ 2) threePoints (wideArc 1) ∧
      IsMarkedLink (𝓡∂ 2) threePoints (wideArc (3 / 2)) := by
  rw [threePoints_eq, wideArc_eq one_pos, wideArc_eq (by norm_num)]
  exact ⟨isMarkedLink_arcBand_one_markedThree 0, isMarkedLink_arcBand_three_halves_markedThree 0⟩

/-- The product of isotopy classes is not commutative: the two semicircular bands of the
half-plane with three marked points end over the same marked point `(0, 1)`, and stacking the
second on top of the first or the first on top of the second gives links with different isotopy
classes. -/
theorem mk_mul_mk_ne_mk_mul_mk (L₁ L₂ : MarkedLink (𝓡∂ 2) threePoints)
    (h₁ : L₁.1 = wideArc 1) (h₂ : L₂.1 = wideArc (3 / 2)) :
    MarkedLinkClass.mk L₁ * MarkedLinkClass.mk L₂ ≠
      MarkedLinkClass.mk L₂ * MarkedLinkClass.mk L₁ := by
  revert L₁ L₂
  rw [threePoints_eq]
  intro L₁ L₂ h₁ h₂
  exact MarkedLinkClass.mk_mul_mk_ne_of_arcBand L₁ L₂ (h₁.trans (wideArc_eq one_pos))
    (h₂.trans (wideArc_eq (by norm_num)))

/-- The monoid of isotopy classes of links of the half-plane with three marked points is not
commutative. -/
theorem not_commutative_markedLinkClass :
    ¬ ∀ x y : MarkedLinkClass (𝓡∂ 2) threePoints, x * y = y * x := fun h =>
  mk_mul_mk_ne_mk_mul_mk ⟨_, isMarkedLink_wideArc.1⟩ ⟨_, isMarkedLink_wideArc.2⟩ rfl rfl (h _ _)

/-- Stacking is not commutative, even up to isotopy: the stack of the semicircular band of scale
`1` below the one of scale `3 / 2` and the stack of the first on top of the second are
different isotopy classes of links of the half-plane with the three marked points. -/
theorem mk_stack_wideArc_ne :
    MarkedLinkClass.mk (MarkedLink.stack
        (⟨wideArc 1, isMarkedLink_wideArc.1⟩ : MarkedLink (𝓡∂ 2) threePoints)
        ⟨wideArc (3 / 2), isMarkedLink_wideArc.2⟩) ≠
      MarkedLinkClass.mk (MarkedLink.stack
        (⟨wideArc (3 / 2), isMarkedLink_wideArc.2⟩ : MarkedLink (𝓡∂ 2) threePoints)
        ⟨wideArc 1, isMarkedLink_wideArc.1⟩) :=
  mk_mul_mk_ne_mk_mul_mk _ _ rfl rfl

end NotCommutative

section Relations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {B : Set F} {o : Manifold.Orientation I F}

/-- The three links of a skein triple are not empty. -/
theorem isSkeinTriple_nonempty {Lp L0 Li : MarkedLink I B}
    (h : MarkedLink.IsSkeinTriple o Lp L0 Li) :
    Lp.1.Nonempty ∧ L0.1.Nonempty ∧ Li.1.Nonempty := by
  obtain ⟨φ, -, -, hp, h0, hi, -, -⟩ := h
  have one : |(1 : ℝ)| = 1 := abs_one
  have mone : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have hs : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · have : φ (overStrip (0, 0)) ∈ φ '' (crossingTangle ∩ standardBall) := by
      refine mem_image_of_mem φ ?_
      rw [crossingTangle_inter_standardBall]
      exact Or.inl ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, hs⟩, rfl⟩
    rw [← hp] at this
    exact ⟨_, this.1⟩
  · have : φ (overStrip (3 * (-1), 0)) ∈ φ '' (zeroSmoothing ∩ standardBall) := by
      refine mem_image_of_mem φ ?_
      rw [zeroSmoothing_inter_standardBall]
      exact Or.inl (overStrip_mem_smoothingArc mone one hs)
    rw [← h0] at this
    exact ⟨_, this.1⟩
  · have : φ (overStrip (3 * 1, 0)) ∈ φ '' (inftySmoothing ∩ standardBall) := by
      refine mem_image_of_mem φ ?_
      rw [inftySmoothing_inter_standardBall]
      exact Or.inl (overStrip_mem_smoothingArc one one hs)
    rw [← hi] at this
    exact ⟨_, this.1⟩

/-- The three links of a skein triple coincide outside the coordinate ball where they differ:
two of them meet the complement of some subset of the interior in the same set. -/
theorem isSkeinTriple_diff_eq {Lp L0 Li : MarkedLink I B}
    (h : MarkedLink.IsSkeinTriple o Lp L0 Li) :
    ∃ U : Set (F × ℝ), Lp.1 \ U = L0.1 \ U ∧ Lp.1 \ U = Li.1 \ U ∧ L0.1 \ U = Li.1 \ U := by
  obtain ⟨φ, -, -, -, -, -, h4, h5⟩ := h
  exact ⟨φ '' standardBall, h4, h5, h4.symm.trans h5⟩

/-- The three links of a skein triple are three different sets: the centre of the crossing lies
on `L₊` and on neither smoothing, and the two smoothings differ inside the coordinate ball. -/
theorem isSkeinTriple_ne {Lp L0 Li : MarkedLink I B}
    (h : MarkedLink.IsSkeinTriple o Lp L0 Li) :
    Lp.1 ≠ L0.1 ∧ Lp.1 ≠ Li.1 ∧ L0.1 ≠ Li.1 := by
  obtain ⟨φ, hφ, -, hp, h0, hi, -, -⟩ := h
  have hinj := hφ.2.2
  have hc : ((0 : ℝ), (0 : ℝ)) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have hcb : overStrip (0, 0) ∈ standardBall := overStrip_mem_standardBall hc
  have hcp : φ (overStrip (0, 0)) ∈ Lp.1 := by
    have : φ (overStrip (0, 0)) ∈ φ '' (crossingTangle ∩ standardBall) := by
      refine mem_image_of_mem φ ?_
      rw [crossingTangle_inter_standardBall]
      exact Or.inl ⟨(0, 0), hc, rfl⟩
    rw [← hp] at this
    exact this.1
  have hzero : smoothAbs 0 = 1 :=
    le_antisymm (by have := smoothAbs_le 0; simpa using this) (one_le_smoothAbs 0)
  have hc0 : overStrip (0, 0) ∉ zeroSmoothing := by
    rintro ⟨-, h⟩
    simp only [overStrip_apply_zero, overStrip_apply_one] at h
    norm_num [hzero] at h
  have hci : overStrip (0, 0) ∉ inftySmoothing := by
    rintro ⟨-, h⟩
    simp only [overStrip_apply_zero, overStrip_apply_one] at h
    norm_num [hzero] at h
  -- a point of the `0`-smoothing which is not on the `∞`-smoothing
  set q : EuclideanSpace ℝ (Fin 3) := !₂[-(1 / 2 : ℝ), 1 / 2, 0] with hq
  have q0 : q 0 = -(1 / 2) := by simp [hq]
  have q1 : q 1 = 1 / 2 := by simp [hq]
  have q2 : q 2 = 0 := by simp [hq]
  have hqb : q ∈ standardBall := by
    rw [mem_standardBall_iff, q0, q1, q2]
    norm_num [abs_le]
  have hqz : q ∈ zeroSmoothing := by
    refine ⟨q2, ?_⟩
    rw [q0, q1]
    norm_num [hzero]
  have hqi : q ∉ inftySmoothing := by
    rintro ⟨-, h⟩
    rw [q0, q1] at h
    have h1 := one_le_smoothAbs ((1 : ℝ) / 2 - -(1 / 2))
    norm_num at h
    rw [abs_le] at h
    norm_num at h1
    linarith [h.1]
  refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
  · have hm : φ (overStrip (0, 0)) ∈ L0.1 ∩ φ '' standardBall :=
      ⟨he ▸ hcp, mem_image_of_mem φ hcb⟩
    rw [h0] at hm
    obtain ⟨p, ⟨hpz, hpb⟩, hpe⟩ := hm
    exact hc0 (hinj hpb hcb hpe ▸ hpz)
  · have hm : φ (overStrip (0, 0)) ∈ Li.1 ∩ φ '' standardBall :=
      ⟨he ▸ hcp, mem_image_of_mem φ hcb⟩
    rw [hi] at hm
    obtain ⟨p, ⟨hpz, hpb⟩, hpe⟩ := hm
    exact hci (hinj hpb hcb hpe ▸ hpz)
  · have hm0 : φ q ∈ L0.1 ∩ φ '' standardBall := by
      rw [h0]
      exact mem_image_of_mem φ ⟨hqz, hqb⟩
    have hm : φ q ∈ Li.1 ∩ φ '' standardBall := ⟨he ▸ hm0.1, hm0.2⟩
    rw [hi] at hm
    obtain ⟨p, ⟨hpz, hpb⟩, hpe⟩ := hm
    exact hqi (hinj hpb hqb hpe ▸ hpz)

/-- A union with a trivial framed knot contains the link and is strictly larger: the knot is
disjoint from the link. -/
theorem isTrivialUnion_ssubset {L L' : MarkedLink I B} (h : MarkedLink.IsTrivialUnion o L L') :
    L.1 ⊂ L'.1 := by
  obtain ⟨φ, -, hd, hL'⟩ := h
  rw [hL']
  refine ⟨subset_union_left, fun hsub => ?_⟩
  have hx : φ (polarParam (1, 0)) ∈ φ '' standardAnnulus := by
    refine mem_image_of_mem φ ?_
    rw [standardAnnulus_eq_image]
    exact ⟨(1, 0), ⟨⟨le_refl 1, one_le_two⟩, ⟨neg_nonpos.2 Real.pi_pos.le, Real.pi_pos.le⟩⟩, rfl⟩
  exact Set.disjoint_left.1 hd (image_mono standardAnnulus_subset_standardBall hx)
    (hsub (Or.inr hx))

/-- No link is the union of itself and a trivial framed knot. -/
theorem not_isTrivialUnion_self (L : MarkedLink I B) : ¬ MarkedLink.IsTrivialUnion o L L :=
  fun h => (isTrivialUnion_ssubset h).ne rfl

/-- The union of a link with a trivial framed knot is not empty. -/
theorem isTrivialUnion_nonempty {L L' : MarkedLink I B} (h : MarkedLink.IsTrivialUnion o L L') :
    L'.1.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have := (isTrivialUnion_ssubset h).1
  rw [hne, subset_empty_iff] at this
  exact (isTrivialUnion_ssubset h).ne (this.trans hne.symm)

/-- The skein expression of a skein triple is a skein relation. -/
theorem skeinExpression_mem (R : Type*) [CommRing R] (A : Rˣ) {Lp L0 Li : MarkedLink I B}
    (h : MarkedLink.IsSkeinTriple o Lp L0 Li) :
    Finsupp.single (MarkedLinkClass.mk Lp) 1 -
        (A : R) • Finsupp.single (MarkedLinkClass.mk L0) 1 -
        ((A⁻¹ : Rˣ) : R) • Finsupp.single (MarkedLinkClass.mk Li) 1 ∈
      markedSkeinRelators o B R A :=
  Or.inl ⟨Lp, L0, Li, h, rfl⟩

/-- The expression removing a trivial framed knot is a skein relation. -/
theorem trivialExpression_mem (R : Type*) [CommRing R] (A : Rˣ) {L L' : MarkedLink I B}
    (h : MarkedLink.IsTrivialUnion o L L') :
    Finsupp.single (MarkedLinkClass.mk L') 1 +
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          Finsupp.single (MarkedLinkClass.mk L) 1 ∈
      markedSkeinRelators o B R A :=
  Or.inr ⟨L, L', h, rfl⟩

/-- When `A + A⁻¹ = 1`, the coefficients of every skein relation add up to zero: the relations
are compatible with giving every link the value `1`, as the Kauffman bracket does at a primitive
sixth root of unity. -/
theorem linearCombination_one_eq_zero (R : Type*) [CommRing R] (A : Rˣ)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    ∀ x ∈ markedSkeinRelators o B R A,
      Finsupp.linearCombination R (fun _ : MarkedLinkClass I B => (1 : R)) x = 0 := by
  have hinv : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  rintro x (⟨Lp, L0, Li, -, rfl⟩ | ⟨L, L', -, rfl⟩)
  · exact RelatorFunctional.linearCombination_one_triple _ _ _ hA
  · simp only [map_add, map_smul, Finsupp.linearCombination_single, smul_eq_mul, mul_one]
    linear_combination ((A : R) + ((A⁻¹ : Rˣ) : R) + 1) * hA - 2 * hinv

/-- When `A ^ 4 = -1`, the coefficient of the class of the empty link in every skein relation
is zero: no skein relation involves the empty link except through a trivial framed knot, whose
value `-(A² + A⁻²)` is then zero. -/
theorem coeff_one_eq_zero (R : Type*) [CommRing R] (A : Rˣ) (hA : (A : R) ^ 4 = -1) :
    ∀ x ∈ markedSkeinRelators o B R A, x (1 : MarkedLinkClass I B) = 0 := by
  have hinv : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have hz : (A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R) = 0 := by
    linear_combination (((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) * hA +
      (-((A : R) * (A : R)) * (1 + (A : R) * ((A⁻¹ : Rˣ) : R))) * hinv
  have hne : ∀ L : MarkedLink I B, L.1.Nonempty → MarkedLinkClass.mk L ≠ 1 := fun L hL h =>
    hL.ne_empty ((mk_eq_one_iff L).1 h)
  rintro x (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
  · obtain ⟨hp, h0, hi⟩ := isSkeinTriple_nonempty h
    simp [hne Lp hp, hne L0 h0, hne Li hi]
  · simp [hne L' (isTrivialUnion_nonempty h), hz]

/-- When `A ^ 4 = -1` and the ground ring is not trivial, the class of the empty link is not a
combination of skein relations. -/
theorem single_one_notMem_span (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ)
    (hA : (A : R) ^ 4 = -1) :
    Finsupp.single (1 : MarkedLinkClass I B) (1 : R) ∉
      Submodule.span R (markedSkeinRelators o B R A) := by
  intro h
  have hle : Submodule.span R (markedSkeinRelators o B R A) ≤
      LinearMap.ker (Finsupp.lapply (R := R) (1 : MarkedLinkClass I B)) :=
    Submodule.span_le.2 fun x hx => coeff_one_eq_zero R A hA x hx
  have := hle h
  simp at this

/-- Without marked points, three links form a skein triple exactly when they do as framed
links of the thickened surface, with its orientation. -/
theorem isSkeinTriple_iff_framedLink {Lp L0 Li : MarkedLink I (∅ : Set F)}
    {Kp K0 Ki : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hp : (Kp : Set (F × ℝ)) = Lp.1)
    (h0 : (K0 : Set (F × ℝ)) = L0.1) (hi : (Ki : Set (F × ℝ)) = Li.1) :
    MarkedLink.IsSkeinTriple o Lp L0 Li ↔
      Skein.IsSkeinTriple (thickenedOrientation o) Kp K0 Ki := by
  constructor
  · rintro ⟨φ, hφ, ⟨n, m, c, a, hP, hL, hover, hunder⟩, h1, h2, h3, h4, h5⟩
    have hm : m = 0 := by
      by_contra hm
      obtain ⟨p, hp', -⟩ := hP.2.2.1 ⟨0, Nat.pos_of_ne_zero hm⟩ 0 (by simp)
      exact hp'.2.2
    subst hm
    have ha : a = Fin.elim0 := funext fun j => j.elim0
    subst ha
    refine ⟨φ, hφ, ⟨n, c, hP.1.1, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hp, hL, bandSystemSet_elim0_right]
    · rcases hover with h | ⟨j, -⟩
      · exact h
      · exact j.elim0
    · rcases hunder with h | ⟨j, -⟩
      · exact h
      · exact j.elim0
    · rw [hp]; exact h1
    · rw [h0]; exact h2
    · rw [hi]; exact h3
    · rw [hp, h0]; exact h4
    · rw [hp, hi]; exact h5
  · rintro ⟨φ, hφ, ⟨n, b, hb, hL, hover, hunder⟩, h1, h2, h3, h4, h5⟩
    refine ⟨φ, hφ, ⟨n, 0, b, Fin.elim0, hb.isMarkedLinkParam, ?_, Or.inl hover, Or.inl hunder⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hp, hL, bandSystemSet_elim0_right]
    · rw [← hp]; exact h1
    · rw [← h0]; exact h2
    · rw [← hi]; exact h3
    · rw [← hp, ← h0]; exact h4
    · rw [← hp, ← hi]; exact h5

/-- Without marked points, a link is the union of another with a trivial framed knot exactly
when this holds for them as framed links of the thickened surface. -/
theorem isTrivialUnion_iff_framedLink {L L' : MarkedLink I (∅ : Set F)}
    {K K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} (h : (K : Set (F × ℝ)) = L.1)
    (h' : (K' : Set (F × ℝ)) = L'.1) :
    MarkedLink.IsTrivialUnion o L L' ↔ Skein.IsTrivialUnion (thickenedOrientation o) K K' := by
  constructor
  · rintro ⟨φ, hφ, hd, hL'⟩
    exact ⟨φ, hφ, by rw [h]; exact hd, by rw [h, h']; exact hL'⟩
  · rintro ⟨φ, hφ, hd, hL'⟩
    exact ⟨φ, hφ, by rw [← h]; exact hd, by rw [← h, ← h']; exact hL'⟩

omit [FiniteDimensional ℝ E] in
/-- Without marked points every link is a framed link of the thickened surface. -/
theorem exists_framedLink_of_empty [T2Space F] (L : MarkedLink I (∅ : Set F)) :
    ∃ K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), (K : Set (F × ℝ)) = L.1 := by
  obtain ⟨n, m, c, a, hP, hL⟩ := L.2
  have hm : m = 0 := by
    by_contra hm
    obtain ⟨p, hp', -⟩ := hP.2.2.1 ⟨0, Nat.pos_of_ne_zero hm⟩ 0 (by simp)
    exact hp'.2.2
  subst hm
  have ha : a = Fin.elim0 := funext fun j => j.elim0
  subst ha
  exact ⟨⟨bandSet c, n, c, hP.1.1, rfl⟩, by rw [hL, bandSystemSet_elim0_right]; rfl⟩

/-- Without marked points the skein relations are those of the framed links of the thickened
surface: an element is a skein relation exactly when it is the skein expression of three links
which form a skein triple as framed links of the thickened surface, or the expression removing
a trivial framed knot from a link which, as a framed link, is the union of another with a
trivial framed knot. -/
theorem mem_markedSkeinRelators_empty_iff [T2Space F] (R : Type*) [CommRing R] (A : Rˣ)
    (x : MarkedLinkClass I (∅ : Set F) →₀ R) :
    x ∈ markedSkeinRelators o (∅ : Set F) R A ↔
      (∃ (Lp L0 Li : MarkedLink I (∅ : Set F))
          (Kp K0 Ki : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
        (Kp : Set (F × ℝ)) = Lp.1 ∧ (K0 : Set (F × ℝ)) = L0.1 ∧ (Ki : Set (F × ℝ)) = Li.1 ∧
        Skein.IsSkeinTriple (thickenedOrientation o) Kp K0 Ki ∧
        x = Finsupp.single (MarkedLinkClass.mk Lp) 1 -
          (A : R) • Finsupp.single (MarkedLinkClass.mk L0) 1 -
          ((A⁻¹ : Rˣ) : R) • Finsupp.single (MarkedLinkClass.mk Li) 1) ∨
      ∃ (L L' : MarkedLink I (∅ : Set F)) (K K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
        (K : Set (F × ℝ)) = L.1 ∧ (K' : Set (F × ℝ)) = L'.1 ∧
        Skein.IsTrivialUnion (thickenedOrientation o) K K' ∧
        x = Finsupp.single (MarkedLinkClass.mk L') 1 +
          ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
            Finsupp.single (MarkedLinkClass.mk L) 1 := by
  constructor
  · rintro (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
    · obtain ⟨Kp, hp⟩ := exists_framedLink_of_empty Lp
      obtain ⟨K0, h0⟩ := exists_framedLink_of_empty L0
      obtain ⟨Ki, hi⟩ := exists_framedLink_of_empty Li
      exact Or.inl ⟨Lp, L0, Li, Kp, K0, Ki, hp, h0, hi,
        (isSkeinTriple_iff_framedLink hp h0 hi).1 h, rfl⟩
    · obtain ⟨K, hK⟩ := exists_framedLink_of_empty L
      obtain ⟨K', hK'⟩ := exists_framedLink_of_empty L'
      exact Or.inr ⟨L, L', K, K', hK, hK', (isTrivialUnion_iff_framedLink hK hK').1 h, rfl⟩
  · rintro (⟨Lp, L0, Li, Kp, K0, Ki, hp, h0, hi, h, rfl⟩ | ⟨L, L', K, K', hK, hK', h, rfl⟩)
    · exact Or.inl ⟨Lp, L0, Li, (isSkeinTriple_iff_framedLink hp h0 hi).2 h, rfl⟩
    · exact Or.inr ⟨L, L', (isTrivialUnion_iff_framedLink hK hK').2 h, rfl⟩

/-- When `A + A⁻¹ = 1` and the ground ring is not trivial, the class of a single link is not a
combination of skein relations. -/
theorem single_mk_notMem_span (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (L : MarkedLink I B) :
    Finsupp.single (MarkedLinkClass.mk L) (1 : R) ∉
      Submodule.span R (markedSkeinRelators o B R A) := by
  intro h
  have hle : Submodule.span R (markedSkeinRelators o B R A) ≤
      LinearMap.ker (Finsupp.linearCombination R (fun _ : MarkedLinkClass I B => (1 : R))) :=
    Submodule.span_le.2 fun x hx => linearCombination_one_eq_zero R A hA x hx
  have := hle h
  simp at this

end Relations

section HalfPlaneRelations

/-- In the thickened half-plane with two marked points and its standard orientation, the
semicircular band at height `5` together with the closed band `loop` is a union of the
semicircular band with a trivial framed knot. -/
theorem isTrivialUnion_arcLink :
    MarkedLink.IsTrivialUnion halfPlaneOrientation (arcLink 5) arcLoopLink :=
  ⟨halfPlaneBall, isOrientedBall_halfPlaneBall, disjoint_ball_arc,
    congrArg (arc 5 ∪ ·) loop_eq⟩

/-- The closed band `loop` is a union of the empty link with a trivial framed knot. -/
theorem isTrivialUnion_empty_loopLink :
    MarkedLink.IsTrivialUnion halfPlaneOrientation (MarkedLink.empty (𝓡∂ 2) markedPair)
      loopLink :=
  ⟨halfPlaneBall, isOrientedBall_halfPlaneBall, disjoint_empty _,
    loop_eq.trans (empty_union _).symm⟩

/-- The relation is not symmetric: the semicircular band is not the union of the band with the
closed band `loop` and a trivial framed knot. -/
theorem not_isTrivialUnion_arcLoopLink :
    ¬ MarkedLink.IsTrivialUnion halfPlaneOrientation arcLoopLink (arcLink 5) := fun h =>
  (isTrivialUnion_ssubset h).not_subset subset_union_left

/-- An explicit skein relation of the half-plane with two marked points: the semicircular band
together with a trivial framed knot, plus `A² + A⁻²` times the semicircular band. -/
theorem trivialExpression_arcLink (R : Type*) [CommRing R] (A : Rˣ) :
    Finsupp.single (MarkedLinkClass.mk arcLoopLink) 1 +
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          Finsupp.single (MarkedLinkClass.mk (arcLink 5)) 1 ∈
      markedSkeinRelators halfPlaneOrientation markedPair R A :=
  trivialExpression_mem R A isTrivialUnion_arcLink

/-- A second explicit skein relation of the half-plane with two marked points: the closed band
`loop`, a trivial framed knot, plus `A² + A⁻²` times the empty link. -/
theorem trivialExpression_loopLink (R : Type*) [CommRing R] (A : Rˣ) :
    Finsupp.single (MarkedLinkClass.mk loopLink) 1 +
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          Finsupp.single (MarkedLinkClass.mk (MarkedLink.empty (𝓡∂ 2) markedPair)) 1 ∈
      markedSkeinRelators halfPlaneOrientation markedPair R A :=
  trivialExpression_mem R A isTrivialUnion_empty_loopLink

/-- Over the field with seven elements, when `A + A⁻¹ = 1` (as for `A = 3`), the class of the
semicircular band alone is not a combination of skein relations of the half-plane with two
marked points. -/
theorem single_mk_arcLink_notMem_span (A : (ZMod 7)ˣ)
    (hA : (A : ZMod 7) + ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1) (z : ℝ) :
    Finsupp.single (MarkedLinkClass.mk (arcLink z)) (1 : ZMod 7) ∉
      Submodule.span (ZMod 7)
        (markedSkeinRelators halfPlaneOrientation markedPair (ZMod 7) A) :=
  have : Fact (1 < 7) := ⟨by norm_num⟩
  single_mk_notMem_span (ZMod 7) A hA (arcLink z)

/-- The kink in the thickened closed half-plane with marked points `B`: the image under the
coordinate ball `(u, v, w) ↦ ((exp u, v), w)` of the kink of `ℝ³`, a framed knot with one
crossing whose core winds twice around the third axis, the outer turn passing over the inner
turn. -/
def kinkLink (B : Set (EuclideanHalfSpace 2)) : MarkedLink (𝓡∂ 2) B :=
  ⟨halfPlaneBall '' (Kink.kink : Set (EuclideanSpace ℝ (Fin 3))),
    isMarkedLink_image_halfPlaneBall B Kink.kink⟩

/-- The `0`-smoothing of the kink in the thickened closed half-plane: the image of the
`0`-smoothing of the kink of `ℝ³`, two unlinked trivial framed knots. -/
def kinkZeroLink (B : Set (EuclideanHalfSpace 2)) : MarkedLink (𝓡∂ 2) B :=
  ⟨halfPlaneBall '' (Kink.kinkZero : Set (EuclideanSpace ℝ (Fin 3))),
    isMarkedLink_image_halfPlaneBall B Kink.kinkZero⟩

/-- The `∞`-smoothing of the kink in the thickened closed half-plane: the image of the
`∞`-smoothing of the kink of `ℝ³`, one trivial framed knot. -/
def kinkInftyLink (B : Set (EuclideanHalfSpace 2)) : MarkedLink (𝓡∂ 2) B :=
  ⟨halfPlaneBall '' (Kink.kinkInfty : Set (EuclideanSpace ℝ (Fin 3))),
    isMarkedLink_image_halfPlaneBall B Kink.kinkInfty⟩

/-- The kink and its two smoothings form a skein triple of the half-plane, whatever the marked
points. -/
theorem isSkeinTriple_kinkLink (B : Set (EuclideanHalfSpace 2)) :
    MarkedLink.IsSkeinTriple halfPlaneOrientation (kinkLink B) (kinkZeroLink B)
      (kinkInftyLink B) :=
  isSkeinTriple_image_halfPlaneBall Kink.isSkeinTriple_kink rfl rfl rfl

/-- An explicit skein relation with a crossing, in the half-plane with marked points `B`: the
kink minus `A` times its `0`-smoothing minus `A⁻¹` times its `∞`-smoothing. -/
theorem skeinExpression_kinkLink (B : Set (EuclideanHalfSpace 2)) (R : Type*) [CommRing R]
    (A : Rˣ) :
    Finsupp.single (MarkedLinkClass.mk (kinkLink B)) 1 -
        (A : R) • Finsupp.single (MarkedLinkClass.mk (kinkZeroLink B)) 1 -
        ((A⁻¹ : Rˣ) : R) • Finsupp.single (MarkedLinkClass.mk (kinkInftyLink B)) 1 ∈
      markedSkeinRelators halfPlaneOrientation B R A :=
  skeinExpression_mem R A (isSkeinTriple_kinkLink B)

/-- The framing relation, with its sign and its handedness: modulo the skein relations the kink,
whose outer turn passes over its inner turn, is `A³ (A² + A⁻²)` times the empty link, that is
`-A³` times the value `-(A² + A⁻²)` of a trivial framed knot. -/
theorem kinkExpression_mem_span (B : Set (EuclideanHalfSpace 2)) (R : Type*) [CommRing R]
    (A : Rˣ) :
    Finsupp.single (MarkedLinkClass.mk (kinkLink B)) 1 -
        ((A : R) ^ 3 * ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
          Finsupp.single (MarkedLinkClass.mk (MarkedLink.empty (𝓡∂ 2) B)) 1 ∈
      Submodule.span R (markedSkeinRelators halfPlaneOrientation B R A) := by
  have h := mk_image_kink R A (kinkLink B) rfl
  rw [MarkedSkeinModule.one_eq_mk] at h
  exact (Submodule.Quotient.eq _).1 h

/-- In the thickened half-plane without marked points, the three links of a skein triple are
three different sets; in particular the two smoothings of a crossing are not the same link. -/
theorem isSkeinTriple_ne_halfPlane
    {Lp L0 Li : MarkedLink (𝓡∂ 2) (∅ : Set (EuclideanHalfSpace 2))}
    (h : MarkedLink.IsSkeinTriple halfPlaneOrientation Lp L0 Li) :
    Lp.1 ≠ L0.1 ∧ Lp.1 ≠ Li.1 ∧ L0.1 ≠ Li.1 :=
  isSkeinTriple_ne h

/-- In the thickened half-plane no link is the union of itself and a trivial framed knot. -/
theorem not_isTrivialUnion_self_halfPlane (L : MarkedLink (𝓡∂ 2) markedPair) :
    ¬ MarkedLink.IsTrivialUnion halfPlaneOrientation L L :=
  not_isTrivialUnion_self L

/-- Over the field with seven elements, when `A + A⁻¹ = 1` (as for `A = 3`), the coefficients
of every skein relation of the half-plane with two marked points add up to zero. -/
theorem linearCombination_one_zmod_seven (A : (ZMod 7)ˣ)
    (hA : (A : ZMod 7) + ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1) :
    ∀ x ∈ markedSkeinRelators halfPlaneOrientation markedPair (ZMod 7) A,
      Finsupp.linearCombination (ZMod 7)
        (fun _ : MarkedLinkClass (𝓡∂ 2) markedPair => (1 : ZMod 7)) x = 0 :=
  linearCombination_one_eq_zero (ZMod 7) A hA

/-- The hypothesis `A + A⁻¹ = 1` is met by a unit of the field with seven elements. -/
theorem exists_unit_add_inv_eq_one :
    ∃ A : (ZMod 7)ˣ, (A : ZMod 7) + ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1 :=
  ⟨Units.mkOfMulEqOne 3 5 (by decide), by decide⟩

/-- The hypothesis `A ^ 4 = -1` is met by a unit of the field with seventeen elements. -/
theorem exists_unit_pow_four_eq_neg_one : ∃ A : (ZMod 17)ˣ, (A : ZMod 17) ^ 4 = -1 :=
  ⟨Units.mkOfMulEqOne 2 9 (by decide), by decide⟩

end HalfPlaneRelations

section CrossingArcs

open MarkedCrossing

/-- The four marked points `(0, ± exp (π / 2))` and `(0, ± exp (-π / 2))` on the boundary line
of the closed half-plane, in coordinates. -/
def fourPoints : Set (EuclideanHalfSpace 2) :=
  {b | b.val 0 = 0 ∧
    (|b.val 1| = Real.exp (Real.pi / 2) ∨ |b.val 1| = Real.exp (-(Real.pi / 2)))}

/-- The part of a subset `T` of `ℝ³` in the strip `|y - x| ≤ 4 π`, wrapped around the origin of
the closed half-plane: the point `(x, y, z)` goes to the point at height `z` over the point of
the half-plane with polar radius `exp ((x + y) / 8)` and polar angle `(y - x) / 8`.  The two
edges `y - x = ± 4 π` of the strip go to the two halves of the boundary line. -/
def wrap (T : Set (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {q | ∃ p ∈ T, |p 1 - p 0| ≤ 4 * Real.pi ∧ q.2 = p 2 ∧
    q.1.val 0 = Real.exp ((p 0 + p 1) / 8) * Real.cos ((p 1 - p 0) / 8) ∧
    q.1.val 1 = Real.exp ((p 0 + p 1) / 8) * Real.sin ((p 1 - p 0) / 8)}

theorem wrap_eq (T : Set (EuclideanSpace ℝ (Fin 3))) : wrap T = chartMap '' (T ∩ slantStrip) := by
  ext q
  exact mem_image_chartMap_iff.symm

/-- Two arcs of the half-plane with the four marked points which cross once: the standard
crossing of two flat bands, cut off by the strip and wrapped around the origin.  The band along
the first axis and the band along the second axis each run from one edge of the strip to the
other, so each has its two ends on the boundary line. -/
def crossArcs : MarkedLink (𝓡∂ 2) fourPoints :=
  ⟨wrap crossingTangle, (wrap_eq _).symm ▸ isMarkedLink_crossingTangle⟩

/-- The `0`-smoothing of the two crossing arcs: the standard `0`-smoothing, cut off by the strip
and wrapped around the origin, two arcs which do not cross. -/
def zeroArcs : MarkedLink (𝓡∂ 2) fourPoints :=
  ⟨wrap zeroSmoothing, (wrap_eq _).symm ▸ isMarkedLink_zeroSmoothing⟩

/-- The `∞`-smoothing of the two crossing arcs: the standard `∞`-smoothing, cut off by the strip
and wrapped around the origin, two arcs which do not cross. -/
def inftyArcs : MarkedLink (𝓡∂ 2) fourPoints :=
  ⟨wrap inftySmoothing, (wrap_eq _).symm ▸ isMarkedLink_inftySmoothing⟩

/-- The two crossing arcs and their two smoothings form a skein triple of the half-plane with
the four marked points. -/
theorem isSkeinTriple_crossArcs :
    MarkedLink.IsSkeinTriple halfPlaneOrientation crossArcs zeroArcs inftyArcs :=
  isSkeinTriple_crossing (wrap_eq _) (wrap_eq _) (wrap_eq _)

/-- An explicit skein relation at a crossing of two arcs, in the half-plane with four marked
points: the two crossing arcs minus `A` times their `0`-smoothing minus `A⁻¹` times their
`∞`-smoothing.  Each of the three links has a point over every one of the four marked points:
they are made of bands with ends. -/
theorem skeinExpression_crossArcs (R : Type*) [CommRing R] (A : Rˣ) :
    Finsupp.single (MarkedLinkClass.mk crossArcs) 1 -
          (A : R) • Finsupp.single (MarkedLinkClass.mk zeroArcs) 1 -
          ((A⁻¹ : Rˣ) : R) • Finsupp.single (MarkedLinkClass.mk inftyArcs) 1 ∈
        markedSkeinRelators halfPlaneOrientation fourPoints R A ∧
      ∀ b ∈ fourPoints, (b, (0 : ℝ)) ∈ crossArcs.1 ∧ (b, (0 : ℝ)) ∈ zeroArcs.1 ∧
        (b, (0 : ℝ)) ∈ inftyArcs.1 := by
  have key : ∀ T : Set (EuclideanSpace ℝ (Fin 3)), outerStubs ⊆ T → ∀ b ∈ fourPoints,
      (b, (0 : ℝ)) ∈ wrap T := by
    intro T hT b hb
    rw [wrap_eq]
    exact mem_image_chartMap_of_mem_markedCross hb hT
  exact ⟨skeinExpression_mem R A isSkeinTriple_crossArcs, fun b hb =>
    ⟨key _ outerStubs_subset_crossingTangle b hb, key _ outerStubs_subset_zeroSmoothing b hb,
      key _ outerStubs_subset_inftySmoothing b hb⟩⟩

end CrossingArcs

section Chirality

/-- A primitive twelfth root of unity, as asked for below: the unit `2` of the field with
thirteen elements satisfies `A⁴ - A² + 1 = 0` and `A⁶ ≠ 1`. -/
theorem exists_unit_twelfth_root :
    ∃ A : (ZMod 13)ˣ, (A : ZMod 13) ^ 4 - (A : ZMod 13) ^ 2 + 1 = 0 ∧ (A : ZMod 13) ^ 6 ≠ 1 :=
  ⟨Units.mkOfMulEqOne 2 7 (by decide), by decide, by decide⟩

/-- The skein relations tell `A` from `A⁻¹`, that is, which smoothing carries `A`.  Let `A` be
a primitive twelfth root of unity of the ring: `A⁴ - A² + 1 = 0` and `A⁶ ≠ 1`.  For every
skein triple `(L₊, L₀, L∞)` of links of the closed half-plane without marked points, the skein
expression with `A` and `A⁻¹` exchanged, `L₊ - A⁻¹ L₀ - A L∞`, is not a combination of skein
relations.  The thickened half-plane lies in `ℝ³`, where the linear functional
`[L] ↦ (-1) ^ c (-A³) ^ σ`, with `c` the number of components of `L` and `σ` its total
self-linking number modulo `4`, respects the skein relations and takes opposite values on the
two smoothings of a crossing. -/
theorem swappedExpression_notMem_span (R : Type*) [CommRing R] (A : Rˣ)
    (hA : (A : R) ^ 4 - (A : R) ^ 2 + 1 = 0) (h6 : (A : R) ^ 6 ≠ 1)
    {Lp L0 Li : MarkedLink (𝓡∂ 2) (∅ : Set (EuclideanHalfSpace 2))}
    (h : MarkedLink.IsSkeinTriple halfPlaneOrientation Lp L0 Li) :
    Finsupp.single (MarkedLinkClass.mk Lp) (1 : R) -
        ((A⁻¹ : Rˣ) : R) • Finsupp.single (MarkedLinkClass.mk L0) 1 -
        (A : R) • Finsupp.single (MarkedLinkClass.mk Li) 1 ∉
      Submodule.span R
        (markedSkeinRelators halfPlaneOrientation (∅ : Set (EuclideanHalfSpace 2)) R A) :=
  swapped_skeinExpression_notMem_span R A hA h6 h

/-- An instance: over the field with thirteen elements at a primitive twelfth root of unity
(as `A = 2`), the kink of the half-plane without marked points minus `A⁻¹` times its
`0`-smoothing minus `A` times its `∞`-smoothing is not a combination of skein relations,
whereas the same expression with `A` on the `0`-smoothing is a skein relation
(`skeinExpression_kinkLink`). -/
theorem swappedExpression_kinkLink_notMem_span (A : (ZMod 13)ˣ)
    (hA : (A : ZMod 13) ^ 4 - (A : ZMod 13) ^ 2 + 1 = 0) (h6 : (A : ZMod 13) ^ 6 ≠ 1) :
    Finsupp.single (MarkedLinkClass.mk (kinkLink ∅)) (1 : ZMod 13) -
        ((A⁻¹ : (ZMod 13)ˣ) : ZMod 13) • Finsupp.single (MarkedLinkClass.mk (kinkZeroLink ∅)) 1 -
        (A : ZMod 13) • Finsupp.single (MarkedLinkClass.mk (kinkInftyLink ∅)) 1 ∉
      Submodule.span (ZMod 13)
        (markedSkeinRelators halfPlaneOrientation (∅ : Set (EuclideanHalfSpace 2)) (ZMod 13)
          A) :=
  swappedExpression_notMem_span (ZMod 13) A hA h6 (isSkeinTriple_kinkLink ∅)

end Chirality

end Skein.MarkedLinkMonoidSanity
