/-
Tests for the product of the coarser stated skein module of a surface.
-/
import Canon.Skein.TangleAlgebra
import Canon.Skein.MullerAlgebra.Sanity
import Canon.Skein.Stated
import Canon.Lemmas.Skein.TangleAlgebra
import Canon.Lemmas.Skein.TangleEndOrder
import Canon.Lemmas.Skein.StackAbove
import Canon.Lemmas.Skein.TangleUnionAbove
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `Skein.CoarseStatedSkein.mul`

* Properties: the product of the stated skeins of two stated tangles of a surface is the stated
  skein of the first stacked above the second, the stack being given explicitly: the first tangle
  is moved to the positive heights by `t ↦ exp t`, the second to the negative heights by
  `t ↦ -exp (-t)`, and the ends keep their states.  In the form of the sources: when every point
  of the first tangle is higher than every point of the second, the product is the stated skein
  of their union, so the two changes of height play no role.  The product is the product of the
  ring structure, it is associative, and the stated skein of the empty tangle is a unit on both
  sides; the structure map of the algebra sends a scalar to the corresponding multiple of the
  stated skein of the empty tangle.
* The lift to the quotient is the only one possible: a bilinear map that sends two tangles, the
  first above the second, to their union is the stacking product.
* The first factor is on top, and the product is not commutative.  When the boundary of the
  surface is connected and `A + A⁻¹ = 1`, there is a linear form with the value `1` on the stated
  skeins of the tangles having an end in the state `l` above all ends in the state `l'`, and `0`
  on those of the other tangles.  On the product of a tangle with ends in the state `l` and a
  tangle with ends in the state `l'` it takes the value `1`, and on the product in the other
  order the value `0`.
* Real examples, in the half-plane, the tangles being given by explicit sets of points: the
  U-turn with both ends in the state `+` and the U-turn with both ends in the state `-` do not
  commute over the integers modulo `3` at `A = -1`; the stated skein of the empty tangle is
  idempotent.  For two U-turns at explicit heights, one above the other, the product is the
  stated skein of their union when the upper one is the first factor, and not in general when it
  is the second.
* The general stacking product beneath, for any end locus and any labels: for tangles without
  states and with ends over marked points it covers the stacking product of the skein algebra of
  the marked surface.
-/

namespace Skein.TangleAlgebraSanity

open scoped Manifold ContDiff
open Set

/-! ### Properties -/

section Properties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (A : Rˣ)

/-- The product of the stated skeins of two stated tangles is the stated skein of the first
stacked above the second: the tangle whose points are those of the first, moved to the positive
heights by `t ↦ exp t`, and those of the second, moved to the negative heights by
`t ↦ -exp (-t)`, the ends keeping their states. -/
theorem mul_mk_mk (T₁ T₂ T : StatedSurfaceTangle I S)
    (hT : T.1.1 = Prod.map id Real.exp '' T₁.1.1 ∪
      Prod.map id (fun t : ℝ => -Real.exp (-t)) '' T₂.1.1)
    (hT' : ∀ l, T.1.2 l = Prod.map id Real.exp '' T₁.1.2 l ∪
      Prod.map id (fun t : ℝ => -Real.exp (-t)) '' T₂.1.2 l) :
    CoarseStatedSkein.mul o R A (CoarseStatedSkein.mk o R A T₁) (CoarseStatedSkein.mk o R A T₂) =
      CoarseStatedSkein.mk o R A T := by
  obtain rfl : T = T₁.stack T₂ := Subtype.ext (Prod.ext hT (funext hT'))
  exact TangleSkein.mk_mul_mk o (I.boundary S) ℤˣ R A T₁ T₂

/-- The stack of two stated tangles is a stated tangle. -/
theorem exists_mul_mk_mk (T₁ T₂ : StatedSurfaceTangle I S) :
    ∃ T : StatedSurfaceTangle I S,
      T.1.1 = Prod.map id Real.exp '' T₁.1.1 ∪
        Prod.map id (fun t : ℝ => -Real.exp (-t)) '' T₂.1.1 ∧
      (∀ l, T.1.2 l = Prod.map id Real.exp '' T₁.1.2 l ∪
        Prod.map id (fun t : ℝ => -Real.exp (-t)) '' T₂.1.2 l) ∧
      CoarseStatedSkein.mul o R A (CoarseStatedSkein.mk o R A T₁) (CoarseStatedSkein.mk o R A T₂) =
        CoarseStatedSkein.mk o R A T :=
  ⟨T₁.stack T₂, rfl, fun _ => rfl, TangleSkein.mk_mul_mk o (I.boundary S) ℤˣ R A T₁ T₂⟩

/-- The product of the ring structure is the stacking product. -/
theorem mul_eq_mul (x y : CoarseStatedSkein o R A) : CoarseStatedSkein.mul o R A x y = x * y :=
  rfl

/-- **The product as the sources define it.**  If every point of the stated tangle `T₁` is higher
than every point of the stated tangle `T₂`, and `T` is the stated tangle made of the two, each
end with its state, then the product of the stated skeins of `T₁` and `T₂` is the stated skein of
`T`: the product of two tangles, the first of which lies above the second, is their union.  So
the product does not depend on the two changes of height by which the definition stacks. -/
theorem mul_mk_mk_of_lt (T₁ T₂ T : StatedSurfaceTangle I S)
    (h : ∀ p ∈ T₁.1.1, ∀ p' ∈ T₂.1.1, p'.2 < p.2) (hT : T.1.1 = T₁.1.1 ∪ T₂.1.1)
    (hT' : ∀ l, T.1.2 l = T₁.1.2 l ∪ T₂.1.2 l) :
    CoarseStatedSkein.mul o R A (CoarseStatedSkein.mk o R A T₁) (CoarseStatedSkein.mk o R A T₂) =
      CoarseStatedSkein.mk o R A T := by
  have hiso : (T₁.stack T₂).IsotopicB T := StatedTangle.stack_isotopic_union
    (fun p hp p' hp' _ => h p hp p' hp') (fun p hp p' hp' _ _ _ => h p hp p' hp')
    (Prod.ext hT (funext hT'))
  rw [mul_eq_mul, TangleSkein.mk_mul_mk]
  change TangleSkein.mk o (I.boundary S) ℤˣ R A (T₁.stack T₂) =
    TangleSkein.mk o (I.boundary S) ℤˣ R A T
  unfold TangleSkein.mk
  rw [Quot.sound hiso]

/-- **The product is determined by the unions of tangles in separated heights.**  A bilinear map
that sends the stated skeins of two stated tangles, the first above the second, to the stated
skein of their union is the stacking product: every pair of stated skeins is spanned by such
pairs, each tangle being isotopic to one at positive and to one at negative heights. -/
theorem eq_mul_of_forall_lt
    (μ : CoarseStatedSkein o R A →ₗ[R] CoarseStatedSkein o R A →ₗ[R] CoarseStatedSkein o R A)
    (hμ : ∀ T₁ T₂ T : StatedSurfaceTangle I S, (∀ p ∈ T₁.1.1, ∀ p' ∈ T₂.1.1, p'.2 < p.2) →
      T.1.1 = T₁.1.1 ∪ T₂.1.1 → (∀ l, T.1.2 l = T₁.1.2 l ∪ T₂.1.2 l) →
      μ (CoarseStatedSkein.mk o R A T₁) (CoarseStatedSkein.mk o R A T₂) =
        CoarseStatedSkein.mk o R A T) :
    μ = CoarseStatedSkein.mul o R A := by
  refine TangleSkein.linearMap_ext o _ ℤˣ R A fun T₁ =>
    TangleSkein.linearMap_ext o _ ℤˣ R A fun T₂ => ?_
  let U₁ := T₁.stack (StatedTangle.empty I (I.boundary S) ℤˣ)
  let U₂ := (StatedTangle.empty I (I.boundary S) ℤˣ).stack T₂
  have e₁ : CoarseStatedSkein.mk o R A U₁ = CoarseStatedSkein.mk o R A T₁ :=
    congrArg (fun c => (Submodule.Quotient.mk (Finsupp.single c 1) :
      TangleSkein o (I.boundary S) ℤˣ R A)) (Quot.sound (StatedTangle.stack_empty_isotopic T₁))
  have e₂ : CoarseStatedSkein.mk o R A U₂ = CoarseStatedSkein.mk o R A T₂ :=
    congrArg (fun c => (Submodule.Quotient.mk (Finsupp.single c 1) :
      TangleSkein o (I.boundary S) ℤˣ R A)) (Quot.sound (StatedTangle.empty_stack_isotopic T₂))
  have hlt : ∀ p ∈ U₁.1.1, ∀ p' ∈ U₂.1.1, p'.2 < p.2 := by
    rintro p (⟨q, -, rfl⟩ | ⟨q, hq, -⟩) p' (⟨q', hq', -⟩ | ⟨q', -, rfl⟩)
    · exact absurd hq' (notMem_empty q')
    · exact (Height.down_neg q'.2).trans (Height.up_pos q.2)
    · exact absurd hq (notMem_empty q)
    · exact absurd hq (notMem_empty q)
  obtain ⟨U, hU, hU'⟩ := StatedTangle.exists_union_of_forall_lt U₁ U₂ hlt
  change μ (CoarseStatedSkein.mk o R A T₁) (CoarseStatedSkein.mk o R A T₂) =
    CoarseStatedSkein.mul o R A (CoarseStatedSkein.mk o R A T₁) (CoarseStatedSkein.mk o R A T₂)
  rw [← e₁, ← e₂, hμ U₁ U₂ U hlt hU hU', mul_mk_mk_of_lt o R A U₁ U₂ U hlt hU hU']

/-- The stacking product is associative. -/
theorem mul_mul (x y z : CoarseStatedSkein o R A) :
    CoarseStatedSkein.mul o R A (CoarseStatedSkein.mul o R A x y) z =
      CoarseStatedSkein.mul o R A x (CoarseStatedSkein.mul o R A y z) :=
  mul_assoc x y z

omit [FiniteDimensional ℝ E] in
/-- A stated tangle without points is the empty tangle. -/
theorem eq_empty {T₀ : StatedSurfaceTangle I S} (hT₀ : T₀.1.1 = ∅) :
    T₀ = StatedTangle.empty I (I.boundary S) ℤˣ :=
  StatedTangle.eq_empty_of_fst_eq_empty hT₀

/-- The class of the empty tangle is a unit of the stacking product on both sides. -/
theorem mk_empty_mul (T₀ : StatedSurfaceTangle I S) (hT₀ : T₀.1.1 = ∅)
    (x : CoarseStatedSkein o R A) :
    CoarseStatedSkein.mul o R A (CoarseStatedSkein.mk o R A T₀) x = x ∧
      CoarseStatedSkein.mul o R A x (CoarseStatedSkein.mk o R A T₀) = x := by
  obtain rfl := eq_empty hT₀
  exact ⟨one_mul x, mul_one x⟩

/-- The unit of the ring structure is the class of the empty tangle, and every product with it
is computed by the stacking product. -/
theorem one_eq_mk (T₀ : StatedSurfaceTangle I S) (hT₀ : T₀.1.1 = ∅) (x : CoarseStatedSkein o R A) :
    (1 : CoarseStatedSkein o R A) = CoarseStatedSkein.mk o R A T₀ ∧
      CoarseStatedSkein.mul o R A 1 x = x := by
  obtain rfl := eq_empty hT₀
  exact ⟨rfl, one_mul x⟩

/-- The structure map of the algebra sends a scalar `r` to `r` times the class of the empty
tangle, and the product with it is the scalar multiple. -/
theorem algebraMap_mul (T₀ : StatedSurfaceTangle I S) (hT₀ : T₀.1.1 = ∅) (r : R)
    (x : CoarseStatedSkein o R A) :
    algebraMap R (CoarseStatedSkein o R A) r = r • CoarseStatedSkein.mk o R A T₀ ∧
      CoarseStatedSkein.mul o R A (algebraMap R (CoarseStatedSkein o R A) r) x = r • x := by
  obtain rfl := eq_empty hT₀
  refine ⟨TangleSkein.algebraMap_apply o (I.boundary S) ℤˣ R A r, ?_⟩
  rw [mul_eq_mul, ← Algebra.smul_def]

open Classical in
/-- **The first factor is on top.**  If a linear form takes the value `1` on the stated skeins of
the tangles having an end in the state `l` above all ends in the state `l'`, and `0` on those of
the other tangles, then it takes the value `1` on the product of a tangle with ends in the state
`l` and none in the state `l'` with a tangle with ends in the state `l'` and none in the state
`l`, and the value `0` on the product in the other order. -/
theorem linear_mul_mk_mk (l l' : ℤˣ) (F : CoarseStatedSkein o R A →ₗ[R] R)
    (hF : ∀ T : StatedSurfaceTangle I S, F (CoarseStatedSkein.mk o R A T) =
      if ∃ p ∈ T.1.2 l, ∀ p' ∈ T.1.2 l', p'.2 < p.2 then 1 else 0)
    (T₁ T₂ : StatedSurfaceTangle I S) (h₁ : (T₁.1.2 l).Nonempty) (h₁' : T₁.1.2 l' = ∅)
    (h₂ : T₂.1.2 l = ∅) (h₂' : (T₂.1.2 l').Nonempty) :
    F (CoarseStatedSkein.mul o R A (CoarseStatedSkein.mk o R A T₁)
        (CoarseStatedSkein.mk o R A T₂)) = 1 ∧
      F (CoarseStatedSkein.mul o R A (CoarseStatedSkein.mk o R A T₂)
        (CoarseStatedSkein.mk o R A T₁)) = 0 := by
  rw [mul_eq_mul, mul_eq_mul, TangleSkein.mk_mul_mk, TangleSkein.mk_mul_mk, hF, hF]
  exact ⟨if_pos (StatedTangle.hasEndAbove_stack h₁ h₁'),
    if_neg (StatedTangle.not_hasEndAbove_stack h₂ h₂')⟩

open Classical in
/-- When the boundary of the surface is connected and `A + A⁻¹ = 1`, such a linear form exists:
the height order of ends in different states cannot change in an isotopy.  Hence, over a
nontrivial ring, the stacking product is not commutative. -/
theorem exists_linear_mul_mk_mk_ne [Nontrivial R] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (hX : IsPreconnected (I.boundary S)) {l l' : ℤˣ} (hl : l ≠ l') (T₁ T₂ : StatedSurfaceTangle I S)
    (h₁ : (T₁.1.2 l).Nonempty) (h₁' : T₁.1.2 l' = ∅) (h₂ : T₂.1.2 l = ∅)
    (h₂' : (T₂.1.2 l').Nonempty) :
    (∃ F : CoarseStatedSkein o R A →ₗ[R] R, ∀ T : StatedSurfaceTangle I S,
      F (CoarseStatedSkein.mk o R A T) =
        if ∃ p ∈ T.1.2 l, ∀ p' ∈ T.1.2 l', p'.2 < p.2 then 1 else 0) ∧
      CoarseStatedSkein.mul o R A (CoarseStatedSkein.mk o R A T₁) (CoarseStatedSkein.mk o R A T₂) ≠
        CoarseStatedSkein.mul o R A (CoarseStatedSkein.mk o R A T₂)
          (CoarseStatedSkein.mk o R A T₁) := by
  have hF := TangleSkein.endAboveFunctional_mk o hX hl hA
  refine ⟨⟨TangleSkein.endAboveFunctional o hX hl hA, hF⟩, fun h => ?_⟩
  obtain ⟨e1, e0⟩ := linear_mul_mk_mk o R A l l' _ hF T₁ T₂ h₁ h₁' h₂ h₂'
  rw [h, e0] at e1
  exact zero_ne_one e1

/-- The general stacking product, for tangles without states and with ends over a set `P` of
marked points, covers the stacking product of the skein algebra of the marked surface: the map
which sends the class of a tangle in the skein module of tangles to its class in the skein module
of the marked surface is surjective and carries the one product to the other. -/
theorem exists_linearMap_mullerSkein (P : Set S) :
    ∃ π : TangleSkein o P Unit R A →ₗ[R] MullerSkein o P R A, Function.Surjective π ∧
      (∀ T, π (TangleSkein.mk o P Unit R A T) = MullerSkein.mk o P R A T) ∧
      ∀ x y, π (TangleSkein.mul o P Unit R A x y) = MullerSkein.mul o P R A (π x) (π y) := by
  obtain ⟨π, hπ, hmk, hmul⟩ := MullerAlgebraSanity.exists_algHom_tangleSkein o P R A
  exact ⟨π.toLinearMap, hπ, hmk, hmul⟩

end Properties

/-! ### Examples in the half-plane -/

section Examples

/-- The band of half-width `r` standing vertically over the curve `t ↦ (t (1 - t), g t)`,
`0 ≤ t ≤ 1`, of the half-plane, at the heights `η t`: the curve leaves the boundary point
`(0, g 0)` at the height `η 0` and reaches the boundary point `(0, g 1)` at the height `η 1`. -/
def archBand (g η : ℝ → ℝ) (r : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
    p.1.val 0 = t * (1 - t) ∧ p.1.val 1 = g t ∧ p.2 = η t + r * s}

/-- The U-turn, the arc over the curve `t ↦ (t (1 - t), t)` from the boundary point `(0, 0)` at
height `0` to the boundary point `(0, 1)` at height `2`, is a stated tangle of the half-plane
with both ends in the state `ε`. -/
theorem exists_uTurn (ε : ℤˣ) :
    ∃ T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
      T.1.1 = archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∧ T.1.2 (-ε) = ∅ := by
  have hε : ε ≠ -ε := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> decide
  exact ⟨uTurnTangle 0 2 (by norm_num) ε ε, MarkedHalfPlane.arcTangle_arch_fst _ ε ε,
    arcTangle_snd_eq_empty _ (by simp [hε])⟩

/-- A stated tangle over the U-turn has an end in each state that is not excluded. -/
theorem nonempty_ends_of_uTurn (ε : ℤˣ)
    (T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2))
    (hT : T.1.1 = archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2))
    (hε : T.1.2 (-ε) = ∅) : (T.1.2 ε).Nonempty := by
  have hp : ((HalfPlaneBand.pt 0 0, 0) : EuclideanHalfSpace 2 × ℝ) ∈
      T.1.1 ∩ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := by
    constructor
    · rw [hT]
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨by norm_num, by norm_num⟩, ?_, ?_, by norm_num⟩
      · rw [HalfPlaneBand.pt_val_zero]
        norm_num
      · exact HalfPlaneBand.pt_val_one 0 0
    · rw [TangleStack.mem_boundary_prod_real_iff, Manifold.mem_boundary_euclideanHalfSpace_iff,
        HalfPlaneBand.pt_val_zero, max_self]
  rw [← T.iUnion_ends_eq_inter_boundary] at hp
  obtain ⟨δ, hδ⟩ := hp
  by_cases e : δ = ε
  · exact ⟨_, e ▸ hδ⟩
  · have e' : δ = -ε := by
      rcases Int.units_eq_one_or δ with rfl | rfl <;>
        rcases Int.units_eq_one_or ε with rfl | rfl <;> simp at e ⊢
    rw [e', hε] at hδ
    exact absurd hδ (notMem_empty _)

/-- Over the integers modulo `3` at `A = -1`, the U-turn with both ends in the state `+` and the
U-turn with both ends in the state `-` do not commute. -/
theorem exists_mul_mk_uTurn_ne :
    ∃ T₁ T₂ : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
      T₁.1.1 = archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∧ T₁.1.2 (-1) = ∅ ∧
      T₂.1.1 = archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∧ T₂.1.2 1 = ∅ ∧
      CoarseStatedSkein.mul halfPlaneOrientation (ZMod 3) (-1)
          (CoarseStatedSkein.mk halfPlaneOrientation (ZMod 3) (-1) T₁)
          (CoarseStatedSkein.mk halfPlaneOrientation (ZMod 3) (-1) T₂) ≠
        CoarseStatedSkein.mul halfPlaneOrientation (ZMod 3) (-1)
          (CoarseStatedSkein.mk halfPlaneOrientation (ZMod 3) (-1) T₂)
          (CoarseStatedSkein.mk halfPlaneOrientation (ZMod 3) (-1) T₁) := by
  obtain ⟨T₁, h₁, h₁'⟩ := exists_uTurn 1
  obtain ⟨T₂, h₂, h₂'⟩ := exists_uTurn (-1)
  rw [neg_neg] at h₂'
  exact ⟨T₁, T₂, h₁, h₁', h₂, h₂', (exists_linear_mul_mk_mk_ne halfPlaneOrientation
    (ZMod 3) (-1) (by decide) isPreconnected_boundary_halfPlane (by decide) T₁ T₂
    (nonempty_ends_of_uTurn 1 T₁ h₁ h₁') h₁' h₂'
    (nonempty_ends_of_uTurn (-1) T₂ h₂ (by rw [neg_neg]; exact h₂'))).2⟩

/-- The heights of the points of an arch band with heights going linearly from `a` to `a + 2`
and half-width `1 / 2` lie between `a - 1 / 2` and `a + 5 / 2`. -/
theorem height_of_mem_archBand (a : ℝ) {p : EuclideanHalfSpace 2 × ℝ}
    (hp : p ∈ archBand (fun t => t) (fun t => a + ((a + 2) - a) * t) (1 / 2)) :
    a - 1 / 2 ≤ p.2 ∧ p.2 ≤ a + 5 / 2 := by
  obtain ⟨t, ⟨t0, t1⟩, s, ⟨s0, s1⟩, -, -, h⟩ := hp
  rw [h]
  constructor <;> nlinarith

/-- **A computed product.**  The U-turn from height `5` to height `7` times the U-turn from height
`0` to height `2`, with any states, is the stated skein of their union, left at those heights. -/
theorem mul_mk_uTurn_eq_union (R : Type*) [CommRing R] (A : Rˣ)
    (T₁ T₂ T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2))
    (h₁ : T₁.1.1 = archBand (fun t => t) (fun t => 5 + ((5 + 2) - 5) * t) (1 / 2))
    (h₂ : T₂.1.1 = archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2))
    (hT : T.1.1 = T₁.1.1 ∪ T₂.1.1) (hT' : ∀ l, T.1.2 l = T₁.1.2 l ∪ T₂.1.2 l) :
    CoarseStatedSkein.mul halfPlaneOrientation R A
      (CoarseStatedSkein.mk halfPlaneOrientation R A T₁)
      (CoarseStatedSkein.mk halfPlaneOrientation R A T₂) =
        CoarseStatedSkein.mk halfPlaneOrientation R A T := by
  refine mul_mk_mk_of_lt halfPlaneOrientation R A T₁ T₂ T (fun p hp p' hp' => ?_) hT hT'
  rw [h₁] at hp
  rw [h₂] at hp'
  have h := height_of_mem_archBand 5 hp
  have h' := height_of_mem_archBand 0 (p := p') (by simpa using hp')
  linarith

/-- The two U-turns and their union exist, and over the integers modulo `3` at `A = -1` the
product in the other order is not the union: the lower tangle would be stacked above. -/
theorem exists_mul_mk_uTurn_eq_union :
    ∃ T₁ T₂ T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
      T₁.1.1 = archBand (fun t => t) (fun t => 5 + ((5 + 2) - 5) * t) (1 / 2) ∧
      T₁.1.2 (-1) = ∅ ∧
      T₂.1.1 = archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∧ T₂.1.2 1 = ∅ ∧
      T.1.1 = T₁.1.1 ∪ T₂.1.1 ∧ (∀ l, T.1.2 l = T₁.1.2 l ∪ T₂.1.2 l) ∧
      CoarseStatedSkein.mul halfPlaneOrientation (ZMod 3) (-1)
          (CoarseStatedSkein.mk halfPlaneOrientation (ZMod 3) (-1) T₂)
          (CoarseStatedSkein.mk halfPlaneOrientation (ZMod 3) (-1) T₁) ≠
        CoarseStatedSkein.mk halfPlaneOrientation (ZMod 3) (-1) T := by
  have h₁ : (uTurnTangle 5 (5 + 2) (by norm_num) (1 : ℤˣ) 1).1.1 =
      archBand (fun t => t) (fun t => 5 + ((5 + 2) - 5) * t) (1 / 2) :=
    MarkedHalfPlane.arcTangle_arch_fst _ 1 1
  have h₂ : (uTurnTangle 0 2 (by norm_num) (-1 : ℤˣ) (-1)).1.1 =
      archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) :=
    MarkedHalfPlane.arcTangle_arch_fst _ (-1) (-1)
  have h₁' : (uTurnTangle 5 (5 + 2) (by norm_num) (1 : ℤˣ) 1).1.2 (-1) = ∅ :=
    arcTangle_snd_eq_empty _ (by decide)
  have h₂' : (uTurnTangle 0 2 (by norm_num) (-1 : ℤˣ) (-1)).1.2 1 = ∅ :=
    arcTangle_snd_eq_empty _ (by decide)
  obtain ⟨T, hT, hT'⟩ := StatedTangle.exists_union_of_forall_lt
    (uTurnTangle 5 (5 + 2) (by norm_num) (1 : ℤˣ) 1)
    (uTurnTangle 0 2 (by norm_num) (-1 : ℤˣ) (-1)) (fun p hp p' hp' => by
      rw [h₁] at hp
      rw [h₂] at hp'
      have h := height_of_mem_archBand 5 hp
      have h' := height_of_mem_archBand 0 (p := p') (by simpa using hp')
      linarith)
  refine ⟨_, _, T, h₁, h₁', h₂, h₂', hT, hT', fun h => ?_⟩
  rw [← mul_mk_uTurn_eq_union (ZMod 3) (-1) _ _ T h₁ h₂ hT hT'] at h
  exact (exists_linear_mul_mk_mk_ne halfPlaneOrientation (ZMod 3) (-1) (by decide)
    isPreconnected_boundary_halfPlane (show (1 : ℤˣ) ≠ -1 by decide) _ _
    (arcTangle_snd_nonempty _ 1) h₁' h₂' (arcTangle_snd_nonempty _ (-1))).2 h.symm

open Classical in
/-- **The first factor is on top.**  In the half-plane over the integers modulo `3` at `A = -1`
there is a linear form with the value `1` on the classes of the tangles having an end in the
state `+` above all ends in the state `-`, and `0` on the classes of the other tangles; on the
product of the U-turn with ends in the state `+` and the U-turn with ends in the state `-` it
takes the value `1`, and on the product in the other order the value `0`. -/
theorem exists_linear_mul_mk_uTurn :
    ∃ F : CoarseStatedSkein halfPlaneOrientation (ZMod 3) (-1) →ₗ[ZMod 3] ZMod 3,
      ∃ T₁ T₂ : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
      (∀ T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
        F (CoarseStatedSkein.mk halfPlaneOrientation (ZMod 3) (-1) T) =
          if ∃ p ∈ T.1.2 1, ∀ p' ∈ T.1.2 (-1), p'.2 < p.2 then 1 else 0) ∧
      T₁.1.1 = archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∧
      (T₁.1.2 1).Nonempty ∧ T₁.1.2 (-1) = ∅ ∧
      T₂.1.1 = archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∧
      T₂.1.2 1 = ∅ ∧ (T₂.1.2 (-1)).Nonempty ∧
      F (CoarseStatedSkein.mul halfPlaneOrientation (ZMod 3) (-1)
          (CoarseStatedSkein.mk halfPlaneOrientation (ZMod 3) (-1) T₁)
          (CoarseStatedSkein.mk halfPlaneOrientation (ZMod 3) (-1) T₂)) = 1 ∧
      F (CoarseStatedSkein.mul halfPlaneOrientation (ZMod 3) (-1)
          (CoarseStatedSkein.mk halfPlaneOrientation (ZMod 3) (-1) T₂)
          (CoarseStatedSkein.mk halfPlaneOrientation (ZMod 3) (-1) T₁)) = 0 := by
  obtain ⟨T₁, h₁, h₁'⟩ := exists_uTurn 1
  obtain ⟨T₂, h₂, h₂'⟩ := exists_uTurn (-1)
  rw [neg_neg] at h₂'
  have n₁ := nonempty_ends_of_uTurn 1 T₁ h₁ h₁'
  have n₂ := nonempty_ends_of_uTurn (-1) T₂ h₂ (by rw [neg_neg]; exact h₂')
  obtain ⟨⟨F, hF⟩, -⟩ := exists_linear_mul_mk_mk_ne halfPlaneOrientation (ZMod 3) (-1) (by decide)
    isPreconnected_boundary_halfPlane (show (1 : ℤˣ) ≠ -1 by decide) T₁ T₂ n₁ h₁' h₂' n₂
  obtain ⟨e₁, e₂⟩ := linear_mul_mk_mk halfPlaneOrientation (ZMod 3) (-1) 1 (-1) F hF T₁ T₂
    n₁ h₁' h₂' n₂
  exact ⟨F, T₁, T₂, hF, h₁, n₁, h₁', h₂, h₂', n₂, e₁, e₂⟩

/-- The class of the empty tangle of the half-plane is idempotent. -/
theorem mul_mk_empty_mk_empty (R : Type*) [CommRing R] (A : Rˣ)
    (T₀ : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2))
    (hT₀ : T₀.1.1 = ∅) :
    CoarseStatedSkein.mul halfPlaneOrientation R A
      (CoarseStatedSkein.mk halfPlaneOrientation R A T₀)
      (CoarseStatedSkein.mk halfPlaneOrientation R A T₀) =
        CoarseStatedSkein.mk halfPlaneOrientation R A T₀ :=
  (mk_empty_mul halfPlaneOrientation R A T₀ hT₀ _).1

end Examples

end Skein.TangleAlgebraSanity
