/-
The stacking product of boundary tangles and the monoid of their isotopy classes.
-/
import Canon.Skein.BoundaryTangle
import Canon.Lemmas.Skein.TangleStack

/-!
# Stacking boundary tangles

Two boundary tangles in a thickened surface `S × ℝ` are multiplied by placing the first above
the second: the first is pushed to the positive heights, the second to the negative heights, and
the product is the union.  Up to isotopy this product is associative, and the empty tangle is a
unit for it, so the isotopy classes of stated boundary tangles form a monoid.  This holds for
every end locus and every type of labels.

## Main definitions

* `Skein.StatedTangle.empty I X L`: the empty tangle.
* `Skein.StatedTangle.stack T₁ T₂`: the tangle `T₁` placed above the tangle `T₂`.
* the instance `Monoid (Skein.StatedTangle.Class I X L)`: the product of two classes is the class
  of the first placed above the second, and the unit is the class of the empty tangle.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S}
  {L : Type*}

namespace StatedTangle

variable (I X L) in
/-- The empty stated tangle: no components and no ends. -/
def empty : StatedTangle I X L :=
  ⟨(∅, fun _ => ∅), TangleStack.isStatedTangle_empty⟩

/-- The stack of two stated boundary tangles, the first above the second: the band set of `T₁` is
pushed to the positive heights by `(x, t) ↦ (x, exp t)`, the band set of `T₂` to the negative
heights by `(x, t) ↦ (x, -exp (-t))`, and the stack is the union of the two; an end of the stack
carries the label that it had in `T₁` or in `T₂`.  The two height changes are increasing, so the
stack is again a stated boundary tangle.  Up to isotopy, stacking is associative, the empty
tangle is a unit for it, and the stack depends only on the isotopy classes of the two tangles;
the products of the skein algebras of tangles are induced by it.

The thickened surface is `S × ℝ`, so the two height changes take the place of the isotopies into
`S × (1/2, 1)` and `S × (0, 1/2)` of the sources (Lê, *Triangular decomposition of skein
algebras*, p. 7 and p. 28). -/
def stack (T₁ T₂ : StatedTangle I X L) : StatedTangle I X L :=
  ⟨(Prod.map id Height.up '' T₁.1.1 ∪ Prod.map id Height.down '' T₂.1.1,
    fun l => Prod.map id Height.up '' T₁.1.2 l ∪ Prod.map id Height.down '' T₂.1.2 l),
    TangleStack.isStatedTangle_layers T₁.2 T₂.2 Height.contDiff_up Height.deriv_up_pos
      Height.contDiff_down Height.deriv_down_pos Height.up_ne_down⟩

/-- Isotopic tangles have isotopic stacks with a given tangle below. -/
theorem stack_isotopic_left {T₁ T₁' : StatedTangle I X L} (T₂ : StatedTangle I X L)
    (h : T₁.IsotopicB T₁') : (stack T₁ T₂).IsotopicB (stack T₁' T₂) :=
  TangleStack.isotopic_layers h (TangleStack.isotopic_refl T₂) Height.contDiff_up
    Height.deriv_up_pos Height.contDiff_down Height.deriv_down_pos Height.up_ne_down _ _ rfl rfl

/-- Isotopic tangles have isotopic stacks with a given tangle above. -/
theorem stack_isotopic_right (T₁ : StatedTangle I X L) {T₂ T₂' : StatedTangle I X L}
    (h : T₂.IsotopicB T₂') : (stack T₁ T₂).IsotopicB (stack T₁ T₂') :=
  TangleStack.isotopic_layers (TangleStack.isotopic_refl T₁) h Height.contDiff_up
    Height.deriv_up_pos Height.contDiff_down Height.deriv_down_pos Height.up_ne_down _ _ rfl rfl

/-- Stacking is associative up to isotopy. -/
theorem stack_assoc_isotopic (T₁ T₂ T₃ : StatedTangle I X L) :
    (stack (stack T₁ T₂) T₃).IsotopicB (stack T₁ (stack T₂ T₃)) :=
  TangleStack.isotopic_assoc T₁ T₂ T₃ _ _ rfl rfl

/-- A tangle stacked above the empty tangle is isotopic to itself. -/
theorem stack_empty_isotopic (T : StatedTangle I X L) : (stack T (empty I X L)).IsotopicB T := by
  refine TangleStack.isotopic_push T _ _ Height.contDiff_unitUp Height.deriv_unitUp_pos ?_ ?_
  · have e : Height.unitUp 0 = Height.up := funext Height.unitUp_zero
    rw [e]
    exact Prod.ext (by simp [stack, empty]) (funext fun l => by simp [stack, empty])
  · have e : Height.unitUp 1 = id := funext Height.unitUp_one
    rw [e]
    exact Prod.ext (by simp) (funext fun l => by simp)

/-- A tangle stacked below the empty tangle is isotopic to itself. -/
theorem empty_stack_isotopic (T : StatedTangle I X L) : (stack (empty I X L) T).IsotopicB T := by
  refine TangleStack.isotopic_push T _ _ Height.contDiff_unitDown Height.deriv_unitDown_pos ?_ ?_
  · have e : Height.unitDown 0 = Height.down := funext Height.unitDown_zero
    rw [e]
    exact Prod.ext (by simp [stack, empty]) (funext fun l => by simp [stack, empty])
  · have e : Height.unitDown 1 = id := funext Height.unitDown_one
    rw [e]
    exact Prod.ext (by simp) (funext fun l => by simp)

end StatedTangle

/-- The monoid of isotopy classes of stated boundary tangles: the product of the classes of `T₁`
and `T₂` is the class of `T₁` stacked above `T₂`, and the unit is the class of the empty
tangle. -/
instance : Monoid (StatedTangle.Class I X L) where
  mul := Quot.map₂ StatedTangle.stack (fun T₁ _ _ h => StatedTangle.stack_isotopic_right T₁ h)
    (fun _ _ T₂ h => StatedTangle.stack_isotopic_left T₂ h)
  one := Quot.mk _ (StatedTangle.empty I X L)
  mul_assoc a b c := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    induction c using Quot.ind with | _ c =>
    exact Quot.sound (StatedTangle.stack_assoc_isotopic a b c)
  one_mul a := by
    induction a using Quot.ind with | _ a =>
    exact Quot.sound (StatedTangle.empty_stack_isotopic a)
  mul_one a := by
    induction a using Quot.ind with | _ a =>
    exact Quot.sound (StatedTangle.stack_empty_isotopic a)

end Skein
