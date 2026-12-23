/-
Tests for the product of two stated tangles of a surface.
-/
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Published2.StatedTangle.Stack
import Canon.Skein.TangleMonoid.Sanity

/-!
# Tests for the product of stated tangles

The first factor lies above the second, the ends keep their states, and up to isotopy the product is
associative with the empty tangle as unit, but not commutative.
-/

namespace Published2.StatedTangle.StackSanity

open scoped Manifold ContDiff

section Properties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- Link. The product is the stack of the library, which is defined for all boundary tangles. -/
theorem stack_eq (α β : Skein.StatedSurfaceTangle I S) : stack α β = Skein.StatedTangle.stack α β :=
  rfl

/-- Value. The part of the product at positive heights lies over the first factor, the part at
negative heights over the second, and no point has height zero. -/
theorem stack_pos_neg (α β : Skein.StatedSurfaceTangle I S) :
    {x | ∃ h : ℝ, 0 < h ∧ (x, h) ∈ (stack α β).1.1} = Prod.fst '' α.1.1 ∧
      {x | ∃ h : ℝ, h < 0 ∧ (x, h) ∈ (stack α β).1.1} = Prod.fst '' β.1.1 ∧
      ∀ p ∈ (stack α β).1.1, p.2 ≠ 0 :=
  Skein.TangleMonoidSanity.stack_pos_neg α β

/-- Value. A point at height `h` of the first factor is at height `exp h` in the product, and a
point at height `h` of the second one at height `-exp (-h)`. -/
theorem mem_stack (α β : Skein.StatedSurfaceTangle I S) (x : S) (h : ℝ) :
    ((x, Real.exp h) ∈ (stack α β).1.1 ↔ (x, h) ∈ α.1.1) ∧
      ((x, -Real.exp (-h)) ∈ (stack α β).1.1 ↔ (x, h) ∈ β.1.1) :=
  ⟨Skein.TangleMonoidSanity.mem_stack_exp α β x h,
    Skein.TangleMonoidSanity.mem_stack_neg_exp α β x h⟩

/-- Property. Every end keeps its state. -/
theorem mem_stack_ends (α β : Skein.StatedSurfaceTangle I S) (ε : ℤˣ) (x : S) (h : ℝ) :
    ((x, h) ∈ α.1.2 ε → (x, Real.exp h) ∈ (stack α β).1.2 ε) ∧
      ((x, h) ∈ β.1.2 ε → (x, -Real.exp (-h)) ∈ (stack α β).1.2 ε) :=
  Skein.TangleMonoidSanity.mem_stack_ends α β ε x h

/-- Property. The product is well defined on isotopy classes. -/
theorem stack_isotopic {α α' β β' : Skein.StatedSurfaceTangle I S} (h₁ : α.IsotopicB α')
    (h₂ : β.IsotopicB β') :
    (stack α β).IsotopicB (stack α' β) ∧ (stack α β).IsotopicB (stack α β') :=
  Skein.TangleMonoidSanity.stack_isotopic h₁ h₂

/-- Property. Up to isotopy the product is associative. -/
theorem stack_assoc (α β γ : Skein.StatedSurfaceTangle I S) :
    (stack (stack α β) γ).IsotopicB (stack α (stack β γ)) :=
  Skein.StatedTangle.stack_assoc_isotopic α β γ

/-- Property. Up to isotopy the empty tangle is a unit on both sides. -/
theorem stack_empty (α ε : Skein.StatedSurfaceTangle I S) (h : ε.1.1 = ∅) :
    (stack α ε).IsotopicB α ∧ (stack ε α).IsotopicB α :=
  Skein.TangleMonoidSanity.stack_empty α ε h

/-- Property. In the stated skein algebra, the class of the product is the product of the
classes. -/
theorem mk_stack [FiniteDimensional ℝ E] (o : Manifold.Orientation I S) (R : Type*) [CommRing R]
    (r : Rˣ) (α β : Skein.StatedSurfaceTangle I S) :
    Skein.StatedSkein.mk o R r (stack α β) =
      Skein.StatedSkein.mk o R r α * Skein.StatedSkein.mk o R r β :=
  (Skein.StatedSkein.mk_mul_mk o R r α β).symm

end Properties

/-- Value. A stated tangle of the half-plane, multiplied by the empty tangle on the right, lies at
positive heights. -/
theorem pos_of_mem_stack_empty (α ε : Skein.StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2))
    (h : ε.1.1 = ∅) : ∀ p ∈ (stack α ε).1.1, 0 < p.2 := by
  rintro p (⟨q, -, rfl⟩ | ⟨q, hq, rfl⟩)
  · exact Real.exp_pos _
  · exact absurd (h ▸ hq) (Set.notMem_empty q)

/-- Example. In the thickened half-plane, let `α` and `β` be the arc over the curve
`t ↦ (t (1 - t), t)` whose heights run from `0` to `2`, with the state `+` at both ends of `α` and
the state `-` at both ends of `β`. Then the products in the two orders are not isotopic. -/
theorem exists_not_isotopic_stack :
    ∃ α β : Skein.StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
      α.1.1 = Skein.TangleMonoidSanity.archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∧
      β.1.1 = α.1.1 ∧ α.1.2 (-1) = ∅ ∧ β.1.2 1 = ∅ ∧ ¬(stack α β).IsotopicB (stack β α) :=
  ⟨Skein.uTurnTangle 0 2 (by norm_num) 1 1, Skein.uTurnTangle 0 2 (by norm_num) (-1) (-1),
    Skein.MarkedHalfPlane.arcTangle_arch_fst _ 1 1, rfl,
    Skein.arcTangle_snd_eq_empty _ (by decide), Skein.arcTangle_snd_eq_empty _ (by decide),
    Skein.TangleMonoidSanity.not_isotopic_stack Skein.isPreconnected_boundary_halfPlane
      (by decide) _ _ (Skein.arcTangle_snd_nonempty _ 1)
      (Skein.arcTangle_snd_eq_empty _ (by decide)) (Skein.arcTangle_snd_eq_empty _ (by decide))
      (Skein.arcTangle_snd_nonempty _ (-1))⟩

end Published2.StatedTangle.StackSanity
