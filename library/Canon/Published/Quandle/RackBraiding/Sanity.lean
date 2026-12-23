/-
Tests for the braiding of a rack.
-/
import Canon.Published.Quandle.RackBraiding
import Canon.Published3.Braid.AlexanderQuandle
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the braiding of a rack

* The braiding satisfies the Yang–Baxter equation, and for a rack it is bijective. For the operation
  `x * y = y`, which is not that of a rack, it is not injective.
* The braiding of a quandle fixes the pairs of equal elements, and no others.
* For the conjugation in a group the braiding is `(g, h) ↦ (h, h g h⁻¹)`.
* For the Alexander quandle of an invertible element `N` of a ring the braiding is
  `(x, y) ↦ (y, N x + (1 - N) y)`. Modulo seven, with `N = 2`, it maps `(3, 1)` to `(1, 5)`.
-/

namespace Published.Quandle

namespace RackBraidingSanity

open Quandles

/-- A map of pairs, applied to the first two entries of a triple. -/
def onFirst {X : Type*} (b : X × X → X × X) (p : X × X × X) : X × X × X :=
  ((b (p.1, p.2.1)).1, (b (p.1, p.2.1)).2, p.2.2)

/-- A map of pairs, applied to the last two entries of a triple. -/
def onLast {X : Type*} (b : X × X → X × X) (p : X × X × X) : X × X × X :=
  (p.1, b p.2)

/-- Property. The braiding satisfies the Yang–Baxter equation. -/
theorem braiding_yangBaxter {X : Type*} [Shelf X] (p : X × X × X) :
    onFirst (braiding X) (onLast (braiding X) (onFirst (braiding X) p)) =
      onLast (braiding X) (onFirst (braiding X) (onLast (braiding X) p)) := by
  simp only [onFirst, onLast, braiding]
  rw [Shelf.self_distrib]

/-- Property. The braiding of a rack is bijective. -/
theorem bijective_braiding (X : Type*) [Rack X] : Function.Bijective (braiding X) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun p => (p.1 ◃⁻¹ p.2, p.1), fun p => ?_, fun p => ?_⟩
  · simp [braiding, Rack.left_inv p.2 p.1]
  · simp [braiding, Rack.right_inv p.1 p.2]

/-- Property. The braiding of a quandle fixes the pairs of equal elements, and no others. -/
theorem braiding_eq_self_iff {X : Type*} [Quandle X] (x y : X) :
    braiding X (x, y) = (x, y) ↔ x = y := by
  refine ⟨fun h => (congrArg Prod.fst h).symm, ?_⟩
  rintro rfl
  exact congrArg (Prod.mk x) Quandle.fix

/-- Value. For the conjugation in a group the braiding is `(g, h) ↦ (h, h g h⁻¹)`. -/
theorem braiding_conj {G : Type*} [Group G] (g h : G) :
    braiding (Quandle.Conj G) (g, h) = (h, (h * g * h⁻¹ : G)) := rfl

/-- Value. For the Alexander quandle of an invertible element `N` of a ring the braiding is
`(x, y) ↦ (y, N x + (1 - N) y)`. -/
theorem braiding_alexander {K : Type*} [Ring K] (N : Kˣ) (x y : K) :
    letI := Published3.alexanderQuandle K N
    braiding K (x, y) = (y, N * x + (1 - N) * y) := rfl

/-- Value. Modulo seven, with `N = 2`, the braiding maps `(3, 1)` to `(1, 5)`. -/
theorem braiding_seven :
    letI := Published3.alexanderQuandle (ZMod 7) (ZMod.unitOfCoprime (n := 7) 2 (by decide))
    braiding (ZMod 7) (3, 1) = (1, 5) := by
  decide

/-- Non-example. For the operation `x * y = y`, which is not that of a rack, the braiding is not
injective. -/
theorem not_injective_of_constant : ¬ Function.Injective
    (@braiding Bool { act := fun y _ => y, self_distrib := rfl }) :=
  fun h => absurd (h (a₁ := (true, true)) (a₂ := (false, true)) rfl) (by decide)

end RackBraidingSanity

end Published.Quandle
