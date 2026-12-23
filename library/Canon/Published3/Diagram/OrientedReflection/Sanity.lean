/-
Tests of the reflected oriented link diagram.
-/
import Canon.Published3.Diagram.AbstractLinkDiagram.Sanity
import Canon.Published3.Diagram.AbstractLinkKinds
import Canon.Diagram.Witnesses.Standard
import Canon.Published3.Diagram.OrientedReflection

/-!
# Tests of reflected oriented link diagrams

* Reflecting twice gives the diagram back; the curves run as before, so that an arc that leads from
  one end to another leads from the image of the first to the image of the second.
* Every crossing changes its sign; so the reflection of a positive diagram is not positive, unless
  there is no crossing.
* The negative crossings of the left-handed trefoil become positive, and the positive virtual Hopf
  link is reflected to the negative one.
-/

namespace Published3.OrientedAbstractLinkDiagram

namespace ReflectTest

open Diagram Diagram.Example AbstractLinkDiagram.Sanity

/-- Reflecting a diagram twice gives it back. -/
theorem reflect_reflect (X : OrientedAbstractLinkDiagram) : X.reflect.reflect = X := by
  obtain ⟨⟨n, E, h1, h2, o, h3, l⟩, f, h4, h5⟩ := X
  simp [reflect, AbstractLinkDiagram.reflect]

/-- The arc that leaves a crossing at an end `d` leaves it at the image of `d` in the reflected
diagram, and it leads to the image of the end to which it led. -/
theorem out_edge_reflect (X : OrientedAbstractLinkDiagram) (d : Fin X.numCrossings × ZMod 4) :
    X.reflect.out (d.1, -d.2) = X.out d ∧
      X.reflect.edge (d.1, -d.2) = ((X.edge d).1, -(X.edge d).2) := by
  simp [reflect, AbstractLinkDiagram.reflect]

/-- **Reflection changes the sign of every crossing.** -/
theorem sign_reflect (X : OrientedAbstractLinkDiagram) (c : Fin X.numCrossings) :
    sign X.reflect c = -sign X c := by
  have key : ∀ f g : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → (∀ j, g (j + 2) = !g j) →
      (if (g (-0) == g (-1)) != f (-1) then (1 : ℤ) else -1) =
        -(if (g 0 == g 1) != f 1 then 1 else -1) := by decide
  exact key (fun i => X.isOver (c, i)) (fun i => X.out (c, i)) (X.isOver_add_one c)
    (X.out_add_two c)

/-- A diagram that is positive both itself and after reflection has no crossing. -/
theorem numCrossings_eq_zero (X : OrientedAbstractLinkDiagram) (h : X.IsPositive)
    (h' : X.reflect.IsPositive) : X.numCrossings = 0 := by
  by_contra h0
  have key : ∀ f g : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → (∀ j, g (j + 2) = !g j) →
      ¬ ((∀ j, f j = true → g j = true → g (j + 1) = true) ∧
        ∀ j, f (-j) = true → g (-j) = true → g (-(j + 1)) = true) := by decide
  let c : Fin X.numCrossings := ⟨0, Nat.pos_of_ne_zero h0⟩
  exact key (fun i => X.isOver (c, i)) (fun i => X.out (c, i)) (X.isOver_add_one c)
    (X.out_add_two c) ⟨h c, h' c⟩

/-- The crossings of the left-handed trefoil are negative. -/
theorem sign_trefoil (c) : sign (ofOriented trefoilLeft trefoilLeftOrientation) c = -1 := by
  revert c
  decide

/-- Those of its reflection are positive. -/
theorem sign_reflect_trefoil (c) :
    sign (ofOriented trefoilLeft trefoilLeftOrientation).reflect c = 1 := by
  revert c
  decide

/-- Reflecting the positive virtual Hopf link gives a negative crossing. -/
theorem sign_reflect_directedHopf :
    sign (directedHopf true).reflect (0 : Fin 1) = -1 := by
  decide

/-- Circles without crossings are their own reflection. -/
theorem reflect_circles (n : ℕ) : (circles n).reflect = circles n := by
  simp only [reflect, AbstractLinkDiagram.reflect, circles]
  congr
  funext d
  exact d.1.elim0

end ReflectTest

end Published3.OrientedAbstractLinkDiagram
