import Canon.Other.Proofs.TQFT.Extended.Bicategory
import Canon.Other.Proofs.TQFT.Extended.Relabelling.Basic

/-!
# Frames of squares along relabellings

## Main definitions

* `BordismPoints.SquareFrame u v f g`: a relabelling `f → g` of 1-morphisms with relabelled
  cylinders `u`, `v` at the two ends.
-/

open Set CategoryTheory

noncomputable section

namespace Canon.BordismPoints

open MooreBordism

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X X' Y Y' : BordismPoints ε}

/-- Relabellings `f → g` and, at the two ends, of cylinders to `u` and to `v`, which match.

-/
structure SquareFrame (u : X ⟶ Y) (v : X' ⟶ Y') (f : X ⟶ X') (g : Y ⟶ Y') where
  /-- The relabelled cylinder at the source. -/
  left : Relabelling (idOfLength X (length u) (length_nonneg u)) u
  /-- The relabelled cylinder at the target. -/
  right : Relabelling (idOfLength X' (length v) (length_nonneg v)) v
  /-- The relabelling between the two 1-morphisms. -/
  map : Relabelling f g
  left_source : EqOn left.source.toFun _root_.id X.toSubmanifold.carrier
  right_source : EqOn right.source.toFun _root_.id X'.toSubmanifold.carrier
  map_source : EqOn map.source.toFun left.target.toFun X.toSubmanifold.carrier
  map_target : EqOn map.target.toFun right.target.toFun X'.toSubmanifold.carrier

end Canon.BordismPoints
