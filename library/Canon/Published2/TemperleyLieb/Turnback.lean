/-
Turnbacks of Temperley–Lieb diagrams.
-/
import Canon.TemperleyLieb.Diagram

/-!
# Turnbacks

* `Published2.TemperleyLieb.IsTurnback d x y`: the arc of the Temperley–Lieb diagram `d` that begins
  at the point `x` turns back and ends at the point `y` of the same edge.
-/

namespace Published2.TemperleyLieb

open TemperleyLiebB (Diagram)

/-- The points `x` and `y` are the ends of a **turnback** of the Temperley–Lieb diagram `d`: they
are joined by an arc, and both are bottom points or both are top points.

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.3
See more: freedman-walker-wang p.5 -/
def IsTurnback {m n : ℕ} (d : Diagram m n) (x y : Fin m ⊕ Fin n) : Prop :=
  d.1 x = y ∧ x.isLeft = y.isLeft

end Published2.TemperleyLieb
