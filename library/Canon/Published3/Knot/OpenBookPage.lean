/-
The pages of an open book that is given by a complex function.
-/
import Mathlib.Analysis.Complex.Circle

/-!
# The pages of an open book

An open book is often given by a complex function: the binding is its zero set, and the direction
of the values fibres the complement of the binding over the circle.

## Main definition

* `Published3.openBookPage Φ z`: the page of the open book of `Φ` in the direction `z`.
-/

namespace Published3

/-- The **page** in the direction `z` of the open book which the function `Φ` defines: the points at
which the value of `Φ` lies on the ray from `0` through `z`.

The binding of the open book, the zero set of `Φ`, belongs to every page.  Off the binding the page
is the fibre over `z` of the map `Φ / |Φ|` to the unit circle.

See more: standard textbooks
Convention: pages are closed, with the binding for their boundary; `Φ` may be any function, and it defines an open book if `0` is a regular value and `Φ / |Φ|` is a fibration off the binding. -/
def openBookPage {X : Type*} (Φ : X → ℂ) (z : Circle) : Set X :=
  {x | Φ x = ‖Φ x‖ * z}

end Published3
