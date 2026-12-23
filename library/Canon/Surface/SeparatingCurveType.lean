import Canon.Surface.Basic
import Canon.Surface.Curve

/-!
# The type of a separating curve

A separating simple closed curve of a closed surface cuts it into two surfaces, each with one
boundary circle; the genera of the two are the type of the curve.

## Main definitions

* `Surface.IsSeparatingCurveOfType c h h'`: the curve `c` cuts the space into pieces of genus `h`
  and `h'`.
-/

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- The simple closed curve `c` is **separating of type `(h, h')`**: the space is the union of two
closed subsets which meet in `c`, the one a compact surface of genus `h` and the other one of
genus `h'`, each with one boundary circle.  For a closed surface of genus `g` the curve is then
said to be of type `(h, g - h)`.

See more: mss-torelli-group-johnson p.2
Convention: stated for any space; the order of the pair only names the two sides, so a curve of type (h, h') is of type (h', h); curves bounding a disc are those with a zero in the pair. -/
def IsSeparatingCurveOfType (c : Set X) (h h' : ℕ) : Prop :=
  IsSimpleClosedCurve c ∧ ∃ A B : Set X, IsClosed A ∧ IsClosed B ∧ A ∪ B = Set.univ ∧ A ∩ B = c ∧
    IsOfType A h 1 0 ∧ IsOfType B h' 1 0

end Surface
