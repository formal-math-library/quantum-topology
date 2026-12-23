/-
Planar algebras, after V. F. R. Jones, Planar algebras I, section 1.
-/
import Canon.PlanarAlgebra.Operations
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Planar algebras

A general planar algebra is a filtered algebra that is presented on a set of labels: a
quotient of the algebras of formal combinations of labelled tangles, compatible with adding a
string on the right, whose kernel is stable under surrounding by annular tangles.  A planar
algebra is one whose spaces of closed networks are one-dimensional and whose two closed loops
are non-zero; it has a partition function, and is spherical when that is an invariant of
networks on the sphere.

## Main definitions

* `PlanarAlgebraB.Presentation`: a presentation of a filtered algebra on labelled tangles.
* `PlanarAlgebraB.Presentation.straight`: the subalgebra spanned by the tangles whose first
  strings are straight.
* `PlanarAlgebraB.Presentation.IsPlanar`: planar algebras among general planar algebras.
* `PlanarAlgebraB.Presentation.partitionFunction`: the partition function.
* `PlanarAlgebraB.Presentation.IsSpherical`: spherical planar algebras.
-/

universe u v w

namespace PlanarAlgebraB

/-- A presentation of the filtered algebra `P 0 ⊆ P 1 ⊆ ⋯`, with inclusions `incl`, as a
general planar algebra on the labels `L`: surjective algebra homomorphisms from the algebras of
formal combinations of labelled tangles, which take the tangle with one more string on the right
to the image under the inclusion, and whose kernels are stable under surrounding by annular
tangles.  These tangles are lists of slices up to isotopy.  By
`Checks.BoxTangle.exists_equiv_presentation` a presentation is the same as such a homomorphism
from the formal combinations of isotopy classes of tangles drawn in the standard box, if no label
has size `0`.

See more: jones-planar-algebras-i p.17
Convention: the filtered algebra is given by its levels and injective inclusion maps; the ground ring may be any commutative ring. -/
structure Presentation (K : Type w) [CommRing K] (L : ℕ → Type u) (P : ℕ → Type v)
    [∀ k, Ring (P k)] [∀ k, Algebra K (P k)] (incl : ∀ k, P k →ₐ[K] P (k + 1)) where
  /-- The presenting map on tangles with `k` end points on each edge. -/
  toFun : ∀ k, MonoidAlgebra K (TangleB L false k k) →ₐ[K] P k
  surjective : ∀ k, Function.Surjective (toFun k)
  incl_injective : ∀ k, Function.Injective (incl k)
  map_addStrand : ∀ (k : ℕ) (T : TangleB L false k k),
    toFun (k + 1) (MonoidAlgebra.of K _ T.addStrand) = incl k (toFun k (MonoidAlgebra.of K _ T))
  annular : ∀ (j k : ℕ) (A : AnnularTangle L j k) (x : MonoidAlgebra K (TangleB L false j j)),
    toFun j x = 0 → toFun k (MonoidAlgebra.mapDomain A.act x) = 0

namespace Presentation

variable {K : Type w} {L : ℕ → Type u} {P : ℕ → Type v}

section CommRing

variable [CommRing K] [∀ k, Ring (P k)] [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The position, below the slice `g`, of the string that is at position `p` above it, if the
slice does not touch that string: a slice on the right of the string leaves its position, and a
slice on its left moves it by the number of strings that the slice adds. -/
def straight.pass (g : Slice L) (p : ℕ) : Option ℕ :=
  if p < g.pos then some p else if g.pos + g.top ≤ p then some (p + g.bot - g.top) else none

/-- The position, below a list of slices, of the string that is at position `p` above it, if
no slice of the list touches that string. -/
def straight.passWord : List (Slice L) → ℕ → Option ℕ
  | [], p => some p
  | g :: w, p => (straight.pass g p).bind (straight.passWord w)

/-- The subalgebra of `P k` spanned by the images of the tangles whose first `j` strings are
straight: vertical lines that no slice touches, with anything on their right and closed networks
on their left and between them.  For `j ≤ k` it is Jones' algebra `P_{j,k}`: if no label has size
`0`, by `Checks.BoxTangle.toSubmodule_straight` it is spanned by the images of the tangles in the
standard box whose first `j` marked points are joined by vertical lines.

See more: jones-planar-algebras-i p.21
Convention: a tangle has its first j strings straight when some list of slices for it touches none of them and leaves each at its position; for j > k, outside the source's range, this constrains the k strings only. -/
def straight (Φ : Presentation K L P incl) (j k : ℕ) : Subalgebra K (P k) :=
  Algebra.adjoin K {y | ∃ (w : List (Slice L)) (h : Valid false k w k),
    (∀ p < j, straight.passWord w p = some p) ∧ Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord w h)) = y}

open Classical in
/-- The partition function of a presentation, on formal combinations of closed networks whose
outer region is shaded iff `s`: the scalar `c` such that the image of the combination, put on
the right of a straight string if `s` holds, is `c` times the unit.

See more: jones-planar-algebras-i p.22
Convention: extended linearly to formal combinations of networks; the value is zero unless exactly one scalar has this property, so it is zero when the image is not a scalar multiple of the unit and when the scalars do not embed in the level; in a planar algebra the scalar exists and is unique. -/
noncomputable def partitionFunction (Φ : Presentation K L P incl) :
    (s : Bool) → MonoidAlgebra K (TangleB L s 0 0) → K
  | false, x => if h : ∃! c : K, algebraMap K (P 0) c = Φ.toFun 0 x then h.exists.choose else 0
  | true, x =>
    if h : ∃! c : K, algebraMap K (P 1) c =
        Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) then h.exists.choose else 0

/-- A presentation is spherical when its partition function defines an invariant for networks on the
sphere: it has the same value at any two labelled networks that a smooth isotopy of the sphere
carries onto each other.  `PlanarAlgebraB.Presentation.isSpherical_iff_isotopy_invariant` proves
that this holds exactly under the condition stated here: the partition function takes the same
value on the two closures of a tangle with one string, around the right and around the left,
which differ by moving the closing string through the point at infinity.

See more: jones-planar-algebras-i p.24
Convention: invariance on the sphere is stated for its generating move, the passage of an outermost string through the point at infinity; the source says it of planar algebras, and for other presentations the condition is read with the default value zero of the partition function. -/
def IsSpherical (Φ : Presentation K L P incl) : Prop :=
  ∀ (s : Bool) (T : TangleB L s 1 1),
    Φ.partitionFunction s (MonoidAlgebra.of K _ T.closeRight) =
      Φ.partitionFunction (!s) (MonoidAlgebra.of K _ T.closeLeft)

/-- A presentation is non-degenerate when an element all of whose closures by annular tangles
vanish is zero. -/
def IsNondegenerate (Φ : Presentation K L P incl) : Prop :=
  ∀ (k : ℕ) (x : MonoidAlgebra K (TangleB L false k k)),
    (∀ A : AnnularTangle L k 0, Φ.toFun 0 (MonoidAlgebra.mapDomain A.act x) = 0) →
      Φ.toFun k x = 0

end CommRing

section Field

variable [Field K] [∀ k, Ring (P k)] [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- A presentation is a planar algebra when the space of closed networks with unshaded outer
region and the space spanned by the tangles on one string whose string is straight are both
one-dimensional, and the two closed loops, with unshaded and with shaded outer region, are
non-zero.

See more: jones-planar-algebras-i p.21 -/
def IsPlanar (Φ : Presentation K L P incl) : Prop :=
  Module.finrank K (P 0) = 1 ∧ Module.finrank K (Φ.straight 1 1) = 1 ∧
    Φ.toFun 0 (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L false 1 1))) ≠ 0 ∧
    Φ.toFun 1 (MonoidAlgebra.of K _
      (TangleB.addStrandLeft (TangleB.closeRight (1 : TangleB L true 1 1)))) ≠ 0

end Field

end Presentation

end PlanarAlgebraB
