/-
Orientations of gluings of tetrahedra, and the gluings that have one.
-/
import Canon.Topology.PiecewiseLinear.PartialGluing
import Mathlib.GroupTheory.Perm.Sign

/-!
# Oriented and orientable gluings of tetrahedra

An orientation of a tetrahedron with corners `0, 1, 2, 3` is a sign: `1` when the order of the
labels is positive, `-1` when it is negative.  It induces orientations of the four faces.  The
space glued from oriented tetrahedra is oriented away from its edges and corners when every two
faces are glued by a map that reverses these induced orientations.

## Main definitions

* `Published3.IsGluingOrientation G ε`: the signs `ε` orient the gluing `G`.
* `Published3.IsOrientableGluing G`: some signs orient the gluing `G`.
-/

namespace Published3

/-- The signs `ε` of the tetrahedra orient the gluing `G`: every two matched faces are glued by a
map that reverses the orientations which these faces get from their tetrahedra.  If a face of `t` is
matched with a face of `t'` by the bijection `σ` of the four labels, this says that
`ε t' = -sign σ * ε t`.

See more: baseilhac-benedetti-classical-quantum-dilogarithmic p.10
Convention: the sign `1` is the orientation by the order `0, 1, 2, 3` of the labels; a free face puts no condition on the signs. -/
def IsGluingOrientation {n : ℕ} (G : PartialGluing n) (ε : Fin n → ℤˣ) : Prop :=
  ∀ f g σ, G.pairing f = some (g, σ) → ε g.1 = -Equiv.Perm.sign σ * ε f.1

/-- The gluing `G` is orientable: its tetrahedra can be oriented so that every two matched faces
are glued by a map reversing their orientations.

See more: standard textbooks
Convention: the gluing need not be connected, and some of its faces may be free. -/
def IsOrientableGluing {n : ℕ} (G : PartialGluing n) : Prop :=
  ∃ ε : Fin n → ℤˣ, IsGluingOrientation G ε

end Published3
