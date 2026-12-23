/-
The braid of a system of Puiseux roots.
-/
import Canon.Published2.ClosedGeometricBraid
import Canon.Published2.Puiseux

/-!
# The braid of a plane curve singularity

Over a small circle about the origin of the `x`-line the points of a plane curve near the origin
form a closed braid. Its conjugacy class of braids is the local braid monodromy of the curve.

## Main definition

* `Published2.Puiseux.RootSystem.HasBraid β`: the braid `β` is in the conjugacy class of the closed
  braid of the roots.
-/

open Filter Topology

namespace Published2.Puiseux.RootSystem

/-- The system of `m` Puiseux roots **has the braid** `β` on `m` strands: when `x` runs once
counterclockwise around a small circle about the origin, the values of the roots are a closed braid
in the conjugacy class of `β`. This class is the local braid monodromy of the plane curve with these
roots.

Original citation: Brieskorn, Knörrer, Plane Algebraic Curves.
See more: standard notion (Rudolph, Some knot theory of complex plane curves, arXiv:math/0106058, Section 7,
the closed braid of a singularity)
Convention: the circle is `|x| = r ^ N`, for all small `r`. -/
def HasBraid {m : ℕ} (S : RootSystem m) (β : Braid.BraidGroup m) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, ClosedGeometricBraid.Represents
    (fun i θ ↦ S.root i (r * Complex.exp (θ / S.denominator * Complex.I))) β

end Published2.Puiseux.RootSystem
