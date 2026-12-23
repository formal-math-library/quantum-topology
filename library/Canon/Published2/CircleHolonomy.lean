/-
Local systems on the circle, given by their monodromy.
-/
import Canon.Topology.FibersOverCircle

/-!
# Local systems on the circle

A local system on a connected space is a representation of its fundamental group.  The fundamental
group of the circle is infinite cyclic, so a local system on the circle is determined by the action
of the loop that runs once counterclockwise around the circle, its holonomy.

## Main definitions

* `Published2.CircleHolonomy.localSystem g z`: the local system on the circle with holonomy `g`, as
  a representation of the fundamental group at the point `z`.
-/

namespace Published2.CircleHolonomy

/-- The **local system on the circle with holonomy** `g`: the homomorphism from the fundamental
group of the circle at the point `z` to a group `G` that sends the loops of winding number `n` to
`g ^ n`. When `G` is the group of units of a field `k`, this is the local system of rank one with
monodromy `g`.

See more: ben-zvi-sakellaridis-venkatesh-relative p.132
Convention: a local system is given by its monodromy representation; `g` is the value on the counterclockwise loop; any group `G`, for instance `GL(n, k)` for rank `n`. -/
noncomputable def localSystem {G : Type*} [Group G] (g : G) (z : Circle) :
    FundamentalGroup Circle z →* G :=
  (zpowersHom G g).comp (Circle.windingNumber z)

end Published2.CircleHolonomy
