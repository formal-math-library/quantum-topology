/-
The pure braid whose closure is a closed chain of rings around an axis.
-/
import Canon.Braid.Pure

/-!
# The braid of a closed chain of rings with its axis

Plumbing disc bundles over spheres along a cycle gives a four-manifold whose boundary is a torus
bundle over the circle.  Its framed link is a closed chain of unknotted rings, one for each bundle,
with an axis of framing `0`, through which the chain closes up.  This file gives the chain with its
axis as the closure of a pure braid, the necklace braid.  With two rings it is the link of Borromean
rings, on which surgery with framings `0` gives the three-dimensional torus.

## Main definitions

* `Published3.necklaceBraid m ε δ`: the pure braid.
-/

namespace Published3

open Braid.PureBraidGroup

/-- The **link of a plumbing along a cycle**, as the closure of a pure braid: for `m ≥ 1` a closed
chain of `2 m` unknotted rings, each clasped with the next, and an unknotted axis through which the
chain closes up.  The signs of the clasps alternate.  The strand `0` closes up to the axis and the
strands `1, …, 2 m` to the rings.  First the rings `1` and `2`, the rings `3` and `4` and so on are
clasped by `ε` full twists of the two strands, then the rings `2` and `3`, the rings `4` and `5` and
so on by `-ε` full twists.  At last the chain is closed by `-ε` full twists of the strands `1` and
`2 m`, before and after which the strand `1` winds `δ` and `-δ` times around the axis.

This is one braid, and no element of the necklace braid group, which consists of the motions of
rings strung on a circle.

Original citation: Gompf, Stipsicz, 4-Manifolds and Kirby Calculus.
See more: standard notion (Nicolaescu, Notes on the Reidemeister Torsion, for the link of a plumbing along a
cycle)
Convention: `A i j` is the full twist of the strands `i` and `j`. In the surgery diagram of a torus bundle `ε` and `δ` are `1` or `-1`; all integers are allowed. For `m = 0` there is only the axis, and the braid is trivial. -/
def necklaceBraid (m : ℕ) (ε δ : ℤ) : Braid.BraidGroup (2 * m + 1) :=
  (List.ofFn fun j : Fin m => A ⟨2 * j + 1, by omega⟩ ⟨2 * j + 2, by omega⟩ ^ ε).prod *
    (List.ofFn fun j : Fin (m - 1) => A ⟨2 * j + 2, by omega⟩ ⟨2 * j + 3, by omega⟩ ^ (-ε)).prod *
      (A 0 1 ^ δ * A 1 (Fin.last (2 * m)) ^ (-ε) * A 0 1 ^ (-δ))

end Published3
