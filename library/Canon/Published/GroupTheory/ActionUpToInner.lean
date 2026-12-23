/-
Actions of a group on a group up to inner automorphisms, and their obstructions.
-/
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Actions up to inner automorphisms and their obstructions

A group `G` acts on a group `N` up to inner automorphisms when every element `g` of `G` has an
automorphism `α g` of `N` and the automorphisms `α g * α h` and `α (g * h)` differ by conjugation
with an element `u g h` of `N`. Every group extension of `G` by `N` gives such an action after a
choice of representatives in the extension. Conversely, an action up to inner automorphisms need not
come from an extension. When `α g * α h * α k` is compared with `α (g * h * k)` in the two possible
ways, two elements of `N` come out that need not be equal. Their quotient lies in the centre
of `N`. It is a 3-cocycle of `G`, the obstruction of the action.

## Main definitions

* `Published.GroupTheory.IsActionUpToInner α u`: the automorphisms `α g` and the elements `u g h`
  form an action up to inner automorphisms.
* `Published.GroupTheory.IsObstruction α u c`: the central elements `c g h k` are the obstruction of
  the action.
-/

namespace Published.GroupTheory

variable {G N : Type*} [Group G] [Group N]

/-- An action of a group `G` on a group `N` up to inner automorphisms: automorphisms `α g` of `N`,
one for each element `g` of `G`, and elements `u g h` of `N`, one for each pair of elements of `G`,
such that `α g * α h` is the automorphism `α (g * h)` followed by the conjugation with `u g h`,
which sends `x` to `u g h * x * (u g h)⁻¹`. No further identity is required of the elements `u g h`.

Convention: the two families are arbitrary functions, not normalised at the neutral element of `G`; a standard example has the unitary group of an algebra for `N`.

See more: ogata-h-3-g p.40; standard (abstract kernels, Neeb, Non-abelian extensions of
infinite-dimensional Lie groups, arXiv:math/0504295, Definition I.4) -/
def IsActionUpToInner (α : G → MulAut N) (u : G → G → N) : Prop :=
  ∀ g h : G, α g * α h = MulAut.conj (u g h) * α (g * h)

/-- The central elements `c g h k` of `N`, one for each triple of elements of `G`, are the
obstruction of the automorphisms `α g` and the elements `u g h` of `N`: they measure how far `u` is
from a cocycle, `u g h * u (g * h) k = c g h k * α g (u h k) * u g (h * k)`. If `α` and `u` are an
action up to inner automorphisms, then there is exactly one such family `c`, a 3-cocycle.

Convention: `c` stands on the side of `α g (u h k) * u g (h * k)`, as in the first source; other authors have its inverse.

See more: ogata-h-3-g p.40; ogata-h-3-g p.11; standard (obstruction of an abstract kernel, Neeb,
Non-abelian extensions of infinite-dimensional Lie groups, arXiv:math/0504295, Lemma I.10 (3),
(5)) -/
def IsObstruction (α : G → MulAut N) (u : G → G → N) (c : G → G → G → Subgroup.center N) : Prop :=
  ∀ g h k : G, u g h * u (g * h) k = c g h k * (α g (u h k) * u g (h * k))

end Published.GroupTheory
