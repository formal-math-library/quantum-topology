/-
Weight spaces, split Cartan subalgebras and roots of a Lie superalgebra.
-/
import Canon.Lie.RootLength
import Canon.LieSuper.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Roots of a Lie superalgebra

Let `H` be a subspace of the even part of a Lie superalgebra, in practice a Cartan subalgebra of the
even part.  The algebra splits into the weight spaces of `H`, each with a linear function on `H` as
its weight, and the nonzero weights are the roots.

## Main definitions

* `Published2.LieSuper.weightSpace g H α`: the elements on which `H` acts by the linear function
  `α`.
* `Published2.LieSuper.IsSplitCartan g H`: `H` is a split Cartan subalgebra of `g`.
* `Published2.LieSuper.roots g H i`: the roots of degree `i`, even for `i = 0` and odd for `i = 1`.
* `Published2.LieSuper.rootForm H B`: the bilinear form on the dual of `H` that a form on the
  algebra induces.
-/

namespace Published2.LieSuper

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-- The **weight space** of a Lie superalgebra `g` for a linear function `α` on a subspace `H`: the
elements `v` with `[h, v] = α(h) v` for all `h` in `H`.  When `α` is a root it is the root space.

See more: lieberum-vassiliev-not-from-semisimple p.3 -/
def weightSpace (g : LieSuperalgebraB K L) (H : Submodule K L) (α : Module.Dual K H) :
    Submodule K L :=
  ⨅ h : H, Module.End.eigenspace (g.bracket h) (α h)

/-- The subspace `H` is a **split Cartan subalgebra** of the Lie superalgebra `g`: the algebra is
the sum of the weight spaces of `H`, and the even elements that commute with `H` are exactly the
elements of `H`. In particular `H` is even and commutative.

See more: standard textbooks
Convention: a Cartan subalgebra of a Lie superalgebra is one of its even part; split means that it acts by simultaneously diagonalisable maps, as every Cartan subalgebra of a classical Lie superalgebra over an algebraically closed field of characteristic zero does. -/
def IsSplitCartan (g : LieSuperalgebraB K L) (H : Submodule K L) : Prop :=
  weightSpace g H 0 ⊓ g.part 0 = H ∧ ⨆ α, weightSpace g H α = ⊤

/-- The **roots** of degree `i` of the Lie superalgebra `g` with respect to `H`: the nonzero linear
functions on `H` with a nonzero root vector of degree `i`.  The even roots are those of degree `0`,
the odd roots those of degree `1`.

See more: standard textbooks -/
def roots (g : LieSuperalgebraB K L) (H : Submodule K L) (i : ZMod 2) : Set (Module.Dual K H) :=
  {α | α ≠ 0 ∧ weightSpace g H α ⊓ g.part i ≠ ⊥}

/-- The **bilinear form on the dual of `H`** induced by a bilinear form `B` on the whole space whose
restriction to `H` is nondegenerate: the restricted form identifies `H` with its dual, and the form
is carried over.

See more: lieberum-vassiliev-not-from-semisimple p.3
Convention: the form is zero when the restriction of `B` to `H` does not identify `H` with its dual. -/
noncomputable def rootForm (H : Submodule K L) (B : LinearMap.BilinForm K L) :
    LinearMap.BilinForm K (Module.Dual K H) :=
  (B.restrict H).dualForm

end Published2.LieSuper
