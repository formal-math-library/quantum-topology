/-
Lie algebras as Lie superalgebras.
-/
import Canon.LieSuper.Basic
import Mathlib.Algebra.Lie.Basic

/-!
# Lie algebras as Lie superalgebras

The ordinary Lie algebras are the Lie superalgebras whose odd part is zero.

## Main definitions

* `Published2.LieSuper.ofLieAlgebra R L`: the Lie algebra `L` as a Lie superalgebra.
-/

namespace Published2.LieSuper

/-- An ordinary **Lie algebra** `L` as a Lie superalgebra: every element is even, the odd part is
zero, and the bracket is the Lie bracket of `L`.

See more: cdm-vassiliev-book p.471
See more: lieberum-vassiliev-not-from-semisimple p.2
See more: cdm-vassiliev-book p.198
See more: cdm-vassiliev-book p.199 -/
def ofLieAlgebra (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    LieSuperalgebraB R L where
  part i := if i = 0 then ⊤ else ⊥
  isCompl := by simpa using isCompl_top_bot
  bracket := LinearMap.mk₂ R (fun x y => ⁅x, y⁆) add_lie (fun c x y => smul_lie c x y) lie_add
    fun c x y => lie_smul c x y
  bracket_mem i j x y hx hy := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp_all
  bracket_skew i j x y hx hy := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp_all
  jacobi i j k x y z hx hy hz := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp_all
    rw [add_right_comm, lie_jacobi]

end Published2.LieSuper
