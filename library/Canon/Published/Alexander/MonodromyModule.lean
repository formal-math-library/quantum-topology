import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The monodromy module of an automorphism

Let the infinite cyclic group `⟨t⟩` act on a group `N`, its element `t ^ n` as the automorphism
`θ n`. The abelianisation of `N` is then a module over the integral Laurent polynomials, whose
variable `T` acts through the automorphism `θ 1`.

For a space that fibres over the circle, `N` is the fundamental group of the fibre and `θ 1` is the
monodromy. The module is then the first homology of the fibre with the action of the monodromy.

## Main definitions

* `Published.Alexander.monodromyModule θ`: the abelianisation of `N` as a module over the Laurent
  polynomials.
-/

open LaurentPolynomial

namespace Published.Alexander

variable {N : Type*} [Group N]

/-- The action of the infinite cyclic group on the abelianisation of `N`, written additively, that
is induced by an action `θ` on the group `N`: the class of `x` is sent to the class of `θ n x`. -/
def abelianizedAction (θ : Multiplicative ℤ →* MulAut N) :
    Multiplicative ℤ →* Module.End ℤ (Additive (Abelianization N)) where
  toFun n := (MonoidHom.toAdditive (Abelianization.map (θ n).toMonoidHom)).toIntLinearMap
  map_one' := by
    ext x
    induction x using Additive.rec with | ofMul x => ?_
    induction x using QuotientGroup.induction_on with | H x => ?_
    change Additive.ofMul (Abelianization.map _ (Abelianization.of x)) =
      Additive.ofMul (Abelianization.of x)
    rw [Abelianization.map_of, map_one]
    rfl
  map_mul' m n := by
    ext x
    induction x using Additive.rec with | ofMul x => ?_
    induction x using QuotientGroup.induction_on with | H x => ?_
    change Additive.ofMul (Abelianization.map _ (Abelianization.of x)) =
      Additive.ofMul (Abelianization.map _ (Abelianization.map _ (Abelianization.of x)))
    rw [Abelianization.map_of, Abelianization.map_of, Abelianization.map_of, map_mul]
    rfl

/-- The **monodromy module** of an action `θ` of the infinite cyclic group on a group `N`: the
abelianisation of `N`, written additively, as a module over the integral Laurent polynomials, the
variable `T` acting as the automorphism that `θ 1` induces on the abelianisation. When `N` is the
fundamental group of the fibre of a fibration over the circle and `θ 1` is the monodromy, it is the
first homology of the fibre with the homology monodromy.

See more: standard textbooks
Convention: `T` acts as the automorphism `θ 1` itself, not as its inverse. -/
noncomputable def monodromyModule (θ : Multiplicative ℤ →* MulAut N) : ModuleCat ℤ[T;T⁻¹] :=
  letI : Module ℤ[T;T⁻¹] (Additive (Abelianization N)) :=
    Module.compHom (Additive (Abelianization N))
      (AddMonoidAlgebra.lift ℤ (Module.End ℤ (Additive (Abelianization N))) ℤ
        (abelianizedAction θ)).toRingHom
  ModuleCat.of ℤ[T;T⁻¹] (Additive (Abelianization N))

/-- The monomial `T ^ n` acts on the monodromy module as the automorphism induced by `θ n`. -/
theorem monodromyModule_T_smul (θ : Multiplicative ℤ →* MulAut N) (n : ℤ)
    (x : monodromyModule θ) :
    (T n : ℤ[T;T⁻¹]) • x = abelianizedAction θ (Multiplicative.ofAdd n) x := by
  change (AddMonoidAlgebra.lift ℤ (Module.End ℤ (Additive (Abelianization N))) ℤ
      (abelianizedAction θ)) (AddMonoidAlgebra.single n 1) x = _
  rw [AddMonoidAlgebra.lift_single, one_smul]

end Published.Alexander
