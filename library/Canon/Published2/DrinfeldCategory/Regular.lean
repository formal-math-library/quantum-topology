/-
The regular module of a Lie algebra over the formal power series.
-/
import Canon.Lemmas.DrinfeldCategory.FormalAction
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The regular module of a Lie algebra over the formal power series

A Lie algebra acts on its enveloping algebra `U(g)` by left multiplication.  In the category of
topologically free modules of `g` over `k[[ℏ]]`, which is Drinfeld's category when it is given an
associator, the module `U(g)[[ℏ]]` represents the forgetful functor.

## Main definitions

* `Published2.DrinfeldCategory.regular k g`: the module `U(g)[[ℏ]]`.
-/

universe u

attribute [local instance] LieRing.ofAssociativeRing

namespace Published2.DrinfeldCategory

/-- The **regular module** `U(g)[[ℏ]]` of a Lie algebra `g` over `k`: the topologically free module
of the formal power series in `ℏ` with coefficients in the enveloping algebra, on which an element
`x` of `g` acts by left multiplication with `x` on every coefficient.

See more: etingof-kazhdan-quantization-lie-bialgebras p.7
Convention: `k` is a commutative ring over which the enveloping algebra is free, as it is over a field. -/
noncomputable def regular (k : Type u) [CommRing k] (g : Type u) [LieRing g] [LieAlgebra k g]
    [Module.Free k (UniversalEnvelopingAlgebra k g)] : TopologicallyFreeLieModule k g :=
  .ofFormalAction (UniversalEnvelopingAlgebra k g)
    { toFun x := PowerSeries.C (Algebra.lmul k _ (UniversalEnvelopingAlgebra.ι k x))
      map_add' x y := by rw [map_add, map_add, map_add]
      map_smul' c x := by
        rw [map_smul, map_smul, RingHom.id_apply]
        ext n
        rw [PowerSeries.coeff_C, PowerSeries.coeff_smul, PowerSeries.coeff_C, smul_ite, smul_zero]
      map_lie' {x y} := by
        rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul, map_sub,
          map_mul, map_mul, LieRing.of_associative_ring_bracket] }

end Published2.DrinfeldCategory
