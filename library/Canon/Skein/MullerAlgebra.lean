/-
The stacking product on the skein module of a marked surface.
-/
import Canon.Skein.Muller
import Canon.Skein.TangleMonoid
import Canon.Lemmas.Skein.MullerStack

/-!
# The skein algebra of a marked surface

The skein module of a marked surface `(S, P)` is an algebra over the ground ring: the product of
the classes of two `P`-tangles is the class of the first tangle stacked above the second, and the
unit is the class of the empty tangle.

## Main definitions

* `Skein.MullerSkein.mul`: the stacking product, as a bilinear map.
* The instances `Ring (Skein.MullerSkein o P R q)` and `Algebra R (Skein.MullerSkein o P R q)`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R] (q : Rˣ)

/-- The product of the skein module of the marked surface `(S, P)`: the `R`-bilinear map sending
the classes of two `P`-tangles `T₁` and `T₂` to the class of the tangle obtained by stacking `T₁`
above `T₂`.  Here `T₁` is pushed to the positive heights and `T₂` to the negative heights by two
increasing changes of the height coordinate, and the stack is their union.  The product is well
defined on isotopy classes and on skein classes, because stacking a skein triple, a tangle and
its union with a trivial loop, or a tangle and its union with a trivial arc, above or below a
given tangle gives again a configuration of the same kind.

See more: le-triangular p.28
See more: muller-skein-cluster-marked-surfaces p.11
See more: muller-skein-cluster-marked-surfaces p.12
Convention: the first factor is stacked above the second, crossing over it. -/
def mul : MullerSkein o P R q →ₗ[R] MullerSkein o P R q →ₗ[R] MullerSkein o P R q :=
  RelatorAlgebra.mul (mullerSubmodule o P R q) (TangleStack.muller_mapDomain_mul_left_mem o P R q)
    (TangleStack.muller_mapDomain_mul_right_mem o P R q)

/-- The skein module of a marked surface is a ring: the product is the stacking product
`Skein.MullerSkein.mul` and the unit is the class of the empty tangle. -/
instance : Ring (MullerSkein o P R q) where
  mul x y := mul o P R q x y
  one := mk o P R q (StatedTangle.empty I P Unit)
  left_distrib x y z := map_add (mul o P R q x) y z
  right_distrib x y z := LinearMap.map_add₂ (mul o P R q) x y z
  zero_mul x := LinearMap.map_zero₂ (mul o P R q) x
  mul_zero x := map_zero (mul o P R q x)
  mul_assoc := RelatorAlgebra.mul_mul_eq _ _ _
  one_mul := RelatorAlgebra.mk_one_mul _ _ _
  mul_one := RelatorAlgebra.mul_mk_one _ _ _

/-- The skein module of a marked surface is an algebra over the ground ring, with the scalar
action of the module structure. -/
instance : Algebra R (MullerSkein o P R q) :=
  Algebra.ofModule (fun r x y => LinearMap.map_smul₂ (mul o P R q) r x y)
    (fun r x y => map_smul (mul o P R q x) r y)

end Skein.MullerSkein
