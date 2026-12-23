/-
The stacking product on the stated skein module of a surface.
-/
import Canon.Lemmas.Skein.StatedStack
import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# The stated skein algebra of a surface

Two stated tangles over a surface `S` are multiplied by stacking the first above the second.  The
defining relations of the stated skein module are carried along by stacking, so the product
descends to the stated skein module and makes it an algebra over the ring of coefficients, the
stated skein algebra, with the class of the empty tangle as unit.

## Main definitions

* `Skein.StatedSkein.mul o R r`: the product of the stated skein module, a bilinear map.
* `Skein.statedSkeinAlgebra o R r`: the stated skein algebra, an object of the category of
  `R`-algebras: the stated skein module with the product `Skein.StatedSkein.mul` and the class of
  the empty tangle as unit.
* the instances `Ring (Skein.StatedSkein o R r)` and `Algebra R (Skein.StatedSkein o R r)`: the
  structures that the stated skein algebra carries, on the type of the stated skein module.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

namespace StatedSkein

variable (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- The product of the stated skein module of the oriented surface `S`: the `R`-bilinear map that
sends the classes of two stated tangles `T₁` and `T₂` to the class of `T₁` stacked above `T₂`.
In the stack, `T₁` is moved to the positive heights by the change of heights `t ↦ exp t`, `T₂` is
moved to the negative heights by the change of heights `t ↦ -exp (-t)`, and the stack is the
union of the two, each end keeping its state.  With this product the stated skein module is the
stated skein algebra.

See more: le-triangular p.7
See more: costantino-le-stated-skein p.12
Convention: the first factor is stacked above the second, as in the sources; the two tangles are moved into the upper and the lower half of the thickened surface by two fixed changes of height in place of an isotopy. -/
def mul : StatedSkein o R r →ₗ[R] StatedSkein o R r →ₗ[R] StatedSkein o R r :=
  RelatorAlgebra.mul (statedSkeinSubmodule o R r)
    (StatedStack.mapDomain_mul_left_mem o R r) (StatedStack.mapDomain_mul_right_mem o R r)

/-- The ring structure of the stated skein module given by stacking: the product is the stacking
product `Skein.StatedSkein.mul` and the unit is the class of the empty tangle. -/
instance instRingStacking : Ring (StatedSkein o R r) where
  mul x y := mul o R r x y
  one := mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ)
  left_distrib x y z := map_add (mul o R r x) y z
  right_distrib x y z := LinearMap.map_add₂ (mul o R r) x y z
  zero_mul x := LinearMap.map_zero₂ (mul o R r) x
  mul_zero x := map_zero (mul o R r x)
  mul_assoc := RelatorAlgebra.mul_mul_eq _ _ _
  one_mul := RelatorAlgebra.mk_one_mul _ _ _
  mul_one := RelatorAlgebra.mul_mk_one _ _ _

/-- The stated skein module with the stacking product is an algebra over the ground ring, with
the scalar action of the module structure. -/
instance instAlgebraStacking : Algebra R (StatedSkein o R r) :=
  Algebra.ofModule (fun c x y => LinearMap.map_smul₂ (mul o R r) c x y)
    (fun c x y => map_smul (mul o R r x) c y)

end StatedSkein

variable (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- The stated skein algebra of the oriented surface `S` over the commutative ring `R`, for a
unit `r` of `R` in the role of the square root `q^(1/2)` of the quantum parameter: the stated
skein module of `S` with the product given by stacking, for which the product of the classes of
two stated tangles `T₁` and `T₂` is the class of `T₁` stacked above `T₂`, and with the class of
the empty tangle as unit.  It is an algebra over `R`, given here as an object of the category of
`R`-algebras; its elements are those of the stated skein module.

The sources take a punctured bordered surface for `S`.  Here `S` is any oriented manifold with
boundary, with the same relations and the same product, so that the bigon can be taken in the
form of the strip `[0, 1] × ℝ`.  On a manifold whose dimension is not two there are no
relations, and the algebra is the free module on the isotopy classes of stated tangles with the
stacking product; on a surface with a closed boundary component the relations are those of the
sources, with the collapse that they note for such a surface.

See more: le-triangular p.7
See more: costantino-le-stated-skein p.12
Convention: the first factor is stacked above the second, as in the sources; r is the source's q^(1/2); the surface is any oriented manifold with boundary, thickened by the real line. -/
abbrev statedSkeinAlgebra : AlgCat R :=
  AlgCat.of R (StatedSkein o R r)

namespace StatedSkein

/-- The ring structure of the stated skein algebra, on the type of the stated skein module. -/
instance instRing : Ring (StatedSkein o R r) :=
  (statedSkeinAlgebra o R r).isRing

/-- The algebra structure of the stated skein algebra over the ground ring, on the type of the
stated skein module. -/
instance instAlgebra : Algebra R (StatedSkein o R r) :=
  (statedSkeinAlgebra o R r).isAlgebra

/-- The addition of the stated skein algebra, on the type of the stated skein module. -/
instance instAddCommGroup : AddCommGroup (StatedSkein o R r) :=
  (statedSkeinAlgebra o R r).isRing.toAddCommGroup

/-- The scalar multiplication of the stated skein algebra, on the type of the stated skein
module. -/
instance instModule : Module R (StatedSkein o R r) :=
  (statedSkeinAlgebra o R r).isAlgebra.toModule

end StatedSkein

end Skein
