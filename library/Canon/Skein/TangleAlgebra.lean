/-
The stacking product on the skein module of boundary tangles in a thickened surface.
-/
import Canon.Skein.TangleRelations
import Canon.Skein.TangleMonoid
import Canon.Lemmas.Skein.TangleSkeinStack

/-!
# The skein algebra of tangles in a thickened surface

The skein module of stated boundary tangles in a thickened oriented surface `S × ℝ` is an algebra
over the ground ring: the product of the classes of two tangles is the class of the first tangle
stacked above the second, and the unit is the class of the empty tangle.  This holds for every
end locus and every type of labels; for the stated tangles of a surface, with ends over its
boundary and the two signs as states, it is the coarser stated skein algebra, in which the
boundary relations are not imposed: the algebra of stated skeins of Bonahon and Wong, with the
opposite product.

## Main definitions

* `Skein.TangleSkein.mul`: the stacking product for any end locus and any labels, as a bilinear
  map, with the instances `Ring (Skein.TangleSkein o X L R A)` and
  `Algebra R (Skein.TangleSkein o X L R A)`.
* `Skein.CoarseStatedSkein.mul`: the product of the coarser stated skein module of a surface,
  with the instances `Ring (Skein.CoarseStatedSkein o R A)` and
  `Algebra R (Skein.CoarseStatedSkein o R A)`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.TangleSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (X : Set S) (L : Type*) (R : Type*) [CommRing R] (A : Rˣ)

/-- The stacking product of the skein module of tangles in the thickened surface `S × ℝ`, for
any end locus and any type of labels: the `R`-bilinear map sending the classes of two stated
boundary tangles `T₁` and `T₂` to the class of the tangle obtained by stacking `T₁` above `T₂`.
Here `T₁` is pushed to the positive heights and `T₂` to the negative heights by two increasing
changes of the height coordinate, and the stack is their union; its ends keep their labels.  The
product is well defined on isotopy classes and on skein classes, because stacking a skein triple,
or a tangle and its union with a trivial loop, above or below a given tangle gives again a skein
triple, or a tangle and its union with a trivial loop. -/
def mul : TangleSkein o X L R A →ₗ[R] TangleSkein o X L R A →ₗ[R] TangleSkein o X L R A :=
  RelatorAlgebra.mul (TangleSkein.relSubmodule o X L R A) (TangleStack.mapDomain_mul_left_mem o R A)
    (TangleStack.mapDomain_mul_right_mem o R A)

/-- The stacking product is associative. -/
theorem mul_mul (x y z : TangleSkein o X L R A) :
    mul o X L R A (mul o X L R A x y) z = mul o X L R A x (mul o X L R A y z) :=
  RelatorAlgebra.mul_mul_eq (TangleSkein.relSubmodule o X L R A)
    (TangleStack.mapDomain_mul_left_mem o R A) (TangleStack.mapDomain_mul_right_mem o R A) x y z

/-- The class of the empty tangle is a left unit for the stacking product. -/
theorem mk_empty_mul (x : TangleSkein o X L R A) :
    mul o X L R A (mk o X L R A (StatedTangle.empty I X L)) x = x :=
  RelatorAlgebra.mk_one_mul (TangleSkein.relSubmodule o X L R A)
    (TangleStack.mapDomain_mul_left_mem o R A) (TangleStack.mapDomain_mul_right_mem o R A) x

/-- The class of the empty tangle is a right unit for the stacking product. -/
theorem mul_mk_empty (x : TangleSkein o X L R A) :
    mul o X L R A x (mk o X L R A (StatedTangle.empty I X L)) = x :=
  RelatorAlgebra.mul_mk_one (TangleSkein.relSubmodule o X L R A)
    (TangleStack.mapDomain_mul_left_mem o R A) (TangleStack.mapDomain_mul_right_mem o R A) x

end Skein.TangleSkein

namespace Skein.CoarseStatedSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (A : Rˣ)

/-- The product of the coarser stated skein algebra of the oriented surface `S`, the bigger
algebra of Lê that Bonahon and Wong introduced: its module `Skein.CoarseStatedSkein o R A` is
spanned by the isotopy classes of the stated tangles of `S` subject to the skein relation and the
trivial loop relation only, without boundary relations.  The product is the `R`-bilinear map
sending the stated skeins of two stated tangles `T₁` and `T₂` to the stated skein of the tangle
obtained by stacking `T₁` above `T₂`.  Here `T₁` is pushed to the positive heights and `T₂` to
the negative heights by two increasing changes of the height coordinate, and the stack is their
union; its ends keep their states.  The product is well defined on isotopy classes and on
skeins, because stacking a skein triple, or a tangle and its union with a trivial loop, above or
below a given tangle gives again a configuration of the same kind.

See more: le-triangular p.3
See more: costantino-le-stated-skein p.12
Convention: the product of Lê's bigger algebra S^cs(S), Costantino and Lê's coarser S_c(S): only the skein and trivial loop relations are imposed, no boundary relations; the first factor is stacked above the second, as in both sources; Bonahon and Wong put it below; S any oriented manifold, heights any reals. -/
abbrev mul : CoarseStatedSkein o R A →ₗ[R] CoarseStatedSkein o R A →ₗ[R] CoarseStatedSkein o R A :=
  TangleSkein.mul o (I.boundary S) ℤˣ R A

/-- The stated skeins of a surface form a ring: the product is the stacking product
`Skein.CoarseStatedSkein.mul` and the unit is the stated skein of the empty tangle.  The instance
has a high priority: at this type it is found before the ring structure of the general skein
module of tangles declared below, to which it unfolds. -/
instance (priority := high) instRing : Ring (CoarseStatedSkein o R A) where
  mul x y := mul o R A x y
  one := CoarseStatedSkein.mk o R A (StatedTangle.empty I (I.boundary S) ℤˣ)
  left_distrib x y z := map_add (mul o R A x) y z
  right_distrib x y z := LinearMap.map_add₂ (mul o R A) x y z
  zero_mul x := LinearMap.map_zero₂ (mul o R A) x
  mul_zero x := map_zero (mul o R A x)
  mul_assoc := TangleSkein.mul_mul o (I.boundary S) ℤˣ R A
  one_mul := TangleSkein.mk_empty_mul o (I.boundary S) ℤˣ R A
  mul_one := TangleSkein.mul_mk_empty o (I.boundary S) ℤˣ R A

/-- The stated skeins of a surface form an algebra over the ground ring, with the scalar action
of the module structure. -/
instance (priority := high) instAlgebra : Algebra R (CoarseStatedSkein o R A) :=
  Algebra.ofModule (fun r x y => LinearMap.map_smul₂ (mul o R A) r x y)
    (fun r x y => map_smul (mul o R A x) r y)

end Skein.CoarseStatedSkein

namespace Skein.TangleSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (X : Set S) (L : Type*) (R : Type*) [CommRing R] (A : Rˣ)

/-- The skein module of tangles in a thickened surface is a ring: the product is the stacking
product `Skein.TangleSkein.mul` and the unit is the class of the empty tangle. -/
instance instRing : Ring (TangleSkein o X L R A) where
  mul x y := mul o X L R A x y
  one := mk o X L R A (StatedTangle.empty I X L)
  left_distrib x y z := map_add (mul o X L R A x) y z
  right_distrib x y z := LinearMap.map_add₂ (mul o X L R A) x y z
  zero_mul x := LinearMap.map_zero₂ (mul o X L R A) x
  mul_zero x := map_zero (mul o X L R A x)
  mul_assoc := mul_mul o X L R A
  one_mul := mk_empty_mul o X L R A
  mul_one := mul_mk_empty o X L R A

/-- The skein module of tangles in a thickened surface is an algebra over the ground ring, with
the scalar action of the module structure. -/
instance instAlgebra : Algebra R (TangleSkein o X L R A) :=
  Algebra.ofModule (fun r x y => LinearMap.map_smul₂ (mul o X L R A) r x y)
    (fun r x y => map_smul (mul o X L R A x) r y)

end Skein.TangleSkein
