import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.Oper
import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.Oper.Sanity
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.CriticalLevel.Oper

/-- The multiplicative group `𝔾_m = Spec ℚ[T, T⁻¹]` over `Spec ℚ`, as a group object of
`Over (Spec ℚ)`. -/
noncomputable abbrev multiplicativeGroup : Grp (Over (Spec (CommRingCat.of ℚ))) :=
  (hopfSpec (CommRingCat.of ℚ)).obj (op (CommHopfAlgCat.of ℚ (LaurentPolynomial ℚ)))

attribute [local instance] EquivariantIso.regularAct

/-- The identity element of `Isom_{χ,χ}` for the trivial `𝔾_m`-torsor over `Spec ℚ`: the identity
automorphism of `𝔾_m` acting on itself by right multiplication is `𝔾_m`-equivariant.
Catalogue: rt-def-set-isomorphisms-between-local-systems-underlying-two-opers. -/
noncomputable def gmTrivialTorsorRefl :
    EquivariantIso multiplicativeGroup.X multiplicativeGroup.X multiplicativeGroup.X where
  iso := Iso.refl _
  act_comp _ _ := by simp

/-- The global point `-1 ∈ 𝔾_m(ℚ)`: `Spec` of `ℚ[T, T⁻¹] → ℚ`, `T ↦ -1`. -/
noncomputable def minusOne : 𝟙_ (Over (Spec (CommRingCat.of ℚ))) ⟶ multiplicativeGroup.X :=
  Over.homMk (Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (RingHom.id ℚ) (-1)) :
      CommRingCat.of (LaurentPolynomial ℚ) ⟶ CommRingCat.of ℚ)) <| by
    refine (Spec.map_comp (CommRingCat.ofHom (algebraMap ℚ (LaurentPolynomial ℚ))) _).symm.trans ?_
    refine Eq.trans ?_ (Spec.map_id (CommRingCat.of ℚ))
    congr 1
    ext r
    simp

/-- An element of `Isom_{χ,χ}` for the trivial `𝔾_m`-torsor over `Spec ℚ` (Frenkel §10.3.7,
`Isom_{χ,χ} = ^LG` acting by left multiplication for the trivial torsor, here `^LG = 𝔾_m`):
left multiplication `x ↦ (-1) x` by the point `-1 ∈ 𝔾_m(ℚ)`, which commutes with the right
action `x ↦ x g`.
Catalogue: rt-def-set-isomorphisms-between-local-systems-underlying-two-opers. -/
noncomputable def gmLeftMulMinusOne :
    EquivariantIso multiplicativeGroup.X multiplicativeGroup.X multiplicativeGroup.X where
  iso := EquivariantIso.leftMul minusOne
  act_comp x b := by
    change (x * b) ≫ ((toUnit _ ≫ minusOne) * 𝟙 _) = (x ≫ ((toUnit _ ≫ minusOne) * 𝟙 _)) * b
    rw [MonObj.comp_mul, MonObj.comp_mul, Category.comp_id, Category.comp_id, ← Category.assoc,
      ← Category.assoc, comp_toUnit, comp_toUnit, mul_assoc]

end RT.Witnesses.RepresentationTheory.GeometricLanglands.CriticalLevel.Oper
