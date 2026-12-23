import Canon.Topology.Category.GSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Int

namespace TopologicalGCategoryInfiniteGroup

open CategoryTheory Limits

/-- `ℤ` (written multiplicatively) mapped into the automorphisms of the `ℝ`-algebra `ℂ`,
`n ↦ conj^n`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §2.1,
unnumbered, pdf p. 9.

Catalogue: ht-def-topological-g-category. -/
noncomputable def conjPow : Multiplicative ℤ →* (ℂ ≃ₐ[ℝ] ℂ) :=
  zpowersHom _ Complex.conjAe

/-- The zero morphisms of `SingleObj ℂ`: the number `0`, since `0 * f = f * 0 = 0`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §2.1,
unnumbered, pdf p. 9.

Catalogue: ht-def-topological-g-category. -/
scoped instance instHasZeroMorphisms : HasZeroMorphisms (SingleObj ℂ) where
  zero _ _ := ⟨(0 : ℂ)⟩
  comp_zero f _ := zero_mul (show ℂ from f)
  zero_comp _ _ _ f := mul_zero (show ℂ from f)

/-- The hom space of `SingleObj ℂ` carries the usual topology of `ℂ`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §2.1,
unnumbered, pdf p. 9.

Catalogue: ht-def-topological-g-category. -/
scoped instance instTopologicalSpaceHom (X Y : SingleObj ℂ) : TopologicalSpace (X ⟶ Y) :=
  inferInstanceAs (TopologicalSpace ℂ)

/-- `ℤ` acts on the hom space `ℂ` of `SingleObj ℂ` by powers of complex conjugation,
`n • z = conj^n z`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §2.1,
unnumbered, pdf p. 9.

Catalogue: ht-def-topological-g-category. -/
noncomputable scoped instance instMulActionHom (X Y : SingleObj ℂ) :
    MulAction (Multiplicative ℤ) (X ⟶ Y) :=
  MulAction.compHom ℂ conjPow

/-- Fact (1): `SingleObj ℂ`, with hom space `ℂ`, zero morphism `0` and `ℤ` acting by
powers of conjugation, is a topological `ℤ`-category in the sense of `TopologicalGCategory`, `ℤ`
discrete. HHR's standing assumption is that `G` be finite; `ℤ` is not (fact (2),
`not_finite_multiplicativeInt`). The action is not trivial (`exists_smul_ne`) and factors
through `ℤ/2`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §2.1,
unnumbered, pdf p. 9.
Catalogue: ht-def-topological-g-category. -/
theorem topologicalGCategory_singleObjComplex :
    TopologicalGCategory (Multiplicative ℤ) (SingleObj ℂ) where
  continuousSMul _ _ :=
    ⟨continuous_prod_of_discrete_left.2 fun g =>
      LinearMap.continuous_of_finiteDimensional (conjPow g).toLinearMap⟩
  compactlyGenerated _ _ := inferInstanceAs (CompactlyGeneratedSpace ℂ)
  weakHausdorff _ _ := ⟨fun _ k => (isCompact_range (Y := ℂ) k.continuous).isClosed⟩
  smul_zero g _ _ := map_zero (conjPow g)
  smul_id g _ := map_one (conjPow g)
  smul_comp g _ _ _ f f' := map_mul (conjPow g) (show ℂ from f') (show ℂ from f)
  continuous_comp X Y Z :=
    @continuous_from_compactlyGenerated _ _ (TopCat.of ((X ⟶ Y) × (Y ⟶ Z))).str _ _ fun _ k =>
      (show Continuous fun p : ℂ × ℂ => p.2 * p.1 from continuous_snd.mul continuous_fst).comp
        k.2

/-- Fact (2): the assumption that the declaration drops fails at the group of
`topologicalGCategory_singleObjComplex`: HHR's `G` is finite, and `ℤ` is not.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §2.1,
unnumbered, pdf p. 9.
Catalogue: ht-def-topological-g-category. -/
theorem not_finite_multiplicativeInt : ¬ Finite (Multiplicative ℤ) :=
  not_finite_iff_infinite.2 (inferInstanceAs (Infinite ℤ))

/-- Both facts at once: a topological `G`-category at a group `G` that is not finite.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §2.1,
unnumbered, pdf p. 9.
Catalogue: ht-def-topological-g-category. -/
theorem topologicalGCategory_and_not_finite :
    TopologicalGCategory (Multiplicative ℤ) (SingleObj ℂ) ∧ ¬ Finite (Multiplicative ℤ) :=
  ⟨topologicalGCategory_singleObjComplex, not_finite_multiplicativeInt⟩

/-- Non-degeneracy: the generator of `ℤ` moves the morphism `I` of `SingleObj ℂ` (to `-I`), so
the action on the hom space is not trivial.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §2.1,
unnumbered, pdf p. 9.
Catalogue: ht-def-topological-g-category. -/
theorem exists_smul_ne :
    ∃ (g : Multiplicative ℤ) (f : SingleObj.star ℂ ⟶ SingleObj.star ℂ), g • f ≠ f := by
  refine ⟨Multiplicative.ofAdd 1, Complex.I, fun h => ?_⟩
  change (conjPow (Multiplicative.ofAdd 1)) Complex.I = Complex.I at h
  rw [conjPow, zpowersHom_apply, toAdd_ofAdd, zpow_one, Complex.conjAe_coe,
    Complex.conj_I] at h
  have him := congrArg Complex.im h
  norm_num at him

end TopologicalGCategoryInfiniteGroup
