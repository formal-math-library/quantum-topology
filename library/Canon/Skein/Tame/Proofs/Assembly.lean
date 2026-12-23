import Canon.Bridge.Proofs.CharacterVariety.CharRing
import Canon.Bridge.Proofs.Skein.TameModule
import Canon.Lemmas.CharacterVariety.CharRingFunctorial
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterScheme
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Skein.TameDimension.Proofs
import Canon.Skein.Module
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Dimension bounds read on a model in the other part of the library

The bounds for tame skein modules follow from those of the other part of the library once the skein modules
and the fundamental group are identified with those of a closed connected model.

## Main results

* `Skein.dimension_bounds_of_model`
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

namespace Skein

universe u v

/-- The extended natural rank is unchanged by a linear equivalence across universes. -/
theorem toENat_rank_eq_of_linearEquiv {R : Type*} [Semiring R] {V : Type u} {W : Type v}
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] (e : V ≃ₗ[R] W) :
    Cardinal.toENat (Module.rank R V) = Cardinal.toENat (Module.rank R W) := by
  simpa using congrArg Cardinal.toENat e.lift_rank_eq

/-- An isomorphism of commutative algebras matches the nilradicals. -/
def nilradicalEquiv {k A B : Type*} [CommSemiring k] [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] (e : A ≃ₐ[k] B) : nilradical A ≃ₗ[k] nilradical B where
  toFun x := ⟨e x.1, mem_nilradical.2 ((mem_nilradical.1 x.2).map e)⟩
  invFun y := ⟨e.symm y.1, mem_nilradical.2 ((mem_nilradical.1 y.2).map e.symm)⟩
  map_add' x y := Subtype.ext (map_add e x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul e c x.1)
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

/-- A linear equivalence of `ℚ[A, A⁻¹]`-modules matches the kernels of a scalar, as spaces over
`ℚ`. -/
def torsionByEquiv {S S' : Type*} [AddCommGroup S] [Module ℚ[T;T⁻¹] S] [AddCommGroup S']
    [Module ℚ[T;T⁻¹] S'] (e : S ≃ₗ[ℚ[T;T⁻¹]] S') (a : ℚ[T;T⁻¹]) :
    RestrictScalars ℚ ℚ[T;T⁻¹] (Submodule.torsionBy ℚ[T;T⁻¹] S a) ≃ₗ[ℚ]
      RestrictScalars ℚ ℚ[T;T⁻¹] (Submodule.torsionBy ℚ[T;T⁻¹] S' a) :=
  let f : Submodule.torsionBy ℚ[T;T⁻¹] S a ≃ₗ[ℚ[T;T⁻¹]] Submodule.torsionBy ℚ[T;T⁻¹] S' a :=
    e.ofSubmodules _ _ (by
      ext y
      rw [Submodule.mem_map_equiv]
      simp only [Submodule.mem_torsionBy_iff]
      rw [← e.symm.map_smul, LinearEquiv.map_eq_zero_iff])
  { ((RestrictScalars.addEquiv ℚ ℚ[T;T⁻¹] _).trans
      (f.toAddEquiv.trans (RestrictScalars.addEquiv ℚ ℚ[T;T⁻¹] _).symm)) with
    map_smul' := fun c y => f.map_smul (algebraMap ℚ ℚ[T;T⁻¹] c) y }

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {x : M}

/-- The dimension bounds for a tame skein module, given a model of the manifold in the other
part of the library with the same skein modules and the same fundamental group.

Route: the bounds on the model are `Canon.tame_skeinModule_dimension_bounds_proved`; the character
rings are compared by `CharacterVariety.charRingEquiv`, their points by
`Canon.CharacterVariety.exists_equiv_characterVariety`. -/
theorem dimension_bounds_of_model (M' : Type) [TopologicalSpace M'] [T2Space M']
    [CompactSpace M'] [ConnectedSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) ∞ M'] (o' : Canon.ManifoldOrientation (𝓡 3) M') (x' : M')
    (p : FundamentalGroup M x ≃* FundamentalGroup M' x')
    (eL : SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit ≃ₗ[ℚ[T;T⁻¹]]
      Canon.SkeinModule o' ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)
    (eQ : SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) ≃ₗ[RatFunc ℚ]
      Canon.SkeinModule o' (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))
    (h : IsTame (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)) :
    (ENat.card (CharacterVariety.CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ) ≤
        Cardinal.toENat (Module.rank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) ∧
      Cardinal.toENat (Module.rank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) ≤
        Cardinal.toENat (Module.rank ℂ (CharacterVariety.CharRing ℂ (FundamentalGroup M x)))) ∧
    Cardinal.toENat (Module.rank ℚ (RestrictScalars ℚ ℚ[T;T⁻¹]
        (Submodule.torsionBy ℚ[T;T⁻¹]
          (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)
          (LaurentPolynomial.T 1 + 1)))) ≤
      Cardinal.toENat (Module.rank ℂ
        (nilradical (CharacterVariety.CharRing ℂ (FundamentalGroup M x)))) ∧
    (IsReduced (CharacterVariety.CharRing ℂ (FundamentalGroup M x)) →
      Cardinal.toENat (Module.rank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) =
        ENat.card (CharacterVariety.CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ) ∧
      ∀ (y : SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) (n : ℕ), 0 < n →
        (LaurentPolynomial.T 1 + 1 : ℚ[T;T⁻¹]) ^ n • y = 0 → y = 0) := by
  have : LocallyPathConnectedSpace M' := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡 3)
  have : PathConnectedSpace M' := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have := Canon.fundamentalGroup_fg (x₀ := x') (M := M') (𝓡 3)
  let c : CharacterVariety.CharRing ℂ (FundamentalGroup M x) ≃ₐ[ℂ]
      Canon.CharacterVariety.characterRing (FundamentalGroup M' x') :=
    (CharacterVariety.CharRing.mapEquiv ℂ p).trans (CharacterVariety.charRingEquiv _)
  obtain ⟨q, -⟩ :=
    Canon.CharacterVariety.exists_equiv_characterVariety (G := FundamentalGroup M' x')
  have hcard : ENat.card (CharacterVariety.CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ) =
      Cardinal.toENat (Cardinal.mk
        (Canon.CharacterVariety.characterVariety (FundamentalGroup M' x'))) := by
    rw [ENat.card_congr ((c.arrowCongr AlgEquiv.refl).trans q.symm)]
    rfl
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := Canon.tame_skeinModule_dimension_bounds_proved M' o' x' (h.toOther eL)
  rw [hcard, toENat_rank_eq_of_linearEquiv eQ, toENat_rank_eq_of_linearEquiv c.toLinearEquiv,
    toENat_rank_eq_of_linearEquiv (nilradicalEquiv c),
    toENat_rank_eq_of_linearEquiv (torsionByEquiv eL (LaurentPolynomial.T 1 + 1))]
  refine ⟨⟨h1, h2⟩, h3, fun hred => ?_⟩
  obtain ⟨h5, h6⟩ := h4 (isReduced_of_injective c.symm c.symm.injective)
  exact ⟨h5, fun y n _ hy => eq_zero_of_pow_smul_eq_zero eL h6 y n hy⟩

end Skein
