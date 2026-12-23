/-
The Frobenius algebra of an inclusion of algebras with a conditional expectation.
-/
import Canon.CategoryTheory.Monoidal.FrobeniusAlgebra
import Canon.Published3.Subfactor.InclusionComul
import Canon.Published3.Subfactor.InclusionCounit

/-!
# The Frobenius algebra of an inclusion

A subfactor `N ⊆ M` of finite index makes `M` a Frobenius algebra in the category of
`N`-`N`-bimodules: its unit is the inclusion of `N` and its counit is the conditional expectation of
`M` onto `N`.  The construction is algebraic.  It is made here for a subalgebra `N` of an algebra
`M` over a commutative ring and a map `E : M → N` of `N`-`N`-bimodules with finite dual bases.

## Main definitions

* `Published3.Subfactor.inclusionFrobenius`: the Frobenius algebra `M`.
-/

namespace Published3.Subfactor

open CategoryTheory MonoidalCategory MulOpposite TensorProduct _root_.Subfactor

universe w u

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M]

variable {N : Subalgebra k M} {ι : Type*} [Fintype ι] {E : M →ₗ[k] N} {b c : ι → M}

section Laws

variable (hb : ∀ m, ∑ i, b i * (E (c i * m) : M) = m) (hc : ∀ m, ∑ i, (E (m * b i) : M) * c i = m)

theorem inclusionComul_apply (m : M) :
    (inclusionComul hb hc).hom (inclusionBimodule.equiv N m) =
      ∑ i, inclusionTmul N (m * b i) (c i) :=
  rfl

theorem inclusionComul_counit_left (hE : ∀ (a b : N) (m : M), E (a * m * b) = a * E m * b) :
    inclusionComul hb hc ≫ inclusionCounit E hE ▷ inclusionBimodule N =
      (λ_ (inclusionBimodule N)).inv := by
  rw [← cancel_mono (λ_ (inclusionBimodule N)).hom, Iso.inv_hom_id, Category.assoc]
  refine inclusion_ext fun m => ?_
  rw [comp_hom_apply, inclusionComul_apply]
  refine (hom_sum_apply _ _ (fun i => inclusionBimodule.equiv N (E (m * b i) * c i))
    fun i => ?_).trans ?_
  · rw [comp_hom_apply, inclusionTmul, whiskerRight_hom_tmul, inclusionCounit_apply]
    refine (BimodCatB.leftUnitor_hom_tmul _ _ _).trans ?_
    rw [inclusionBimodule.smul_equiv]
    simp
  · rw [← map_sum, hc]
    rfl

theorem inclusionComul_counit_right (hE : ∀ (a b : N) (m : M), E (a * m * b) = a * E m * b) :
    inclusionComul hb hc ≫ inclusionBimodule N ◁ inclusionCounit E hE =
      (ρ_ (inclusionBimodule N)).inv := by
  rw [← cancel_mono (ρ_ (inclusionBimodule N)).hom, Iso.inv_hom_id, Category.assoc]
  refine inclusion_ext fun m => ?_
  rw [comp_hom_apply, inclusionComul_apply]
  refine (hom_sum_apply _ _ (fun i => inclusionBimodule.equiv N (m * b i * E (c i)))
    fun i => ?_).trans ?_
  · rw [comp_hom_apply, inclusionTmul, whiskerLeft_hom_tmul, inclusionCounit_apply]
    refine (BimodCatB.rightUnitor_hom_tmul _ _ _).trans ?_
    rw [inclusionBimodule.smul_equiv]
    simp
  · rw [← map_sum]
    have h := congrArg (m * ·) (hb 1)
    simp only [mul_one, Finset.mul_sum, ← mul_assoc] at h
    rw [h]
    rfl

theorem mul_inclusionComul_apply (m m' : M) :
    (inclusionBimodule.mul N ≫ inclusionComul hb hc).hom (inclusionTmul N m m') =
      ∑ i, inclusionTmul N (m * m' * b i) (c i) := by
  rw [comp_hom_apply, inclusionTmul, inclusionBimodule.mul_tmul, inclusionComul_apply]

theorem inclusionComul_frobenius_left :
    inclusionBimodule N ◁ inclusionComul hb hc ≫
      (α_ (inclusionBimodule N) (inclusionBimodule N) (inclusionBimodule N)).inv ≫
        inclusionBimodule.mul N ▷ inclusionBimodule N =
      inclusionBimodule.mul N ≫ inclusionComul hb hc := by
  refine inclusion_ext₂ fun m m' => ?_
  rw [mul_inclusionComul_apply, comp_hom_apply, inclusionTmul, whiskerLeft_hom_tmul,
    inclusionComul_apply, tmul_sum]
  refine hom_sum_apply _ _ _ fun i => ?_
  rw [comp_hom_apply, inclusionTmul, associator_inv_tmul, whiskerRight_hom_tmul,
    inclusionBimodule.mul_tmul, mul_assoc]
  rfl

theorem inclusionComul_frobenius_right :
    inclusionBimodule.mul N ≫ inclusionComul hb hc =
      inclusionComul hb hc ▷ inclusionBimodule N ≫
      (α_ (inclusionBimodule N) (inclusionBimodule N) (inclusionBimodule N)).hom ≫
        inclusionBimodule N ◁ inclusionBimodule.mul N := by
  refine inclusion_ext₂ fun m m' => ?_
  rw [mul_inclusionComul_apply, ← sum_inclusionTmul_eq hb hc, comp_hom_apply, inclusionTmul,
    whiskerRight_hom_tmul, inclusionComul_apply, sum_tmul]
  refine (hom_sum_apply _ _ _ fun i => ?_).symm
  rw [comp_hom_apply, inclusionTmul]
  refine (congrArg _ (BimodCatB.associator_hom_tmul _ _ _ _ _ _)).trans ?_
  rw [whiskerLeft_hom_tmul, inclusionBimodule.mul_tmul]
  rfl

theorem inclusionComul_coassoc :
    inclusionComul hb hc ≫ inclusionComul hb hc ▷ inclusionBimodule N ≫
      (α_ (inclusionBimodule N) (inclusionBimodule N) (inclusionBimodule N)).hom =
      inclusionComul hb hc ≫ inclusionBimodule N ◁ inclusionComul hb hc := by
  refine inclusion_ext fun m => ?_
  rw [comp_hom_apply (inclusionComul hb hc), comp_hom_apply (inclusionComul hb hc),
    inclusionComul_apply]
  refine (hom_sum_apply _ _ (fun j => Finset.sum (M := (inclusionBimodule N ⊗
    inclusionBimodule N ⊗ inclusionBimodule N).toModuleCat) Finset.univ fun i =>
      bimodTensor.tmul (inclusionBimodule.equiv N (m * b i)) (inclusionTmul N (c i * b j) (c j)))
    fun j => ?_).trans ?_
  · rw [comp_hom_apply, inclusionTmul, whiskerRight_hom_tmul, inclusionComul_apply,
      ← sum_inclusionTmul_eq hb hc, sum_tmul]
    exact hom_sum_apply _ _ _ fun i => BimodCatB.associator_hom_tmul _ _ _ _ _ _
  · rw [Finset.sum_comm]
    refine (hom_sum_apply _ _ _ fun i => ?_).symm
    rw [inclusionTmul, whiskerLeft_hom_tmul, inclusionComul_apply, tmul_sum]

end Laws

/-- The **Frobenius algebra of an inclusion** `N ⊆ M` of algebras of finite index with a conditional
expectation `E` of `M` onto `N`: the object `M` of the category of `N`-`N`-bimodules with the
inclusion of `N` as unit, the multiplication of `M`, the counit `E` and the comultiplication given
by dual bases for `E`.

See more: standard notion (an algebra of finite index over a subalgebra `N` is a Frobenius algebra in the category of `N`-`N`-bimodules)
See more: muger-subfactors-categories-i p.4
Convention: finite index is used in the form that `E` has finite dual bases `b` and `c`. -/
noncomputable def inclusionFrobenius (hE : ∀ (a b : N) (m : M), E (a * m * b) = a * E m * b)
    (hb : ∀ m, ∑ i, b i * (E (c i * m) : M) = m) (hc : ∀ m, ∑ i, (E (m * b i) : M) * c i = m) :
    FrobeniusAlgebraIn (BimodCatB k N) where
  Q := inclusionBimodule N
  v := inclusionBimodule.unit N
  v' := inclusionCounit E hE
  w := inclusionComul hb hc
  w' := inclusionBimodule.mul N
  frobenius := ⟨inclusionComul_frobenius_left hb hc, inclusionComul_frobenius_right hb hc⟩
  counit := ⟨inclusionComul_counit_left hb hc hE, inclusionComul_counit_right hb hc hE⟩
  unit := ⟨inclusionBimodule.unit_mul N, inclusionBimodule.mul_unit N⟩
  coassoc := inclusionComul_coassoc hb hc
  assoc := inclusionBimodule.mul_assoc N

end Published3.Subfactor
