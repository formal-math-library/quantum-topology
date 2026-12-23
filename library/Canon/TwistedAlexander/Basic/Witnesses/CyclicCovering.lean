/-
The first homology of an infinite cyclic covering as a module over the Laurent polynomials.
-/
import Canon.Lemmas.TwistedAlexander.InvertClass
import Canon.Lemmas.TwistedAlexander.Space
import Canon.TwistedAlexander.Basic.Witnesses.Group

/-!
# The homology of an infinite cyclic covering

* `TwistedAlexanderB.exists_addEquiv_module_inv_singularHomology_covering`: for the monodromy
  character `μ` of an infinite cyclic covering, the twisted Alexander module of degree one of the
  class `μ` is the first homology of the covering space, on which `t` acts as the inverse of the
  translation by `1`.
-/

open scoped LaurentPolynomial TensorProduct

open CategoryTheory LaurentPolynomial

namespace TwistedAlexanderB

/-- Let `p : E → X` be the quotient of a path connected space by an action of the group of integers
and a covering map, and let `μ` be its monodromy character, which sends a loop whose lift starting at
`e` ends at `k +ᵥ e` to `k`.  The homology of degree one of `X` with coefficients in `ℤ[t^{±1}]`, on
which `g` acts as `t^{-μ(g)}`, is the first singular homology of `E`, and `t` acts on it as the map
induced by `y ↦ -1 +ᵥ y`. -/
theorem exists_addEquiv_module_inv_singularHomology_covering {E X : Type} [TopologicalSpace E]
    [TopologicalSpace X] [AddAction ℤ E] {p : E → X} (hp : IsAddQuotientCoveringMap p ℤ)
    [PathConnectedSpace E] (e : E) :
    ∃ Φ : TwistedAlexanderB.module (Hurewicz.monodromyInt hp e)⁻¹
          (Representation.trivial ℤ (FundamentalGroup X (p e)) ℤ) 1 ≃+
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)),
      ∀ m, Φ ((T 1 : ℤ[T;T⁻¹]) • m) =
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).map
            (TopCat.ofHom ⟨fun y : E => (-1 : ℤ) +ᵥ y, hp.continuous_const_vadd (-1)⟩)).hom
          (Φ m) := by
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_singularHomology_covering hp e
  let f := moduleLinearEquivGroupModule (Hurewicz.monodromyInt hp e)
    (Representation.trivial ℤ (FundamentalGroup X (p e)) ℤ) 1 le_rfl
  obtain ⟨j, hj⟩ := exists_semilinearMap_module_inv (Hurewicz.monodromyInt hp e)
    (Representation.trivial ℤ (FundamentalGroup X (p e)) ℤ) 1
  refine ⟨(AddEquiv.ofBijective j.toAddMonoidHom hj).trans (f.toAddEquiv.trans Φ), fun m => ?_⟩
  have hj1 : j ((T 1 : ℤ[T;T⁻¹]) • m) = (T (-1) : ℤ[T;T⁻¹]) • j m :=
    (j.map_smulₛₗ (T 1) m).trans (congrArg (· • j m) (invert_T 1))
  have hf1 : f ((T (-1) : ℤ[T;T⁻¹]) • j m) = (T (-1) : ℤ[T;T⁻¹]) • f (j m) := f.map_smul _ _
  have hinv : (T 1 : ℤ[T;T⁻¹]) • (T (-1) : ℤ[T;T⁻¹]) • f (j m) = f (j m) := by
    rw [smul_smul, ← T_add, add_neg_cancel, T_zero, one_smul]
  have hcomp : TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩ ≫
      TopCat.ofHom ⟨fun y : E => (-1 : ℤ) +ᵥ y, hp.continuous_const_vadd (-1)⟩ =
        𝟙 (TopCat.of E) :=
    TopCat.hom_ext (ContinuousMap.ext fun y => neg_vadd_vadd 1 y)
  have hid : ∀ y, (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨fun y : E => (-1 : ℤ) +ᵥ y, hp.continuous_const_vadd (-1)⟩)).hom
      ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom y) = y :=
    fun y => by
      rw [← ModuleCat.comp_apply, ← Functor.map_comp, hcomp, CategoryTheory.Functor.map_id]
      rfl
  have h := hΦ ((T (-1) : ℤ[T;T⁻¹]) • f (j m))
  refine (congrArg (fun x => Φ (f x)) hj1).trans ((congrArg Φ hf1).trans ?_)
  exact (hid _).symm.trans (congrArg _ (h.symm.trans (congrArg Φ hinv)))

end TwistedAlexanderB
