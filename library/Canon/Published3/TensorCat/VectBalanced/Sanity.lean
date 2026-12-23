/-
Tests for the canonical balancing over the vector spaces.
-/
import Canon.Lemmas.Links3.TensorCat.VectBalancing
import Canon.Published3.TensorCat.VectBalanced
import Canon.Published3.TensorCat.VectorSpaceBalancing

/-!
# Tests for the canonical balancing over the vector spaces

* It is the only balancing over the vector spaces, and the canonical one of
  `Published3.vectorSpaceBalancing`.
* A vector that acts on the first variable acts, after the balancing, on the second one.
* With it a Deligne–Kelly product is a relative tensor product over the vector spaces.
* For the tensor product of vector spaces it is the associator.
-/

namespace Published3.TensorCat.VectBalancedSanity

open CategoryTheory MonoidalCategory PrTensor
open scoped MonoidalLeftAction MonoidalRightAction

universe u

section

variable {k : Type u} [Field k]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction (ModuleCat.{u} k) M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (ModuleCat.{u} k) N]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  (hM : ∀ m : M, IsCocontinuousLinear k
    ((MonoidalRightAction.curriedAction (ModuleCat.{u} k) M).flip.obj m))
  (hN : ∀ n : N, IsCocontinuousLinear k
    ((MonoidalLeftAction.curriedAction (ModuleCat.{u} k) N).flip.obj n))

/-- Property. A balanced functor over the vector spaces that is linear and cocontinuous in each
variable has the canonical balancing. -/
theorem eq_vectBalanced (B : TensorCat.BalancedFunctor k (ModuleCat.{u} k) M N L)
    (hB : IsCocontinuousBilinear k B.functor) : B = vectBalanced hM hN B.functor hB :=
  eq_of_functor_eq hM hB rfl

/-- Property. The balancing is the canonical one, `Published3.vectorSpaceBalancing`. -/
theorem vectBalanced_balancing {F : M ⥤ N ⥤ L} (hF : IsCocontinuousBilinear k F) (m : M)
    (V : ModuleCat.{u} k) (n : N) :
    (vectBalanced hM hN F hF).balancing m V n = vectorSpaceBalancing hM hN hF m V n := by
  let B := vectBalanced hM hN F hF
  let τ : (MonoidalRightAction.curriedAction (ModuleCat.{u} k) M).flip.obj m ⋙ F.flip.obj n ⟶
      (MonoidalLeftAction.curriedAction (ModuleCat.{u} k) N).flip.obj n ⋙ F.obj m :=
    { app := fun V => (B.balancing m V n).hom
      naturality := fun V W g => by
        change (B.functor.map (m ⊴ᵣ g)).app n ≫ (B.balancing m W n).hom =
          (B.balancing m V n).hom ≫ (B.functor.obj m).map (g ⊵ₗ n)
        simpa using B.balancing_naturality (𝟙 m) g (𝟙 n) }
  refine Iso.ext (congrArg (fun t => t.app V) (BraidedDualizability.natTrans_ext_at_tensorUnit
    (α := τ) ((hM m).comp k (hF.2 n)) (Eq.trans ?_
      (BraidedDualizability.exists_iso_app_tensorUnit ((hM m).comp k (hF.2 n))
        ((hN n).comp k (hF.1 m)) _).choose_spec.symm)))
  change (B.balancing m (𝟙_ _) n).hom = (B.functor.map (ρᵣ m).hom).app n ≫
    (B.functor.obj m).map (λₗ n).inv
  rw [← B.triangle, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- Value. The balancing moves a vector `v`, a morphism from the unit object to `V`, from the first
variable to the second one. -/
theorem vectBalanced_vector {F : M ⥤ N ⥤ L} (hF : IsCocontinuousBilinear k F) (m : M)
    {V : ModuleCat.{u} k} (v : 𝟙_ (ModuleCat.{u} k) ⟶ V) (n : N) :
    (F.map ((ρᵣ m).inv ≫ m ⊴ᵣ v)).app n ≫ ((vectBalanced hM hN F hF).balancing m V n).hom =
      (F.obj m).map ((λₗ n).inv ≫ v ⊵ₗ n) :=
  balancing_unit_hom (vectBalanced hM hN F hF) m v n

/-- Property. A Deligne–Kelly product of `M` and `N` is their relative tensor product over the
vector spaces, by the canonical balancing. -/
theorem isRelativeDeligneKellyProduct_vectBalanced {F : M ⥤ N ⥤ L}
    (hF : IsDeligneKellyProduct k F) :
    IsRelativeDeligneKellyProduct k (vectBalanced hM hN F hF.isCocontinuousBilinear) :=
  BraidedDualizability.isRelativeDeligneKellyProduct_of_isDeligneKellyProduct _ hF hM
    fun hG _ _ e => BraidedDualizability.natTrans_ext_at_tensorUnit hG e

end

section Vect

/-- Example. For the tensor product of vector spaces the balancing is the associator
`(U ⊗ V) ⊗ W ≅ U ⊗ (V ⊗ W)`. -/
theorem vectBalanced_tensor (k : Type u) [Field k] (U V W : ModuleCat.{u} k) :
    (vectBalanced (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor.1
      (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor.2
      (curriedTensor (ModuleCat.{u} k))
      (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor).balancing U V W =
        α_ U V W := by
  let B : TensorCat.BalancedFunctor k (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k)
      (ModuleCat.{u} k) :=
    { functor := curriedTensor (ModuleCat.{u} k)
      isRightExactBilinear :=
        (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor.isRightExactBilinear
      balancing := fun U V W => α_ U V W
      balancing_naturality := fun f g h => by simp [tensorHom_def]
      pentagon := fun U V V' W => by simp
      triangle := fun U W => by simp }
  have h := eq_vectBalanced (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor.1
    (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor.2 B
    (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor
  exact (congrFun (congrFun (congrFun (eq_of_heq (TensorCat.BalancedFunctor.mk.inj h).2) U) V)
    W).symm

/-- Value. The tensor product of rational vector spaces, as a balanced functor, sends two lines to a
line. -/
theorem finrank_vectBalanced : Module.finrank ℚ
    (((vectBalanced (isPrTensor_moduleCat ℚ).isCocontinuousBilinear_curriedTensor.1
      (isPrTensor_moduleCat ℚ).isCocontinuousBilinear_curriedTensor.2
      (curriedTensor (ModuleCat.{0} ℚ))
      (isPrTensor_moduleCat ℚ).isCocontinuousBilinear_curriedTensor).functor.obj
        (ModuleCat.of ℚ ℚ)).obj (ModuleCat.of ℚ ℚ)) = 1 :=
  (Module.finrank_tensorProduct (R := ℚ) (S := ℚ)).trans (by simp)

end Vect

end Published3.TensorCat.VectBalancedSanity
