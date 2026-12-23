/-
Values and tests of the canonical balancing over vector spaces.
-/
import Canon.Published3.TensorCat.VectBalanced
import Canon.Published3.TensorCat.VectorSpaceBalancing
import Canon.TensorCat.BalancedCategory

/-!
# Values and tests of the balancing over vector spaces

The balancing is natural in the vector space and given by the unitors at the line.  It is the only
balancing, so that there is exactly one balanced functor for each cocontinuous functor of two
variables.  For the tensor product of vector spaces it is the associator.
-/

namespace Published3.VectorSpaceBalancingSanity

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability _root_.TensorCat

open scoped MonoidalLeftAction MonoidalRightAction TensorProduct

universe u

section General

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
  {F : M ⥤ N ⥤ L} (hF : IsCocontinuousBilinear k F)

/-- At the line the balancing is given by the unitors of the two actions. -/
theorem vectorSpaceBalancing_unit (m : M) (n : N) :
    (vectorSpaceBalancing hM hN hF m (𝟙_ _) n).hom =
      (F.map (ρᵣ m).hom).app n ≫ (F.obj m).map (λₗ n).inv :=
  (exists_iso_app_tensorUnit ((hM m).comp k (hF.2 n)) ((hN n).comp k (hF.1 m))
    ((F.mapIso (ρᵣ m)).app n ≪≫ (F.obj m).mapIso (λₗ n).symm)).choose_spec

/-- The balancing is natural in the vector space. -/
theorem vectorSpaceBalancing_naturality (m : M) (n : N) {V W : ModuleCat.{u} k} (g : V ⟶ W) :
    (F.map (m ⊴ᵣ g)).app n ≫ (vectorSpaceBalancing hM hN hF m W n).hom =
      (vectorSpaceBalancing hM hN hF m V n).hom ≫ (F.obj m).map (g ⊵ₗ n) :=
  (exists_iso_app_tensorUnit ((hM m).comp k (hF.2 n)) ((hN n).comp k (hF.1 m))
    ((F.mapIso (ρᵣ m)).app n ≪≫ (F.obj m).mapIso (λₗ n).symm)).choose.hom.naturality g

/-- Every balancing over vector spaces is the canonical one. -/
theorem balancing_eq (B : BalancedFunctor k (ModuleCat.{u} k) M N L)
    (hB : IsCocontinuousBilinear k B.functor) (m : M) (V : ModuleCat.{u} k) (n : N) :
    B.balancing m V n = vectorSpaceBalancing hM hN hB m V n := by
  let β : (MonoidalRightAction.curriedAction (ModuleCat.{u} k) M).flip.obj m ⋙
      B.functor.flip.obj n ⟶
      (MonoidalLeftAction.curriedAction (ModuleCat.{u} k) N).flip.obj n ⋙ B.functor.obj m :=
    { app := fun V => (B.balancing m V n).hom
      naturality := fun V W g => by
        change (B.functor.map (m ⊴ᵣ g)).app n ≫ (B.balancing m W n).hom =
          (B.balancing m V n).hom ≫ (B.functor.obj m).map (g ⊵ₗ n)
        simpa using B.balancing_naturality (𝟙 m) g (𝟙 n) }
  let γ : (MonoidalRightAction.curriedAction (ModuleCat.{u} k) M).flip.obj m ⋙
      B.functor.flip.obj n ⟶
      (MonoidalLeftAction.curriedAction (ModuleCat.{u} k) N).flip.obj n ⋙ B.functor.obj m :=
    { app := fun V => (vectorSpaceBalancing hM hN hB m V n).hom
      naturality := fun _ _ g => vectorSpaceBalancing_naturality hM hN hB m n g }
  have h : β = γ := natTrans_ext_at_tensorUnit ((hM m).comp k (hB.2 n)) (by
    change (B.balancing m (𝟙_ _) n).hom = (vectorSpaceBalancing hM hN hB m (𝟙_ _) n).hom
    rw [vectorSpaceBalancing_unit, ← B.triangle, Category.assoc, ← Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id])
  exact Iso.ext (congrArg (fun t => t.app V) h)

/-- It is the balancing of `Published3.TensorCat.vectBalanced`, the functor `F` as a balanced
functor over vector spaces. -/
theorem vectBalanced_balancing (m : M) (V : ModuleCat.{u} k) (n : N) :
    (Published3.TensorCat.vectBalanced hM hN F hF).balancing m V n =
      vectorSpaceBalancing hM hN hF m V n :=
  balancing_eq hM hN (Published3.TensorCat.vectBalanced hM hN F hF) hF m V n

include hM hN hF in
/-- Over vector spaces a cocontinuous functor of two variables underlies exactly one balanced
functor. -/
theorem existsUnique_balancedFunctor :
    ∃! B : BalancedFunctor k (ModuleCat.{u} k) M N L, B.functor = F := by
  obtain ⟨B, rfl⟩ := exists_balancedFunctor_of_bilinear hM hN hF
  refine ⟨B, rfl, fun B' h => ?_⟩
  have hb := balancing_eq hM hN B hF
  have hb' := fun h' => balancing_eq hM hN B' h'
  obtain ⟨F, h1, b, h2, h3, h4⟩ := B
  obtain ⟨F', h1', b', h2', h3', h4'⟩ := B'
  obtain rfl : F' = F := h
  obtain rfl : b' = b := by
    funext m V n
    exact (hb' hF m V n).trans (hb m V n).symm
  rfl

end General

/-- Example: vector spaces act on themselves by the tensor product, linearly and cocontinuously.
The canonical balancing of the tensor product of rational vector spaces is the associator. -/
theorem vectorSpaceBalancing_tmul (x y z : ℚ) :
    (vectorSpaceBalancing (M := ModuleCat.{0} ℚ) (N := ModuleCat.{0} ℚ)
      (isPrTensor_moduleCat ℚ).isCocontinuousBilinear_curriedTensor.1
      (isPrTensor_moduleCat ℚ).isCocontinuousBilinear_curriedTensor.2
      (isPrTensor_moduleCat ℚ).isCocontinuousBilinear_curriedTensor (ModuleCat.of ℚ ℚ)
      (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ)).hom.hom ((x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] z) =
      x ⊗ₜ[ℚ] (y ⊗ₜ[ℚ] z) := by
  have hF := (isPrTensor_moduleCat ℚ).isCocontinuousBilinear_curriedTensor
  have h := balancing_eq hF.1 hF.2 (BalancedFunctor.ofLeftAction ℚ (ModuleCat.{0} ℚ)
    (ModuleCat.{0} ℚ) hF.isRightExactBilinear) hF (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ)
    (ModuleCat.of ℚ ℚ)
  exact (congrArg (fun e => e.hom.hom ((x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] z)) h).symm

end Published3.VectorSpaceBalancingSanity
