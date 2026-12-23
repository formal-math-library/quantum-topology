import Canon.HigherCat.LevelwiseHolim.Cone
import Canon.Lemmas.Tangle.Higher.TowerSquares
import Canon.Tangle.Higher.MonoidalFunctors
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# The tower of monoidal functors out of framed tangles

For a symmetric monoidal `(∞, k)`-category `C` and every `m` the monoidal functors from the framed
`k`-dimensional tangles in `ℝ^m × ℝ^k` to the underlying `E_m`-monoidal structure of `C` form a
`(∞, k)`-category.  Restriction along stabilisation makes a tower of them, and restriction along
the maps to framed bordisms sends the symmetric monoidal functors out of framed bordisms to its
homotopy limit.

## Main definitions

* `HigherTangle.Tang.functorTower k C`: the tower.
* `HigherTangle.Tang.restriction m C`: restriction from framed bordisms to tangles.
* `HigherTangle.Tang.toTowerLimit k C`: the map to the homotopy limit.
-/

open CategoryTheory Opposite

namespace HigherTangle

open HigherBord HigherCat

variable {k : ℕ} (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k)

/-- The last entries of a multi-index do not see the insertion, on the products with the arrow. -/
theorem prod_insertIndex_comp_snd (m k : ℕ) :
    (𝟭 (Fin 2)).prod (insertIndex m k).op ⋙
        (CategoryTheory.Prod.snd (Fin 2) (Fin (m + 1 + k) → SimplexCategory)ᵒᵖ ⋙
          (tailIndex (m + 1) k).op) =
      CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙
        (tailIndex m k).op :=
  congrArg (fun T => CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙
    Functor.op T) (insertIndex_comp_tailIndex m k)

/-- The index functor of the pointed structure lies over the last entries. -/
theorem arrowFunctor_deloopIndexUnit_comp_snd (m k : ℕ) :
    arrowFunctor (deloopIndexUnit m k) ⋙
        CategoryTheory.Prod.snd SegalGamma (Fin k → SimplexCategory)ᵒᵖ =
      CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙
        (tailIndex m k).op :=
  arrowFunctor_comp_eq_snd _ _ rfl rfl fun _ => rfl

/-- Restriction of monoidal functors along stabilisation, from those out of the tangles in
`ℝ^(m+1) × ℝ^k` to those out of the tangles in `ℝ^m × ℝ^k`. -/
noncomputable def functorTransition :
    Tang.monoidalFun (m + 1) k (underlyingEm.pointed (m + 1) C) ⟶
      Tang.monoidalFun m k (underlyingEm.pointed m C) :=
  coherentHom.map ((𝟭 (Fin 2)).prod (insertIndex m k).op) (prod_insertIndex_comp_snd m k)
    (Tang.stabilisationPointed m k) (eqToHom (prod_insertIndex_comp_pointed m C))

variable (k) in
/-- The tower of the `(∞, k)`-categories of monoidal functors from the framed `k`-dimensional
tangles in `ℝ^m × ℝ^k` to a symmetric monoidal `(∞, k)`-category `C` with its underlying
`E_m`-monoidal structures, for `m = 0, 1, 2, …`: its maps are restriction along stabilisation.

See more: lurie-classification-tft-cobordism-hypothesis p.106
See more: lurie-classification-tft-cobordism-hypothesis p.105
Convention: indexed by the codimension m = n - k; a functor is restricted by precomposing with stabilisation and reading the target's delooping for m + 1 at the entry ⦋1⦌ of the new direction, where it is the one for m. -/
noncomputable def Tang.functorTower : ℕᵒᵖ ⥤ NUpleSimplicialSpace.{0} k :=
  Functor.ofOpSequence (X := fun m => Tang.monoidalFun m k (underlyingEm.pointed m C))
    fun m => functorTransition m C

/-- Restriction of symmetric monoidal functors out of framed bordisms to monoidal functors out of
the framed tangles in `ℝ^m × ℝ^k`, along the map that forgets the embedding.

See more: lurie-classification-tft-cobordism-hypothesis p.106
Convention: a symmetric monoidal functor restricts to the deloopings along Segal's functor in the first m entries, with its unit, and is precomposed with the map from tangles to bordisms. -/
noncomputable def Tang.restriction :
    symmMonoidalFun (PBordFrGamma k k) C ⟶
      Tang.monoidalFun m k (underlyingEm.pointed m C) :=
  coherentHom.map (F := Functor.uncurry.obj (PBordFrGamma k k))
    (G := Functor.uncurry.obj C) (arrowFunctor (deloopIndexUnit m k))
    (arrowFunctor_deloopIndexUnit_comp_snd m k) (Tang.toBordPointed m k)
    (𝟙 (underlyingEm.pointed m C))

/-- The restrictions commute with restriction along stabilisation. -/
theorem restriction_comp_functorTransition :
    Tang.restriction (m + 1) C ≫ functorTransition m C = Tang.restriction m C := by
  refine (coherentHom.map_map _ _ _ _ _ _ _ _).trans ((coherentHom.map_congr
    (prod_insertIndex_comp_arrowFunctor_deloopIndexUnit m k) _ _ _).trans ?_)
  unfold Tang.restriction
  congr 1
  · exact (Category.assoc _ _ _).trans (Tang.stabilisationPointed_comp_toBordPointed m k)
  · exact (congrArg (eqToHom _ ≫ ·) ((congrArg (· ≫ eqToHom _)
      (Functor.whiskerLeft_id' _)).trans (Category.id_comp _))).trans (eqToHom_trans _ _)

variable (k) in
/-- The map from the symmetric monoidal functors out of framed bordisms to the homotopy limit of
the tower of monoidal functors out of framed tangles that the restrictions induce.

See more: lurie-classification-tft-cobordism-hypothesis p.106
Convention: the restrictions commute strictly with the tower, so the map sends a functor to its restrictions with constant paths; the homotopy limit is taken level by level. -/
noncomputable def Tang.toTowerLimit :
    symmMonoidalFun (PBordFrGamma k k) C ⟶ levelwiseHolim (Tang.functorTower k C) :=
  levelwiseHolim.lift _ (NatTrans.ofOpSequence (F := (Functor.const ℕᵒᵖ).obj
    (symmMonoidalFun (PBordFrGamma k k) C)) (G := Tang.functorTower k C)
    (fun m => Tang.restriction m C) fun m => by
      simp only [Functor.const_obj_map, Tang.functorTower, Functor.ofOpSequence_map_homOfLE_succ]
      exact (restriction_comp_functorTransition m C).symm)

end HigherTangle
