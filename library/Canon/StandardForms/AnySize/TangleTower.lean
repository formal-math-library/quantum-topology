import Canon.CobordismLurie.AnyUniverse
import Canon.StandardForms.AnySize.Tangles
import Canon.Tangle.Higher.Tower

/-!
# The tower of monoidal functors out of framed tangles, for targets of any size

For a symmetric monoidal `(∞, k)`-category `C` of any universe and every `m` the monoidal functors
from the lifted framed `k`-dimensional tangles in `ℝ^m × ℝ^k` to the underlying `E_m`-monoidal
structure of `C` form an `(∞, k)`-category.  Restriction along stabilisation makes a tower of them,
and restriction along the maps to framed bordisms sends the symmetric monoidal functors out of
lifted framed bordisms to its homotopy limit.

## Main definitions

* `StandardForms.AnySize.liftedFunctorTower k C`: the tower.
* `StandardForms.AnySize.liftedRestriction m C`: restriction from framed bordisms to tangles.
* `StandardForms.AnySize.liftedToTowerLimit k C`: the map to the homotopy limit.
-/

universe w

open CategoryTheory Opposite
open HigherBord HigherCat HigherTangle CobordismLurie

noncomputable section

namespace StandardForms.AnySize

/-- The map from the lifted tangles to the lifted framed bordisms that forgets the embedding: the
lift of the map of small diagrams. -/
def liftTang.toBord (m k : ℕ) :
    liftTang.{w} m k ⟶ underlyingEm.pointed m (liftGamma.{w} (PBordFrGamma k k)) where
  app d := SSet.uliftFunctor.{w, 0}.map ((Tang.toBordPointed m k).app d)
  naturality _ _ f :=
    congrArg SSet.uliftFunctor.{w, 0}.map ((Tang.toBordPointed m k).naturality f)

/-- The maps from lifted tangles to lifted framed bordisms commute with stabilisation. -/
theorem liftTang.stabilisation_comp_toBord (m k : ℕ) :
    Functor.whiskerRight (Tang.stabilisationPointed m k) SSet.uliftFunctor.{w, 0} ≫
        Functor.whiskerLeft ((𝟭 (Fin 2)).prod (insertIndex m k).op)
          (liftTang.toBord.{w} (m + 1) k) ≫
        eqToHom (prod_insertIndex_comp_pointed m (liftGamma.{w} (PBordFrGamma k k))) =
      liftTang.toBord m k := by
  refine NatTrans.ext (funext fun d => ?_)
  have h : (eqToHom (prod_insertIndex_comp_pointed m (liftGamma.{w} (PBordFrGamma k k)))).app d =
      SSet.uliftFunctor.{w, 0}.map
        ((eqToHom (prod_insertIndex_comp_pointed m (PBordFrGamma k k))).app d) := by
    rw [eqToHom_app, eqToHom_app, eqToHom_map]
    rfl
  refine Eq.trans ?_ (congrArg SSet.uliftFunctor.{w, 0}.map
    (congr_app (Tang.stabilisationPointed_comp_toBordPointed m k) d))
  exact congrArg (fun t => SSet.uliftFunctor.{w, 0}.map ((Tang.stabilisationPointed m k).app d) ≫
    SSet.uliftFunctor.{w, 0}.map ((Tang.toBordPointed (m + 1) k).app
      (((𝟭 (Fin 2)).prod (insertIndex m k).op).obj d)) ≫ t) h

variable {k : ℕ} (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} k)

/-- Restriction of monoidal functors along stabilisation, from those out of the lifted tangles in
`ℝ^(m+1) × ℝ^k` to those out of the lifted tangles in `ℝ^m × ℝ^k`. -/
def liftedFunctorTransition :
    liftedMonoidalFun (m + 1) k (underlyingEm.pointed (m + 1) C) ⟶
      liftedMonoidalFun m k (underlyingEm.pointed m C) :=
  coherentHom.map ((𝟭 (Fin 2)).prod (insertIndex m k).op) (prod_insertIndex_comp_snd m k)
    (Functor.whiskerRight (Tang.stabilisationPointed m k) SSet.uliftFunctor.{w, 0})
    (eqToHom (prod_insertIndex_comp_pointed m C))

variable (k) in
/-- The tower of the `(∞, k)`-categories of monoidal functors from the lifted framed
`k`-dimensional tangles in `ℝ^m × ℝ^k` to a symmetric monoidal `(∞, k)`-category `C` of any universe
with its underlying `E_m`-monoidal structures, for `m = 0, 1, 2, …`: its maps are restriction along
stabilisation.

The tower is indexed by the codimension `m = n - k`, and the small tangles are lifted to the
universe of `C`.  A functor out of the tangles of codimension `m + 1` is restricted to those of
codimension `m` by precomposing with stabilisation and by reading the delooping of the target for
`m + 1` at the entry `⦋1⦌` of the new direction, where it is the one for `m`.  The definition takes
every diagram `C`; that `C` is a symmetric monoidal `(∞, k)`-category is left to the theorems.

See more: lurie-classification-tft-cobordism-hypothesis p.106
See more: lurie-classification-tft-cobordism-hypothesis p.105
Convention: indexed by the codimension m = n - k, tangles lifted to the universe of C; a functor is restricted by precomposing with stabilisation and reading the target's delooping for m + 1 at the entry ⦋1⦌ of the new direction, where it is the one for m. -/
def liftedFunctorTower : ℕᵒᵖ ⥤ NUpleSimplicialSpace.{w} k :=
  Functor.ofOpSequence (X := fun m => liftedMonoidalFun m k (underlyingEm.pointed m C))
    fun m => liftedFunctorTransition m C

/-- Restriction of symmetric monoidal functors out of the lifted framed bordisms, with values in
any universe, to monoidal functors out of the lifted framed tangles in `ℝ^m × ℝ^k`, along the map
that forgets the embedding.

See more: lurie-classification-tft-cobordism-hypothesis p.106
Convention: a symmetric monoidal functor restricts to the deloopings along Segal's functor in the first m entries, with its unit, and is precomposed with the lifted map from tangles to bordisms. -/
def liftedRestriction :
    symmMonoidalFun (liftGamma.{w} (PBordFrGamma k k)) C ⟶
      liftedMonoidalFun m k (underlyingEm.pointed m C) :=
  coherentHom.map (F := Functor.uncurry.obj (liftGamma.{w} (PBordFrGamma k k)))
    (G := Functor.uncurry.obj C) (arrowFunctor (deloopIndexUnit m k))
    (arrowFunctor_deloopIndexUnit_comp_snd m k) (liftTang.toBord m k)
    (𝟙 (underlyingEm.pointed m C))

/-- The restrictions commute with restriction along stabilisation. -/
theorem liftedRestriction_comp_liftedFunctorTransition :
    liftedRestriction (m + 1) C ≫ liftedFunctorTransition m C = liftedRestriction m C := by
  refine (coherentHom.map_map _ _ _ _ _ _ _ _).trans ((coherentHom.map_congr
    (prod_insertIndex_comp_arrowFunctor_deloopIndexUnit m k) _ _ _).trans ?_)
  unfold liftedRestriction
  congr 1
  · exact (Category.assoc _ _ _).trans (liftTang.stabilisation_comp_toBord m k)
  · exact (congrArg (eqToHom _ ≫ ·) ((congrArg (· ≫ eqToHom _)
      (Functor.whiskerLeft_id' _)).trans (Category.id_comp _))).trans (eqToHom_trans _ _)

variable (k) in
/-- The map from the symmetric monoidal functors out of the lifted framed bordisms to the homotopy
limit of the tower of monoidal functors out of lifted framed tangles that the restrictions induce,
for a target of any universe.

The restrictions from bordisms commute strictly with the tower, so a functor goes to its
restrictions with constant paths between them.  The homotopy limit is taken level by level, and the
small bordisms and tangles are lifted to the universe of the target.

See more: lurie-classification-tft-cobordism-hypothesis p.106
Convention: the restrictions commute strictly with the tower, so the map sends a functor to its restrictions with constant paths; the homotopy limit is taken level by level; the small bordisms and tangles are lifted to the universe of the target. -/
def liftedToTowerLimit :
    symmMonoidalFun (liftGamma.{w} (PBordFrGamma k k)) C ⟶
      levelwiseHolim (liftedFunctorTower k C) :=
  levelwiseHolim.lift _ (NatTrans.ofOpSequence (F := (Functor.const ℕᵒᵖ).obj
    (symmMonoidalFun (liftGamma.{w} (PBordFrGamma k k)) C)) (G := liftedFunctorTower k C)
    (fun m => liftedRestriction m C) fun m => by
      simp only [Functor.const_obj_map, liftedFunctorTower,
        Functor.ofOpSequence_map_homOfLE_succ]
      exact (liftedRestriction_comp_liftedFunctorTransition m C).symm)

end StandardForms.AnySize
