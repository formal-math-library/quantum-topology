import Canon.CobordismLurie.AnyUniverse.Sanity
import Canon.HigherCat.LevelwiseHolim.Cone.Sanity
import Canon.Lemmas.HigherCat.CoherentEdge
import Canon.Lemmas.HigherCat.CoherentReindexEval
import Canon.Lemmas.HigherCat.StrictModel
import Canon.Lemmas.HigherCat.UnderlyingEmKMonoidal
import Canon.Lemmas.Tangle.Higher.PointTransition
import Canon.Lemmas.Tangle.Higher.ToBordPoint
import Canon.Lemmas.Tangle.Higher.TowerPairs
import Canon.StandardForms.AnySize.TangleTower
import Canon.StandardForms.AnySize.Tangles.Sanity

/-!
# Tests for the tower of monoidal functors out of lifted framed tangles

* In the lowest universe the tower, the restrictions and the map to the homotopy limit are carried
  to the ones without lifting by the isomorphism with the functors out of the small tangles.
* There the stages are told apart by their functors: into a `Γ`-set with one element at `⟨0⟩` and
  `⟨1⟩` the stage of `ℝ^0` has one functor, while that of `ℝ^1` can have two.
* The homotopy limit keeps more than the stage of `ℝ^0`: functors from framed points into such a
  `Γ`-set all restrict to one functor there, but they differ in the limit.
* In every universe the tower consists of the functor categories, its maps restrict along
  stabilisation, and the restrictions from framed bordisms commute with them and are the projections
  of the map to the homotopy limit, whose connecting paths are constant.
* At every tangle of every level the restriction of a strict functor has its value at the bordisms
  of the pieces of the tangle.  The restricted identity gives the point its standard framing, also
  at every stage of the homotopy limit.
* Evaluation at the point commutes with every transition, on the whole space of functors.
* Counting points with a weight in a commutative monoid of any universe gives, at every stage of the
  homotopy limit, a functor with that weight as value at the point, and functors that count with
  different weights lie in different components.
* For a symmetric monoidal category the stages map into `m`-monoidal deloopings with contractible
  units.
-/

namespace StandardForms.AnySize

namespace TangleTowerSanity

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Bundle
open HigherBord HigherCat HigherTangle InfinityCat CobordismLurie

universe w

variable {k : ℕ}

section LowestUniverse

/-- In the lowest universe the comparison with the functors out of the small tangles commutes with
restriction along stabilisation. -/
theorem compare_transition (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k) :
    liftedFunctorTransition m C ≫ TanglesSanity.compare (underlyingEm.pointed m C) =
      TanglesSanity.compare (underlyingEm.pointed (m + 1) C) ≫ functorTransition m C :=
  rfl

/-- In the lowest universe restriction to the lifted tangles is restriction to the small ones. -/
theorem compare_restriction (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k) :
    liftedRestriction m C ≫ TanglesSanity.compare (underlyingEm.pointed m C) =
      symmMonoidalFun.precomp (AnyUniverseSanity.up (PBordFrGamma k k)) C ≫ Tang.restriction m C :=
  rfl

/-- The comparison of the towers in the lowest universe. -/
noncomputable def compareTower (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k) :
    liftedFunctorTower k C ⟶ Tang.functorTower k C :=
  NatTrans.ofOpSequence (fun m => TanglesSanity.compare (underlyingEm.pointed m C)) fun m => by
    simp only [liftedFunctorTower, Tang.functorTower, Functor.ofOpSequence_map_homOfLE_succ]
    exact compare_transition m C

/-- In the lowest universe the tower is the one of functors out of the small tangles. -/
theorem isIso_compareTower (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k) :
    IsIso (compareTower C) :=
  have : ∀ m, IsIso ((compareTower C).app m) := fun _ => TanglesSanity.isIso_compare _
  NatIso.isIso_of_isIso_app _

/-- The map of homotopy limits of a map of diagrams. -/
noncomputable def mapHolim {J : Type} [SmallCategory J] {n : ℕ}
    {X Y : J ⥤ NUpleSimplicialSpace.{w} n} (φ : X ⟶ Y) : levelwiseHolim X ⟶ levelwiseHolim Y where
  app K := coherentNat.postcomp _ (Functor.whiskerRight φ ((evaluation _ _).obj K))
  naturality K K' f := by
    refine (coherentNat.postcomp_comp _ _ _).symm.trans
      (Eq.trans ?_ (coherentNat.postcomp_comp _ _ _))
    congr 1
    ext j : 2
    exact (φ.app j).naturality f

/-- In the lowest universe the map to the homotopy limit is the one for the small tangles. -/
theorem compare_toTowerLimit (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k) :
    liftedToTowerLimit k C ≫ mapHolim (compareTower C) =
      symmMonoidalFun.precomp (AnyUniverseSanity.up (PBordFrGamma k k)) C ≫
        Tang.toTowerLimit k C :=
  rfl

/-- In the lowest universe the objects of the functors out of the lifted tangles are those of the
functors out of the small ones. -/
theorem bijective_compare (m : ℕ) (G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    Function.Bijective fun Z : (liftedMonoidalFun m k G).Obj =>
      (((TanglesSanity.compare G).app (op (zeroIndex k))).app (op ⦋0⦌) Z :
        (Tang.monoidalFun m k G).Obj) :=
  Function.bijective_iff_has_inverse.2
    ⟨fun Z => (coherentNat.precomp (TanglesSanity.down m k ▷ _) G).app (op ⦋0⦌) Z,
      fun _ => rfl, fun _ => rfl⟩

/-- Example 4.4.5 for the stage `m = 0`: the configurations in `ℝ^0` are the empty one and the
point, so into a `Γ`-set with one element at `⟨0⟩` and at `⟨1⟩` this stage has one functor. -/
theorem stage_zero_subsingleton (S : SegalGamma ⥤ Type)
    (hS : ∀ n : ℕ, n ≤ 1 → Subsingleton (S.obj n)) :
    Subsingleton ((liftedFunctorTower 0 (PairTargets.setGamma S)).obj (op 0)).Obj :=
  have := PairTargets.subsingleton_stageZero S hS
  (bijective_compare (k := 0) 0 (underlyingEm.pointed 0 (PairTargets.setGamma S))).1.subsingleton

/-- Example 4.4.5 for the stage `m = 1`: configurations in `ℝ^1` see pairs, so this stage has two
functors into a `Γ`-set with one element at `⟨0⟩` and `⟨1⟩` that tells pairs apart. -/
theorem stage_one_not_subsingleton :
    ¬ Subsingleton ((liftedFunctorTower 0 PairTargets.pairGamma).obj (op 1)).Obj := fun h =>
  have : Subsingleton (liftedMonoidalFun 1 0 (underlyingEm.pointed 1 PairTargets.pairGamma)).Obj :=
    h
  PairTargets.not_subsingleton_stageOne
    (bijective_compare (k := 0) 1 (underlyingEm.pointed 1 PairTargets.pairGamma)).2.subsingleton

end LowestUniverse

variable (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} k)

/-- The terms of the tower. -/
theorem tower_obj :
    (liftedFunctorTower k C).obj (op m) = liftedMonoidalFun m k (underlyingEm.pointed m C) :=
  rfl

/-- The maps of the tower restrict along stabilisation. -/
theorem tower_map :
    (liftedFunctorTower k C).map (homOfLE (Nat.le_add_right m 1)).op =
      coherentHom.map ((𝟭 (Fin 2)).prod (insertIndex m k).op) (prod_insertIndex_comp_snd m k)
        (Functor.whiskerRight (Tang.stabilisationPointed m k) SSet.uliftFunctor.{w, 0})
        (eqToHom (prod_insertIndex_comp_pointed m C)) :=
  Functor.ofOpSequence_map_homOfLE_succ _ m

/-- The restrictions commute with the tower. -/
theorem restriction_compatible :
    liftedRestriction (m + 1) C ≫
        (liftedFunctorTower k C).map (homOfLE (Nat.le_add_right m 1)).op =
      liftedRestriction m C := by
  rw [tower_map]
  exact liftedRestriction_comp_liftedFunctorTransition m C

/-- The projections of the map to the homotopy limit are the restrictions. -/
theorem toTowerLimit_π :
    liftedToTowerLimit k C ≫ levelwiseHolim.π (liftedFunctorTower k C) (op m) =
      liftedRestriction m C :=
  LevelwiseHolimConeSanity.lift_π _ _ _

/-- The connecting paths are constant at every level: between two stages the cell of the homotopy
limit that a cell of functors of any multi-index gives has the constant path at its restriction. -/
theorem toTowerLimit_edge_cell (K : (Fin k → SimplexCategory)ᵒᵖ)
    (Z : ((symmMonoidalFun (liftGamma.{w} (PBordFrGamma k k)) C).obj K) _⦋0⦌) :
    coherentNat.edge (((liftedToTowerLimit k C).app K).app (op ⦋0⦌) Z)
        (homOfLE (Nat.le_add_right m 1)).op PUnit.unit =
      SSet.const (((liftedRestriction m C).app K).app (op ⦋0⦌) Z) := by
  ext q a
  rfl

/-- The restriction of a strict functor takes at every tangle of every level, not only at the
point, its value at the tuple of bordisms of the pieces of the tangle. -/
theorem valueAt_restriction (F : liftGamma.{w} (PBordFrGamma k k) ⟶ C)
    (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) (x : ((Tang 0 m k).obj K) _⦋0⦌) :
    TanglesSanity.valueAt (((liftedRestriction m C).app (op (zeroIndex k))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans F)) K x =
      ((Functor.uncurry.map F).app ((deloopIndex m k).obj K)).app (op ⦋0⦌)
        (ULift.up (((Tang.toBord m k).app K).app (op ⦋0⦌) x)) := by
  refine (congrArg (fun g => g (symmMonoidalFun.ofNatTrans F))
    (congrArg (fun g => ConcreteCategory.hom (NatTrans.app g (op ⦋0⦌)))
      ((coherentHom.map_evalAt (F := Functor.uncurry.obj (liftGamma.{w} (PBordFrGamma k k)))
        (G := Functor.uncurry.obj C) (arrowFunctor (deloopIndexUnit m k))
        (arrowFunctor_deloopIndexUnit_comp_snd m k) (liftTang.toBord.{w} m k)
        (𝟙 (underlyingEm.pointed m C)) ((1 : Fin 2), K) (ULift.up x)).trans
          (Category.comp_id _)))).trans ?_
  refine (coherentNat.evalAt_ofNatTrans _ _ _).trans ?_
  exact congrArg (fun g : (Tang 0 m k).obj K ⟶ (underlyingEm m (PBordFrGamma k k)).obj K =>
      ((Functor.uncurry.map F).app ((deloopIndex m k).obj K)).app (op ⦋0⦌)
        (ULift.up (g.app (op ⦋0⦌) x)))
      (Tang.toBordPointed_app m k K).2

/-- The restriction of a strict functor evaluates at the point to its value at the bordism of the
framed point. -/
theorem evalPoint_restriction (F : liftGamma.{w} (PBordFrGamma k k) ⟶ C) :
    (liftedMonoidalFun.evalPoint m k (underlyingEm.pointed m C)).app (op ⦋0⦌)
        (((liftedRestriction m C).app (op (zeroIndex k))).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans F)) =
      ((Functor.uncurry.map F).app ((deloopIndex m k).obj (op (cellIndex (m + k) m)))).app
        (op ⦋0⦌) (ULift.up (((Tang.toBord m k).app (op (cellIndex (m + k) m))).app (op ⦋0⦌)
          (Tang.point 0 m k))) :=
  valueAt_restriction m C F _ (Tang.point 0 m k)

/-- The value at the point of a restricted functor is found at every stage of the homotopy
limit. -/
theorem evalPoint_toTowerLimit (F : liftGamma.{w} (PBordFrGamma k k) ⟶ C) :
    (liftedMonoidalFun.evalPoint m k (underlyingEm.pointed m C)).app (op ⦋0⦌)
        (((levelwiseHolim.π (liftedFunctorTower k C) (op m)).app (op (zeroIndex k))).app (op ⦋0⦌)
          (((liftedToTowerLimit k C).app (op (zeroIndex k))).app (op ⦋0⦌)
            (symmMonoidalFun.ofNatTrans F))) =
      ((Functor.uncurry.map F).app ((deloopIndex m k).obj (op (cellIndex (m + k) m)))).app
        (op ⦋0⦌) (ULift.up (((Tang.toBord m k).app (op (cellIndex (m + k) m))).app (op ⦋0⦌)
          (Tang.point 0 m k))) := by
  have h := congrArg (fun f : symmMonoidalFun (liftGamma.{w} (PBordFrGamma k k)) C ⟶
      liftedMonoidalFun m k (underlyingEm.pointed m C) =>
    (liftedMonoidalFun.evalPoint m k (underlyingEm.pointed m C)).app (op ⦋0⦌)
      ((f.app (op (zeroIndex k))).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F)))
      (toTowerLimit_π m C)
  exact h.trans (evalPoint_restriction m C F)

/-- The restricted identity gives the point its standard framing `w ↦ w`, with no change of
sign. -/
theorem mem_evalPoint_restriction_id (m k : ℕ)
    (β : Fin (DeltaN.numCells ((headIndex m k).obj (cellIndex (m + k) m))))
    (z : GraphInf (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k 0) :
    z ∈ (ULift.down ((liftedMonoidalFun.evalPoint m k
        (underlyingEm.pointed m (liftGamma.{w} (PBordFrGamma k k)))).app (op ⦋0⦌)
          (((liftedRestriction m (liftGamma.{w} (PBordFrGamma k k))).app (op (zeroIndex k))).app
            (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 _)))) :
      StableStrTuple (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
        k k (DeltaN.numCells ((headIndex m k).obj (cellIndex (m + k) m)))
        (fun j => ((tailIndex m k).obj (cellIndex (m + k) m) j).len) 0).1.2 β ↔
      z.1.1.1 = 0 ∧
      z.1.1.2 ∈ boxFamily
        (fun j : Fin k => standardIntervals (cellIndex (m + k) m (Fin.natAdd m j)).len 0) ∧
      z.1.2.1 = 0 ∧
      z.2 = TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 z.1.2.2) := by
  rw [evalPoint_restriction, CategoryTheory.Functor.map_id]
  exact Tang.mem_toBord_tangPoint β z

/-- At every stage of the homotopy limit the identity gives the point its standard framing, with no
change of sign. -/
theorem mem_evalPoint_toTowerLimit_id (m k : ℕ)
    (β : Fin (DeltaN.numCells ((headIndex m k).obj (cellIndex (m + k) m))))
    (z : GraphInf (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k 0) :
    z ∈ (ULift.down ((liftedMonoidalFun.evalPoint m k
        (underlyingEm.pointed m (liftGamma.{w} (PBordFrGamma k k)))).app (op ⦋0⦌)
          (((levelwiseHolim.π (liftedFunctorTower k (liftGamma.{w} (PBordFrGamma k k)))
            (op m)).app (op (zeroIndex k))).app (op ⦋0⦌)
              (((liftedToTowerLimit k (liftGamma.{w} (PBordFrGamma k k))).app
                (op (zeroIndex k))).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 _))))) :
      StableStrTuple (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
        k k (DeltaN.numCells ((headIndex m k).obj (cellIndex (m + k) m)))
        (fun j => ((tailIndex m k).obj (cellIndex (m + k) m) j).len) 0).1.2 β ↔
      z.1.1.1 = 0 ∧
      z.1.1.2 ∈ boxFamily
        (fun j : Fin k => standardIntervals (cellIndex (m + k) m (Fin.natAdd m j)).len 0) ∧
      z.1.2.1 = 0 ∧
      z.2 = TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 z.1.2.2) := by
  rw [evalPoint_toTowerLimit, CategoryTheory.Functor.map_id]
  exact Tang.mem_toBord_tangPoint β z

/-- The transition from the functors out of tangles in `ℝ^(m+1) × ℝ^k` to those in `ℝ^m × ℝ^k`
does not collapse: the identity still has a value at the point that is nowhere empty. -/
theorem evalPoint_transition_id_nonempty (m k : ℕ)
    (β : Fin (DeltaN.numCells ((headIndex m k).obj (cellIndex (m + k) m)))) :
    ((ULift.down ((liftedMonoidalFun.evalPoint m k
        (underlyingEm.pointed m (liftGamma.{w} (PBordFrGamma k k)))).app (op ⦋0⦌)
          ((((liftedFunctorTower k (liftGamma.{w} (PBordFrGamma k k))).map
            (homOfLE (Nat.le_add_right m 1)).op).app (op (zeroIndex k))).app (op ⦋0⦌)
              (((liftedRestriction (m + 1) (liftGamma.{w} (PBordFrGamma k k))).app
                (op (zeroIndex k))).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 _))))) :
      StableStrTuple (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
        k k (DeltaN.numCells ((headIndex m k).obj (cellIndex (m + k) m)))
        (fun j => ((tailIndex m k).obj (cellIndex (m + k) m) j).len) 0).1.2 β).Nonempty := by
  have h := congrArg (fun f : symmMonoidalFun (liftGamma.{w} (PBordFrGamma k k))
        (liftGamma.{w} (PBordFrGamma k k)) ⟶
      liftedMonoidalFun m k (underlyingEm.pointed m (liftGamma.{w} (PBordFrGamma k k))) =>
    (ULift.down ((liftedMonoidalFun.evalPoint m k
      (underlyingEm.pointed m (liftGamma.{w} (PBordFrGamma k k)))).app (op ⦋0⦌)
        ((f.app (op (zeroIndex k))).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 _)))) :
      StableStrTuple (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
        k k (DeltaN.numCells ((headIndex m k).obj (cellIndex (m + k) m)))
        (fun j => ((tailIndex m k).obj (cellIndex (m + k) m) j).len) 0).1.2 β)
    (restriction_compatible m (liftGamma.{w} (PBordFrGamma k k)))
  refine h.symm ▸ ⟨(((0, fun _ => -2, ExtSimplex.vertex 0), (0, 0)),
      TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 0)),
    (mem_evalPoint_restriction_id.{w} m k β _).2 ⟨rfl, fun j => ⟨?_, ?_⟩, rfl, rfl⟩⟩
  · change 4 * (((0 : Fin _) : ℕ) : ℝ) - 3 < -2
    norm_num
  · change -2 < 4 * (((Fin.last _ : Fin _) : ℕ) : ℝ) - 1
    have h : (0 : ℝ) ≤ (((Fin.last (cellIndex (m + k) m (Fin.natAdd m j)).len : Fin _) : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    linarith

/-- Evaluation at the framed point does not depend on the way its multi-index is written. -/
theorem evalAt_point_eq {m : ℕ}
    (G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{w})
    {K : Fin (m + k) → SimplexCategory} (h : K = cellIndex (m + k) m) :
    coherentHom.evalAt
        (CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙ (tailIndex m k).op)
        (F := liftTang.{w} m k) (G := G) ((1 : Fin 2), op K)
        (ULift.up (TangSimplex.point 0 m k (fun i => (K i).len) 0)) =
      liftedMonoidalFun.evalPoint m k G ≫
        eqToHom (congrArg (fun K' => G.obj ((1 : Fin 2), op K'))
          (show cellIndex (m + k) m = K from h.symm)) := by
  subst h
  exact (Category.comp_id _).symm

/-- Evaluation at the point commutes with the transitions: whatever the functor out of the
tangles in `ℝ^(m+1) × ℝ^k`, after the transition it has the same value at the point. -/
theorem evalPoint_comp_transition
    (h : (underlyingEm.pointed (m + 1) C).obj ((1 : Fin 2), op (cellIndex (m + 1 + k) (m + 1))) =
      (underlyingEm.pointed m C).obj ((1 : Fin 2), op (cellIndex (m + k) m))) :
    ((liftedFunctorTower k C).map (homOfLE (Nat.le_add_right m 1)).op).app (op (zeroIndex k)) ≫
        liftedMonoidalFun.evalPoint m k (underlyingEm.pointed m C) =
      liftedMonoidalFun.evalPoint (m + 1) k (underlyingEm.pointed (m + 1) C) ≫ eqToHom h := by
  rw [tower_map]
  refine (coherentHom.map_evalAt (F := liftTang.{w} (m + 1) k)
    (G := underlyingEm.pointed (m + 1) C) (F' := liftTang.{w} m k)
    (G' := underlyingEm.pointed m C) ((𝟭 (Fin 2)).prod (insertIndex m k).op)
    (prod_insertIndex_comp_snd m k)
    (Functor.whiskerRight (Tang.stabilisationPointed m k) SSet.uliftFunctor.{w, 0})
    (eqToHom (prod_insertIndex_comp_pointed m C)) ((1 : Fin 2), op (cellIndex (m + k) m))
    (ULift.up (Tang.point 0 m k))).trans ?_
  have hx : ((Tang.stabilisationPointed m k).app ((1 : Fin 2), op (cellIndex (m + k) m))).app
      (op ⦋0⦌) (Tang.point 0 m k) =
        TangSimplex.point 0 (m + 1) k
          (fun i => (((insertIndex m k).obj (cellIndex (m + k) m)) i).len) 0 :=
    (congrArg (fun g : (Tang 0 m k).obj (op (cellIndex (m + k) m)) ⟶
        (Tang 0 (m + 1) k).obj (op ((insertIndex m k).obj (cellIndex (m + k) m))) =>
      g.app (op ⦋0⦌) (Tang.point 0 m k)) (Tang.stabilisationPointed_app m k _).2).trans
      (TangSimplex.insertCoord_point _)
  refine (congrArg (fun x => coherentHom.evalAt _ (F := liftTang.{w} (m + 1) k)
    (G := underlyingEm.pointed (m + 1) C)
    ((1 : Fin 2), op ((insertIndex m k).obj (cellIndex (m + k) m))) (ULift.up x) ≫ _) hx).trans ?_
  refine (congrArg (· ≫ _) (evalAt_point_eq (underlyingEm.pointed (m + 1) C)
    (insertIndex_obj_cellIndex m))).trans ?_
  rw [eqToHom_app]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))

/-- The values at the point of neighbouring stages lie in the same space, so the hypothesis of
`evalPoint_comp_transition` holds. -/
theorem evalPoint_target :
    (underlyingEm.pointed (m + 1) C).obj ((1 : Fin 2), op (cellIndex (m + 1 + k) (m + 1))) =
      (underlyingEm.pointed m C).obj ((1 : Fin 2), op (cellIndex (m + k) m)) := by
  rw [← insertIndex_obj_cellIndex m]
  exact Functor.congr_obj (prod_insertIndex_comp_pointed m C)
    ((1 : Fin 2), op (cellIndex (m + k) m))

/-- The multiples of an element of a commutative monoid of any universe, as a symmetric monoidal
functor from the lifted natural numbers. -/
noncomputable def multiples {M : Type w} [AddCommMonoid M] (a : M) :
    liftGamma.{w} ((gammaConst.{0} 0).obj (AddCommMonCat.of ℕ)) ⟶
      (gammaConst.{w} 0).obj (AddCommMonCat.of M) where
  app n := { app := fun K => { app := fun L => ↾fun x β => (ULift.down x : Fin n → ℕ) β • a } }
  naturality n n' f := by
    ext K L x
    funext j
    change gammaPush (M := ℕ) f.hom.toFun (ULift.down x) j • a =
      gammaPush f.hom.toFun (fun β => (ULift.down x : Fin n → ℕ) β • a) j
    rw [gammaPush, gammaPush, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => (ite_smul _ _ _ _).trans (by rw [zero_smul])

/-- The symmetric monoidal functor that counts framed points with the weight `a`, an element of a
commutative monoid of any universe. -/
noncomputable def countFun {M : Type w} [AddCommMonoid M] (a : M) :
    liftGamma.{w} (PBordFrGamma 0 0) ⟶ (gammaConst.{w} 0).obj (AddCommMonCat.of M) :=
  Functor.whiskerRight (PBordStrGamma.countTrans (EuclideanSpace ℝ (Fin 0))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) (1 : ℕ)) _ ≫ multiples a

/-- The value at the point of a functor that counts points is the weight, at every stage of the
homotopy limit: every element of the monoid is the value of a compatible family. -/
theorem evalPoint_toTowerLimit_count {M : Type w} [AddCommMonoid M] (a : M) (m : ℕ) :
    ((liftedMonoidalFun.evalPoint m 0
        (underlyingEm.pointed m ((gammaConst.{w} 0).obj (AddCommMonCat.of M)))).app (op ⦋0⦌)
        (((levelwiseHolim.π (liftedFunctorTower 0 ((gammaConst.{w} 0).obj (AddCommMonCat.of M)))
          (op m)).app (op (zeroIndex 0))).app (op ⦋0⦌)
            (((liftedToTowerLimit 0 ((gammaConst.{w} 0).obj (AddCommMonCat.of M))).app
              (op (zeroIndex 0))).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (countFun a)))) :
      Fin (DeltaN.numCells ((headIndex m 0).obj (cellIndex (m + 0) m))) → M) = fun _ => a :=
  (evalPoint_toTowerLimit m _ (countFun a)).trans (funext fun β =>
    (congrArg (fun v : Fin _ → ℕ => v β • a) (TanglesSanity.count_point m)).trans (one_smul ℕ a))

/-- The map to the homotopy limit does not collapse: functors that count points with different
weights land in different components. -/
theorem toTowerLimit_count_injective {M : Type w} [AddCommMonoid M] (a b : M)
    (h : SSet.π₀.mk (((liftedToTowerLimit 0 ((gammaConst.{w} 0).obj (AddCommMonCat.of M))).app
          (op (zeroIndex 0))).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (countFun a))) =
        SSet.π₀.mk (((liftedToTowerLimit 0 ((gammaConst.{w} 0).obj (AddCommMonCat.of M))).app
          (op (zeroIndex 0))).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (countFun b)))) :
    a = b := by
  let C := (gammaConst.{w} 0).obj (AddCommMonCat.of M)
  let f : (levelwiseHolim (liftedFunctorTower 0 C)).obj (op (zeroIndex 0)) ⟶
      discrete.obj (Fin (DeltaN.numCells ((headIndex 0 0).obj (cellIndex (0 + 0) 0))) → M) :=
    (levelwiseHolim.π (liftedFunctorTower 0 C) (op 0)).app (op (zeroIndex 0)) ≫
      liftedMonoidalFun.evalPoint 0 0 (underlyingEm.pointed 0 C)
  have h' := congrArg (SSet.π₀.lift
    (fun y => (f.app (op ⦋0⦌) y :
      Fin (DeltaN.numCells ((headIndex 0 0).obj (cellIndex (0 + 0) 0))) → M))
    fun x₀ x₁ E => (E.map f).src_eq.symm.trans (E.map f).tgt_eq) h
  have ha := congrFun (evalPoint_toTowerLimit_count a 0) (DeltaN.cellEquiv _ fun i => i.elim0)
  have hb := congrFun (evalPoint_toTowerLimit_count b 0) (DeltaN.cellEquiv _ fun i => i.elim0)
  exact ha.symm.trans ((congrFun h' _).trans hb)

/-- Each gap of the configuration of two points holds one of them. -/
theorem ncard_toBord_twoGaps (β : Fin (DeltaN.numCells ((headIndex 1 0).obj (oneIndex 2)))) :
    (GraphInf.vertexPoints ((((Tang.toBord 1 0).app (op (oneIndex 2))).app (op ⦋0⦌) twoGaps :
      StableStrTuple (EuclideanSpace ℝ (Fin 0)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0)))
        0 0 (DeltaN.numCells ((headIndex 1 0).obj (oneIndex 2)))
        (fun j => ((tailIndex 1 0).obj (oneIndex 2) j).len) 0).1.2 β)).ncard = 1 := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv ((headIndex 1 0).obj (oneIndex 2))).surjective β
  refine (congrArg (fun d => (GraphInf.vertexPoints ((twoGaps.framedPiece d).graphInf)).ncard)
    ((DeltaN.cellEquiv ((headIndex 1 0).obj (oneIndex 2))).symm_apply_apply c)).trans ?_
  rw [StrSimplex.ncard_vertexPoints]
  refine Eq.trans ?_ ((congrArg Set.ncard (twoGaps_piece c)).trans (Set.ncard_singleton _))
  rw [← Set.ncard_image_of_injective {x | x ∈ twoGaps.piece c ∧ x.2.2 = ExtSimplex.vertex 0}
    (f := squashTotal) fun x y hxy => by
      simpa only [unsquashTotal_squashTotal] using congrArg unsquashTotal hxy]
  congr 1
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hs⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hs⟩

/-- The functor from the lifted framed points to the quotient of `HigherTangle.PairTargets` that
counts points with the weight `a`. -/
noncomputable def pairCount (a : ℕ) : liftGamma.{0} (PBordFrGamma 0 0) ⟶ PairTargets.pairGamma :=
  countFun a ≫ PairTargets.toPair

/-- At two points in neighbouring gaps of the line this functor has the value `(a, a)`. -/
theorem valueAt_pairCount (a : ℕ) :
    (TanglesSanity.valueAt (((liftedRestriction 1 PairTargets.pairGamma).app (op (zeroIndex 0))).app
        (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (pairCount a))) (op (oneIndex 2)) twoGaps :
      PairTargets.pairSet.obj (2 : ℕ)) = Quot.mk (PairTargets.smallRel 2) fun _ => a := by
  refine (valueAt_restriction (k := 0) 1 PairTargets.pairGamma (pairCount a) (op (oneIndex 2))
    twoGaps).trans (congrArg (Quot.mk (PairTargets.smallRel 2)) (funext fun β => ?_))
  exact (congrArg (fun n : ℕ => (n • (1 : ℕ)) • a) (ncard_toBord_twoGaps β)).trans (by simp)

/-- The homotopy limit keeps more than its first stage: restricted to the tangles in `ℝ^0` all
symmetric monoidal functors into the quotient agree, but in the homotopy limit they differ. -/
theorem toTowerLimit_pair :
    (∀ F G : liftGamma.{0} (PBordFrGamma 0 0) ⟶ PairTargets.pairGamma,
      ((liftedRestriction 0 PairTargets.pairGamma).app (op (zeroIndex 0))).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans F) =
        ((liftedRestriction 0 PairTargets.pairGamma).app (op (zeroIndex 0))).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans G)) ∧
    ¬ ∀ F G : liftGamma.{0} (PBordFrGamma 0 0) ⟶ PairTargets.pairGamma,
      ((liftedToTowerLimit 0 PairTargets.pairGamma).app (op (zeroIndex 0))).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans F) =
        ((liftedToTowerLimit 0 PairTargets.pairGamma).app (op (zeroIndex 0))).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans G) := by
  refine ⟨fun F G => ?_, fun h => ?_⟩
  · have := PairTargets.subsingleton_stageZero _ PairTargets.subsingleton_pairSet
    exact (Function.LeftInverse.injective (g := fun Z : (Tang.monoidalFun 0 0
      (underlyingEm.pointed 0 PairTargets.pairGamma)).Obj =>
        (coherentNat.precomp (TanglesSanity.down 0 0 ▷ _) _).app (op ⦋0⦌) Z)
      (f := fun Z : (liftedMonoidalFun 0 0 (underlyingEm.pointed 0 PairTargets.pairGamma)).Obj =>
        ((TanglesSanity.compare _).app (op (zeroIndex 0))).app (op ⦋0⦌) Z)
      fun _ => rfl).subsingleton.elim _ _
  · have hπ (a : ℕ) := congrArg
      (fun f : symmMonoidalFun (liftGamma.{0} (PBordFrGamma 0 0)) PairTargets.pairGamma ⟶
          liftedMonoidalFun 1 0 (underlyingEm.pointed 1 PairTargets.pairGamma) =>
        (f.app (op (zeroIndex 0))).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (pairCount a)))
      (toTowerLimit_π 1 PairTargets.pairGamma)
    have hr := (hπ 0).symm.trans ((congrArg (fun Z =>
      ((levelwiseHolim.π _ (op 1)).app (op (zeroIndex 0))).app (op ⦋0⦌) Z)
        (h (pairCount 0) (pairCount 1))).trans (hπ 1))
    have hv := (valueAt_pairCount 0).symm.trans ((congrArg (fun Z =>
      TanglesSanity.valueAt Z (op (oneIndex 2)) twoGaps) hr).trans (valueAt_pairCount 1))
    have hp : PairTargets.small (fun _ : Fin 2 => (0 : ℕ)) ↔
        PairTargets.small (fun _ : Fin 2 => (1 : ℕ)) :=
      iff_of_eq (congrArg (Quot.lift (fun a : Fin 2 → ℕ => PairTargets.small a) fun a b h =>
        h.elim (fun e => congrArg _ e) fun h => propext ⟨fun _ => h.2, fun _ => h.1⟩) hv)
    exact absurd (hp.1 (fun _ _ h => absurd rfl h) 0 1 Nat.one_ne_zero Nat.one_ne_zero)
      Fin.zero_ne_one

/-- For a symmetric monoidal `(∞, k)`-category every stage is the category of monoidal functors
into an `E_m`-monoidal one: the delooping is weakly equivalent to an `m`-monoidal one and its unit
starts at contractible levels. -/
theorem tower_stage_isKMonoidal (hC : IsSymmetricMonoidalComplete C) :
    (∃ (X : NUpleSimplicialSpace.{w} (m + k)) (φ : underlyingEm m C ⟶ X),
        (∀ K, IsWeakEquivalence (φ.app K)) ∧ IsKMonoidal m 0 X) ∧
      (∀ K, (underlyingEm.pointed m C).obj ((1 : Fin 2), K) = (underlyingEm m C).obj K) ∧
      ∀ K, IsWeakEquivalence (toUnit ((underlyingEm.pointed m C).obj ((0 : Fin 2), K))) :=
  ⟨exists_isKMonoidal_of_isHybrid ((Nat.zero_add m).symm ▸ underlyingEm.isHybrid m hC) fun j hj =>
    underlyingEm.isJConnected hC.1 (by omega), fun _ => rfl,
    fun _ => hC.1.isWeakEquivalence_toUnit_obj_zero _⟩

end TangleTowerSanity

end StandardForms.AnySize
