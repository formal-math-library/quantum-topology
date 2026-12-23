import Canon.CobordismSingularities.LinkEvaluation
import Canon.StandardForms.AnySize.GammaMap

/-!
# Pairs of a theory and values at cones, for targets of any size

Bordisms with conical singularities are small, while the target of a field theory may lie in any
universe `w`.  This file lifts the bordisms, their links and their cones to that universe and gives
the maps of the cobordism hypothesis with singularities there: a theory on the lifted bordisms goes
to its restriction to the bordisms without the deepest stratum, together with its values at the
cones.

## Main definitions

* `StandardForms.AnySize.liftedPairs X C`: for a framed singularity datum `X`, the pairs of a theory
  on the shorter datum and arrows out of the unit.
* `StandardForms.AnySize.liftedEvalPairs X C`: restriction together with the values at the cones.
* `StandardForms.AnySize.liftedLinkPairs Y C`, `StandardForms.AnySize.liftedEvalLinkPairs Y C`: the
  same for one kind of singularity, with link `Y`.
-/

universe w

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord CobordismLurie
open CobordismSingularities

namespace StandardForms.AnySize

variable {n : ℕ}

section Evaluation

variable {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- The value of symmetric monoidal functors out of a lifted `Γ`-object at the lift of a closed
`i`-morphism, as a map to the objects of the `i`-fold looping. -/
noncomputable def liftedObjectsEval (i : Fin n)
    (p : ((A.obj (1 : ℕ)).obj (op (morphismIndex n i.val))) _⦋0⦌)
    (hp : (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn p)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    (symmMonoidalFun (liftGamma.{w} A) C).core ⟶ loopObjects i C :=
  loopObjectsEval (A := liftGamma.{w} A) i (ULift.up p)
    (fun _ φ hφ => congrArg ULift.up (hp φ hφ)) C

/-- The value of symmetric monoidal functors out of a lifted `Γ`-object at the lift of an
`(i + 1)`-morphism out of the unit, as a map to the arrows out of the unit of the `i`-fold
looping. -/
noncomputable def liftedArrowsEval (i : Fin n)
    (p : ((A.obj (1 : ℕ)).obj (op (morphismIndex n (i.val + 1)))) _⦋0⦌)
    (hp : (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).IsTrivialOn p)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    (symmMonoidalFun (liftGamma.{w} A) C).core ⟶ loopUnitArrows i C :=
  loopUnitArrowsEval (A := liftGamma.{w} A) i (ULift.up p)
    (fun _ φ hφ => congrArg ULift.up (hp φ hφ)) C

/-- The target of the value at an arrow out of the unit is the value at the target. -/
theorem liftedArrowsEval_comp_loopTarget (i : Fin n)
    (p : ((A.obj (1 : ℕ)).obj (op (morphismIndex n (i.val + 1)))) _⦋0⦌)
    (hp : (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).IsTrivialOn p)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    liftedArrowsEval i p hp C ≫ loopTarget i C =
      liftedObjectsEval i (((A.obj (1 : ℕ)).map (targetHom i).op).app _ p) hp.target C :=
  loopUnitArrowsEval_comp_loopTarget (A := liftGamma.{w} A) i (ULift.up p)
    (fun _ φ hφ => congrArg ULift.up (hp φ hφ)) C

/-- Restriction of functors along the lift of a map of small `Γ`-objects, followed by evaluation at
a closed morphism, is evaluation at its image. -/
theorem precomp_comp_liftedObjectsEval (ι : B ⟶ A) (i : Fin n)
    (q : ((B.obj (1 : ℕ)).obj (op (morphismIndex n i.val))) _⦋0⦌)
    (hq : (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn q)
    (hq' : (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn
      (((ι.app (1 : ℕ)).app (op (morphismIndex n i.val))).app _ q))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    (symmMonoidalFun.precomp (liftGammaMap.{w} ι) C).app (op (zeroIndex n)) ≫
        liftedObjectsEval i q hq C =
      liftedObjectsEval i (((ι.app (1 : ℕ)).app (op (morphismIndex n i.val))).app _ q) hq' C := by
  refine (coherentNat.precomp_comp _ _ _).symm.trans
    (congrArg (fun t => coherentNat.precomp t _) ?_)
  refine NatTrans.ext (funext fun Y => NatTrans.ext (funext fun Δ => ?_))
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  refine Prod.ext (congrArg ULift.up ?_)
    (congrArg (fun t => ULift.up (Quot.mk _ t)) (funext fun _ => Subsingleton.elim _ _))
  change ((ι.app Y.1).app Y.2).app Δ (((B.obj Y.1).obj Y.2).map _ _) =
    ((A.obj Y.1).obj Y.2).map _ _
  rw [NatTrans.naturality_apply]
  refine congrArg _ ?_
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (ι.naturality (SegalGamma.ofFun (m := 1) fun _ => s.down.1.2)) Y.2) (op ⦋0⦌))
    (((B.obj (1 : ℕ)).map s.down.1.1.op).app _ q)
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((ι.app (1 : ℕ)).naturality s.down.1.1.op) (op ⦋0⦌)) q
  exact h₁.trans (congrArg _ h₂)

end Evaluation

section Datum

variable {k : ℕ} (X : SingularityDatum n (k + 1)) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)

/-- The space of pairs `(Z₀, η)` with values in a `Γ`-object `C` of any universe: `Z₀` is a
symmetric monoidal functor to `C` out of the lifted bordisms of the shorter datum, and `η x`, one
for every label `x` of the greatest codimension `k + 1`, is an arrow from the unit to `Z₀ (E_x)` in
the `k`-fold looping of `C`, where `E_x` is the lifted link of `x`.  It is the homotopy fibre
product of the space of functors `Z₀` and the product of the spaces of arrows out of the unit over
the product of the spaces of objects.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: small bordisms and links lifted to the universe of C; framed data, the labels a set: the frames over a label form one free O(n−k)-orbit, so an equivariant family is one arrow for each label; C is any Γ-object; a point is Z₀, the arrows and, for each x, a path from Z₀ (E_x) to the target of η x; the homotopy type is the intended one when C has Kan levels. -/
noncomputable def liftedPairs : SSet.{w} :=
  hoPullback
    (Pi.lift fun x => liftedObjectsEval X.coneDirection (X.linkObject x)
      (X.isTrivialOn_linkObject x) C)
    (Limits.Pi.map fun _ : X.Label (Fin.last (k + 1)) => loopTarget X.coneDirection C)

/-- The value of the restriction at a lifted link is the target of the value at the lifted cone. -/
theorem precomp_inclusion_liftedObjectsEval (x : X.Label (Fin.last (k + 1))) :
    (symmMonoidalFun.precomp (liftGammaMap.{w} X.inclusion) C).app (op (zeroIndex n)) ≫
        liftedObjectsEval X.coneDirection (X.linkObject x) (X.isTrivialOn_linkObject x) C =
      liftedArrowsEval X.coneDirection (X.cone x) (X.isTrivialOn_cone x) C ≫
        loopTarget X.coneDirection C := by
  have hq' : (UnitPart.looped k (morphismIndex n k)).IsTrivialOn (A := X.bord)
      (((X.inclusion.app (1 : ℕ)).app (op (morphismIndex n k))).app _ (X.linkObject x)) := by
    rw [← X.target_cone x]
    exact (X.isTrivialOn_cone x).target (i := X.coneDirection)
  refine (precomp_comp_liftedObjectsEval X.inclusion X.coneDirection (X.linkObject x)
    (X.isTrivialOn_linkObject x) hq' C).trans (Eq.trans ?_
      (liftedArrowsEval_comp_loopTarget X.coneDirection (X.cone x) (X.isTrivialOn_cone x) C).symm)
  congr 1
  exact (X.target_cone x).symm

/-- The square of restriction and values at the lifted cones commutes. -/
theorem liftedEvalPairs_condition :
    (symmMonoidalFun.precomp (liftGammaMap.{w} X.inclusion) C).app (op (zeroIndex n)) ≫
        Pi.lift (fun x => liftedObjectsEval X.coneDirection (X.linkObject x)
          (X.isTrivialOn_linkObject x) C) =
      Pi.lift (fun x => liftedArrowsEval X.coneDirection (X.cone x) (X.isTrivialOn_cone x) C) ≫
        Limits.Pi.map fun _ : X.Label (Fin.last (k + 1)) => loopTarget X.coneDirection C := by
  refine Limits.Pi.hom_ext _ _ fun x => ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Pi.lift_π _ x)).trans
    ((precomp_inclusion_liftedObjectsEval X C x).trans (Eq.symm ?_)))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.Pi.map_π _ x)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Pi.lift_π _ x))

/-- The map that sends a symmetric monoidal functor `Z` out of the lifted bordisms of `X`, with
values in a `Γ`-object `C` of any universe, to its restriction to the lifted bordisms of the shorter
datum together with its values at the lifted cones on the links, with constant paths: the target of
a cone is the link, so the values agree strictly.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: small bordisms and cones lifted to the universe of C; C is any Γ-object, the source's having duals and Kan levels, for which it states an equivalence; framed data, the labels a set: the frames over a label form one free O(n−k)-orbit, so an equivariant family is one arrow for each label. -/
noncomputable def liftedEvalPairs :
    (symmMonoidalFun (liftGamma.{w} X.bord) C).core ⟶ liftedPairs X C :=
  hoPullback.lift
    (a := (symmMonoidalFun.precomp (liftGammaMap.{w} X.inclusion) C).app (op (zeroIndex n)))
    (b := Pi.lift fun x =>
      liftedArrowsEval X.coneDirection (X.cone x) (X.isTrivialOn_cone x) C)
    (liftedEvalPairs_condition X C)

end Datum

section Link

variable {i : Fin n} (Y : Link n i) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)

/-- The space of pairs `(Z₀, η)` with values in a `Γ`-object `C` of any universe: `Z₀` is a
symmetric monoidal functor to `C` out of the lifted framed bordisms, and `η` is a 1-morphism from
the unit to `Z₀ (Y)` in the `i`-fold looping of `C`, where `Y` is lifted too.  It is the homotopy
fibre product of the space of functors and the space of arrows out of the unit over the space of
objects of the looping.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: small bordisms and Y lifted to the universe of C; the framed case: the frames over the one point form one free O(n−k)-orbit, so an equivariant family is one arrow η and nothing is left out; a point is Z₀, η and a path from Z₀ (Y) to the target of η; the homotopy type is the intended one when C has Kan levels. -/
noncomputable def liftedLinkPairs : SSet.{w} :=
  hoPullback (liftedObjectsEval i Y.object Y.isTrivialOn_object C) (loopTarget i C)

/-- The square of restriction and the value at the lifted cone commutes. -/
theorem liftedEvalLinkPairs_condition :
    (symmMonoidalFun.precomp (liftGammaMap.{w} Y.frInclusion) C).app (op (zeroIndex n)) ≫
        liftedObjectsEval i Y.object Y.isTrivialOn_object C =
      liftedArrowsEval i (Y.datum.cone Y.singularLabel)
          (Y.datum.isTrivialOn_cone Y.singularLabel) C ≫ loopTarget i C := by
  have hq' : (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn (A := Y.datum.bord)
      (((Y.frInclusion.app (1 : ℕ)).app (op (morphismIndex n i.val))).app _ Y.object) := by
    rw [← Y.target_cone]
    exact (Y.datum.isTrivialOn_cone Y.singularLabel).target
  refine (precomp_comp_liftedObjectsEval Y.frInclusion i Y.object Y.isTrivialOn_object
    hq' C).trans (Eq.trans ?_ (liftedArrowsEval_comp_loopTarget i (Y.datum.cone Y.singularLabel)
      (Y.datum.isTrivialOn_cone Y.singularLabel) C).symm)
  congr 1
  exact Y.target_cone.symm

/-- The comparison map from the functors of Theorem 4.3.11, for the datum of one link and a
`Γ`-object `C` of any universe, to the data (1) and (2) there.  It sends a symmetric monoidal
functor `Z` out of the lifted bordisms of `Y`-manifolds to its restriction to the lifted framed
bordisms together with its value at the lifted cone on `Y`, with a constant path: the target of the
cone is `Y`, so the values agree strictly.  That it is a weak equivalence when `C` has duals is what
the theorem claims, and no part of this definition.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: small bordisms and cones lifted to the universe of C; the map by which Z gives its data, for any Γ-object C; that it is an equivalence for C with duals and Kan levels is the theorem, stated apart; the framed case, so no equivariance. -/
noncomputable def liftedEvalLinkPairs :
    (symmMonoidalFun (liftGamma.{w} Y.datum.bord) C).core ⟶ liftedLinkPairs Y C :=
  hoPullback.lift
    (a := (symmMonoidalFun.precomp (liftGammaMap.{w} Y.frInclusion) C).app (op (zeroIndex n)))
    (b := liftedArrowsEval i (Y.datum.cone Y.singularLabel)
      (Y.datum.isTrivialOn_cone Y.singularLabel) C)
    (liftedEvalLinkPairs_condition Y C)

end Link

end StandardForms.AnySize
