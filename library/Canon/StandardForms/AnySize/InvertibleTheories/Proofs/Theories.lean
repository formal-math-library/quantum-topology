import Canon.CobordismProgram.InvertibleTheories.Proofs.Equivalences
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.StandardForms.AnySize.InvertibleTheories.Proofs.PicardPieces

/-!
# Invertible theories with values in a target of any size

For a small source the spaces of invertible theories are decided on small pieces of the target:
a theory takes its values in a small piece and is invertible there as soon as it is invertible in
the whole target.  They are Kan complexes, and weak equivalences of targets induce weak
equivalences of them.

## Main results

* `StandardForms.AnySize.hasPieceSupport_invertibleTheoriesFunctor`
* `StandardForms.AnySize.kanComplex_invertibleTheoriesFunctor_obj`
* `StandardForms.AnySize.isWeakEquivalence_invertibleTheoriesFunctor_map`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

variable {n : ℕ} {A C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- **Invertibility of theories descends to retracting subdiagrams** of the target. -/
theorem isInvertibleTheory_of_curriedIncl (hC : IsSymmetricMonoidalComplete C)
    {Y : SubDiagram (Functor.uncurry.obj C)} (hY : RetractsCountable Y)
    {Z : (symmMonoidalFun A Y.curried).Obj}
    (hZ : symmMonoidalFun.IsInvertibleTheory
      (((coherentNat.postcomp _ (Functor.uncurry.map Y.curriedIncl) :
        (symmMonoidalFun A Y.curried).core ⟶ (symmMonoidalFun A C).core).app (op ⦋0⦌) Z :
          (symmMonoidalFun A C).Obj))) :
    symmMonoidalFun.IsInvertibleTheory Z := by
  have key : ∀ (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌),
      (symmMonoidalFun.evalAt C k p).app (op ⦋0⦌)
        ((coherentNat.postcomp _ (Functor.uncurry.map Y.curriedIncl) :
          (symmMonoidalFun A Y.curried).core ⟶ (symmMonoidalFun A C).core).app (op ⦋0⦌) Z) =
        ((Y.curriedIncl.app (1 : ℕ)).app k).app (op ⦋0⦌)
          ((symmMonoidalFun.evalAt Y.curried k p).app (op ⦋0⦌) Z) := fun k p => by
    have e : (coherentNat.postcomp _ (Functor.uncurry.map Y.curriedIncl) :
        (symmMonoidalFun A Y.curried).core ⟶ (symmMonoidalFun A C).core) ≫
          symmMonoidalFun.evalAt C k p =
        symmMonoidalFun.evalAt Y.curried k p ≫ (Y.curriedIncl.app (1 : ℕ)).app k :=
      coherentNat.postcomp_evalAt _ _ _
    exact congrArg (fun t => t.app (op ⦋0⦌) Z) e
  refine ⟨fun x => isInvertibleObj_of_curriedIncl hC hY ?_,
    fun j hj hjn f => isInvertible_of_curriedIncl hY _ ?_⟩
  · exact (congrArg (IsInvertibleObj C) (key _ x)).mp (hZ.1 x)
  · exact (congrArg (IsInvertible _) (key _ f)).mp (hZ.2 j hj hjn f)

/-- **Invertible theories on a small source have piece support.** -/
theorem hasPieceSupport_invertibleTheoriesFunctor (hA : IsSmallDiagram (Functor.uncurry.obj A)) :
    HasPieceSupport (invertibleTheoriesFunctor A) where
  injective C Y hY l x y h := Subtype.ext
    (funPostcomp_curriedIncl_injective A Y (op (zeroIndex n)) l (congrArg Subtype.val h))
  exists_support C l x := by
    obtain ⟨T, hT, h⟩ := exists_symmMonoidalFun_support hA (op (zeroIndex n))
      (CobordismGeneral.Localisation.small_stdSimplex_obj l.unop) (SSet.yonedaEquiv.symm x.1)
    refine ⟨T, hT, fun Y hY hTY => ?_⟩
    obtain ⟨s, hs⟩ := h Y hTY
    let π : (symmMonoidalFun A (SubDiagram.curried Y)).core ⟶
        (symmMonoidalFun A C.obj).core :=
      coherentNat.postcomp _ (Functor.uncurry.map (SubDiagram.curriedIncl Y))
    have hx : π.app l (SSet.yonedaEquiv s) = x.1 :=
      (SSet.yonedaEquiv_comp s π).symm.trans
        ((congrArg SSet.yonedaEquiv hs).trans (SSet.yonedaEquiv.apply_symm_apply x.1))
    refine ⟨⟨SSet.yonedaEquiv s, fun v => isInvertibleTheory_of_curriedIncl C.property hY ?_⟩,
      Subtype.ext hx⟩
    refine (congrArg symmMonoidalFun.IsInvertibleTheory ?_).mp (x.2 v)
    exact (congrArg ((symmMonoidalFun A C.obj).core.map v.op) hx.symm).trans
      (NatTrans.naturality_apply π v.op _).symm

/-- The invertible theories form a Kan complex. -/
theorem kanComplex_invertibleTheoriesFunctor_obj (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (C : Target.{w} n) : SSet.KanComplex ((invertibleTheoriesFunctor A).obj C) :=
  have := isIso_toInvertibleFunctor_app A C
  have : SSet.KanComplex
      ((picardFunctor n ⋙ Functor.uncurry ⋙ coherentFunctor (Functor.uncurry.obj A)).obj C) :=
    Bridge.kanComplex_coherentNat _ fun d => kanComplex_picardSubgroupoid C.property d.1 d.2
  kanComplex_of_isIso (inv ((toInvertibleFunctor A).app C))

/-- **Weak equivalences of targets** induce weak equivalences of the invertible theories. -/
theorem isWeakEquivalence_invertibleTheoriesFunctor_map
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) {C C' : Target.{w} n} (G : C ⟶ C')
    (hG : (Target n).weakEquivalences G) :
    IsWeakEquivalence ((invertibleTheoriesFunctor A).map G) := by
  refine IsWeakEquivalence.of_comp_left
    (@isWeakEquivalence_of_isIso _ _ _ (isIso_toInvertibleFunctor_app A C)) ?_
  rw [← (toInvertibleFunctor A).naturality G]
  refine (Bridge.isWeakEquivalence_postcomp _ (fun d => ?_)
    (fun d => kanComplex_picardSubgroupoid C.property d.1 d.2)
    fun d => kanComplex_picardSubgroupoid C'.property d.1 d.2).comp
      (@isWeakEquivalence_of_isIso _ _ _ (isIso_toInvertibleFunctor_app A C'))
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_picardConstMap C d.1 d.2) ?_
  have h := congrArg (fun t => (t.app d.1).app d.2) ((picardConstMap n).naturality G)
  exact (congrArg (fun t => IsWeakEquivalence t) h).mp
    ((isWeakEquivalence_picardGammaSpace_map G hG d.1).comp
      (isWeakEquivalence_picardConstMap C' d.1 d.2))

end StandardForms.AnySize
