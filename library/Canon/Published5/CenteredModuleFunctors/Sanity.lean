/-
Tests for the centered bimodule category of module functors.
-/
import Canon.Lemmas.Bimod.HalfBraidingShift
import Canon.Lemmas.PrTensor.CenteredTwist
import Canon.Lemmas.Published5.UnitEvaluation
import Canon.Published5.CenteredModuleFunctors

/-!
# Tests for `Published5.CenteredBimodule.moduleFunctors`

* Example: for every centered bimodule category `N` over a cp-rigid central algebra `C`, evaluation
  at the unit object is an equivalence of centered bimodule categories from the module functors
  `C → N` to `N`.
* Values: the two actions and the centered structure.
* Properties: for a module functor `φ` from `M` to `C` and an object `n` of `M` the centered
  structure at the module functor `m ↦ φ m ⊙ₗ n` is made from the one at `φ` and that of `M` at `n`,
  so that `(φ, n) ↦ (m ↦ φ m ⊙ₗ n)` is centered; twisting the centered structure of `M` does not
  change the centered bimodule category of its module endofunctors.
-/

namespace Published5

namespace CenteredModuleFunctorsSanity

open CategoryTheory MonoidalCategory PrTensor CocontinuousModuleFunctor CenteredBimodule

open Functor.OplaxLeftLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D E : CentralAlg A B}
  (hC : IsCpRigid k C.carrier)

/-! ### Values -/

section Values

variable (M : CenteredBimod C D) (hM : HasEnoughCompactProjectives k M.carrier)
  (N : CenteredBimod C E)

/-- The functor from `M` to `N` that underlies an object of `moduleFunctors hC M hM N`. -/
abbrev toFunctor (F : (moduleFunctors hC M hM N).carrier) : M.carrier ⥤ N.carrier :=
  CocontinuousModuleFunctor.functor F

/-- Value: `D` acts on a module functor by precomposition and `E` acts by postcomposition. -/
theorem toFunctor_action (F : (moduleFunctors hC M hM N).carrier) (d : D.carrier)
    (e : E.carrier) (m : M.carrier) :
    (toFunctor hC M hM N (d ⊙ₗ F)).obj m = (toFunctor hC M hM N F).obj (m ⊙ᵣ d) ∧
      (toFunctor hC M hM N (F ⊙ᵣ e)).obj m = (toFunctor hC M hM N F).obj m ⊙ᵣ e :=
  ⟨rfl, rfl⟩

/-- The component at `m` of the centered structure of `moduleFunctors hC M hM N` at `F`. -/
noncomputable abbrev centeringApp
    (F : CocontinuousModuleFunctor M.toBimodCatB N.toBimodCatB)
    (p : A.carrier × B.bop.carrier) (m : M.carrier) :
    F.functor.obj (m ⊙ᵣ (D.functor.obj p).1) ⟶ F.functor.obj m ⊙ᵣ (E.functor.obj p).1 :=
  (natTrans (F := (D.functor.obj p).1 ⊙ₗ F) (G := F ⊙ᵣ (E.functor.obj p).1)
    ((moduleFunctors hC M hM N).centering p F).hom).app m

/-- Value: the centered structure at a module functor `F` from `M` to `N` is the composite
`F (m ⊙ᵣ F_D (p)) ≅ F (F_C (p) ⊙ₗ m) ≅ F_C (p) ⊙ₗ F m ≅ F m ⊙ᵣ F_E (p)`. -/
theorem centeringApp_eq (F : CocontinuousModuleFunctor M.toBimodCatB N.toBimodCatB)
    (p : A.carrier × B.bop.carrier) (m : M.carrier) :
    centeringApp hC M hM N F p m =
      F.functor.map (M.centering p m).inv ≫ δₗ F.functor (C.functor.obj p).1 m ≫
        (N.centering p (F.functor.obj m)).hom :=
  (natTrans_centering_hom_app M N p F m).trans (exchangeApp_hom _ _ _ _)

end Values

/-! ### The module functors on a central algebra -/

section Regular

variable (N : CenteredBimod C E)

/-- Value: at the unit object of `C` the centered structure is that of `N` after
`F (𝟙 ⊗ F_C (p)) ≅ F (F_C (p) ⊗ 𝟙) ≅ F_C (p) ⊙ₗ F 𝟙`. -/
theorem centeringApp_unit
    (F : CocontinuousModuleFunctor (CenteredBimod.regular C).toBimodCatB N.toBimodCatB)
    (p : A.carrier × B.bop.carrier) :
    centeringApp hC (CenteredBimod.regular C) hC.hasEnoughCompactProjectives N F p (𝟙_ C.carrier) =
      (evalUnitLineator (C.functor.obj p).1 F).hom ≫
        (N.centering p (F.functor.obj (𝟙_ C.carrier))).hom :=
  ((centeringApp_eq hC (CenteredBimod.regular C) hC.hasEnoughCompactProjectives N F p
    (𝟙_ C.carrier)).trans (congrArg (F.functor.map · ≫ δₗ F.functor (C.functor.obj p).1
      (𝟙_ C.carrier) ≫ (N.centering p (F.functor.obj (𝟙_ C.carrier))).hom)
        (C.functor.obj p).2.β_unit_inv)).trans (Category.assoc _ _ _).symm

/-- Evaluation at the unit object as a morphism of centered bimodule categories from the module
functors `C → N` to `N`. -/
noncomputable def evalUnitHom :
    moduleFunctors hC (CenteredBimod.regular C) hC.hasEnoughCompactProjectives N ⟶ N where
  toHom := ⟨evalUnitBimoduleFunctor N.toBimodCatB,
    (isCocontinuousLinear_evaluation (BimodCatB.regular C.toTensCat) N.toBimodCatB _).2.2⟩
  centering_comm p F := (Category.comp_id _).trans (centeringApp_unit hC N F p)

/-- Example: evaluation at the unit object is an equivalence of centered bimodule categories from
the module functors `C → N` to `N`. -/
theorem exists_isEquivalence_regular :
    ∃ f : moduleFunctors hC (CenteredBimod.regular C) hC.hasEnoughCompactProjectives N ⟶ N,
      f.toHom.toBimoduleFunctor.toFunctor.IsEquivalence :=
  ⟨evalUnitHom hC N, inferInstanceAs (evalUnitEquivalence N.toBimodCatB).functor.IsEquivalence⟩

end Regular

/-! ### Properties -/

section Properties

variable (M : CenteredBimod C D) (hM : HasEnoughCompactProjectives k M.carrier)

/-- For a module functor `φ` from `M` to `C` and an object `n` of `M`, the centered structure at
the module functor `m ↦ φ m ⊙ₗ n` is the one at `φ` followed by that of `M` at `n`: the functor
`(φ, n) ↦ (m ↦ φ m ⊙ₗ n)` is centered. -/
theorem centeringApp_comp_free
    (φ : CocontinuousModuleFunctor M.toBimodCatB (CenteredBimod.regular C).toBimodCatB)
    (p : A.carrier × B.bop.carrier) (m n : M.carrier) :
    let c : C.carrier := φ.functor.obj m
    let c' : C.carrier := φ.functor.obj (m ⊙ᵣ (D.functor.obj p).1)
    let s : c' ⟶ c ⊗ (C.functor.obj p).1 := centeringApp hC M hM (CenteredBimod.regular C) φ p m
    centeringApp hC M hM M (φ.comp (free n)) p m =
      s ⊵ₗ n ≫ (αₗ c (C.functor.obj p).1 n).hom ≫ c ⊴ₗ (M.centering p n).hom ≫
        (TensorCat.BimoduleCategory.middleAssocIso c n (D.functor.obj p).1).inv := by
  intro c c' s
  have hs : s = _ := natTrans_centering_hom_app M (CenteredBimod.regular C) p φ m
  rw [hs]
  exact (natTrans_centering_hom_app M M p _ m).trans
    (exchange_actionLeft (M.centering_left p _ n) _ _)

/-- Twisting the centered structure of `M` by a monoidal automorphism of the central functor of `C`
does not change the centered bimodule category of module endofunctors of `M`. -/
theorem moduleFunctors_twist (θ : C.functor ≅ C.functor) [NatTrans.IsMonoidal θ.hom] :
    moduleFunctors hC (M.twist θ) hM (M.twist θ) = moduleFunctors hC M hM M := by
  unfold moduleFunctors
  congr 1
  funext p F
  refine Iso.ext (CocontinuousModuleFunctor.hom_ext fun m => ?_)
  exact ((natTrans_centering_hom_app (M.twist θ) (M.twist θ) p F m).trans
    (exchangeApp_twist F.functor rfl rfl)).trans (natTrans_centering_hom_app M M p F m).symm

/-- The centered structure at the module functor `m ↦ m ⊙ᵣ d` is the half-braiding with `d`. -/
theorem centeringApp_actionRight (p : A.carrier × B.bop.carrier) (d : D.carrier) (m : M.carrier) :
    (αᵣ m (D.functor.obj p).1 d).hom ≫ centeringApp hC M hM M (actionRight M.toBimodCatB d) p m =
      m ⊴ᵣ ((D.functor.obj p).2.β d).hom ≫ (αᵣ m d (D.functor.obj p).1).hom :=
  (congrArg ((αᵣ m (D.functor.obj p).1 d).hom ≫ ·) (natTrans_centering_hom_app M M p _ m)).trans
    (exchange_actionRight (M.centering_right p m d)).symm

end Properties

end CenteredModuleFunctorsSanity

end Published5
