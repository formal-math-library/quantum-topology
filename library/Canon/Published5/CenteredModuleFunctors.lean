/-
The centered bimodule category of module functors between two centered bimodule categories, after
Brochier, Jordan and Snyder, On dualizability of braided tensor categories.
-/
import Canon.Lemmas.Published5.ModuleFunctorExchange
import Canon.Lemmas.Published5.ModuleFunctorPresentable
import Canon.PrTensor.Centered
import Canon.Published5.CocontinuousModuleFunctor.Bimodule

/-!
# Centered structures on categories of module functors

Let `C`, `D` and `E` be `A`–`B`-central algebras, let `M` be a centered `C`–`D`-bimodule category
and `N` a centered `C`–`E`-bimodule category.  The cocontinuous `C`-module functors from `M` to `N`
form a centered `D`–`E`-bimodule category.  For `N = C` it is the left dual of `M`, and for `N = M`
it is the category of module endofunctors of `M`.

## Main definitions

* `Published5.CenteredBimodule.moduleFunctors hC M hM N`: the centered bimodule category of module
  functors from `M` to `N`.
-/

namespace Published5

open CategoryTheory MonoidalCategory PrTensor CocontinuousModuleFunctor

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

namespace CenteredBimodule

/-- The `D`–`E`-bimodule category of cocontinuous `C`-module functors from `M` to `N`, in the
presentable setting: it is locally presentable since `C` is cp-rigid and `M` has enough compact
projectives. -/
@[reducible]
noncomputable def moduleFunctorCategory {C D E : TensCat k} (hC : IsCpRigid k C.carrier)
    (M : BimodCatB C D) (hM : HasEnoughCompactProjectives k M.carrier) (N : BimodCatB C E) :
    BimodCatB D E where
  carrier := CocontinuousModuleFunctor M N
  isLocallyPresentable := CocontinuousModuleFunctor.isLocallyPresentable hC hM
  leftAction_bilinear := leftAction_isCocontinuousBilinear M N
  rightAction_bilinear := rightAction_isCocontinuousBilinear M N

variable {A B : BrTensCat k} {C D E : CentralAlg A B}

/-- The isomorphism `F_D (p) ⊙ₗ F ≅ F ⊙ᵣ F_E (p)` for a module functor `F` from `M` to `N`, where
`F_C`, `F_D` and `F_E` are the central functors.  At an object `m` it is the composite
`F (m ⊙ᵣ F_D (p)) ≅ F (F_C (p) ⊙ₗ m) ≅ F_C (p) ⊙ₗ F m ≅ F m ⊙ᵣ F_E (p)`. -/
noncomputable def centering (M : CenteredBimod C D) (N : CenteredBimod C E)
    (p : A.carrier × B.bop.carrier)
    (F : CocontinuousModuleFunctor M.toBimodCatB N.toBimodCatB) :
    (D.functor.obj p).1 ⊙ₗ F ≅ F ⊙ᵣ (E.functor.obj p).1 :=
  isoMk (F := (D.functor.obj p).1 ⊙ₗ F) (G := F ⊙ᵣ (E.functor.obj p).1)
    (NatIso.ofComponents (exchangeApp (M.centering p) (N.centering p) F.functor) fun f =>
      exchangeApp_naturality F.functor (fun _ _ f => by simpa using M.centering_naturality (𝟙 p) f)
        (fun _ _ f => by simpa using N.centering_naturality (𝟙 p) f) f)
    fun c m => exchangeApp_isModuleTransformation F.functor
      (fun _ _ f => by simpa using N.centering_naturality (𝟙 p) f)
      (M.centering_left p) (N.centering_left p) c m

/-- The components of the isomorphism `F_D (p) ⊙ₗ F ≅ F ⊙ᵣ F_E (p)`. -/
theorem natTrans_centering_hom_app (M : CenteredBimod C D) (N : CenteredBimod C E)
    (p : A.carrier × B.bop.carrier)
    (F : CocontinuousModuleFunctor M.toBimodCatB N.toBimodCatB) (m : M.carrier) :
    (natTrans (centering M N p F).hom).app m =
      (exchangeApp (M.centering p) (N.centering p) F.functor m).hom :=
  NatTrans.congr_app (natTrans_homMk (F := (D.functor.obj p).1 ⊙ₗ F)
    (G := F ⊙ᵣ (E.functor.obj p).1) _ _) m

/-- The centered `D`–`E`-bimodule category of cocontinuous `C`-module functors from `M` to `N`, for
a cp-rigid central algebra `C`, a centered `C`–`D`-bimodule category `M` with enough compact
projectives and a centered `C`–`E`-bimodule category `N`.

An object `d` of `D` acts on a module functor `F` from the left by `(d ⊙ₗ F) m = F (m ⊙ᵣ d)`, and an
object `e` of `E` acts from the right by `(F ⊙ᵣ e) m = F m ⊙ᵣ e`.  With the central functors `F_C`,
`F_D` and `F_E`, the centered structure is the composite
`F (m ⊙ᵣ F_D (p)) ≅ F (F_C (p) ⊙ₗ m) ≅ F_C (p) ⊙ₗ F m ≅ F m ⊙ᵣ F_E (p)`: the centered structure of
`M` backwards, the isomorphism of the module functor `F` and the centered structure of `N`.

See more: brochier-jordan-snyder-dualizability p.59
See more: brochier-jordan-snyder-dualizability p.60
Convention: that `C` is cp-rigid and `M` has enough projectives is the standing assumption of p.59 (before Proposition 5.17); any `N` is allowed, the identity bimodule category of `C` giving the dual of `M` and `N = M` its module endofunctors; the pairs `p` treat the two braided tensor categories at once. -/
noncomputable def moduleFunctors (hC : IsCpRigid k C.carrier) (M : CenteredBimod C D)
    (hM : HasEnoughCompactProjectives k M.carrier) (N : CenteredBimod C E) :
    CenteredBimod D E where
  toBimodCatB := moduleFunctorCategory hC M.toBimodCatB hM N.toBimodCatB
  centering p F := centering M N p F
  centering_naturality {p p' F G} f η := by
    rw [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def]
    ext m
    simp only [natTrans_comp, NatTrans.comp_app, natTrans_actionHomLeft_app,
      natTrans_actionHomRight_app, natTrans_rightActionHomLeft_app,
      natTrans_rightActionHomRight_app]
    rw [natTrans_centering_hom_app, natTrans_centering_hom_app]
    exact exchangeApp_naturality_transformation F.functor (isLeftModuleTransformation η)
      (fun m => by simpa using M.centering_naturality f (𝟙 m))
      (fun _ _ t => N.centering_naturality f t) m
  centering_left p d F := by
    ext m
    simp only [natTrans_comp, NatTrans.comp_app, natTrans_actionAssocIso_inv_app,
      natTrans_actionHomLeft_app, natTrans_actionAssocIso_hom_app, natTrans_actionHomRight_app,
      natTrans_middleAssocIso_inv_app, natTrans_centering_hom_app]
    exact (exchangeApp_actionLeft F.functor (M.centering_right p m d)).trans (by simp)
  centering_right p F e := by
    ext m
    simp only [natTrans_comp, NatTrans.comp_app, natTrans_middleAssocIso_inv_app,
      natTrans_rightActionHomLeft_app, natTrans_rightActionAssocIso_inv_app,
      natTrans_rightActionHomRight_app, natTrans_rightActionAssocIso_hom_app,
      natTrans_centering_hom_app]
    exact (exchangeApp_actionRight F.functor (N.centering_right p _ e)).trans (by simp)
  centering_tensor p q F := by
    have hD : (μ D.functor p q).f ≫ (δ D.functor p q).f = 𝟙 _ := by
      rw [← Center.comp_f, Functor.Monoidal.μ_δ]
      rfl
    refine eq_tensor_of_app fun m => ?_
    rw [natTrans_centering_hom_app, natTrans_centering_hom_app, natTrans_centering_hom_app]
    exact exchangeApp_tensor F.functor
      (fun _ _ f => by simpa using M.centering_naturality (𝟙 q) f)
      (fun _ _ f => by simpa using N.centering_naturality (𝟙 q) f)
      (M.centering_left q) (N.centering_left q) hD (M.centering_tensor p q)
      (N.centering_tensor p q) m

end CenteredBimodule

end Published5
