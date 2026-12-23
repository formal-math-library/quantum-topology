import Canon.TangleGeneral.Assembly.Proofs.StepMembers
import Canon.TangleGeneral.Assembly.Proofs.StepPoleBoundary

/-!
# Members over parameters, read at a pole

Members over parameters are read on the configurations over the label of a parameter at the
degree zero of this parameter.  On theories on the slice at the label, taken as configurations
over it, restriction along the members is restriction along this one member.

## Main definitions

* `TangleGeneral.Glued.vertexAlong α r ht`: members over parameters at a parameter.
* `TangleGeneral.poleAlong`: configurations over a label, over a parameter.
* `TangleGeneral.poleMemberAlong q π t b r ht`: the member on the slice at a parameter.

## Main results

* `TangleGeneral.poleConfigurations_along`: **restriction along the members at a pole.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherBord HigherTangle HigherCat TangleGeneral.Labels
open TangleGeneral.Slices (forgetTime)
open TangleGeneral.Local (Diagram prism prismed sing singMap)
open TangleGeneral.Glued
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

namespace Glued

variable {N : ℕ} {S T : SSet.{0}} {f : S ⟶ T} {P : (Functor.Elements T)ᵒᵖ ⥤ Diagram N}
  {G : SimplexCategory ⥤ Diagram N}
  (α : elementDegree S ⋙ G ⟶ (CategoryOfElements.map f).op ⋙ P)
  (r : S _⦋0⦌) {t : T _⦋0⦌} (ht : f.app (op ⦋0⦌) r = t)

include ht in
/-- The simplices of a parameter lie over those of its label. -/
theorem app_vertexSimplex (L : SimplexCategoryᵒᵖ) :
    f.app L (vertexSimplex r L) = vertexSimplex t L :=
  (NatTrans.naturality_apply f _ r).trans (congrArg _ ht)

/-- The label of a parameter as an operator from that of the vertex. -/
abbrev vertexLabelMap (L : SimplexCategoryᵒᵖ) :
    element (f.app L (vertexSimplex r L)) ⟶ element (vertexSimplex t L) :=
  elementMap (𝟙 L) ((T.map_id_apply L _).trans (app_vertexSimplex r ht L).symm)

/-- **Members over parameters at a parameter**, as members over its label. -/
def vertexAlong : G ⟶ vertexElement t ⋙ P where
  app m := α.app (element (vertexSimplex r (op m))) ≫ P.map (vertexLabelMap r ht (op m))
  naturality m m' θ := by
    have h := α.naturality (elementMap θ.op (vertexSimplex_map r θ.op))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    refine (Category.assoc _ _ _).trans
      (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
    refine ((P.map_comp _ _).symm.trans (congrArg P.map ?_)).trans (P.map_comp _ _)
    exact Quiver.Hom.unop_inj (Subtype.ext
      ((Category.id_comp _).trans (Category.comp_id _).symm))

variable (Z : Diagram N)

/-- Maps out of the members over the label, as configurations over the parameter. -/
def vertexLift : sing (vertexElement t ⋙ P) Z ⟶ pullback f (singOverLabel P Z) :=
  pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (X := Δ[0]) r)
    (singVertex P Z t) (by rw [singVertex_label, Category.assoc, SSet.const_comp, ht])

/-- **On them restriction along members over parameters is restriction at the parameter.** -/
theorem vertexLift_along :
    vertexLift r ht Z ≫ singOverAlong f (P := P) α Z = singMap (vertexAlong α r ht) Z := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
  have e₁ : vertexLift r ht Z ≫ pullback.fst f (singOverLabel P Z) =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (X := Δ[0]) r :=
    pullback.lift_fst _ _ _
  have e₂ : vertexLift r ht Z ≫ pullback.snd f (singOverLabel P Z) = singVertex P Z t :=
    pullback.lift_snd _ _ _
  have h₁ : (pullback.fst f (singOverLabel P Z)).app L ((vertexLift r ht Z).app L φ) =
      vertexSimplex r L := ConcreteCategory.congr_hom (NatTrans.congr_app e₁ L) φ
  have h₂ : (pullback.snd f (singOverLabel P Z)).app L ((vertexLift r ht Z).app L φ) =
      ⟨vertexSimplex t L, φ⟩ := ConcreteCategory.congr_hom (NatTrans.congr_app e₂ L) φ
  refine (readAlong_congr α h₁ h₂ (base_snd_app L _) (app_vertexSimplex r ht L).symm).trans ?_
  exact (Category.assoc _ _ _).symm

end Glued

variable {k n : ℕ} {S T : SSet.{0}} {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
  (q : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop P) (π : C(P × B, Descent.Planes 0 k n))
  {f : S ⟶ T} {A : Diagram (k + (n + 1))}
  (b : elementDegree S ⋙ prism A ⟶ (CategoryOfElements.map f).op ⋙ timedBandLabels q π)
  (r : S _⦋0⦌) {t : T _⦋0⦌} (ht : f.app (op ⦋0⦌) r = t)

/-- **The member on the slice at a parameter over the vertex.** -/
def poleMemberAlong : A ⟶ forgetTime k n ⋙ Labelled (pathStart (extSlicePlanes q π t)) :=
  Local.insertAt A (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ (vertexAlong b r ht).app ⦋0⦌ ≫
    (timedSliceProjection q π t).app ⦋0⦌ ≫ forgetIntervals _

/-- Over the simplices of the parameter the members project to that at degree zero. -/
theorem vertexAlong_projection :
    vertexAlong (P := prismedOver (timedBandLabels q π))
        (graphOver (D := (CategoryOfElements.map f).op ⋙ timedBandLabels q π) b) r ht ≫
        Local.projection (timedSliceProjection q π t) =
      prismMap (Local.insertAt A (SSet.stdSimplex.obj₀Equiv.symm 0) ≫
        (vertexAlong b r ht).app ⦋0⦌ ≫ (timedSliceProjection q π t).app ⦋0⦌) := by
  refine NatTrans.ext (funext fun m ↦ diagram_hom_ext fun K L z ↦ Prod.ext ?_ ?_)
  · let g : m ⟶ ⦋0⦌ := m.const ⦋0⦌ 0
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      ((vertexAlong b r ht).naturality g) K) L) z
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      ((timedSliceProjection q π t).naturality g) K) L)
        ((((vertexAlong b r ht).app m).app K).app L z)
    refine h₂.symm.trans ((congrArg (fun w ↦
      (((timedSliceProjection q π t).app ⦋0⦌).app K).app L w) h₁.symm).trans ?_)
    exact congrArg (fun w ↦ (((timedSliceProjection q π t).app ⦋0⦌).app K).app L
      ((((vertexAlong b r ht).app ⦋0⦌).app K).app L w))
        (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext
            (Nat.lt_one_iff.1 (Fin.is_lt _) |>.trans (Nat.lt_one_iff.1 (Fin.is_lt _)).symm))))))
  · exact SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv z.2))

variable (C : HigherCat.NUpleSimplicialSpace.{0} (k + (n + 1))) (x : C.Obj)

/-- **Configurations over a label, over a parameter with this label.** -/
def poleAlong : pullback (timedFibreLabel q π C x) (SSet.const (X := Δ[0]) t) ⟶
    pullback f (singOverLabel (prismedOver (timedBandLabels q π))
      (Canon.InjectiveReplacement.obj C)) :=
  pullback.lift (pullback.snd _ _ ≫ SSet.const (X := Δ[0]) r)
    (pullback.fst _ _ ≫ timedFibreι q π C x)
    (by
      rw [Category.assoc, SSet.const_comp, ht, ← pullback.condition]
      exact (Category.assoc _ _ _).symm)

/-- **Theories on the slice restrict along members over parameters by restriction along that at
the parameter.** -/
theorem poleConfigurations_along :
    poleConfigurations q π t C x ≫ poleAlong q π r ht C x ≫
        singOverAlong f (P := prismedOver (timedBandLabels q π))
          (graphOver (D := (CategoryOfElements.map f).op ⋙ timedBandLabels q π) b)
          (Canon.InjectiveReplacement.obj C) =
      pullback.fst _ _ ≫
        mapSpace.precomp (poleMemberAlong q π b r ht) (Canon.InjectiveReplacement.obj C) := by
  let e : Values.strictBased (Functor.whiskerLeft (forgetTime k n)
        (emptyLabelled (pathStart (extSlicePlanes q π t)))) (Canon.InjectiveReplacement.obj C)
        (imageObj (Canon.InjectiveReplacement.unit C) x) ⟶ _ := pullback.fst _ _ ≫
    mapSpace.precomp (forgetIntervals (pathStart (extSlicePlanes q π t)))
      (Canon.InjectiveReplacement.obj C) ≫
    singMap (Local.projection (timedSliceProjection q π t)) (Canon.InjectiveReplacement.obj C)
  have h : poleConfigurations q π t C x ≫ poleAlong q π r ht C x =
      e ≫ vertexLift (P := prismedOver (timedBandLabels q π)) r ht
        (Canon.InjectiveReplacement.obj C) := by
    let Z := Canon.InjectiveReplacement.obj C
    let P' := prismedOver (timedBandLabels q π)
    have f₁ : poleAlong q π r ht C x ≫ pullback.fst f (singOverLabel P' Z) =
        pullback.snd _ _ ≫ SSet.const (X := Δ[0]) r := pullback.lift_fst _ _ _
    have f₂ : poleAlong q π r ht C x ≫ pullback.snd f (singOverLabel P' Z) =
        pullback.fst _ _ ≫ timedFibreι q π C x := pullback.lift_snd _ _ _
    have g₁ : vertexLift (P := P') r ht Z ≫ pullback.fst f (singOverLabel P' Z) =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (X := Δ[0]) r :=
      pullback.lift_fst _ _ _
    have g₂ : vertexLift (P := P') r ht Z ≫ pullback.snd f (singOverLabel P' Z) =
        singVertex P' Z t := pullback.lift_snd _ _ _
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) f₁).trans ?_)
      refine Eq.trans ?_ ((congrArg (e ≫ ·) g₁).symm.trans (Category.assoc _ _ _).symm)
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
      exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) f₂).trans ?_)
      refine Eq.trans ?_ ((congrArg (e ≫ ·) g₂).symm.trans (Category.assoc _ _ _).symm)
      exact (poleConfigurations_incl q π t C x).trans
        (((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    ((Category.assoc _ _ _).trans ((congrArg (e ≫ ·)
      (vertexLift_along (P := prismedOver (timedBandLabels q π)) _ r ht _)).trans ?_)))
  rw [poleMemberAlong]
  refine (Category.assoc _ _ _).trans
    (congrArg (pullback.fst _ (SSet.const (X := Δ[0]) _) ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ ((mapSpace.precomp_comp (Local.insertAt A _ ≫ (vertexAlong b r ht).app _ ≫
    (timedSliceProjection q π t).app ⦋0⦌) (forgetIntervals _) _).symm.trans
      (congrArg (mapSpace.precomp · _) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))
  refine congrArg (mapSpace.precomp (forgetIntervals _) _ ≫ ·) ?_
  refine Eq.trans ?_ (singMap_prismMap _ _)
  rw [← vertexAlong_projection q π b r ht]
  rfl

end TangleGeneral

end
