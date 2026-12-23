import Canon.TangleGeneral.Assembly.Proofs.StepPoleConfigurations

/-!
# Boundaries of configurations at a pole

Members given at the simplices of the parameters are read over a vertex at its degree zero and
projected to the slice there.  On theories on the slice, taken as configurations over the vertex,
restriction along the members is restriction along this one member.

## Main definitions

* `TangleGeneral.poleMember q π t a`: the member on the slice at a vertex.

## Main results

* `TangleGeneral.poleConfigurations_value`: **restriction along the members at a pole.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherBord HigherTangle HigherCat TangleGeneral.Labels
open TangleGeneral.Slices (forgetTime)
open TangleGeneral.Local (Diagram prism prismed singMap)
open TangleGeneral.Glued
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

variable {k n : ℕ} {T : SSet.{0}} {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
  (q : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop P) (π : C(P × B, Descent.Planes 0 k n))
  (t : T _⦋0⦌) {A : Diagram (k + (n + 1))} (a : elementDegree T ⋙ prism A ⟶ timedBandLabels q π)

/-- **The member on the slice at a vertex.** -/
def poleMember : A ⟶ forgetTime k n ⋙ Labelled (pathStart (extSlicePlanes q π t)) :=
  Local.insertAt A (SSet.stdSimplex.obj₀Equiv.symm 0) ≫
    a.app (element (vertexSimplex t (op ⦋0⦌))) ≫ (timedSliceProjection q π t).app ⦋0⦌ ≫
      forgetIntervals _

/-- Over the simplices of the vertex the members project to that at degree zero. -/
theorem vertexPart_projection :
    vertexPart (graphOver a) t ≫ Local.projection (timedSliceProjection q π t) =
      prismMap (Local.insertAt A (SSet.stdSimplex.obj₀Equiv.symm 0) ≫
        a.app (element (vertexSimplex t (op ⦋0⦌))) ≫ (timedSliceProjection q π t).app ⦋0⦌) := by
  refine NatTrans.ext (funext fun m ↦ diagram_hom_ext fun K L z ↦ Prod.ext ?_ rfl)
  let g : m ⟶ ⦋0⦌ := m.const ⦋0⦌ 0
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (a.naturality (elementMap g.op (vertexSimplex_map t g.op))) K) L) z
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    ((timedSliceProjection q π t).naturality g) K) L)
      (((a.app (element (vertexSimplex t (op m)))).app K).app L z)
  refine h₂.symm.trans ((congrArg (fun w ↦
    (((timedSliceProjection q π t).app ⦋0⦌).app K).app L w) h₁.symm).trans ?_)
  exact congrArg (fun w ↦ (((timedSliceProjection q π t).app ⦋0⦌).app K).app L
    (((a.app (element (vertexSimplex t (op ⦋0⦌)))).app K).app L w))
      (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext
          (Nat.lt_one_iff.1 (Fin.is_lt _) |>.trans (Nat.lt_one_iff.1 (Fin.is_lt _)).symm))))))

variable (C : HigherCat.NUpleSimplicialSpace.{0} (k + (n + 1))) (x : C.Obj)

/-- **Theories on the slice restrict along the members by restriction along that at the
vertex.** -/
theorem poleConfigurations_value :
    poleConfigurations q π t C x ≫ pullback.fst _ _ ≫ timedFibreι q π C x ≫
        singOverValue (Canon.InjectiveReplacement.obj C) (graphOver a) =
      pullback.fst _ _ ≫
        mapSpace.precomp (poleMember q π t a) (Canon.InjectiveReplacement.obj C) := by
  refine (?_ : _ = (poleConfigurations q π t C x ≫ pullback.fst _ _ ≫ timedFibreι q π C x) ≫
    singOverValue (Canon.InjectiveReplacement.obj C) (graphOver a)).trans ?_
  · simp only [Category.assoc]
  rw [poleConfigurations_incl, poleMember]
  simp only [Category.assoc]
  refine congrArg (pullback.fst _ _ ≫ ·) ?_
  refine Eq.trans ?_ ((mapSpace.precomp_comp (Local.insertAt A _ ≫ a.app _ ≫
    (timedSliceProjection q π t).app ⦋0⦌) (forgetIntervals _) _).symm.trans
      (congrArg (mapSpace.precomp · _) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))
  refine congrArg (mapSpace.precomp (forgetIntervals _) _ ≫ ·) ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) (singVertex_value _ (graphOver a) t)).trans
    ((congrArg (singMap · _) (vertexPart_projection q π t a)).trans (singMap_prismMap _ _))

end TangleGeneral
