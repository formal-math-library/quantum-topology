import Canon.HigherCat.PointedEvaluation
import Canon.Lemmas.HigherCat.Pointed

/-!
# Pointed maps are natural in the target

A map of targets sends pointed maps to pointed maps, by composing the transformation and the path,
and commutes with evaluation.

## Main definitions

* `TangleGeneral.Freeness.pointedTarget j g x`: pointed maps composed with a map of targets.

## Main results

* `TangleGeneral.Freeness.pointedTarget_evalAt`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace TangleGeneral.Freeness

variable {N : ℕ} {X : NUpleSimplicialSpace.{u} N}

variable {A₀ A : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)

/-- Constant maps composed with a map of targets are constant at the image. -/
theorem constAt_comp_map {C : NUpleSimplicialSpace.{u} N} (g : C ⟶ X) (x : C.Obj) :
    A₀.constAt x ≫ g = A₀.constAt ((g.app (op (zeroIndex N))).app (op ⦋0⦌) x) := by
  refine NatTrans.ext (funext fun m ↦ ?_)
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  exact ConcreteCategory.congr_hom
    (congrArg (fun e ↦ NatTrans.app e (op ⦋0⦌)) (g.naturality (toZero m.unop).op)) x

/-- Pointed maps composed with a map of targets. -/
def pointedTarget {C : NUpleSimplicialSpace.{u} N} (g : C ⟶ X) (x : C.Obj) :
    pointedMapSpace j C x ⟶
      pointedMapSpace j X ((g.app (op (zeroIndex N))).app (op ⦋0⦌) x) :=
  hoPullback.map (coherentNat.postcomp A g) (𝟙 Δ[0]) (coherentNat.postcomp A₀ g)
    (coherentNat.precomp_postcomp j g).symm
    (by rw [SSet.const_comp, Category.id_comp, coherentNat.postcomp_ofNatTrans, constAt_comp_map])

/-- Evaluation is natural in the target. -/
theorem pointedTarget_evalAt {C : NUpleSimplicialSpace.{u} N} (g : C ⟶ X) (x : C.Obj)
    (d : (Fin N → SimplexCategory)ᵒᵖ) (a : A.obj d _⦋0⦌) :
    pointedTarget j g x ≫ pointedMapSpace.evalAt j X _ d a =
      pointedMapSpace.evalAt j C x d a ≫ g.app d := by
  unfold pointedMapSpace.evalAt pointedTarget pointedMapSpace.forget
  rw [← Category.assoc, hoPullback.map_fst, Category.assoc, coherentNat.postcomp_evalAt,
    Category.assoc]

end TangleGeneral.Freeness
