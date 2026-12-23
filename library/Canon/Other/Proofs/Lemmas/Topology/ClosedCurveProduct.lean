import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Spider
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveClasses

/-!
# Closed curves in products

The class of a closed curve in a product is the sum of the classes of its two components.

## Main results

* `Canon.closedCurveClass_comp_prodMk`
-/

noncomputable section

open unitInterval

namespace Canon

variable {X A B : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]

/-- The two classes of a closed curve agree. -/
theorem closedCurveClass_eq_loopHomologyClass (γ : C(Circle, X)) :
    closedCurveClass γ = loopHomologyClass γ := by
  rw [loopHomologyClass, hurewiczHom_eq_toHomology]
  rfl

/-- The diagonal of the torus has the sum of the classes of the two axes. -/
theorem closedCurveClass_diagonal :
    closedCurveClass (⟨fun z => (z, z), by fun_prop⟩ : C(Circle, Circle × Circle)) =
      closedCurveClass (⟨fun z => (z, 1), by fun_prop⟩ : C(Circle, Circle × Circle)) +
        closedCurveClass (⟨fun z => (1, z), by fun_prop⟩ : C(Circle, Circle × Circle)) := by
  let q : Path.Homotopic.Quotient (1 : Circle) 1 := .mk circlePath
  let r : Path.Homotopic.Quotient (1 : Circle) 1 := .refl 1
  have h : (Path.Homotopic.prod q q : Path.Homotopic.Quotient ((1, 1) : Circle × Circle) (1, 1)) =
      (Path.Homotopic.prod r q).trans (Path.Homotopic.prod q r) := by
    rw [Path.Homotopic.comp_prod_eq_prod_comp, Path.Homotopic.Quotient.trans_refl,
      Path.Homotopic.Quotient.refl_trans]
  rw [closedCurveClass_eq_loopHomologyClass, closedCurveClass_eq_loopHomologyClass,
    closedCurveClass_eq_loopHomologyClass]
  show hurewiczHom ((1, 1) : Circle × Circle) (abelianizedClass
      (FundamentalGroup.fromPath (Path.Homotopic.prod q q))) =
    hurewiczHom ((1, 1) : Circle × Circle) (abelianizedClass
      (FundamentalGroup.fromPath (Path.Homotopic.prod q r))) +
    hurewiczHom ((1, 1) : Circle × Circle) (abelianizedClass
      (FundamentalGroup.fromPath (Path.Homotopic.prod r q)))
  rw [← map_add, ← Hurewicz.abelianizedClass_mul, h]
  rfl

/-- The class of a closed curve in a product is the sum of those of its components, each with the
other component at its starting point. -/
theorem closedCurveClass_comp_prodMk (g : C(A × B, X)) (a : C(Circle, A)) (b : C(Circle, B)) :
    closedCurveClass (g.comp (a.prodMk b)) =
      closedCurveClass (g.comp (a.prodMk (ContinuousMap.const _ (b 1)))) +
        closedCurveClass (g.comp ((ContinuousMap.const _ (a 1)).prodMk b)) := by
  have h := congrArg (singularHomologyMap 1 (g.comp (a.prodMap b))) closedCurveClass_diagonal
  rw [map_add, singularHomologyMap_closedCurveClass, singularHomologyMap_closedCurveClass,
    singularHomologyMap_closedCurveClass] at h
  exact h

end Canon

end
