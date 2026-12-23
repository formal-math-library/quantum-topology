import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.CompositeLagrangian
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.CylinderDouble

/-!
# Composition of bordisms with componentwise signature structure

The bounding manifolds of two surfaces are glued along discs over the middle circles. So the
Lagrangian of a composite consists of the interior classes that restrict into those of the
pieces. The cylinder has no interior classes.

## Main definitions

* `Canon.SignatureBordism.comp A B`, `Canon.SignatureBordism.id X`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff unitInterval

namespace Canon

namespace SignatureBordism

variable {X Y Z : ClosedOrientedManifold 1}

/-- The composite: the surfaces are glued, and the Lagrangian consists of the interior classes
that restrict on the two pieces to classes in their Lagrangians.


-/
def comp (A : SignatureBordism X Y) (B : SignatureBordism Y Z) : SignatureBordism X Z where
  bordism := A.bordism.comp B.bordism
  lagrangian := A.bordism.gluedClasses B.bordism A.lagrangian B.lagrangian
  isLagrangian := Bordism.isLagrangian_gluedClasses A.isLagrangian B.isLagrangian
  le_split _ hs :=
    Bordism.gluedClasses_le_split A.exists_clopenPart_mem B.exists_clopenPart_mem hs

/-- The cylinder over a closed one-manifold has no non-zero interior class. -/
theorem eq_zero_of_mem_interiorCohomology_idCylinder (u : X.idCylinder.interiorCohomology) :
    u = 0 := by
  refine Subtype.ext ?_
  let π : C(X.idCylinder.carrier, X.carrier) := ⟨Prod.fst, continuous_fst⟩
  let i : C(X.carrier, X.idCylinder.carrier) :=
    X.idCylinder.boundaryInclusion.comp inlMap
  have hh : (ContinuousMap.id X.idCylinder.carrier).Homotopic (i.comp π) := by
    refine ⟨{ toFun := fun q ↦ (q.2.1, Set.projIcc (0 : ℝ) 1 zero_le_one
                ((1 - (q.1 : ℝ)) * (q.2.2 : ℝ)))
              continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
                (continuous_projIcc.comp ((continuous_const.sub
                  (continuous_subtype_val.comp continuous_fst)).mul
                  (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
              map_zero_left := fun q ↦ ?_
              map_one_left := fun q ↦ ?_ }⟩
    · simp only [Set.Icc.coe_zero, sub_zero, one_mul, Set.projIcc_val]; rfl
    · refine Prod.ext rfl ?_
      simp only [Set.Icc.coe_one, sub_self, zero_mul]
      refine Eq.trans ?_ (congrArg Prod.snd (Manifold.cylinderCollarBot_zero q.1)).symm
      exact Set.projIcc_left ..
  rw [← RealFirstCohomology.map_id_apply (u : RealFirstCohomology X.idCylinder.carrier),
    RealFirstCohomology.map_eq_of_homotopic hh, ← RealFirstCohomology.map_map,
    ← RealFirstCohomology.map_map,
    show RealFirstCohomology.map X.idCylinder.boundaryInclusion _ = 0 from u.2, map_zero, map_zero]
  rfl

/-- The identity: the cylinder, whose interior classes all vanish.

-/
def id (X : ClosedOrientedManifold 1) : SignatureBordism X X where
  bordism := X.idCylinder
  lagrangian := ⊤
  isLagrangian := by
    refine Submodule.ext fun u ↦ iff_of_true (fun v _ ↦ ?_) trivial
    rw [eq_zero_of_mem_interiorCohomology_idCylinder u]
    exact map_zero _
  le_split s _ u _ := by
    rw [eq_zero_of_mem_interiorCohomology_idCylinder u]
    exact zero_mem _

end SignatureBordism

end Canon

end
