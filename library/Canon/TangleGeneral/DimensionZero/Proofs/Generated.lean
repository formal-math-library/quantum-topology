import Canon.TangleGeneral.DimensionZero.Proofs.Few
import Canon.TangleGeneral.DimensionZero.Proofs.StageOne
import Canon.TangleGeneral.Assembly.Proofs.Relative
import Canon.TangleGeneral.Local.Proofs.CellPushout
import Canon.TangleGeneral.Local.Proofs.Coherent
import Canon.TangleGeneral.Local.Proofs.Replacement

/-!
# Pointed maps out of labelled configurations

If the configurations with at most one curve include locally in the small ones, pointed maps out
of all labelled configurations into a Segal space with Kan levels are the endomorphisms of the
base: restrict to small configurations, to those with at most one curve, to those at the origin,
which are the point with the cell glued along its boundary.

## Main results

* `TangleGeneral.DimensionZero.isWeakEquivalence_pointedOrigin`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace TangleGeneral.DimensionZero

variable {d : ℕ} {a : Fin d → SimplexCategory} {C : NUpleSimplicialSpace.{0} d}

/-- Restriction of coherent transformations to the configurations at the origin is a weak
equivalence. -/
theorem isWeakEquivalence_precomp_originConfigs
    (hlocal : Local.IsLocal (Local.Sub.homOfLE (fewSub_le_smallSub d 1)))
    (hS : IsNUpleSegal C) (hK : ∀ K, SSet.KanComplex (C.obj K)) :
    IsWeakEquivalence (coherentNat.precomp (originConfigs d).ι C) := by
  have e : (originConfigs d).ι =
      Local.Sub.homOfLE (originConfigs_le (S := fewSub d 1) mem_fewSub_one) ≫
        Local.Sub.homOfLE (fewSub_le_smallSub d 1) ≫ (smallSub d).ι := rfl
  rw [e, coherentNat.precomp_comp, coherentNat.precomp_comp]
  exact ((Bridge.isWeakEquivalence_precomp
    (fun K => (Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_smallSub_ι_app K)) hK).comp
      (hlocal.isWeakEquivalence_coherentNat_precomp hS hK)).comp
    (Bridge.isWeakEquivalence_precomp (isWeakEquivalence_originConfigs mem_fewSub_one) hK)

/-- The origin restricted to the boundary of its cell is the base. -/
theorem boundary_originHom (ha : ∀ i, (a i).len = 1) :
    representableBoundaryι a ≫ originHom ha = toPointDiagram _ ≫ emptyHom d :=
  congrArg (· ≫ (originConfigs d).ι) (isPushout_originConfigs ha).w.symm

/-- **Pointed maps out of labelled configurations are endomorphisms.** -/
theorem isWeakEquivalence_pointedOrigin
    (hlocal : Local.IsLocal (Local.Sub.homOfLE (fewSub_le_smallSub d 1)))
    (hS : IsNUpleSegal C) (hK : ∀ K, SSet.KanComplex (C.obj K)) (ha : ∀ i, (a i).len = 1)
    (x : C.Obj) :
    IsWeakEquivalence (pointedMapSpace.map (toPointDiagram _) (originHom ha)
      (boundary_originHom ha) C x) := by
  have h₁ := Local.isWeakEquivalence_pointedMap (j := emptyHom d) (𝟙 (pointDiagram d))
    (originConfigs d).ι
    ((Local.Sub.lift_ι (emptyHom d) (originConfigs d) mem_originConfigs_emptyHom).trans
      (Category.id_comp _).symm) hK
    (by rw [coherentNat.precomp_id]; exact isWeakEquivalence_id _)
    (isWeakEquivalence_precomp_originConfigs hlocal hS hK) x
  have h := h₁.comp (Local.isWeakEquivalence_pointedMap_of_isPushout
    (isPushout_originConfigs ha) hK x)
  rw [pointedMapSpace.map_comp] at h
  simpa only [Category.comp_id, Local.Sub.lift_ι] using h

end TangleGeneral.DimensionZero
