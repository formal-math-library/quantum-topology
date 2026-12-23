import Canon.Other.Proofs.Lemmas.Topology.LogClassLift
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DegreeShift

/-!
# Shifts of classes along functions to the punctured plane

The class of a decorated cobordism can be changed by the winding of a function to the punctured
plane that is one on the boundary: the meridians bound discs, on which the function has logarithms.

## Main definitions

* `Canon.DecoratedCobordism.windingClass`;
* `Canon.DecoratedCobordism.shiftAlong`.

## Main results

* `Canon.DecoratedCobordism.toHomologyHom_windingClass`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Real

namespace Canon.DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r}

variable (M : DecoratedCobordism S T) (F : C(M.Carrier, {z : ℂ // z ≠ 0}))
  (χ : ℂ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

/-- The class of the logarithm of a function, relative to the base points. -/
def windingClass : RelativeCohomologyOne M.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (Subtype.val ⁻¹' M.basePoints) :=
  RelativeCohomologyOne.mk (CircleWinding.logCocycle (F.comp ⟨Subtype.val, continuous_subtype_val⟩)
    χ (have : Finite ↥(Subtype.val ⁻¹' M.basePoints : Set M.Complement) :=
        (M.finite_basePoints.preimage Subtype.val_injective.injOn).to_subtype
      totallyDisconnectedSpace_subtype_iff.1 inferInstance))

lemma toHomologyHom_windingClass (γ : C(Circle, M.Complement)) :
    RelativeCohomologyOne.toHomologyHom (M.windingClass F χ) (loopHomologyClass γ) =
      χ (CircleWinding.increment
        ((F.comp ⟨Subtype.val, continuous_subtype_val⟩).comp γ)) :=
  CircleWinding.toHomologyHom_mk_logCocycle _ _ _ γ

/-- `M` with its class changed by the winding of a function that is one on the boundary. -/
def shiftAlong (hin : ∀ x, (F (M.bordism.inFace x) : ℂ) = 1)
    (hout : ∀ y, (F (M.bordism.outFace y) : ℂ) = 1)
    (hadm : ∀ x, Disjoint (connectedComponent x) M.bordism.inBoundary →
      (∃ e, CategoryTheory.Projective (M.graph.strandColour e) ∧
        M.graph.curve e 0 ∈ connectedComponent x) ∨
      ∃ γ : C(Circle, M.Complement), (γ 1).1 ∈ connectedComponent x ∧
        ∀ m : ℤ, RelativeCohomologyOne.toHomologyHom (M.omega + M.windingClass F χ)
          (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ)) : DecoratedCobordism S T :=
  { M with
    omega := M.omega + M.windingClass F χ
    omega_inFace := fun f h hf ↦ (map_add _ _ _).trans ((congrArg₂ (· + ·) (M.omega_inFace f h hf)
      (CircleWinding.map_mk_logCocycle_eq_zero _ χ _ f h 0
        (fun x ↦ (congrArg (fun q ↦ (F q : ℂ)) (hf x)).trans ((hin x).trans Complex.exp_zero.symm))
        fun _ _ ↦ rfl)).trans (add_zero S.omega))
    omega_outFace := fun f h hf ↦ (map_add _ _ _).trans ((congrArg₂ (· + ·) (M.omega_outFace f h hf)
      (CircleWinding.map_mk_logCocycle_eq_zero _ χ _ f h 0
        (fun y ↦ (congrArg (fun q ↦ (F q : ℂ)) (hf y)).trans ((hout y).trans Complex.exp_zero.symm))
        fun _ _ ↦ rfl)).trans (add_zero T.omega))
    omega_meridian := fun e γ hγ ↦ by
      rw [map_add, AddMonoidHom.add_apply, toHomologyHom_windingClass]
      obtain ⟨φ, hφ, -, -, -, -, hw⟩ := id hγ
      have hc : Continuous φ :=
        continuous_iff_continuousAt.2 fun x ↦ (hφ x).contMDiffAt.continuousAt
      rw [CircleWinding.increment_eq_of_homotopic (h := ContinuousMap.const Circle (F (φ 0))) ⟨{
        toFun := fun p ↦ F (φ ((1 - (p.1 : ℝ)) • !₂[(p.2 : ℂ).re, (p.2 : ℂ).im, 0]))
        continuous_toFun := F.continuous.comp (hc.comp (by fun_prop))
        map_zero_left := fun z ↦ by simp [hw]
        map_one_left := fun z ↦ by simp }⟩, CircleWinding.increment_const, map_zero, add_zero]
      exact M.omega_meridian e γ hγ
    admissible := hadm }

end Canon.DecoratedCobordism

end
