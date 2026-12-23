/-
The path holonomy of a represented cocycle.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.PathHolonomy
import Canon.QuantumHyperbolic.DTriangulation

/-!
# The holonomy of a cocycle

A cocycle on a triangulation that represents a character extends to a path holonomy in the class
of the character with the values of the cocycle on the edges.

## Main results

* `SpineCalculus.exists_pathHolonomy`: the holonomy.
-/

noncomputable section

open TuraevViro QuantumHyperbolic

namespace SpineCalculus

variable {W : Type*} [TopologicalSpace W]

/-- A frame on the classes of paths from the base point carries classes of paths. -/
theorem frame_transport {x₀ : W} {ρ : FundamentalGroup W x₀ →* PSL2}
    (F : ∀ p : W, Path.Homotopic.Quotient x₀ p → PSL2)
    (hF : ∀ (p : W) (ℓ : Path.Homotopic.Quotient x₀ x₀) (ξ : Path.Homotopic.Quotient x₀ p),
      F p (ℓ.trans ξ) = (ρ (FundamentalGroup.fromPath ℓ))⁻¹ * F p ξ)
    {p q : W} (γ : Path.Homotopic.Quotient p q) (ξ ξ' : Path.Homotopic.Quotient x₀ p) :
    (F p ξ)⁻¹ * F q (ξ.trans γ) = (F p ξ')⁻¹ * F q (ξ'.trans γ) := by
  have h : ξ' = (ξ'.trans ξ.symm).trans ξ := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  rw [h, Path.Homotopic.Quotient.trans_assoc (ξ'.trans ξ.symm), hF, hF]
  group

/-- A cocycle representing `ρ` gives a path holonomy in the class of `ρ` with its values on the
straight paths along the edges. -/
theorem exists_pathHolonomy [PathConnectedSpace W] (T : GluedTetrahedra W)
    (hI : ∀ t a, ¬ T.ideal t a) (z : T.Tet → Fin 4 → Fin 4 → PSL2) {x₀ : W}
    {ρ : FundamentalGroup W x₀ →* PSL2} (h : Represents T hI z ρ) :
    ∃ P : PathHolonomy W, P.InClass ρ ∧
      ∀ t a b, P.toFun (edgePath T hI t a b) = z t a b := by
  obtain ⟨F, hedge, hloop⟩ := h
  let base : ∀ p, Path.Homotopic.Quotient x₀ p := fun p =>
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ p)
  let P : PathHolonomy W :=
    { toFun := fun {x y} γ =>
        (F x (base x))⁻¹ * F y ((base x).trans (Path.Homotopic.Quotient.mk γ))
      homotopic := fun h => by rw [Path.Homotopic.Quotient.eq.2 h]
      trans := fun {x y z} γ γ' => by
        rw [Path.Homotopic.Quotient.mk_trans,
          frame_transport F hloop (Path.Homotopic.Quotient.mk γ') (base y)
            ((base x).trans (Path.Homotopic.Quotient.mk γ)),
          ← Path.Homotopic.Quotient.trans_assoc]
        group }
  refine ⟨P, ⟨(F x₀ (Path.Homotopic.Quotient.refl x₀))⁻¹, fun ℓ => ?_⟩, fun t a b => ?_⟩
  · show (F x₀ (base x₀))⁻¹ * F x₀ _ = _
    rw [frame_transport F hloop _ (base x₀) (Path.Homotopic.Quotient.refl x₀),
      Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_refl
        (Path.Homotopic.Quotient.mk ℓ), hloop, Path.Homotopic.Quotient.trans_refl, inv_inv,
      mul_assoc]
  · show (F _ (base _))⁻¹ * F _ ((base _).trans ⟦edgePath T hI t a b⟧) = _
    rw [hedge, inv_mul_cancel_left]

end SpineCalculus

end
