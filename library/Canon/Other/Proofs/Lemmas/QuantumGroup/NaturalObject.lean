import Canon.Other.Proofs.Lemmas.QuantumGroup.NaturalTilting
import Canon.Other.Proofs.QuantumGroup.TiltingCategory

/-!
# The natural module of quantum `sl₂` as a tilting object
-/

noncomputable section

open CategoryTheory

namespace Canon.NaturalModule

open LusztigSpecialisation

variable {k : Type} [Field k] [CharZero k] (ζ : kˣ)

attribute [local instance] naturalModule naturalScalarTower

/-- The natural module as an object of the category of tilting modules. -/
def naturalTiltingObject : (tiltingModules (CartanDatum.typeA 1) ζ).FullSubcategory :=
  ⟨FinDimModule.of k (LusztigSpecialisation (CartanDatum.typeA 1) ζ) (Fin 2 → k),
    iSup_weightSpace ζ, isTilting_natural ζ⟩

theorem naturalTiltingObject_weight_ne_bot (e : ℤ) (he : e = 1 ∨ e = -1) :
    weightSpace (CartanDatum.typeA 1) ζ (naturalTiltingObject ζ).obj ![e] ≠ ⊥ := by
  rcases he with rfl | rfl
  · exact fun h => one_ne_zero (α := k)
      (congrFun ((Submodule.eq_bot_iff _).1 h (vPos : Fin 2 → k) (vPos_mem ζ)) 0)
  · exact fun h => one_ne_zero (α := k)
      (congrFun ((Submodule.eq_bot_iff _).1 h (vNeg : Fin 2 → k) (vNeg_mem ζ)) 1)

end Canon.NaturalModule
