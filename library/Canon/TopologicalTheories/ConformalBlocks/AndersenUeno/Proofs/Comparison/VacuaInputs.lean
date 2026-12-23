/-
The inputs of the comparison on spheres of boxes for a vacua modular functor.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.AlcoveGraph
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.TurnEigenvalue
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.UnionSwap
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.VacuaBoxPaths
import Canon.Lemmas.KazhdanWenzl.AlcoveLabels

/-!
# Inputs of the comparison on spheres of boxes for a vacua modular functor

For the graph of alcove diagrams a vacua modular functor satisfies the inputs of the comparison on
spheres of boxes, the twist scalars being `exp (2 π i Δ)` at the conformal weights `Δ` and the
scalar of the integer `1` being `exp (-π i c / 4)` at the central charge `c`, as soon as the half
turn of two boxes satisfies its equation of degree two.

## Main results

* `FarTopology.ConformalBlocks.VacuaInputs.hasBoxPaths_alc`: the dimensions.
* `FarTopology.ConformalBlocks.VacuaInputs.map_pointTurnHom_zero`: the twists.
* `FarTopology.ConformalBlocks.VacuaInputs.map_eq_zpow_smul`: the class of the identity.
* `FarTopology.ConformalBlocks.VacuaInputs.hasBoxInputs`: the inputs, given the equation
  of degree two.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface CFT
open ModularFunctor (LabelSet)

namespace FarTopology.ConformalBlocks

variable {N K : ℕ} {hN : 2 ≤ N} {W : BordismB.ModularFunctor (LevelLabel hN K)}

namespace VacuaInputs

/-- **The paths of boxes of alcove diagrams.** -/
theorem hasBoxPaths_alc (hW : IsVacuaModularFunctor W) (hK : 1 ≤ K) (β : LevelLabel hN K)
    (hβ : β.weight.1 = boxShift N ⟨0, by omega⟩) :
    HasBoxPaths β (KazhdanWenzl.Alc.edge N (N + K))
      (fun _ μ => LabelSet.dual (alcLabel hN μ)) W :=
  haveI : Nonempty (KazhdanWenzl.Alc N (N + K) 0) := nonempty_alc_zero
  hW.hasBoxPaths β hβ (fun _ μ => alcLabel hN μ) (alcLabel_injective hN)
    (fun m ν => KazhdanWenzl.Alc.exists_edge N (N + K) (by omega) m ν) (alcLabel_root hN)
    (fun _ _ _ => edge_iff_exists_boxShift hN)
    fun _ _ _ _ h => exists_edge_of_weight hN h

/-- **The twists at points**: full turns with the integer `0` act by powers of the twist scalar
of the label. -/
theorem map_pointTurnHom_zero (hW : IsVacuaModularFunctor W) {n : ℕ} [NeZero n]
    (l : Fin n → LevelLabel hN K) (j : Fin n) (k : ℤ) (v : W.obj (standardLabeled l)) :
    W.map (pointTurnHom l j k 0) v =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * conformalWeight (l j).weight) ^ k • v := by
  rw [hW.map_pointTurnHom l j k 0 v, ← Complex.exp_int_mul]
  congr 1
  rw [Int.cast_zero, mul_zero, neg_zero, zero_div, Complex.exp_zero, mul_one]
  congr 1
  ring

/-- **The class of the identity** with the integer `s` acts by `exp (-π i c / 4) ^ s`. -/
theorem map_eq_zpow_smul (hW : IsVacuaModularFunctor W) (X : Labeled (LevelLabel hN K))
    (f : X ⟶ X)
    (hf : f.toMorphism.isotopyClass = (Morphism.id X.toMarkedSurface).isotopyClass)
    (v : W.obj X) :
    W.map f v = Complex.exp (-((Real.pi : ℂ) * Complex.I * centralCharge N K) / 4) ^
      f.toMorphism.weight • v := by
  rw [hW.map_eq_smul_map_of_isotopyClass_eq f (𝟙 X) hf v, ← Complex.exp_int_mul,
    show W.map (𝟙 X) v = v by simp, show (𝟙 X : X ⟶ X).toMorphism.weight = 0 from rfl]
  congr 2
  push_cast
  ring

/-- **The inputs of the comparison on spheres of boxes**, given the equation of degree two of
the half turn of two boxes. -/
theorem hasBoxInputs (hW : IsVacuaModularFunctor W) (hK : 1 ≤ K) (β : LevelLabel hN K)
    (hβ : β.weight.1 = boxShift N ⟨0, by omega⟩) {a b : ℂ}
    (hquad : ∀ (x : LevelLabel hN K) (v : W.obj (standardLabeled ![β, β, x])),
      W.map (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
          (pairLabel_swap ![β, β, x] rfl) 0)
        (W.map (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
          (pairLabel_swap ![β, β, x] rfl) 0) v) =
        (a + b) • W.map (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
          (pairLabel_swap ![β, β, x] rfl) 0) v - (a * b) • v) :
    HasBoxInputs β (KazhdanWenzl.Alc.edge N (N + K))
      (fun _ μ => LabelSet.dual (alcLabel hN μ))
      (fun μ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * conformalWeight μ.weight)) a b
      (Complex.exp (-((Real.pi : ℂ) * Complex.I * centralCharge N K) / 4)) W :=
  ⟨hasBoxPaths_alc hW hK β hβ, fun _ _ l j k v => map_pointTurnHom_zero hW l j k v, hquad,
    map_eq_zpow_smul hW⟩

end VacuaInputs

end FarTopology.ConformalBlocks

end
