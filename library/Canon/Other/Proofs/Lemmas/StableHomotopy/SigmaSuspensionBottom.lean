import Canon.Other.Proofs.Lemmas.StableHomotopy.SigmaSuspensionUnit

/-!
# The bottom group of the suspension by the sign representation

The suspension by the sign representation has no stable homotopy one degree above where the
spectrum has none, the adjoint of a map to twisted loops is onto one degree up from where the map
is, and an action by minus one becomes the trivial action.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum

variable {X Y : BorelSpectrum TwoGroup} {k : ℤ}

/-- The suspension is trivial one degree above where the spectrum is. -/
theorem subsingleton_sigmaSuspension (X : BorelSpectrum TwoGroup)
    (h : Subsingleton (X.V.StableHomotopyGroup k)) :
    Subsingleton ((sigmaSuspension X).V.StableHomotopyGroup (k + 1)) :=
  (sigmaHomotopyEquiv X k).symm.toEquiv.subsingleton

/-- The adjoint of a map onto a degree of twisted loops is onto one degree up. -/
theorem surjective_sigmaAdjoint (η : X ⟶ twistLoop Y)
    (h : Function.Surjective (stableHomotopyMap η.hom k)) :
    Function.Surjective
      (stableHomotopyMap (sigmaSuspensionMap η ≫ sigmaCounit Y).hom (k + 1)) := fun y => by
  obtain ⟨d, rfl⟩ := (Y.V.loopHomotopyEquiv k).surjective y
  obtain ⟨x, rfl⟩ := h d
  refine ⟨sigmaHomotopyEquiv X k x, (loopHomotopyEquiv_map _ _).symm.trans
    (congrArg (Y.V.loopHomotopyEquiv k) ((congrFun (stableHomotopyMap_comp _ _ k) x).symm.trans
      (congrArg (fun φ => stableHomotopyMap φ k x) ?_)))⟩
  exact Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun z => Path.ext (funext fun s => rfl))

/-- An action by minus one becomes the trivial action one degree up. -/
theorem stableHomotopyMap_sigmaSuspension_of_neg
    (h : ∀ g ≠ (1 : TwoGroup), ∀ x, stableHomotopyMap (show X.V ⟶ X.V from X.ρ g) k x = -x)
    (g : TwoGroup) (c : (sigmaSuspension X).V.StableHomotopyGroup (k + 1)) :
    stableHomotopyMap (show (sigmaSuspension X).V ⟶ (sigmaSuspension X).V from
      (sigmaSuspension X).ρ g) (k + 1) c = c := by
  rcases eq_or_ne g 1 with rfl | hg
  · rw [map_one]
    exact congrFun (stableHomotopyMap_id _ _) c
  obtain ⟨x, rfl⟩ := (sigmaHomotopyEquiv X k).surjective c
  refine (sigmaHomotopyEquiv_ρ X hg k x).trans ?_
  rw [h g hg x, map_neg, neg_neg]

end StableHomotopy

end Canon

end
