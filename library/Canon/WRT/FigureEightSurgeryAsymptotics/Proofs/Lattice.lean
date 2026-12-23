/-
The asymptotics of the lattice sum for every slope with `5 ≤ |p|`.
-/
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Conclusion
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Dominance.Five
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Dominance.Large
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Expansion

/-!
# The lattice sum grows with the rate of the saddle

The saddle dominates the sum for the positive slopes `p = 5` and `6 ≤ p`; the negative slopes follow
by conjugation.

## Main results

* `WRT.FigureEightAsymptotics.IsSaddle.hasLatticeAsymptotic`
-/

noncomputable section

namespace WRT.FigureEightAsymptotics

/-- For every slope with `5 ≤ |p|` the lattice sum is asymptotic to a nonzero constant times the
exponential of the potential at the saddle. -/
theorem IsSaddle.hasLatticeAsymptotic {p : ℤ} {α β : ℂ} (h : IsSaddle p α β) (hp : 5 ≤ |p|) :
    HasLatticeAsymptotic p (potential p α β) := by
  refine hasLatticeAsymptotic_of_abs (fun q hq a b hab => ?_) hp h
  rcases hq.eq_or_lt with rfl | hq'
  · obtain ⟨ρ, θ, hd⟩ := exists_dominance_five hab
    exact hasLatticeAsymptotic_of_dominance hq hab hd
  · obtain ⟨ρ, θ, hd⟩ := exists_dominance_of_six_le (by omega) hab
    exact hasLatticeAsymptotic_of_dominance hq hab hd

end WRT.FigureEightAsymptotics

end
