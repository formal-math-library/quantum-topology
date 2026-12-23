import Canon.Other.Proofs.Lemmas.StableHomotopy.PullbackProjections
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistClasses
import Canon.Other.Proofs.StableHomotopy.ReflectionPositive

/-!
# The two parts of a reflection positive theory on the boundary

The part with reflection structure and the twist of the positive part of a class on a span of
restriction data restrict to one class on the boundary.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory

/-- The part with reflection structure and the twist of the positive part of a class agree on the
boundary of the span. -/
theorem incl_comp_toBulk {X : RestrictionData} {T : Spectrum}
    (x : HomotopyPullbackClasses (borelEquivalences TwoGroup) stableEquivalences X T) :
    (borelEquivalences TwoGroup).Q.map X.incl ≫ HomotopyPullbackClasses.toBulk x =
      (borelEquivalences TwoGroup).Q.map X.proj ≫
        gammaTwistClasses.map (HomotopyPullbackClasses.toPositive x) :=
  (HomotopyPullbackClasses.projections_compatible (borelEquivalences TwoGroup) stableEquivalences
    gammaTwistClasses (Localization.Construction.fac _ _) x).trans
      (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)))

end StableHomotopy

end Canon

end
