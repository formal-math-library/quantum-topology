import Canon.Published3.FusionCategory.PrimeFusionRules
import Canon.Published3.FusionRules.Isomorphism

/-!
# Fusion rules of prime modular categories of small rank

* `Published3.IsPrimeModularFusionRule N`: up to the names of the labels, `N` is one of the twelve
  fusion rules of the prime modular categories of rank two to five.
-/

namespace Published3

/-- The fusion rules `N` are those of a **prime modular category** of rank two, three, four or five:
a bijection of the labels identifies them with one of the twelve fusion rules in the classification
of these categories.

See more: rowell-wang-math-tqc p.42
Convention: `N i j l` is the multiplicity of `l` in the product of `i` and `j`. -/
def IsPrimeModularFusionRule {L : Type*} (N : L → L → L → ℕ) : Prop :=
  ∃ R ∈ primeModularFusionRules, Nonempty (FusionRuleIso N R.2)

end Published3
