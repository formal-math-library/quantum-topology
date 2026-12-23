import Canon.Other.Proofs.Lemmas.Skein.Positivity.Product
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Reduction

/-!
# The bracelets form a positive basis

A product of two bracelets is the class of one diagram without null segments, and such a diagram
is a sum of bracelets, so the structure constants of the bracelets are not negative.

## Main results

* `Canon.MarkedSurface.isPositiveBasis_bracelet`.
-/

noncomputable section

open Set

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- **The bracelets form a positive basis.** -/
theorem isPositiveBasis_bracelet
    (b : Module.Basis (Quot (IntegerLamination.IsIsotopic (S := S))) ℤ (ClassicalSkeinAlgebra S))
    (hb : ∀ μ, b (Quot.mk _ μ) = μ.bracelet) : IsPositiveBasis b := by
  have hrange : range b = range (IntegerLamination.bracelet (S := S)) :=
    (Quot.mk_surjective.range_comp b).symm.trans (congrArg range (funext hb))
  refine isPositiveBasis_of_mul_mem_closure b fun x y => ?_
  obtain ⟨μ, rfl⟩ := Quot.mk_surjective x
  obtain ⟨ν, rfl⟩ := Quot.mk_surjective y
  rw [hb, hb, hrange]
  exact IntegerLamination.bracelet_mul_bracelet_mem_closure b hb μ ν

end Canon.MarkedSurface
