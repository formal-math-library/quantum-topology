import Canon.RepresentationTheory.FiniteGroup.ModuleSeries

namespace Module

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

/-- `Socⁿ⁺¹ U` is the preimage of `Soc (U / Socⁿ U)`.
See more: webb-finite-group-rep-theory, §6.3, p. 94, unnumbered.
Catalogue: rt-def-socle-series-module. -/
theorem socleSeries_succ (n : ℕ) :
    socleSeries R M (n + 1) =
      (socle R (M ⧸ socleSeries R M n)).comap (socleSeries R M n).mkQ :=
  rfl

end Module
