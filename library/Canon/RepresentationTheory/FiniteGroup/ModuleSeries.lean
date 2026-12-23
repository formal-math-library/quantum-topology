import Canon.RingTheory.SimpleModule.CompositionSeries
import Mathlib.Data.ENat.Lattice
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.SimpleModule.Basic

noncomputable section

namespace Module

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

/-- The socle `Soc U` of a module `U`: the sum of all simple submodules of `U`, which is the
largest semisimple submodule. It is the first term `Soc¹ U` of the socle series.
See more: webb-finite-group-rep-theory, p. 10, prose.
See more: webb-finite-group-rep-theory, §6.3, p. 94, unnumbered.
Catalogue: rt-def-socle.
Catalogue: rt-def-socle-series-module. -/
def socle : Submodule R M :=
  sSup {N : Submodule R M | IsSimpleModule R N}

/-- The socle series `0 ⊆ Soc U ⊆ Soc² U ⊆ ⋯` of a module `U`: `Soc⁰ U = 0`, and `Socⁿ⁺¹ U` is
the submodule of `U` containing `Socⁿ U` with `Socⁿ⁺¹ U / Socⁿ U = Soc (U / Socⁿ U)`, that is,
the preimage of `Soc (U / Socⁿ U)` under the quotient map `U → U / Socⁿ U`.
See more: webb-finite-group-rep-theory, §6.3, p. 94, unnumbered.
See more: webb-finite-group-rep-theory, §6.3, p. 93, prose (Soc^n U / Soc^{n-1} U).
Catalogue: rt-def-socle-series-module. -/
def socleSeries : ℕ → Submodule R M
  | 0 => ⊥
  | n + 1 => (socle R (M ⧸ socleSeries n)).comap (socleSeries n).mkQ

/-- The Loewy length `ℓ(U)` of a module `U`: the least `n` with `Radⁿ U = 0`, the length of the
radical series. It is `⊤ : ℕ∞` when no power of the radical vanishes. Over a finite-dimensional
algebra `A` it is the least `n` with `(Rad A)ⁿ U = 0` and the common length of the radical and
socle series of a finite-dimensional `U`.
See more: webb-finite-group-rep-theory, p. 95, prose.
Catalogue: rt-def-loewy-length-module. -/
def loewyLength : ℕ∞ :=
  ⨅ (n : ℕ) (_ : radicalSeries R M n = ⊥), (n : ℕ∞)

/-- A module is uniserial when its submodules are linearly ordered by inclusion: any two
submodules are comparable. For a module of finite length this is the same as having a unique
composition series, Webb's definition.
See more: webb-finite-group-rep-theory, p. 87, prose.
Catalogue: rt-def-uniserial-module. -/
def IsUniserial : Prop :=
  ∀ N P : Submodule R M, N ≤ P ∨ P ≤ N

/-- `Rad⁰ U = U`.
See more: webb-finite-group-rep-theory, §6.3, p. 94, unnumbered.
Catalogue: rt-def-radical-series-module. -/
@[simp] theorem radicalSeries_zero : radicalSeries R M 0 = ⊤ :=
  rfl

/-- `Soc⁰ U = 0`.
See more: webb-finite-group-rep-theory, §6.3, p. 94, unnumbered.
Catalogue: rt-def-socle-series-module. -/
@[simp] theorem socleSeries_zero : socleSeries R M 0 = ⊥ :=
  rfl

end Module
