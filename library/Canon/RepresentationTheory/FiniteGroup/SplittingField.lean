import Canon.RepresentationTheory.FiniteGroup.ModuleSeries
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section

universe u v w

open TensorProduct

/-- A representation `ρ` of `G` on `V` is a *permutation representation* when each `ρ g` acts by a
permutation matrix in one common basis: some basis of `V` (a subset `s` of `V`) is mapped
bijectively onto itself by every `ρ g`. The regular representation `ρ g (h) = gh` is one.
See more: webb-finite-group-rep-theory, p. 5, prose.
Catalogue: rt-def-permutation-representation. -/
def Representation.IsPermutation {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V]
    [Module k V] (ρ : Representation k G V) : Prop :=
  ∃ (s : Set V) (b : Module.Basis s k V), (∀ i, b i = (i : V)) ∧ ∀ g, Set.BijOn (ρ g) s s

namespace Module

variable (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M]

/-- The radical (Loewy) layer `Radⁿ U / Radⁿ⁺¹ U` of `U`, indexed from `0`: layer `0` is the head
`U / Rad U`. Webb's `n`-th layer `Radⁿ⁻¹ U / Radⁿ U` (`n ≥ 1`) is `RadicalLayer R U (n - 1)`.
See more: webb-finite-group-rep-theory, §6.3, unnumbered.
Catalogue: rt-def-radical-layers-module. -/
abbrev RadicalLayer (n : ℕ) : Type v :=
  radicalSeries R M n ⧸ (radicalSeries R M (n + 1)).comap (radicalSeries R M n).subtype

/-- The socle layer `Socⁿ⁺¹ U / Socⁿ U` of `U`, indexed from `0`: layer `0` is the socle `Soc U`.
Webb's `n`-th layer `Socⁿ U / Socⁿ⁻¹ U` (`n ≥ 1`) is `SocleLayer R U (n - 1)`.
See more: webb-finite-group-rep-theory, §6.3, unnumbered.
Catalogue: rt-def-socle-layers-module. -/
abbrev SocleLayer (n : ℕ) : Type v :=
  socleSeries R M (n + 1) ⧸ (socleSeries R M n).comap (socleSeries R M (n + 1)).subtype

open scoped Classical in
/-- The composition factor multiplicity `[M : S]`: the number of factors `Mᵢ₊₁ / Mᵢ` isomorphic
to `S` in a composition series of `M` (one chosen series; by Jordan–Hölder every series gives the
same number). It is `0` when `M` has no composition series (infinite length).
See more: webb-finite-group-rep-theory, §7.4, unnumbered.
Catalogue: rt-def-composition-factor-multiplicity. -/
def compositionMultiplicity (S : Type w) [AddCommGroup S] [Module R S] : ℕ :=
  if h : ∃ F : Filtration R M, F.IsCompositionSeries then
    Nat.card {i : Fin h.choose.toRelSeries.length // Nonempty (h.choose.Factor i ≃ₗ[R] S)}
  else 0

variable {R M} in
/-- `π : P → M` is a *projective cover* of `M`: `P` is projective, `π` is surjective, and its
kernel is superfluous (`N + ker π = P` forces `N = P`), so no proper submodule of `P` maps onto
`M`. The module `Q_w` (resp. `Q_F(λ)`) is the projective cover of the simple `L_w` (`L_F(λ)`).
See more: andersen-jantzen-soergel, Introduction, unnumbered.
See more: andersen-jantzen-soergel, §4.15, prose and equations (1)-(2).
Catalogue: rt-def-projective-cover.
Catalogue: rt-con-projective-cover. -/
def IsProjectiveCover {P : Type*} [AddCommGroup P] [Module R P] (π : P →ₗ[R] M) : Prop :=
  Module.Projective R P ∧ Function.Surjective π ∧
    ∀ N : Submodule R P, N ⊔ LinearMap.ker π = ⊤ → N = ⊤

/-- A projective cover of `M`, bundled: the projective module `P` with the covering map
`π : P → M`. It is unique up to isomorphism when it exists (a result). `P` lives in
`Type (max u v)` (`R : Type u`, `M : Type v`): a projective cover of `M` need not fit in `M`'s
universe (it is as large as `R` when `R` is local and `M` its residue field).
See more: andersen-jantzen-soergel, Introduction, unnumbered.
See more: andersen-jantzen-soergel, §4.15, prose and equations (1)-(2).
Catalogue: rt-def-projective-cover.
Catalogue: rt-con-projective-cover. -/
structure ProjectiveCover where
  /-- The projective module `P`. -/
  P : Type (max u v)
  [addCommGroup : AddCommGroup P]
  [module : Module R P]
  /-- The covering surjection `P → M`. -/
  π : P →ₗ[R] M
  /-- `π` is a projective cover. -/
  isProjectiveCover : IsProjectiveCover π

attribute [instance] ProjectiveCover.addCommGroup ProjectiveCover.module

/-- The isomorphism types of simple `A`-modules, each represented by `A ⧸ m` for a maximal left
ideal `m` (every simple module is cyclic, hence of this form): maximal left ideals up to
isomorphism of the quotients. These index the rows and columns of the Cartan matrix.
See more: webb-finite-group-rep-theory, §7.4, unnumbered.
See more: bezrukavnikov-mirkovic-noncommutative-springer, Corollary of §5.1.3, footnote 11.
Catalogue: rt-def-cartan-matrix-3. -/
def SimpleIsoClass (A : Type u) [Ring A] : Type u :=
  Quot fun m m' : {m : Submodule A A // IsCoatom m} => Nonempty ((A ⧸ m.1) ≃ₗ[A] (A ⧸ m'.1))

open scoped Classical in
/-- The Cartan matrix `C = (c_ST)` of `A`: `c_ST = [P_T : S]`, the multiplicity of the simple `S`
(row) in the projective cover `P_T` of the simple `T` (column). The entry is `0` if `T` has no
projective cover (never the case for a finite-dimensional algebra).
See more: webb-finite-group-rep-theory, §7.4, unnumbered.
See more: bezrukavnikov-mirkovic-noncommutative-springer, Corollary of §5.1.3, footnote 11.
Catalogue: rt-def-cartan-matrix-3. -/
def cartanMatrix (A : Type u) [Ring A] : Matrix (SimpleIsoClass A) (SimpleIsoClass A) ℕ :=
  fun s t => if h : Nonempty (ProjectiveCover A (A ⧸ (Quot.out t).1)) then
    compositionMultiplicity A h.some.P (A ⧸ (Quot.out s).1) else 0

/-- The action of `E ⊗_F A` on `E ⊗_F U`: `(e ⊗ a) · (e' ⊗ u) = e e' ⊗ a u`, as an `E`-algebra map
to the `E`-linear endomorphisms of `E ⊗_F U`.
See more: webb-finite-group-rep-theory, §9.2, unnumbered.
Catalogue: rt-def-absolutely-simple-module. -/
def baseChangeAction (F : Type u) (E : Type w) (A : Type v) (U : Type*) [Field F] [Field E]
    [Algebra F E] [Ring A] [Algebra F A] [AddCommGroup U] [Module A U] [Module F U]
    [IsScalarTower F A U] : E ⊗[F] A →ₐ[E] Module.End E (E ⊗[F] U) :=
  Algebra.TensorProduct.lift (Algebra.ofId E _)
    ((Module.End.baseChangeHom F E U).comp (Algebra.lsmul F F U))
    fun e _ => Algebra.commutes e _

/-- A simple `A`-module `U` (`A` an `F`-algebra) is *absolutely simple* if, for every field
extension `E` of `F`, the base change `E ⊗_F U` is a simple `E ⊗_F A`-module.
See more: webb-finite-group-rep-theory, §9.2, unnumbered.
Catalogue: rt-def-absolutely-simple-module. -/
def IsAbsolutelySimple (F : Type u) (A : Type v) (U : Type w) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup U] [Module A U] [Module F U] [IsScalarTower F A U] : Prop :=
  IsSimpleModule A U ∧ ∀ (E : Type u) [Field E] [Algebra F E],
    letI := Module.compHom (E ⊗[F] U) (baseChangeAction F E A U).toRingHom
    IsSimpleModule (E ⊗[F] A) (E ⊗[F] U)

end Module

/-- A field extension `E` of `F` is a *splitting field* for the `F`-algebra `A` if every simple
`E ⊗_F A`-module is absolutely simple (over `E`). For a group algebra `A = F[G]` this is a
splitting field for the group `G`.
See more: webb-finite-group-rep-theory, §9.2, unnumbered.
Catalogue: rt-def-splitting-field. -/
def Algebra.IsSplittingFieldFor (F : Type u) (E : Type w) (A : Type v) [Field F] [Field E]
    [Algebra F E] [Ring A] [Algebra F A] : Prop :=
  ∀ (U : Type (max w v)) [AddCommGroup U] [Module (E ⊗[F] A) U] [Module E U]
    [IsScalarTower E (E ⊗[F] A) U],
    IsSimpleModule (E ⊗[F] A) U → Module.IsAbsolutelySimple E (E ⊗[F] A) U

/-- `A` is *self-injective* (*quasi-Frobenius*): its injective and projective modules coincide.
For a finite-dimensional algebra this is the same as the regular module `ₐA` being injective.
For every ring it is equivalent to the right-module class `IsQuasiFrobeniusRing` of
`Canon.Algebra.Category.ModuleCat.Stable` (ht-def-frobenius-ring), by Faith–Walker on each side
and the left–right symmetry of quasi-Frobenius rings; that equivalence is not formalised.
See more: webb-finite-group-rep-theory, p. 132, prose, unnumbered (immediately after Corollary 8.5.3).
Catalogue: rt-def-self-injective-algebra. -/
def IsLeftQuasiFrobeniusRing (A : Type u) [Ring A] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module A M], Module.Projective A M ↔ Module.Injective A M
