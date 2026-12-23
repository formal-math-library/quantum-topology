import Mathlib.Algebra.Lie.Weights.Basic
import Canon.RepresentationTheory.Hecke.QAnalog

noncomputable section

open LaurentPolynomial

section CentralElement

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} (b : P.Base)

namespace ComplementaryLemmas

/-- `χ = Σ_μ d_μ(L_λ) e^μ` is the character of the irreducible module `L_λ` of dominant highest
weight `λ`, by Weyl's character formula `χ · Σ_w ε(w) e^{w·0} = Σ_w ε(w) e^{w·λ}`, where
`w·λ = w(λ + ρ) − ρ`. There is at most one such `χ`.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§6, (6.3), p. 213. -/
def IsWeylCharacter (l : M) (χ : M →₀ ℤ) : Prop :=
  (∀ i ∈ b.support, 0 ≤ P.coroot' i l) ∧
    (χ.sum fun μ n => AddMonoidAlgebra.single μ (n : ℤ[T;T⁻¹])) * b.weylAlternant 0 =
      b.weylAlternant l

open scoped Classical in
/-- The multiplicity `d_μ(L_λ)` of the weight `μ` in the irreducible module `L_λ` of highest weight
`λ`: the coefficient of `e^μ` in its character. It is `0` if `λ` is not dominant.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§6, (6.3), p. 213. -/
def weightMultiplicity (l μ : M) : ℤ :=
  if h : ∃ χ, IsWeylCharacter b l χ then h.choose μ else 0

end ComplementaryLemmas

open scoped Classical in
/-- Lusztig's element `S_λ = Σ_{μ ≤ λ} d_μ(L_λ) z_μ` for a family `z : M → A` in an abelian group,
the sum over the dominant `μ`; `d_μ(L_λ)` is the multiplicity of the weight `μ` in the irreducible
module `L_λ`, which vanishes unless `μ ≤ λ`. In the source `A` is the centre of the affine Hecke
algebra and `z_μ` is Bernstein's basis of Theorem 8.1. For `λ` not dominant it is `0`.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§8, formula (8.2), p. 223.
Catalogue: rt-def-central-element-s-built-q-weight-multiplicities. -/
def RootPairing.Base.qAnalogCentralElement {A : Type*} [AddCommGroup A] (z : M → A) (l : M) : A :=
  ∑ᶠ μ : M, if ∀ i ∈ b.support, 0 ≤ P.coroot' i μ then
    ComplementaryLemmas.weightMultiplicity b l μ • z μ else 0

end CentralElement

namespace LieModule

variable (K : Type*) {L : Type*} (V : Type*) [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]

/-- The invariants `V^𝔞 = {v | ⁅x, v⁆ = 0 for all x ∈ 𝔞}` of the centralizer
`𝔞 = Z_L(n) = {x ∈ L | ⁅x, n⁆ = 0}` of `n ∈ L`; for `n` the principal nilpotent of `𝔤^∨` and
`V = V_λ` this is Ginzburg's `V_λ^𝔞`.
See more: ginzburg-perverse-loop-group, Proposition 1.8.2, p. 19 (definition embedded in the
statement).
Catalogue: rt-def-generalized-exponents. -/
def centralizerInvariants (n : L) : Submodule K V :=
  ⨅ (x : L) (_ : ⁅x, n⁆ = 0), LinearMap.ker (toEnd K L V x)

/-- `k = (k_1, …, k_m)` are generalized exponents of `V` at the weight `μ` of `H` for `n ∈ L`:
there are a basis `v_1, …, v_m` of the weight space `V(μ)` and a basis `u_1, …, u_m` of the
invariants `V^{Z_L(n)}` with `u_i = n^{k_i} · v_i`. For `H` the Cartan subalgebra of `𝔤^∨`,
`μ = μ_C`, `n` the principal nilpotent and `V = V_λ` this is Ginzburg's definition.
See more: ginzburg-perverse-loop-group, Proposition 1.8.2, p. 19 (definition embedded in the
statement).
Catalogue: rt-def-generalized-exponents. -/
def IsGeneralizedExponents (H : LieSubalgebra K L) (μ : H → K) (n : L) {m : ℕ}
    (k : Fin m → ℕ) : Prop :=
  ∃ (v : Module.Basis (Fin m) K (weightSpace V μ : Submodule K V))
    (u : Module.Basis (Fin m) K (centralizerInvariants K V n)),
    ∀ i, (u i : V) = (toEnd K L V n ^ k i) (v i)

open scoped Classical in
/-- The generalized exponents of `V` at the weight `μ` of `H` for `n ∈ L`: the multiset
`{k_1, …, k_m}` of a family with `IsGeneralizedExponents`, and the empty multiset if there is no
such family. For `V = V_λ`, `μ = μ_C`, `n` the principal nilpotent of `𝔤^∨` these are Kostant's
generalized exponents of `V_λ`.
See more: ginzburg-perverse-loop-group, Proposition 1.8.2, p. 19 (definition embedded in the
statement).
Catalogue: rt-def-generalized-exponents. -/
def generalizedExponents (H : LieSubalgebra K L) (μ : H → K) (n : L) : Multiset ℕ :=
  if h : ∃ m, ∃ k : Fin m → ℕ, IsGeneralizedExponents K V H μ n k then
    (List.ofFn h.choose_spec.choose : Multiset ℕ)
  else 0

end LieModule
