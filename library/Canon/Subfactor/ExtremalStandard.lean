import Canon.Subfactor.Factor

/-!
# Extremal inclusions in standard form

Let `N ⊆ M` be von Neumann algebras on a Hilbert space `H`, and let `Ω` be a vector of `H` that
is cyclic for `M` and whose vector functional `x ↦ ⟪Ω, x Ω⟫` is a trace of `M`. Then `M` acts on
`H` as on its standard space `L²(M)`, the vector functional is the normalised trace of `M`, and
the commutant `N'` of `N` on `H` contains the relative commutant `N' ∩ M`. The inclusion is
extremal when the normalised traces of `N'` and of `M` coincide on `N' ∩ M`.

Jones considers inclusions of factors of type II₁ of finite index; there `M` and `N'` have one
trace each. The definition below makes sense for every inclusion with a cyclic trace vector,
for instance for `ℂ ⊆ ℂ ⊕ ℂ` on `ℂ²`.

## Main definition

* `Subfactor.IsExtremalInStandardForm N M Ω`: the inclusion `N ⊆ M`, in standard form on `H`
  with the cyclic trace vector `Ω`, is extremal.
-/

namespace Subfactor

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The inclusion `N ⊆ M` of von Neumann algebras, with `M` in standard form on `H`, is
*extremal*: the normalised traces of the commutant `N'` and of `M` coincide on the relative
commutant `N' ∩ M`.

The vector `Ω` is cyclic for `M` and its vector functional `x ↦ ⟪Ω, x Ω⟫` is a trace of `M`, so
that `H` is `L²(M)` and this functional is the normalised trace of `M`. The commutant `N'` is
taken on `H`; it is asked to have a trace `σ` with `σ x = ⟪Ω, x Ω⟫` for every `x` of `M` that
commutes with `N`. For factors `N ⊆ M` of type II₁ of finite index the traces of `M` and of
`N'` are unique.

See more: jones-planar-algebras-i p.82
See more: jones-planar-algebras-i p.82
Convention: `M` acts on `H = L²(M)` through the cyclic trace vector `Ω`, whose functional is the trace of `M`. Wider than the source: `N ⊆ M` need not be factors of type II₁ of finite index; then the trace of `M` is the one of `Ω`, and some trace of `N'` is asked to agree with it on `N' ∩ M`. -/
def IsExtremalInStandardForm (N M : VonNeumannAlgebra H) (Ω : H) : Prop :=
  N ≤ M ∧ Dense {v : H | ∃ x ∈ M, x Ω = v} ∧ M.IsTrace (fun x => ⟪Ω, x Ω⟫_ℂ) ∧
    ∃ σ : (H →L[ℂ] H) → ℂ, N.commutant.IsTrace σ ∧
      ∀ x ∈ M, x ∈ N.commutant → σ x = ⟪Ω, x Ω⟫_ℂ

end Subfactor
