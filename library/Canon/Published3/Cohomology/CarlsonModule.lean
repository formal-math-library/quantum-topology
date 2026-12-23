/-
Carlson's modules of the cohomology classes of a bialgebra.
-/
import Canon.Published3.Algebra.Syzygy
import Canon.Published3.Cohomology.SyzygyClass
import Canon.RingTheory.Bialgebra.ExtAlgebra

/-!
# Carlson modules

A class `ψ` in `Ext^n(k, k)` is represented by a map `f : Ωⁿ k → k` out of the `n`-th syzygy of the
trivial module `k`, the value at `k` of the `n`-th power of Heller's operator.  If `ψ` is not zero,
then `f` is surjective, and its kernel is the module `L_ψ` of Carlson.

## Main definitions

* `Published3.IsCarlsonModule ψ L`: the module `L` is `L_ψ`.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits Bialgebra
open scoped ModuleCat

namespace Published3

variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]

/-- The module `L` over the bialgebra `H` is the *Carlson module* `L_ψ` of the cohomology class `ψ`
in `Ext^n_H(k, k)`.  Here `Ω i` is the `i`-th syzygy `Ωⁱ k` of the trivial module `k`: each is the
kernel of the projective cover of the one before.  The class `ψ` is represented by a map
`f : Ω n → k`, that is, `ψ` is the product of the class in `Ext^n_H(k, Ω n)` of an exact sequence
`0 → Ω n → P_{n-1} → ⋯ → P_0 → k → 0` with projective modules `P_i`, and `f`.  If `ψ` is not zero,
then `L_ψ` is the kernel of `f`; if `ψ` is zero, it is the direct sum `Ωⁿ k ⊕ Ω k`.

See more: standard textbooks
Convention: `L_ψ` is given up to isomorphism, as a relation between `ψ` and `L`; it exists for every `ψ` if `H` has finite dimension. -/
def IsCarlsonModule {n : ℕ} (ψ : Ext (trivialModule k H) (trivialModule k H) n)
    (L : ModuleCat.{u} H) : Prop :=
  ∃ (Ω : ℕ → ModuleCat.{u} H) (ω : Ext (trivialModule k H) (Ω n) n) (f : Ω n ⟶ trivialModule k H),
    Ω 0 = trivialModule k H ∧ (∀ i, IsSyzygy (Ω i) (Ω (i + 1))) ∧ IsSyzygyClass k ω ∧
      ω.comp (Ext.mk₀ f) (add_zero n) = ψ ∧
        (ψ ≠ 0 ∧ Nonempty (L ≅ kernel f) ∨ ψ = 0 ∧ Nonempty (L ≅ Ω n ⊞ Ω 1))

end Published3

end
