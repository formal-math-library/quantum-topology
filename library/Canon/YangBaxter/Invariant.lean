import Canon.Braid.ExponentSum
import Canon.YangBaxter.BraidRep

/-!
# The braid invariant of an enhanced Yang–Baxter operator

An enhanced Yang–Baxter operator `(R, μ, a, b)` on `V` attaches to every braid `β` on `n` strands
the complex number `T (β) = a^{-w(β)} b^{-n} Tr (Φ (β) ∘ μ^{⊗ n})`, where `w` is the exponent sum
and `Φ` the braid group representation on `V^{⊗ n}`.

## Main definitions

* `YangBaxter.EnhancedYangBaxterOperator.invariant`: the number `T (β)`.
-/

open TensorProduct

namespace YangBaxter

namespace EnhancedYangBaxterOperator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The number `T_{(R, μ, a, b)} (β) = a^{-w(β)} b^{-n} Tr (Φ (β) ∘ μ^{⊗ n})` attached by an
enhanced Yang–Baxter operator to a braid `β` on `n` strands: `w(β)` is the exponent sum of `β`,
`Φ` is the representation `braidRep` of `B_n` on `V^{⊗ n}`, `μ^{⊗ n}` is the `n`-th tensor power
of `μ`, and `Tr` is the trace of endomorphisms of `V^{⊗ n}`.

See more: murakami-intro-volume-conjecture p.5
Convention: the trace is the ordinary trace on End(V^{⊗n}); it equals the iterated partial trace Tr_1(Tr_2(⋯Tr_n(·)⋯)) of the source. -/
noncomputable def invariant (E : EnhancedYangBaxterOperator V) {n : ℕ} (β : Braid.BraidGroup n) :
    ℂ :=
  (E.a : ℂ) ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β)) * (E.b : ℂ) ^ (-(n : ℤ)) *
    LinearMap.trace ℂ (⨂[ℂ]^n V)
      ((E.braidRep n β : Module.End ℂ (⨂[ℂ]^n V)) ∘ₗ
        PiTensorProduct.map fun _ : Fin n => E.μ.toLinearMap)

end EnhancedYangBaxterOperator

end YangBaxter
