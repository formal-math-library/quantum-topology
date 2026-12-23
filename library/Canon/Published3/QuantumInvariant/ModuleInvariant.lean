/-
The enhanced Yang–Baxter operator of a module over a quantum group, and the link invariants that
it gives.
-/
import Canon.Braid.BlackboardClosure
import Canon.Braid.ExponentSum
import Canon.QuantumGroup.RestrictedBraiding
import Canon.RepresentationTheory.QuantumGroup.YangBaxter
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The link invariants of a module over a quantum group

An enhanced Yang–Baxter operator `(R, μ, a, b)` on a space `V` gives a number for every braid,
`b^{-n} Tr (Φ(β) μ^{⊗n})`, which depends only on the closure of the braid as a framed link; divided
by `a^{w(β)}`, where `w(β)` is the exponent sum, it depends only on the closure as a link.

A module `V` over the quantum group of a semisimple Lie algebra has such an operator when its twist
is a scalar, as it is for a simple module: `R` is the action of the universal R-matrix followed by
the exchange of the two factors, `μ` the action of `K_{2ρ}`, and `b = 1`.  The invariants of this
operator are the Reshetikhin–Turaev invariants of links with all components coloured by `V`.

The quantum group is the restricted quantum group, at any parameter `q = s ^ D`, where `D` is the
determinant of the Cartan matrix.

## Main definitions

* `Published3.QuantumInvariant.framedInvariant S β`: the number of the framed closure of `β`.
* `Published3.QuantumInvariant.IsModuleOperator C s ρ w S`: the operator `S` is that of the module
  `ρ`.
* `Published3.QuantumInvariant.IsModuleFramedLinkValue C s ρ L x`: the invariant of a framed link.
* `Published3.QuantumInvariant.IsModuleLinkValue C s ρ L x`: the invariant of a link.
-/

noncomputable section

namespace Published3

open scoped Manifold

open TensorProduct

namespace QuantumInvariant

open QuantumGroup

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The number `b^{-n} Tr (Φ(β) μ^{⊗n})` that an enhanced Yang–Baxter operator `S = (R, μ, a, b)`
on `V` attaches to a braid `β` on `n` strands, read as a framed link: the closure of `β` with its
blackboard framing.  Here `Φ` is the representation of the braid group on `V^{⊗n}` given by `R`.
Turaev's invariant of the closure as a link without framing is `a^{-w(β)}` times this number, for
the exponent sum `w(β)` of `β`.

See more: gll-colored-homflypt-function p.36
See more: garoufalidis-le-q-holonomic p.31
Convention: Turaev's factor `a^{-w(β)}` is left out, so that a positive kink multiplies the number by `a`; for every enhanced Yang–Baxter operator over any field, where the sources take that of a module, with `b = 1`. -/
def framedInvariant (S : EnhancedYangBaxterOperator K V) {n : ℕ} (β : Braid.BraidGroup n) : K :=
  ((S.b ^ (-(n : ℤ)) : Kˣ) : K) *
    LinearMap.trace K (⨂[K]^n V) ((S.braidRepresentation n β).toLinearMap ∘ₗ
      PiTensorProduct.map fun _ => S.μ.toLinearMap)

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (s : Kˣ)
  (ρ : RestrictedUq (RootDatum.rootLattice C) K (s ^ C.index) →ₐ[K] Module.End K V)

/-- The enhanced Yang–Baxter operator `S = (R, μ, a, b)` on the space `V` is **the operator of the
module** `ρ` on `V` over the quantum group of the Cartan datum `C`: `R` is the action of the
universal R-matrix on `V ⊗ V`, written along the reduced word `w` of the longest element of the
Weyl group, followed by the exchange of the two factors; `μ` is the action of the group-like
element `K_{2ρ}`, where `2ρ` is the sum of the positive roots; and `b = 1`.  The scalar `a` is then
the number with `Tr₂ (R (id ⊗ μ)) = a • id`.

See more: murakami-intro-volume-conjecture p.8
See more: murakami-intro-volume-conjecture p.8
See more: cdm-vassiliev-book p.51
Convention: any finite-dimensional module over the restricted quantum group at any `q = s ^ D`; the R-matrix is that of the coproduct `E ⊗ K + 1 ⊗ E`, with which the braiding belongs to `K_{2ρ}`. -/
def IsModuleOperator (w : List I) (S : EnhancedYangBaxterOperator K V) : Prop :=
  S.R.toLinearMap = RestrictedUq.braiding C s ρ ρ w ∧
    S.μ.toLinearMap = ρ (RestrictedUq.K (RootDatum.rootLattice C) K (s ^ C.index) C.twoRho) ∧
      S.b = 1

variable {m : ℕ}

/-- The number `x` is the value on the framed link `L` in `ℝ³` of **the Reshetikhin–Turaev
invariant with all components coloured by the module** `ρ`: it is the number that the enhanced
Yang–Baxter operator of the module attaches to a braid whose closure, with the blackboard framing,
is `L`.

See more: gll-colored-homflypt-function p.36
See more: cdm-vassiliev-book p.53
Convention: a relation between links and numbers; all framed oriented links and all modules with an enhanced Yang–Baxter operator, in particular simple ones; a generator of the braid group, a positive crossing, acts by the braiding. -/
def IsModuleFramedLinkValue (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m) (x : K) : Prop :=
  ∃ (w : List I) (S : EnhancedYangBaxterOperator K V) (n : ℕ) (β : Braid.BraidGroup n),
    IsModuleOperator C s ρ w S ∧ Braid.IsBlackboardClosure β L ∧ x = framedInvariant S β

/-- The number `x` is the value on the oriented link `L` in `ℝ³` of **the quantum invariant of the
module** `ρ`: it is Turaev's number `a^{-w(β)} b^{-n} Tr (Φ(β) μ^{⊗n})` for the enhanced Yang–Baxter
operator `(R, μ, a, b)` of the module and a braid `β` on `n` strands whose closure is `L`, where
`w(β)` is the exponent sum.

See more: murakami-intro-volume-conjecture p.8
See more: murakami-intro-volume-conjecture p.8
See more: cdm-vassiliev-book p.51
Convention: a relation between links and numbers; for every module with an enhanced Yang–Baxter operator, not only for a generic parameter and a simple module; a generator of the braid group, a positive crossing, acts by the braiding. -/
def IsModuleLinkValue (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (x : K) : Prop :=
  ∃ (w : List I) (S : EnhancedYangBaxterOperator K V) (n : ℕ) (β : Braid.BraidGroup n),
    IsModuleOperator C s ρ w S ∧ Braid.IsClosure β L ∧
      x = ((S.a ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β)) : Kˣ) : K) *
        framedInvariant S β

end QuantumInvariant

end Published3

end
