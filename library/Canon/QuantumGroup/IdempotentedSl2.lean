/-
Lusztig's idempotented form of quantum `sl₂` as the direct sum of its weight spaces.
-/
import Canon.QuantumGroup.IdempotentedAlgebra
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# The idempotented form `U̇` of quantum `sl₂`

The root datum of `sl₂`: the weights are the integers, the simple root is `2` and the simple
coroot pairs with a weight `n` to `n`.  The idempotented form `U̇` of `U_q(sl₂)` is the
idempotented quantum group of this root datum, the algebra without unit of
`Canon.QuantumGroup.IdempotentedAlgebra`: the direct sum of the weight spaces `1_m U̇ 1_n` over
all pairs of integers, with the product `(1_m x 1_n) (1_n' y 1_l) = δ_{n,n'} 1_m x y 1_l`.

## Main definitions

* `QuantumGroup.Udot.sl2Root`, `QuantumGroup.Udot.sl2Coroot`: the simple root `2` and the pairing
  with the simple coroot.
* `QuantumGroup.Udot.Sl2`: the underlying vector space of `U̇`.
* `QuantumGroup.Udot.Sl2.nonUnitalRing`: the idempotented form `U̇` of quantum `sl₂` as a ring
  without unit.
-/

namespace QuantumGroup

namespace Udot

/-- The Cartan datum of `sl₂`: one vertex `i`, with `i · i = 2`. -/
def sl2Datum : CartanDatum (Fin 1) :=
  CartanDatum.typeA 1

/-- The simple root of `sl₂` in the weight lattice `ℤ`: the integer `2`, the weight of `E`; the
weight of `F` is `-2`. -/
def sl2Root : Fin 1 → ℤ :=
  fun _ => 2

/-- The pairing of the weights of `sl₂` with the simple coroot: a weight `n` pairs to `n`. -/
def sl2Coroot : Fin 1 → ℤ →+ ℤ :=
  fun _ => AddMonoidHom.id ℤ

/-- The underlying vector space of `U̇`: the direct sum of the weight spaces `1_m U̇ 1_n` over all
pairs of integers `n`, `m`. -/
def Sl2 : Type :=
  Total sl2Datum sl2Root sl2Coroot

/-- Lusztig's idempotented (modified) form `U̇` of the quantum group `U_q(sl₂)` over `ℚ(q)`, as a
ring without unit: the direct sum `U̇ = ⨁ 1_m U̇ 1_n` of its weight spaces over all pairs of
integers `m`, `n`, with the product that is bilinear over `ℚ(q)` and given by
`(1_m x 1_n) (1_n' y 1_l) = δ_{n,n'} 1_m x y 1_l`: on `1_m U̇ 1_n × 1_n U̇ 1_l` it is the product
of weight spaces, and it vanishes on pairs of weight spaces whose middle weights differ.  The
weight space `1_m U̇ 1_n` is spanned by the products of letters `E`, of weight `2`, and `F`, of
weight `-2`, of total weight `m - n`, followed by `1_n`; these satisfy the commutator relation
`E F 1_k - F E 1_k = [k] 1_k` of `U_q(sl₂)`, in which `K` has been replaced by its value `q ^ k`
on `1_k`.  The `1_n` are orthogonal idempotents with `E 1_n = 1_(n+2) E 1_n` and
`F 1_n = 1_(n-2) F 1_n`, and `U̇` has no unit.  The two actions of `U` on `U̇` are given by this
product: for `x` of weight `d` in `U`, `x (1_m y 1_n) = (1_(m+d) x 1_m) (1_m y 1_n)` and
`(1_m y 1_n) x = (1_m y 1_n) (1_n x 1_(n-d))`, where `1_m x 1_n` is the class of `x` in
`1_m U̇ 1_n`; thus `K 1_n = 1_n K = q ^ n 1_n`.

See more: lauda-categorification-quantum-sl2 p.10
Convention: `1_m U̇ 1_n` is given by the words in `E`, `F` followed by `1_n`, with `K 1_k = q^k 1_k` put into the commutator relation: the quotient of `U` by `(K - q^m) U + U (K - q^n)`. An `x` of weight `d` in `U` acts on `1_m y 1_n` as the product with `1_(m+d) x 1_m`, on the right with `1_n x 1_(n-d)`. -/
noncomputable instance Sl2.nonUnitalRing : NonUnitalRing Sl2 :=
  Total.nonUnitalRing sl2Datum sl2Root sl2Coroot

/-- The vector space structure of `U̇` over `ℚ(q)`, that of the direct sum of the weight
spaces. -/
noncomputable instance Sl2.module : Module (RatFunc ℚ) Sl2 :=
  inferInstanceAs (Module (RatFunc ℚ) (Total sl2Datum sl2Root sl2Coroot))

end Udot

end QuantumGroup
