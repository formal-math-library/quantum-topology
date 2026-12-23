/-
Lusztig's modified quantum group of `sl_n`.
-/
import Canon.QuantumGroup.IdempotentedAlgebra
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# The modified quantum group `U̇(sl_n)`

The root datum of `sl_n` in coordinates: the weights are the integer tuples
`λ = (λ_1, …, λ_(n-1))`, the simple coroot `i` pairs with `λ` to `λ_i`, and the weight `i_X` of
the vertex `i` of the chain `1 — 2 — ⋯ — (n-1)` has coordinate `2` at `i`, `-1` at the
neighbours of `i` and `0` elsewhere.  The modified quantum group `U̇(sl_n)` is the idempotented
quantum group of this root datum, the algebra without unit of
`Canon.QuantumGroup.IdempotentedAlgebra`.

## Main definitions

* `QuantumGroup.Udot.slnRoot n i`, `QuantumGroup.Udot.slnCoroot n i`: the weight `i_X` and the
  coordinate `λ ↦ λ_i`.
* `QuantumGroup.Udot.Sln n`: the underlying vector space of `U̇(sl_n)`.
* `QuantumGroup.Udot.Sln.nonUnitalRing`: the modified quantum group `U̇(sl_n)` as a ring without
  unit.
-/

namespace QuantumGroup

namespace Udot

/-- The Cartan datum of `sl_n`: type `A_(n-1)` on the vertices `1, …, n - 1` of a chain, which are
indexed by `Fin (n - 1)`, with `i · i = 2` for all `i`. -/
def slnDatum (n : ℕ) : CartanDatum (Fin (n - 1)) :=
  CartanDatum.typeA (n - 1)

/-- The weight `i_X` of `sl_n` in the coordinates `λ = (λ_1, …, λ_(n-1))`: its coordinate at `i`
is `2`, its coordinates at the neighbours of `i` in the chain are `-1`, and all its other
coordinates are `0`.  So `λ + i_X` is `λ` with `2` added to `λ_i` and `1` subtracted from
`λ_(i-1)` and `λ_(i+1)`, whichever of them exist. -/
def slnRoot (n : ℕ) (i : Fin (n - 1)) : Fin (n - 1) → ℤ :=
  fun j => CartanMatrix.A (n - 1) j i

/-- The pairing with the simple coroot `i` of `sl_n`: the coordinate `λ ↦ λ_i = ⟨i, λ⟩`. -/
def slnCoroot (n : ℕ) (i : Fin (n - 1)) : (Fin (n - 1) → ℤ) →+ ℤ :=
  Pi.evalAddMonoidHom (fun _ : Fin (n - 1) => ℤ) i

/-- The underlying vector space of `U̇(sl_n)`: the direct sum of the weight spaces
`1_mu U̇(sl_n) 1_lam` over all pairs of weights `lam`, `mu` of `sl_n`. -/
def Sln (n : ℕ) : Type :=
  Total (slnDatum n) (slnRoot n) (slnCoroot n)

/-- Lusztig's modified quantum group `U̇(sl_n)` over `ℚ(q)`, as a ring without unit: the
idempotented quantum group of the root datum of `sl_n`, whose weights are the integer tuples
`λ = (λ_1, …, λ_(n-1))` with `λ_i = ⟨i, λ⟩`, and in which `λ + i_X` is `λ` with `2` added to the
`i`-th coordinate and `1` subtracted from the coordinates at the neighbours `i - 1` and `i + 1`
of `i`.  It is the direct sum of the weight spaces `1_mu U̇(sl_n) 1_lam`, which are spanned by the
products of the `E_i` and `F_i` followed by `1_lam`; the `1_lam` are orthogonal idempotents,
`E_i 1_lam = 1_(lam + i_X) E_i 1_lam` and `F_i 1_lam = 1_(lam - i_X) F_i 1_lam`.

See more: khovanov-lauda-iii p.54
See more: khovanov-lauda-iii p.55
See more: khovanov-lauda-iii p.2
See more: khovanov-lauda-iii p.55
Convention: every `n` is allowed; for `n ≤ 1`, outside the source, there are no vertices, the only weight is `0` and `U̇(sl_n)` is `ℚ(q)` times the idempotent `1_0`; the vertices are indexed by `Fin (n - 1)`, from `0`; the algebra is assembled from its weight spaces, so the `K_i` do not appear. -/
noncomputable instance Sln.nonUnitalRing (n : ℕ) : NonUnitalRing (Sln n) :=
  Total.nonUnitalRing (slnDatum n) (slnRoot n) (slnCoroot n)

/-- The vector space structure of `U̇(sl_n)` over `ℚ(q)`, that of the direct sum of the weight
spaces. -/
noncomputable instance Sln.module (n : ℕ) : Module (RatFunc ℚ) (Sln n) :=
  inferInstanceAs (Module (RatFunc ℚ) (Total (slnDatum n) (slnRoot n) (slnCoroot n)))

end Udot

end QuantumGroup
