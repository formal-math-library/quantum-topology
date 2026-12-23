import Canon.Lemmas.KashiwaraVergne.LieEval

/-!
# Degrees of tangential derivations, and Lie series of tangential derivations

The tangential derivations of the completed free Lie algebra on `x₁, …, xₙ` form a graded Lie
algebra: a derivation `u` with `u(xᵢ) = [xᵢ, aᵢ]` has the degree of the Lie series `aᵢ`. As its
elements are infinite sums of homogeneous ones that start in degree one, a Lie series has a value
at tangential derivations.

## Main definitions

* `Published2.KashiwaraVergne.tderDegreeGE K n k`: the tangential derivations of degree at least
  `k`.
* `Published2.KashiwaraVergne.evalLie f u`: the value of a Lie series `f` at tangential derivations
  `u`.
-/

namespace Published2.KashiwaraVergne

open KV

/-- The tangential derivations of degree at least `k` of the completed free Lie algebra on
`x₁, …, xₙ`: a tangential derivation with tuple `(a₁, …, aₙ)` belongs to them when no `aᵢ` has a
term of degree less than `k`. For `k = 0, 1, 2, …` these subspaces are the degree filtration of
`tder_n`.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.24; alekseev-torossian-kashiwara-vergne-drinfeld-associators p.16 -/
noncomputable def tderDegreeGE (K : Type*) [Field K] (n k : ℕ) : Submodule K (tder K n) :=
  (tupleDegGE K n k).comap (tder K n).subtype

/-- The value `f(u)` of a Lie series `f` at tangential derivations: every letter `y` of `f` is
replaced by the tangential derivation `u y`, the brackets are taken in the Lie algebra `tder_n`, and
the values of the homogeneous terms of `f` are added up. With two letters and the infinitesimal
braids `t¹²` and `t²³` as derivations this is the element `f(t¹², t²³)` of the source.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.15; alekseev-torossian-kashiwara-vergne-drinfeld-associators p.31 -/
noncomputable def evalLie {K : Type*} [Field K] [CharZero K] {Y : Type*} [Fintype Y] {n : ℕ}
    (f : lie K Y) (u : Y → tder K n) : tder K n :=
  ⟨lieEval (f : Ass K Y) fun y => (u y : Fin n → Ass K (Fin n)),
    lieEval_mem_tder _ fun y => (u y).2⟩

end Published2.KashiwaraVergne
