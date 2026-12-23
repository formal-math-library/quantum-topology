import Canon.Published2.Paragroup.BiunitaryConnection

/-!
# Flat fields between biunitary connections

## Main definitions

* `Published2.Paragroup.BiunitaryConnection.flatFields`: the complex vector space of flat fields
  from a connection to another one between the same graphs.
-/

namespace Published2.Paragroup.BiunitaryConnection

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {K : WeightedGraph V} {L : WeightedGraph W}

/-- The complex vector space of **flat fields**, or intertwiners, from a connection `α` to a
connection `β` between the same graphs. A flat field `T` gives for any two vertices `v` and `w` a
matrix `T v w` from the vertical edges of `α` between them to those of `β`. In every cell it makes
no difference whether `T` acts on the left edge or on the right edge:
`∑ T(m, m') α(m', n) = ∑ β(m, n') T(n', n)` for every left edge `m` of `β`, every right edge `n` of
`α` and all upper and lower edges.

See more: asaeda-haagerup-exotic-subfactors p.23
Convention: the flat fields of a single connection are those from it to itself. -/
def flatFields (α β : BiunitaryConnection K L) :
    Submodule ℂ (∀ v w, Matrix (β.Edge v w) (α.Edge v w) ℂ) where
  carrier := {T | ∀ ⦃a b : V⦄ ⦃c d : W⦄ (k : Fin (K.graph.adj a b)) (m : β.Edge a c)
    (n : α.Edge b d) (l : Fin (L.graph.adj c d)),
    ∑ m', T a c m m' * α.value k m' n l = ∑ n', β.value k m n' l * T b d n' n}
  add_mem' := fun hS hT _ _ _ _ k m n l => by
    simp [add_mul, mul_add, Finset.sum_add_distrib, hS k m n l, hT k m n l]
  zero_mem' := by simp
  smul_mem' := fun x T hT _ _ _ _ k m n l => by
    simp [mul_assoc, mul_left_comm _ x, ← Finset.mul_sum, hT k m n l]

end Published2.Paragroup.BiunitaryConnection
