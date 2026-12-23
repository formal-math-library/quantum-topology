import Canon.KashiwaraVergne.Tder

/-!
# The derivation of the noncommutative formal series given by a tangential derivation

A tangential derivation `u` of the completed free Lie algebra on `x_1, …, x_n` is recorded by its
tuple `(a_1, …, a_n)` of Lie series with `u(x_k) = [x_k, a_k]`, an element of `KV.tder K n`. It
extends from Lie series to all noncommutative formal series.

## Main definitions

* `Published2.TangentialDerivation.derivation K n`: the linear map from tuples to derivations of
  the algebra of noncommutative formal series.
-/

namespace Published2.TangentialDerivation

open KV

/-- The action of tangential derivations on the algebra of noncommutative formal series in
`x_1, …, x_n`: the linear map that sends the tuple `a = (a_1, …, a_n)` of a tangential derivation
to the derivation `u` of the algebra with `u(x_k) = [x_k, a_k] = x_k a_k - a_k x_k` for all `k`.
On Lie series `u` is the tangential derivation with tuple `a` itself. The derivation `u` does not
lower degrees, and its values on the generators determine it.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.8, p.13 -/
noncomputable def derivation (K : Type*) [Field K] (n : ℕ) :
    tder K n →ₗ[K] Module.End K (Ass K (Fin n)) where
  toFun a := tupleDer a
  map_add' a b := by
    rw [tupleDer, tupleDer, tupleDer, ← Ass.der_add]
    congr 1
    funext k
    simp only [Submodule.coe_add, Pi.add_apply, mul_add, add_mul]
    abel
  map_smul' c a := by
    rw [tupleDer, tupleDer, RingHom.id_apply, ← Ass.der_smul]
    congr 1
    funext k
    simp only [Submodule.coe_smul, Pi.smul_apply, mul_smul_comm, smul_mul_assoc, smul_sub]

end Published2.TangentialDerivation
