/-
Representations of the Hecke algebra of type A given by idempotents.
-/
import Canon.Hecke.Tower
import Canon.Lemmas.Links3.Hecke.OfIdempotents

/-!
# The Hecke algebra and idempotents

Wenzl's presentation of the Hecke algebra of type `A` has idempotent generators.  Idempotents of
any algebra that satisfy its relations give a homomorphism from the Hecke algebra.

* `Hecke.ofIdempotents`: this homomorphism.
-/

namespace Published3.Hecke

/-- The algebra homomorphism from the Hecke algebra **given by idempotents** `e_i` of an algebra
`A` that satisfy Wenzl's relations: `e_i e_j = e_j e_i` for `|i - j| ≥ 2`, and
`e_i e_j e_i - γ e_i = e_j e_i e_j - γ e_j` for `j = i + 1`, where `γ = q / (1 + q)²`.  It sends
the idempotent generator `(q - g_i) / (1 + q)` of the Hecke algebra with the relation
`(g - q) (g + 1) = 0` to `e_i`.

Convention: over any commutative ring, `γ` being given by `γ (1 + q)² = q`, which makes `1 + q` invertible; generators are numbered from 0.

See more: flw-two-eigenvalue-problem p.8 -/
def ofIdempotents {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {q γ : k}
    (hγ : γ * (1 + q) ^ 2 = q) {n : ℕ} (e : Fin (n - 1) → A) (he : ∀ i, e i * e i = e i)
    (hcomm : ∀ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j → e i * e j = e j * e i)
    (hbraid : ∀ i j : Fin (n - 1), (j : ℕ) = i + 1 →
      e i * e j * e i - γ • e i = e j * e i * e j - γ • e j) :
    HeckeAlgebraB k (q - 1) q n →ₐ[k] A :=
  HeckeAlgebraB.lift (q - 1) q (fun i => q • 1 - (1 + q) • e i)
    (fun i => idempotent_quadratic q (he i))
    (fun i j hij => idempotent_braid hγ (he i) (he j) (hbraid i j hij))
    fun i j hij => idempotent_comm q (hcomm i j hij)

end Published3.Hecke
