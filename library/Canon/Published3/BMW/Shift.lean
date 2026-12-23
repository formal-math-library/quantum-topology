/-
Placing a diagram of a Birman–Wenzl–Murakami algebra on some of the strands of a larger one.
-/
import Canon.Lemmas.BMW.MinusForm

/-!
# The shift of the Birman–Wenzl–Murakami algebras

An element of the algebra on `m` strands can be placed on `m` neighbouring strands of `n ≥ m`
strands, the other strands being vertical.

## Main definition

* `Published3.BWMAlgebra.shift lam δ z k h`: the homomorphism that places an element on the strands
  after the first `k`.
-/

namespace Published3.BWMAlgebra

open _root_.BWMAlgebra

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R)

/-- The **shift** by `k` strands of the Birman–Wenzl–Murakami algebra on `m` strands: the
homomorphism to the algebra on `n ≥ k + m` strands with `g i ↦ g (k + i)` and `e i ↦ e (k + i)`.  It
adds `k` vertical strands before the others and `n - k - m` after them.

See more: goodman-hauschild-affine-bmw p.16
Convention: indices start at `0`; the source's `S` is the case `k = 1`, `n = m + 1`, and its `ι` the case `k = 0`, `n = m + 1`. -/
def shift (k : ℕ) {m n : ℕ} (h : k + m ≤ n) : BWMAlgebra R lam δ z m →ₐ[R] BWMAlgebra R lam δ z n :=
  lift (G := fun i => g lam δ z ⟨k + i, by omega⟩) (E := fun i => e lam δ z ⟨k + i, by omega⟩)
    { e_mul_e := fun _ => (relations lam δ z).e_mul_e _
      braid := fun _ _ hij => (relations lam δ z).braid _ _ (congrArg (k + ·) hij)
      g_comm := fun _ _ hij => (relations lam δ z).g_comm _ _ (Nat.add_le_add_left hij k)
      g_e_comm := fun _ _ hij => (relations lam δ z).g_e_comm _ _ (by rwa [Nat.dist_add_add_left])
      e_comm := fun _ _ hij => (relations lam δ z).e_comm _ _ (Nat.add_le_add_left hij k)
      e_e_e := fun _ _ hij => (relations lam δ z).e_e_e _ _ (by rwa [Nat.dist_add_add_left])
      g_g_e := fun _ _ hij => (relations lam δ z).g_g_e _ _ (by rwa [Nat.dist_add_add_left])
      e_g_g := fun _ _ hij => (relations lam δ z).e_g_g _ _ (by rwa [Nat.dist_add_add_left])
      skein := fun _ => (relations lam δ z).skein _
      g_mul_e := fun _ => (relations lam δ z).g_mul_e _
      e_mul_g := fun _ => (relations lam δ z).e_mul_g _
      e_g_e := fun _ _ hij => (relations lam δ z).e_g_e _ _ (by rwa [Nat.dist_add_add_left]) }

end Published3.BWMAlgebra
