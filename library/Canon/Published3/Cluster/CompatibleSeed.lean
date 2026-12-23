/-
The quantum seed of a compatible pair of matrices.
-/
import Canon.Lemmas.Cluster.SquareSeed
import Canon.Published3.Cluster.CompatiblePair

/-!
# The quantum seed of a compatible pair

A compatible pair of an exchange matrix `B` and a skew-symmetric integer matrix `Λ` is the pair of
matrices of a quantum seed in the skew field of fractions of the quantum torus of `Λ`.

## Main definition

* `Published3.QuantumSeed.ofCompatiblePair`: the quantum seed of a compatible pair.
-/

noncomputable section

namespace Published3.QuantumSeed

open Cluster Matrix Skein

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
  {k : Type*} [CommRing k] [IsDomain k]

/-- The **quantum seed of a compatible pair** `(B, Λ)`, in the skew field of fractions of the
quantum torus of `Λ`.  Its exchange matrix is `B`, its compatibility matrix is `Λ`, and its toric
frame sends an integer vector `c` to the generator `X ^ c` of the quantum torus.

See more: berenstein-zelevinsky-quantum-cluster p.10
See more: muller-skein-cluster-marked-surfaces p.28
Convention: the ground ring is a commutative domain with a unit `v` in the part of `q ^ (1 / 2)`; the principal part of `B` is skew-symmetric, as in the second source. -/
def ofCompatiblePair (v : kˣ) (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)
    (hB : ∀ i j : ex, B i j = -B j i) (h : IsCompatiblePair B Λ) :
    Cluster.QuantumSeed v (QuantumTorus.FractionField k v (TorusModel.form Λ)) ex :=
  TorusModel.seed v B Λ hB h.1 ⟨fun i => if hi : i ∈ ex then compatDiagonal B Λ ⟨i, hi⟩ else 1,
    fun i => by
      by_cases hi : i ∈ ex
      · simpa [hi] using (h.2 ⟨i, hi⟩).1
      · simp [hi], by
    ext i j
    rw [diagonal_mul, of_apply]
    by_cases hij : i = j
    · subst hij
      simp [compatDiagonal]
    · simp [hij, (h.2 j).2 i hij]⟩

end Published3.QuantumSeed

end
