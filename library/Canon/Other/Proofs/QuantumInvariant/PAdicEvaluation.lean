import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# p-adic evaluation of power series in `q - 1`

An element `x` is the p-adic value at `q = ζ` of an integral power series in `q - 1` when the
partial sums converge to it in `lim ℤ[ζ] / pᵏ`. This is how the Ohtsuki series of a homology
sphere determines its Witten–Reshetikhin–Turaev invariants at roots of unity of odd prime power
order.
-/

open Finset

namespace Canon

/-- The power series `s` in `q - 1` converges p-adically at `q = ζ` to `x`: for every `k`, all
late partial sums `∑_{i < N} sᵢ (ζ - 1) ^ i` differ from `x` by an element of `pᵏ ℤ[ζ]`.


-/
def HasPAdicValueAt {A : Type*} [CommRing A] (s : PowerSeries ℤ) (p : ℕ) (ζ x : A) : Prop :=
  ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ w ∈ Algebra.adjoin ℤ ({ζ} : Set A),
    x - ∑ i ∈ range N, ((PowerSeries.coeff i s : ℤ) : A) * (ζ - 1) ^ i = (p : A) ^ k * w

end Canon
