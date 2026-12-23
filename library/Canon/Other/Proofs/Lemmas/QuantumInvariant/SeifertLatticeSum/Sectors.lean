import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertLatticeSum.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# The sectors of the lattice sum of a Seifert manifold

For meridians `p i` times round a point and `q i` times along the fibre, of Euler number zero,
the sum of `SU(n)` has one member for each `j` modulo `n`: its terms at the `i`th fibre are the
`γ ∈ ℤ ^ n` of coordinate sum `j` modulo `p i` times those of sum zero, with the phase
`- q |γ°|² / (2 p)`, the point `-(q / p) γ°` and the shift `- ρ / p`, where `γ° = γ - j / n`.
The coefficient carries the sign `(-1) ^ ((n - 1) j)` of the Weyl denominator translated by `β`
of coordinate sum `j`: the power `s + 2 h - 2` has the parity of `s`.

## Main definitions

* `Canon.sectorVector`: the representatives;
* `Canon.SeifertSumData.sector`: the data.
-/

noncomputable section

namespace Canon

/-- The representatives of the vectors of coordinate sum `j` modulo `p` times those of sum zero:
all coordinates but the last are less than `p`. -/
def sectorVector (n p : ℕ) (j : ℤ) (t : Fin (p ^ (n - 1))) (k : Fin n) : ℤ :=
  if h : (k : ℕ) < n - 1 then ((finFunctionFinEquiv.symm t ⟨k, h⟩ : Fin p) : ℤ)
  else j - ∑ l, ((finFunctionFinEquiv.symm t l : Fin p) : ℤ)

/-- The projection `γ - j / n` to sum zero. -/
def sectorPoint (n p : ℕ) (j : ℤ) (t : Fin (p ^ (n - 1))) (k : Fin n) : ℝ :=
  sectorVector n p j t k - (j : ℝ) / n

/-- Half the sum of the positive roots of `sl n`. -/
def weylVector (n : ℕ) (k : Fin n) : ℝ :=
  ((n : ℝ) - 1) / 2 - (k : ℕ)

namespace SeifertSumData

/-- The data of the sector `j` for meridians `(p i, q i)` over a surface of genus `h`. -/
@[simps]
def sector (n h : ℕ) {s : ℕ} (p : Fin s → ℕ) (q : Fin s → ℤ) (hs : 2 ≤ s + 2 * h) (j : Fin n) :
    SeifertSumData n where
  s := s
  h := h
  power := s + 2 * h - 2
  power_add_two := Nat.sub_add_cancel hs
  terms i := p i ^ (n - 1)
  coeff i t := (-1) ^ ((n - 1) * (j : ℕ)) * Circle.exp (-(2 * Real.pi) / p i *
    ∑ k, sectorPoint n (p i) (j : ℕ) t k * weylVector n k)
  phase i t := -(q i : ℝ) / (2 * p i) * ∑ k, sectorPoint n (p i) (j : ℕ) t k ^ 2
  point i t := fun k => -(q i : ℝ) / p i * sectorPoint n (p i) (j : ℕ) t k
  shift i _ := fun k => -weylVector n k / p i

end SeifertSumData

theorem sum_sectorVector {n : ℕ} (hn : 0 < n) (p : ℕ) (j : ℤ) (t : Fin (p ^ (n - 1))) :
    ∑ k, sectorVector n p j t k = j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e : ∀ k : Fin (m + 1 - 1), sectorVector (m + 1) p j t ⟨k, by omega⟩ =
      ((finFunctionFinEquiv.symm t k : Fin p) : ℤ) := fun k => dif_pos k.isLt
  rw [Fin.sum_univ_castSucc]
  have hlast : sectorVector (m + 1) p j t (Fin.last m) =
      j - ∑ l, ((finFunctionFinEquiv.symm t l : Fin p) : ℤ) := dif_neg (by simp)
  rw [hlast]
  exact (congrArg₂ (· + ·) (Fintype.sum_equiv (Equiv.refl _) _ _ fun k => e k) rfl).trans
    (add_sub_cancel _ _)

theorem sum_sectorPoint {n : ℕ} (hn : 0 < n) (p : ℕ) (j : ℤ) (t : Fin (p ^ (n - 1))) :
    ∑ k, sectorPoint n p j t k = 0 := by
  simp only [sectorPoint, Finset.sum_sub_distrib, ← Int.cast_sum, sum_sectorVector hn p j t,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end Canon

end
