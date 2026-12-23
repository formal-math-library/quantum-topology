import Canon.Other.Proofs.Braid.Colouring
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.HighestWeight
import Canon.Other.Proofs.QuantumGroup.Unrolled.RMatrix
import Canon.Other.Proofs.QuantumGroup.Unrolled.Typical
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The coloured Alexander invariant of Akutsu, Deguchi and Ohtsuki

Fix `r ≥ 2` and `q = exp (π i / r)`. A braid whose strands carry complex numbers acts on the
functions from the strands to `r` states: a crossing acts by Ohtsuki's R-matrix written in the
standard bases of the modules of highest weight `α + r - 1`. Closing all strands but the first
gives the invariant of the closed braid with its blackboard framing, as a state sum.

## Main definitions

* `Canon.ADO.braidMatrix`: the action of a coloured braid word.
* `Canon.ADO.openTrace`: the matrix of the braid closed up except for its first strand.
* `Canon.ADO.adoInvariant`: the framed invariant.
-/

noncomputable section

open Matrix

namespace Canon.ADO

open UnrolledQuantumGroup BraidWord

variable (r : ℕ) {n : ℕ}

/-- The coefficient of `v_(j+m) ⊗ v_(i-m)` in the image of `v_i ⊗ v_j` under a positive crossing
of a strand coloured `α` over one coloured `β`:
`{1}^(2m) / {m}! q^(m (m - 1) / 2) ∏_{t<m} [i - t] [α + r - i + t] q^(λ μ / 2)`, where `λ` and `μ`
are the weights `α + r - 1 - 2 (i - m)` and `β + r - 1 - 2 (j + m)`. -/
def crossingCoeff (α β : ℂ) (i j m : ℕ) : ℂ :=
  rMatrixCoeff r m * (∏ t ∈ Finset.range m, hwCoeff r α (i - t)) *
    qPow r (hwWeight r α (i - m) * hwWeight r β (j + m) / 2)

/-- The matrix of a positive crossing of the strands in positions `p` and `p + 1`, the left one
over, where `c` gives the colours below the crossing. Rows are the states above the crossing. -/
def crossingMatrix (c : Fin (n + 1) → ℂ) (p : Fin n) :
    Matrix (Fin (n + 1) → Fin r) (Fin (n + 1) → Fin r) ℂ :=
  of fun g f =>
    if (∀ s, s ≠ p.castSucc → s ≠ p.succ → g s = f s) ∧
        (g p.castSucc : ℕ) + g p.succ = f p.castSucc + f p.succ ∧
        f p.succ ≤ g p.castSucc then
      crossingCoeff r (c p.castSucc) (c p.succ) (f p.castSucc) (f p.succ)
        (g p.castSucc - f p.succ)
    else 0

/-- The matrix of a letter: a positive crossing, or the inverse of the positive crossing that
undoes it. -/
def letterMatrix (c : Fin (n + 1) → ℂ) :
    Fin n × Bool → Matrix (Fin (n + 1) → Fin r) (Fin (n + 1) → Fin r) ℂ
  | (p, true) => crossingMatrix r c p
  | (p, false) => (crossingMatrix r (coloursAbove c p) p)⁻¹

/-- The matrix of a braid word with colours `c` on its bottom: the product of the matrices of its
letters, the first letter of the word lying lowest. -/
def braidMatrix (c : Fin (n + 1) → ℂ) :
    BraidWord (n + 1) → Matrix (Fin (n + 1) → Fin r) (Fin (n + 1) → Fin r) ℂ
  | [] => 1
  | l :: w => braidMatrix (coloursAbove c l.1) w * letterMatrix r c l

/-- The matrix of the braid closed up on the right except for its first strand: the partial trace
over the other strands, each weighted by the pivotal element `K ^ (1 - r)`. -/
def openTrace (c : Fin (n + 1) → ℂ) (w : BraidWord (n + 1)) : Matrix (Fin r) (Fin r) ℂ :=
  of fun i j => ∑ h : Fin n → Fin r,
    braidMatrix r c w (Fin.cons i h) (Fin.cons j h) *
      ∏ s, qPow r ((1 - r) * hwWeight r (c s.succ) (h s))

variable [r.AtLeastTwo]

/-- The coloured Alexander invariant of Akutsu, Deguchi and Ohtsuki at level `r`, in the framed
form of Costantino, Geer and Patureau-Mirand, of the braid word `w` whose bottom ends are coloured
by `c`: the scalar by which the braid closed up except for its first strand acts on that strand,
read at the highest weight, times the modified dimension of its colour.


-/
def adoInvariant (c : Fin (n + 1) → ℂ) (w : BraidWord (n + 1)) : ℂ :=
  openTrace r c w ⟨0, NeZero.pos r⟩ ⟨0, NeZero.pos r⟩ * UnrolledWeightModule.modifiedDim r (c 0)

end Canon.ADO
