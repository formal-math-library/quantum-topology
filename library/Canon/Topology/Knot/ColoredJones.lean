import Canon.Analysis.SpecialFunctions.Dilogarithm
import Canon.ColoredJones.QuantumInteger
import Mathlib.LinearAlgebra.Matrix.Defs



noncomputable section

open Finset

namespace ColoredJones

def quarterPow (q : ℂ) (e : ℤ) : ℂ :=
  q ^ ((e : ℂ) / 4)

def quantumBracket (q : ℂ) (m : ℤ) : ℂ :=
  quarterPow q (2 * m) - quarterPow q (-(2 * m))

def rMatrix (q : ℂ) (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ := fun ij kl =>
  let i : ℕ := ij.1; let j : ℕ := ij.2; let k : ℕ := kl.1; let l : ℕ := kl.2
  let m : ℕ := l - i
  let s : ℂ := quarterPow q 2
  if i ≤ l ∧ i + j = k + l then
    quantumFactorial s l * quantumFactorial s (N - 1 - k) /
        (quantumFactorial s i * quantumFactorial s m * quantumFactorial s (N - 1 - j)) *
      quarterPow q ((2 * i - N + 1) * (2 * j - N + 1) - 2 * m * ((i : ℤ) - j) - m * (m + 1))
  else 0

def rMatrixInv (q : ℂ) (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ := fun ij kl =>
  let i : ℕ := ij.1; let j : ℕ := ij.2; let k : ℕ := kl.1; let l : ℕ := kl.2
  let m : ℕ := i - l
  let s : ℂ := quarterPow q 2
  if l ≤ i ∧ i + j = k + l then
    (-1) ^ m * quantumFactorial s k * quantumFactorial s (N - 1 - l) /
        (quantumFactorial s j * quantumFactorial s m * quantumFactorial s (N - 1 - i)) *
      quarterPow q (-((2 * i - N + 1) * (2 * j - N + 1)) - 2 * m * ((i : ℤ) - j) + m * (m + 1))
  else 0

def AdmissibleAtCrossing : Bool → ℕ → ℕ → ℕ → ℕ → Prop
  | true, i, j, k, l => i + j = k + l ∧ i ≤ l ∧ k ≤ j
  | false, i, j, k, l => i + j = k + l ∧ l ≤ i ∧ j ≤ k

def IsAdmissibleColoring (N : ℕ) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (s : Fin (w.length + 1) → Fin n → Fin N) : Prop :=
  ∀ t : Fin w.length,
    let a : Fin n := ⟨(w.get t).1, by omega⟩
    let b : Fin n := ⟨(w.get t).1 + 1, by omega⟩
    (∀ p, p ≠ a → p ≠ b → s t.succ p = s t.castSucc p) ∧
      AdmissibleAtCrossing (w.get t).2 (s t.succ a) (s t.succ b) (s t.castSucc a) (s t.castSucc b)

def IsAdmissibleClosedColoring (N : ℕ) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (s : Fin (w.length + 1) → Fin n → Fin N) : Prop :=
  IsAdmissibleColoring N w s ∧ s (Fin.last _) = s 0

end ColoredJones
