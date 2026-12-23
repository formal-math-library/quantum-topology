/-
The Temperley–Lieb operators of the six-vertex model on the states of a spin chain.
-/
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Ring

/-!
# The six-vertex model on a spin chain

* `Published2.TemperleyLieb.spinOperator u v i h`: the operator of the six-vertex model on the
  neighbouring spins `i` and `i + 1` of a chain.
-/

namespace Published2.TemperleyLieb

/-- The **operator of the six-vertex model**, or of the XXZ spin chain, on the neighbouring spins
with the indices `i` and `i + 1` in a chain of `n` spins. It acts on the functions of the states of
the chain, which are the coordinates of the vectors of the `n`-th tensor power of a free module with
a basis `0`, `1`. The state of the other spins is kept, and on the states `00`, `01`, `10`, `11` of
the two spins the operator is the matrix with the rows `0 0 0 0`, `0 u 1 0`, `0 1 v 0`, `0 0 0 0`.

Original citation: Baxter, Exactly Solved Models in Statistical Mechanics.
See more: standard notion (Robertson, Pawelkiewicz, Jacobsen and Saleur, Integrable boundary conditions in the
antiferromagnetic Potts model, arXiv:2003.03261, §3.1, eq. (45); Isaev, Lectures on quantum groups
and Yang-Baxter equations, arXiv:2206.08902)
See more: standard notion (Robertson, Pawelkiewicz, Jacobsen and Saleur, Integrable boundary conditions in the
antiferromagnetic Potts model, arXiv:2003.03261, §3.1, eq. (45) and the −1 variant after it (after
Pasquier and Saleur, 1990))
Convention: the second source has `-1` in the place of `1`, which changes when basis vectors change their signs. The elements `u` and `v` of the sources are inverse to each other, `q⁻¹` and `q` in the second; they are any elements here. -/
def spinOperator {R : Type*} [CommSemiring R] {n : ℕ} (u v : R) (i : ℕ) (h : i + 1 < n) :
    Module.End R ((Fin n → Fin 2) → R) where
  toFun f s :=
    if s ⟨i, Nat.lt_of_succ_lt h⟩ = s ⟨i + 1, h⟩ then 0
    else (if s ⟨i, Nat.lt_of_succ_lt h⟩ = 0 then u else v) * f s +
      f (s ∘ Equiv.swap ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩)
  map_add' f g := by
    funext s
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' r f := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

end Published2.TemperleyLieb
