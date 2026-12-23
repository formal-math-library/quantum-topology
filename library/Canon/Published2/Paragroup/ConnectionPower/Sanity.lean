import Canon.Published2.Paragroup.ConnectionPower
import Canon.Published2.Paragroup.BiunitaryConnection.Sanity

/-!
# Tests for `Published2.Paragroup.BiunitaryConnection.power`

* `card_edge_power`: the matrix of the numbers of vertical edges of a power is the power of this
  matrix.
* `dim_power`: the eigenvalue of a power is the power of the eigenvalue.
* `power_one_value`, `power_two_value`: the values of the cells of the first and of the second
  power.
* `dim_three_power`: the powers of the product of the connection of the Dynkin diagram `A₃` with its
  conjugate.
-/

namespace Published2.Paragroup.BiunitaryConnection.PowerSanity

variable {V : Type} [Fintype V] [DecidableEq V] {K : WeightedGraph V} (β : BiunitaryConnection K K)

/-- The numbers of vertical edges of a power. -/
theorem card_edge_power (n : ℕ) (u v : V) : Fintype.card ((β.power n).Edge u v) =
    ((Matrix.of fun u v => Fintype.card (β.Edge u v)) ^ n) u v := by
  induction n generalizing v with
  | zero => exact (card_plift_eq u v).trans (Matrix.one_apply).symm
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Fintype.card_sigma.trans (Finset.sum_congr rfl fun w _ => (Fintype.card_prod _ _).trans ?_)
    exact congrArg₂ _ (ih w) rfl

/-- The eigenvalue of a power. -/
theorem dim_power (n : ℕ) : (β.power n).dim = β.dim ^ n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih => rw [pow_succ, ← ih]; rfl

/-- The first power is the connection, up to the names of the vertical edges. -/
theorem power_one_value {a b c d : V} (k : Fin (K.graph.adj a b)) (m : β.Edge a c) (n : β.Edge b d)
    (l : Fin (K.graph.adj c d)) :
    (β.power 1).value k ⟨a, ⟨rfl⟩, m⟩ ⟨b, ⟨rfl⟩, n⟩ l = β.value k m n l := by
  change ∑ i : Fin (K.graph.adj a b), (if k = i then 1 else 0) * β.value i m n l = _
  simp

/-- The values of the cells of the second power. -/
theorem power_two_value {a b c d e f : V} (k : Fin (K.graph.adj a b)) (m : β.Edge a c) (n : β.Edge b d)
    (m' : β.Edge c e) (n' : β.Edge d f) (l : Fin (K.graph.adj e f)) :
    (β.power 2).value k ⟨c, ⟨a, ⟨rfl⟩, m⟩, m'⟩ ⟨d, ⟨b, ⟨rfl⟩, n⟩, n'⟩ l =
      ∑ i : Fin (K.graph.adj c d), β.value k m n i * β.value i m' n' l := by
  change ∑ i : Fin (K.graph.adj c d), (β.power 1).value k ⟨a, ⟨rfl⟩, m⟩ ⟨b, ⟨rfl⟩, n⟩ i *
    β.value i m' n' l = _
  simp only [power_one_value]

open Sanity in
/-- The powers of the product of the connection of `A₃` with its conjugate. -/
theorem dim_three_power (n : ℕ) : ((three.product three.conjugate).power n).dim = 2 ^ n := by
  rw [dim_power]
  exact congrArg (· ^ n) (Real.mul_self_sqrt zero_le_two)

end Published2.Paragroup.BiunitaryConnection.PowerSanity
