import Canon.Cluster.ExchangeMatrix.Sanity
import Canon.Published2.Cluster.TropicalMutation.Sanity
import Canon.Published2.Cluster.TropicalRun

/-!
# Tests for the transformation of a sequence of mutations

* One mutation gives `Published2.TropicalMutation.basic`; the same mutation twice gives a linear
  map.
* In the coordinates of the last seed the transformation is the tropical mutation of the coordinates
  along the sequence.
* For type `A₂` five mutations give a rotation of the plane.
-/

namespace Published2.TropicalMutation.RunTests

open Cluster QuantumCluster

variable {I M : Type*} [DecidableEq I] [AddCommGroup M] (v : I → M) (u : I → M →+ ℤ) (x : M)

/-- One mutation gives the transformation `T k`. -/
theorem along_singleton (k : I) : along [k] v u x = basic (v k) (u k) x :=
  rfl

/-- Two mutations in the same direction lead back to the same clusters, but to other vectors of the
seed: the transformation is linear, and not the identity. -/
theorem along_pair (k : I) (h : u k (v k) = 0) : along [k, k] v u x = x + u k x • v k := by
  simp only [along, mutatedBasis, if_true]
  exact Tests.basic_neg_basic _ _ _ h

/-- The linear forms `d i • e i` of the seed that a sequence of mutations leads to. -/
def forms : List I → (I → M) → (I → M →+ ℤ) → I → M →+ ℤ
  | [], _, u => u
  | k :: ks, v, u =>
    forms ks (mutatedBasis (Matrix.of fun i j => u j (v i)) k v)
      (mutatedBasis (Matrix.of fun i j => -u i (v j)) k u)

/-- The exchange matrix of the mutated seed is the mutation of the exchange matrix. -/
theorem mutatedBasis_apply_mutatedBasis (k : I) (h : u k (v k) = 0) :
    (Matrix.of fun i j => mutatedBasis (Matrix.of fun i j => -u i (v j)) k u i
      (mutatedBasis (Matrix.of fun i j => u j (v i)) k v j)) =
      matrixMutation id (Matrix.of fun i j => u i (v j)) k := by
  ext i j
  have key (p q : ℤ) : max q 0 * p + max (-p) 0 * q = max p 0 * max q 0 - max (-p) 0 * max (-q) 0 := by
    rcases le_total p 0 with hp | hp <;> rcases le_total q 0 with hq | hq <;> simp [hp, hq] <;> ring
  by_cases hi : i = k
  · subst hi
    by_cases hj : j = i <;> simp [mutatedBasis, matrixMutation, hj, h]
  by_cases hj : j = k
  · subst hj
    simp [mutatedBasis, matrixMutation, hi, h]
  rw [ExchangeMatrixSanity.matrixMutation_apply_of_ne id _ k i j hi hj]
  simp only [mutatedBasis, Matrix.of_apply, hi, hj, if_false, id, map_add, map_zsmul,
    AddMonoidHom.add_apply, AddMonoidHom.smul_apply, h, smul_eq_mul, mul_zero, add_zero]
  linear_combination key (u i (v k)) (u k (v j))

/-- For every seed, whose exchange matrix is skew-symmetrizable: in the coordinates of the last seed
the transformation is the tropical mutation of the coordinates in the first seed along the
sequence. -/
theorem forms_along (ks : List I) (d : I → ℤ) (hd : ∀ i, 0 < d i)
    (h : ∀ i j, d i * u i (v j) = -(d j * u j (v i))) :
    (fun i => forms ks v u i (along ks v u x)) =
      tropicalXRun (Matrix.of fun i j => u i (v j)) ks fun i => u i x := by
  induction ks generalizing v u x with
  | nil => rfl
  | cons k ks ih =>
    have h0 : u k (v k) = 0 := by
      have := h k k
      exact (mul_eq_zero.1 (by omega)).resolve_left (hd k).ne'
    have hm := mutatedBasis_apply_mutatedBasis v u k h0
    rw [forms, along, tropicalXRun, ih, hm]
    · congr 1
      funext i
      have key (e y : ℤ) : max y 0 * e + max (-e) 0 * y = -(e * min 0 (-Int.sign e * y)) := by
        rcases lt_trichotomy e 0 with he | he | he
        · rcases le_total y 0 with hy | hy <;> simp [Int.sign_eq_neg_one_of_neg he, he.le, hy]
          ring
        · simp [he]
        · rcases le_total y 0 with hy | hy <;> simp [Int.sign_eq_one_of_pos he, he.le, hy]
          ring
      by_cases hi : i = k
      · subst hi
        simp [mutatedBasis, tropicalXMutation, basic, h0]
      · simp only [mutatedBasis, tropicalXMutation, basic, hi, if_false, Matrix.of_apply, map_add,
          map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, h0, smul_eq_mul, mul_zero, add_zero]
        linear_combination key (u i (v k)) (u k x)
    · intro i j
      have := ExchangeMatrixSanity.matrixMutation_skewSymmetrizable (Matrix.of fun i j => u i (v j))
        d hd h k i j
      rwa [← hm] at this

/-- The vectors of a seed of type `A₂`. -/
def vectors : Fin 2 → ℤ × ℤ := ![(0, 1), (-1, 0)]

/-- The linear forms of a seed of type `A₂`. -/
def coordinates : Fin 2 → ℤ × ℤ →+ ℤ := ![.fst ℤ ℤ, .snd ℤ ℤ]

/-- The pentagon: five mutations that alternate between the two indices of a seed of type `A₂` give
a rotation of the plane. -/
theorem along_pentagon (x : ℤ × ℤ) : along [0, 1, 0, 1, 0] vectors coordinates x = (-x.2, x.1) := by
  rw [← Tests.pentagon]
  simp [along, mutatedBasis, vectors, coordinates]

end Published2.TropicalMutation.RunTests
