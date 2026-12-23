/-
Crossings, cups and caps of the vector representation of quantum sl_n.
-/
import Canon.Skein.SLn.Relations
import Canon.Lemmas.QuantumGroup.GlRMatrixHecke

/-!
# Crossings, cups and caps of the vector representation of quantum `sl_n`

A tangle with oriented strands has matrix coefficients: every end carries a state `i : Fin n`, and
the orientation of a strand, a Boolean, tells the vector representation from its dual, whose basis
is numbered by the conjugate states `Fin.rev i`. This file holds the coefficients of the
elementary tangles, at `v = q^(1/(2n))`.

## Main definitions

* `Published3.SLnVector.crossing`: a crossing, with its inverse.
* `Published3.SLnVector.cup`, `Published3.SLnVector.cap`: the two turning points.
-/

open Matrix

namespace Published3.SLnVector

open Skein.FramedWeb (arcConstant)

variable {R : Type*} [CommRing R]

/-- The matrix of `Published3.SLnVector.crossing`: the R-matrix after the flip, with the factor
`q^(-1/n)`, for strands of the same orientation, and the matrix of a negative crossing with the
factor `q^(1/n)` for strands of opposite orientations. -/
def crossingMatrix (v : Rˣ) (n : ℕ) (b c : Bool) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  if b = c then
    (((v ^ 2)⁻¹ : Rˣ) : R) • (QuantumGroup.glRMatrix (v ^ (2 * n)) n).submatrix Prod.swap id
  else
    ((v ^ 2 : Rˣ) : R) • Matrix.of fun x y =>
      (if x = y.swap then (if y.1 = y.2.rev then (((v ^ (2 * n))⁻¹ : Rˣ) : R) else 1) else 0) -
        if y.1 = y.2.rev ∧ x.2 = x.1.rev ∧ x.1 < y.2 then
          (((-(v ^ (2 * n))) ^ ((x.1 : ℤ) - (y.2 : ℤ)) : Rˣ) : R) *
            (((v ^ (2 * n) : Rˣ) : R) - (((v ^ (2 * n))⁻¹ : Rˣ) : R))
        else 0

/-- The sum of `u ^ (a - j) g j` over `j < a`. -/
private def geom (u : Rˣ) (g : ℕ → R) (a : ℕ) : R :=
  ∑ j ∈ Finset.range a, ((u ^ ((a : ℤ) - (j : ℤ)) : Rˣ) : R) * g j

private theorem geom_succ (u : Rˣ) (g : ℕ → R) (a : ℕ) :
    geom u g (a + 1) = (u : R) * (geom u g a + g a) := by
  rw [geom, Finset.sum_range_succ, geom, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← Units.val_mul, ← zpow_one_add]
    congr 3
    push_cast
    ring
  · simp

private theorem geom_geom (q : Rˣ) (g : ℕ → R) (a : ℕ) :
    geom (-q) (fun j => (↑q⁻¹ : R) * g j - ((q : R) - ↑q⁻¹) * geom (-q⁻¹) g j) a =
      (q : R) * geom (-q⁻¹) g a := by
  induction a with
  | zero => simp [geom]
  | succ a ih =>
    rw [geom_succ, geom_succ, ih]
    push_cast
    ring

/-- The values of `f` on the pairs of conjugate states, with `0` beyond `n`. -/
private def anti {n : ℕ} (f : Fin n × Fin n → R) (j : ℕ) : R :=
  if h : j < n then f (⟨j, h⟩, (⟨j, h⟩ : Fin n).rev) else 0

private theorem antiparallel_mulVec {v : Rˣ} {n : ℕ} {b c : Bool} (h : b ≠ c)
    (f : Fin n × Fin n → R) (i j : Fin n) :
    (crossingMatrix v n b c *ᵥ f) (i, j) =
      if j = i.rev then
        ((v ^ 2 : Rˣ) : R) * ((((v ^ (2 * n))⁻¹ : Rˣ) : R) * f (j, i) -
          (((v ^ (2 * n) : Rˣ) : R) - (((v ^ (2 * n))⁻¹ : Rˣ) : R)) *
            geom (-(v ^ (2 * n))⁻¹) (anti f) j)
      else ((v ^ 2 : Rˣ) : R) * f (j, i) := by
  have hsum : ∀ j : Fin n, geom (-(v ^ (2 * n))⁻¹) (anti f) j = ∑ k : Fin n,
      if k < j then (((-(v ^ (2 * n))) ^ ((k : ℤ) - (j : ℤ)) : Rˣ) : R) * f (k, k.rev) else 0 := by
    intro j
    have h1 := Fin.sum_univ_eq_sum_range (fun k => if k < (j : ℕ) then
      (((-(v ^ (2 * n))⁻¹) ^ ((j : ℤ) - (k : ℤ)) : Rˣ) : R) * anti f k else 0) n
    rw [← Finset.sum_filter (s := Finset.range n)] at h1
    have h2 : (Finset.range n).filter (fun k => k < (j : ℕ)) = Finset.range j := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [h2] at h1
    rw [geom, ← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 : (-(v ^ (2 * n))⁻¹ : Rˣ) = (-(v ^ (2 * n)))⁻¹ := by simp
    rw [h3, inv_zpow', neg_sub]
    simp [anti]
  rw [crossingMatrix, if_neg h, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  simp only [mulVec, dotProduct, of_apply, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∀ y : Fin n × Fin n, ((i, j) = y.swap) = (y = (j, i)) := fun y => by
    obtain ⟨k, l⟩ := y
    simp only [Prod.swap, Prod.mk.injEq, eq_iff_iff]
    tauto
  simp only [h1, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Fintype.sum_prod_type]
  have h2 : ∀ k l : Fin n,
      (k = l.rev ∧ j = i.rev ∧ i < l) = (l = k.rev ∧ (j = i.rev ∧ k < j)) := by
    intro k l
    rw [eq_iff_iff]
    constructor
    · rintro ⟨rfl, rfl, h⟩
      simpa using h
    · rintro ⟨rfl, rfl, h⟩
      simpa [Fin.lt_rev_iff] using h
  simp only [h2, ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hj : j = i.rev
  · have hi : ∀ k : Fin n, ((i : ℤ) - (k.rev : ℤ)) = (k : ℤ) - (j : ℤ) := fun k => by
      rw [hj, Fin.val_rev, Fin.val_rev]
      omega
    rw [if_pos hj, if_pos hj, ← sub_mul, hsum, Finset.mul_sum]
    refine congrArg (_ * ·) (congrArg₂ (· - ·) (by simp [hj]) (Finset.sum_congr rfl fun k _ => ?_))
    rw [hi, if_pos hj]
    split_ifs
    · ring
    · simp
  · simp [hj]

/-- The crossing of two strands of the same orientation, applied to a vector. -/
theorem crossingMatrix_self_mulVec (v : Rˣ) {n : ℕ} (b : Bool) (f : Fin n × Fin n → R)
    (i j : Fin n) :
    (crossingMatrix v n b b *ᵥ f) (i, j) = (((v ^ 2)⁻¹ : Rˣ) : R) *
      (QuantumGroup.glRDiag (v ^ (2 * n)) j i * f (j, i) +
        QuantumGroup.glROff (v ^ (2 * n)) j i * f (i, j)) := by
  rw [crossingMatrix, if_pos rfl, smul_mulVec, Pi.smul_apply, smul_eq_mul,
    QuantumGroup.glRMatrix_submatrix_swap_mulVec]

private theorem submatrix_swap_mulVec {n : ℕ} (M : Matrix (Fin n × Fin n) (Fin n × Fin n) R)
    (g : Fin n × Fin n → R) (i j : Fin n) :
    (M.submatrix Prod.swap Prod.swap *ᵥ g) (i, j) = (M *ᵥ fun y => g (y.2, y.1)) (j, i) :=
  congrFun (submatrix_mulVec_equiv M g Prod.swap (Equiv.prodComm (Fin n) (Fin n))) (i, j)

/-- The crossing for `v⁻¹`, seen from behind, is inverse to the crossing for `v`. -/
theorem crossingMatrix_inv_mul (v : Rˣ) (n : ℕ) (b c : Bool) :
    (crossingMatrix v⁻¹ n b c).submatrix Prod.swap Prod.swap * crossingMatrix v n b c = 1 := by
  refine Matrix.ext_of_mulVec_single fun s => funext ?_
  rintro ⟨i, j⟩
  generalize (Pi.single s 1 : Fin n × Fin n → R) = f
  rw [← mulVec_mulVec, submatrix_swap_mulVec, one_mulVec]
  by_cases hbc : b = c
  · subst hbc
    rw [crossingMatrix_self_mulVec]
    simp only [crossingMatrix_self_mulVec, inv_pow, inv_inv]
    generalize v ^ (2 * n) = q
    generalize v ^ 2 = u
    have h1 : (u : R) * ↑u⁻¹ = 1 := u.mul_inv
    have h2 : (q : R) * ↑q⁻¹ = 1 := q.mul_inv
    rcases lt_trichotomy i j with h | h | h
    · simp [QuantumGroup.glRDiag, QuantumGroup.glROff, h, h.ne, h.ne', not_lt.2 h.le]
    · subst h
      simp only [QuantumGroup.glRDiag, QuantumGroup.glROff, if_true, lt_irrefl, if_false]
      linear_combination (q * ↑q⁻¹ * f (i, i)) * h1 + f (i, i) * h2
    · simp [QuantumGroup.glRDiag, QuantumGroup.glROff, h, h.ne, h.ne', not_lt.2 h.le]
      linear_combination f (i, j) * h1
  · rw [antiparallel_mulVec hbc]
    simp only [antiparallel_mulVec hbc, inv_pow, inv_inv]
    generalize v ^ (2 * n) = q
    generalize v ^ 2 = u
    have h1 : (u : R) * ↑u⁻¹ = 1 := u.mul_inv
    have h2 : (q : R) * ↑q⁻¹ = 1 := q.mul_inv
    by_cases hi : i = j.rev
    · have hg : geom (-q) (anti fun y : Fin n × Fin n => if y.1 = y.2.rev then
          (u : R) * (↑q⁻¹ * f (y.1, y.2) - (↑q - ↑q⁻¹) * geom (-q⁻¹) (anti f) ↑y.1)
          else ↑u * f (y.1, y.2)) i = u * (q * geom (-q⁻¹) (anti f) i) := by
        rw [← geom_geom, geom, geom, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl' : l < n := (Finset.mem_range.1 hl).trans i.isLt
        simp only [anti, hl', dif_pos, Fin.rev_rev, if_true]
        ring
      simp only [hg, if_pos hi]
      linear_combination (q * ↑q⁻¹ * f (i, j)) * h1 + f (i, j) * h2
    · simp only [if_neg hi]
      linear_combination f (i, j) * h1

/-- The **crossing** of a strand of the orientation `b` with one of the orientation `c` in the
vector representation of quantum `sl_n`, at `v = q^(1/(2n))`. The column `(i, j)` is the image of
`e_i ⊗ e_j`, where `i` and `j` are the states of the two strands, and the factors change places.

* For `b = c` the crossing is positive and sends `e_i ⊗ e_j` to `q^(-1/n)` times
  `q^δ(i,j) e_j ⊗ e_i`, plus `(q - q⁻¹) e_i ⊗ e_j` if `i < j`.
* For `b ≠ c` it is negative and sends `e_i ⊗ e_j` to `q^(1/n)` times `e_j ⊗ e_i` unless `i` and
  `j` are conjugate, that is `i = Fin.rev j`; then the image is `q^(1/n)` times
  `q⁻¹ e_j ⊗ e_i - (q - q⁻¹) ∑_(k < j) (-q)^(k - j) e_k ⊗ e_(Fin.rev k)`.

The inverse is the crossing with the other strand in front.

See more: le-yu-quantum-traces-sl p.32
Convention: v stands for q^(1/(2n)) and is any unit of any commutative ring; the states 1, …, n of the page are 0, …, n - 1 here; the page's value of the crossing with the states i', j', j, i is the entry at the row (j', i') and the column (i, j). -/
def crossing (v : Rˣ) (n : ℕ) (b c : Bool) : (Matrix (Fin n × Fin n) (Fin n × Fin n) R)ˣ where
  val := crossingMatrix v n b c
  inv := (crossingMatrix v⁻¹ n b c).submatrix Prod.swap Prod.swap
  val_inv := mul_eq_one_comm.1 (crossingMatrix_inv_mul v n b c)
  inv_val := crossingMatrix_inv_mul v n b c

/-- The **cup** of the vector representation of quantum `sl_n`, at `v = q^(1/(2n))`: the vector
`∑_j c_j e_(Fin.rev j) ⊗ e_j` with the constants `c_j = q^((n-1)/(2n)) (-q)^(n-1-j)`. Its
coefficient at `e_i ⊗ e_j` is the value of a trivial arc at a wall whose higher end has the state
`i` and whose lower end has the state `j`. The orientation of the arc does not matter.

See more: le-yu-quantum-traces-sl p.28
Convention: the page's value of the trivial arc at a wall, with the state x.1 at the higher end and x.2 at the lower one, is read as a coefficient of a vector; v stands for q^(1/(2n)) and is any unit of any commutative ring; the states 1, …, n of the page are 0, …, n - 1 here. -/
def cup (v : Rˣ) (n : ℕ) (x : Fin n × Fin n) : R :=
  if x.1 = x.2.rev then (arcConstant n v x.2 : R) else 0

/-- The **cap** of the vector representation of quantum `sl_n`, at `v = q^(1/(2n))`: the linear
form with the value `c_i⁻¹` on `e_i ⊗ e_(Fin.rev i)` and `0` on the other `e_i ⊗ e_j`, where
`c_i = q^((n-1)/(2n)) (-q)^(n-1-i)`. When an arc that turns back in front of a wall is written with
two strands that end on the wall, this value is the coefficient of the strands with the state `i`
at the higher end and `j` at the lower one. The orientation of the arc does not matter.

See more: le-yu-quantum-traces-sl p.28
Convention: the page's coefficient of two strands in an arc turning back in front of a wall, with the state x.1 at the higher end and x.2 at the lower one, is read as a value of a linear form; v stands for q^(1/(2n)) and is any unit of any commutative ring; the states 1, …, n of the page are 0, …, n - 1 here. -/
def cap (v : Rˣ) (n : ℕ) (x : Fin n × Fin n) : R :=
  if x.1 = x.2.rev then (((arcConstant n v x.1)⁻¹ : Rˣ) : R) else 0

/-- The value `(-1)^(n-1) q^((n²-1)/n)` of a full positive twist of a strand, at
`v = q^(1/(2n))`. -/
def twist (v : Rˣ) (n : ℕ) : Rˣ := (-1) ^ (n - 1) * v ^ (2 * (n ^ 2 - 1))

end Published3.SLnVector
