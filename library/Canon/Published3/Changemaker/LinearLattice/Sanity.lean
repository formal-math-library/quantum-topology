/-
Tests for sums of linear lattices and their intervals.
-/
import Canon.Published3.Changemaker.LinearLattice
import Canon.Published3.Lisca.LinearLattice.Sanity

/-!
# Tests for sums of linear lattices

The inner product of a sum of linear lattices agrees with that of each summand, makes the summands
orthogonal, and is positive definite when the weights are at least two.  The class of an interval
has the norm `2 + ∑ (a_i - 2)`.  Sets with a gap, sets that meet two summands and the empty set are
not intervals.
-/

namespace Published3.LinearLatticeSumSanity

open Matrix Lisca.LinearLatticeSanity

variable {m : ℕ} {n : Fin m → ℕ}

/-- Value. Generators of one summand have the inner product of that linear lattice. -/
theorem linearLatticeSum_same (a : (k : Fin m) → Fin (n k) → ℤ) (k : Fin m) (i j : Fin (n k)) :
    linearLatticeSum a ⟨k, i⟩ ⟨k, j⟩ = Lisca.linearLattice (a k) i j :=
  blockDiagonal'_apply_eq (m' := fun k => Fin (n k)) (n' := fun k => Fin (n k)) _ k i j

/-- Value. Generators of different summands are orthogonal. -/
theorem linearLatticeSum_ne (a : (k : Fin m) → Fin (n k) → ℤ) {k l : Fin m} (h : k ≠ l)
    (i : Fin (n k)) (j : Fin (n l)) : linearLatticeSum a ⟨k, i⟩ ⟨l, j⟩ = 0 :=
  blockDiagonal'_apply_ne (m' := fun k => Fin (n k)) (n' := fun k => Fin (n k)) _ i j h

/-- The norm of a vector is the sum of the norms of its parts in the summands. -/
theorem norm_eq_sum (a : (k : Fin m) → Fin (n k) → ℤ) (x : (Σ k, Fin (n k)) → ℤ) :
    x ⬝ᵥ linearLatticeSum a *ᵥ x =
      ∑ k, (fun i => x ⟨k, i⟩) ⬝ᵥ Lisca.linearLattice (a k) *ᵥ fun i => x ⟨k, i⟩ := by
  simp only [dotProduct, mulVec, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_eq_single k]
  · exact Finset.sum_congr rfl fun j _ => by rw [linearLatticeSum_same]
  · exact fun l _ hl => Finset.sum_eq_zero fun j _ => by
      rw [linearLatticeSum_ne a hl.symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ k) h

/-- Property. The inner product of a sum of linear lattices is positive definite when the weights
are at least two. -/
theorem linearLatticeSum_pos {a : (k : Fin m) → Fin (n k) → ℤ} (ha : ∀ k i, 2 ≤ a k i)
    {x : (Σ k, Fin (n k)) → ℤ} (hx : x ≠ 0) : 0 < x ⬝ᵥ linearLatticeSum a *ᵥ x := by
  rw [norm_eq_sum]
  obtain ⟨⟨k, i⟩, hki⟩ := Function.ne_iff.mp hx
  refine Finset.sum_pos' (fun l _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · rcases eq_or_ne (fun i => x ⟨l, i⟩) 0 with h | h
    · rw [h, zero_dotProduct]
    · exact (linearLattice_pos (ha l) h).le
  · exact linearLattice_pos (ha k) fun h => hki (congrFun h i)

/-- Value. The coordinates of the class of a set of generators. -/
theorem vertexSum_apply {ι : Type*} [DecidableEq ι] (T : Finset ι) (i : ι) :
    vertexSum T i = if i ∈ T then 1 else 0 := by
  simp [vertexSum, Finset.sum_apply, Pi.single_apply]

/-- The inner products of the generators `x_i, …, x_j` of a chain with the weights `b` add up to two
more than the sum of `b - 2`. -/
theorem sum_chain (b : ℕ → ℤ) {i j : ℕ} (h : i ≤ j) :
    ∑ u ∈ Finset.Icc i j, ∑ v ∈ Finset.Icc i j,
        (if u = v then b u else if u + 1 = v ∨ v + 1 = u then -1 else 0) =
      2 + ∑ u ∈ Finset.Icc i j, (b u - 2) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have h1 : ∀ u ∈ Finset.Icc i j, (if u = j + 1 then b u else
        if u + 1 = j + 1 ∨ j + 1 + 1 = u then (-1 : ℤ) else 0) = if u = j then -1 else 0 := by
      intro u hu
      have := (Finset.mem_Icc.mp hu).2
      split_ifs <;> first | rfl | omega
    have h2 : ∀ v ∈ Finset.Icc i j, (if j + 1 = v then b (j + 1) else
        if j + 1 + 1 = v ∨ v + 1 = j + 1 then (-1 : ℤ) else 0) = if v = j then -1 else 0 := by
      intro v hv
      have := (Finset.mem_Icc.mp hv).2
      split_ifs <;> first | rfl | omega
    have hj : j ∈ Finset.Icc i j := Finset.mem_Icc.mpr ⟨h, le_rfl⟩
    simp only [Finset.sum_Icc_succ_top (Nat.le_succ_of_le h), Finset.sum_add_distrib]
    rw [ih, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_ite_eq' _ j, if_pos hj,
      if_pos trivial]
    ring

/-- Value. The norm of the class of an interval of a linear lattice. -/
theorem norm_interval {r : ℕ} (a : Fin r → ℤ) {i j : Fin r} (hij : i ≤ j) :
    vertexSum (Finset.Icc i j) ⬝ᵥ Lisca.linearLattice a *ᵥ vertexSum (Finset.Icc i j) =
      2 + ∑ v ∈ Finset.Icc i j, (a v - 2) := by
  have key := sum_chain (fun v => if h : v < r then a ⟨v, h⟩ else 0) (i := i) (j := j) hij
  rw [← Fin.map_valEmbedding_Icc] at key
  simp only [Finset.sum_map, Fin.valEmbedding_apply, Fin.is_lt, dif_pos, Fin.eta] at key
  rw [← key]
  simp only [dotProduct, mulVec, vertexSum_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_mem, Finset.univ_inter, linearLattice_apply, Fin.ext_iff]

/-- Property. The norm of the class of an interval of a sum of linear lattices is two more than the
sum of the weights less two: the class of a single generator has its weight as norm. -/
theorem norm_vertexSum {a : (k : Fin m) → Fin (n k) → ℤ} (k : Fin m) {i j : Fin (n k)}
    (hij : i ≤ j) :
    vertexSum ((Finset.Icc i j).map (Function.Embedding.sigmaMk k)) ⬝ᵥ linearLatticeSum a *ᵥ
        vertexSum ((Finset.Icc i j).map (Function.Embedding.sigmaMk k)) =
      2 + ∑ v ∈ Finset.Icc i j, (a k v - 2) := by
  rw [norm_eq_sum, Finset.sum_eq_single k, ← norm_interval _ hij]
  · congr 1
    · funext i
      simp [vertexSum_apply]
    · congr 1
      funext i
      simp [vertexSum_apply]
  · intro l _ hl
    have h : (fun p => vertexSum ((Finset.Icc i j).map (Function.Embedding.sigmaMk k))
        (⟨l, p⟩ : Σ k, Fin (n k))) = 0 := by
      funext p
      rw [vertexSum_apply, if_neg]
      · rfl
      · rw [Finset.mem_map]
        rintro ⟨q, -, h⟩
        exact hl (congrArg Sigma.fst h).symm
    rw [h, zero_dotProduct]
  · exact fun h => absurd (Finset.mem_univ k) h

/-- Value. In a sum of two linear lattices with three generators each, two neighbours are an
interval.  A set with a gap, a set that meets both summands and the empty set are not. -/
theorem isLinearInterval_examples :
    IsLinearInterval (n := fun _ : Fin 2 => 3) {⟨0, 0⟩, ⟨0, 1⟩} ∧
      ¬ IsLinearInterval (n := fun _ : Fin 2 => 3) {⟨0, 0⟩, ⟨0, 2⟩} ∧
      ¬ IsLinearInterval (n := fun _ : Fin 2 => 3) {⟨0, 2⟩, ⟨1, 0⟩} ∧
      ¬ IsLinearInterval (n := fun _ : Fin 2 => 3) ∅ := by
  decide

/-- Value. In the sum of the linear lattices with the weights `2, 3` and `5, 2` the class of the
first two generators has norm `3`, and its product with the first generator of the second summand is
zero. -/
theorem linearLatticeSum_example :
    let a : Fin 2 → Fin 2 → ℤ := ![![2, 3], ![5, 2]]
    let T : Finset (Σ _ : Fin 2, Fin 2) := {⟨0, 0⟩, ⟨0, 1⟩}
    vertexSum T ⬝ᵥ linearLatticeSum a *ᵥ vertexSum T = 3 ∧
      vertexSum T ⬝ᵥ linearLatticeSum a *ᵥ vertexSum {⟨1, 0⟩} = 0 := by
  intro a T
  have h : linearLatticeSum a = Matrix.of fun x y => if x.1 = y.1 then
      (if x.2 = y.2 then a x.1 x.2 else if (x.2 : ℕ) + 1 = y.2 ∨ (y.2 : ℕ) + 1 = x.2 then -1 else 0)
      else 0 := by
    ext ⟨k, i⟩ ⟨l, j⟩
    rcases eq_or_ne k l with rfl | hkl
    · rw [linearLatticeSum_same, linearLattice_apply, Matrix.of_apply, if_pos rfl]
    · rw [linearLatticeSum_ne a hkl, Matrix.of_apply, if_neg hkl]
  have hv : ∀ S : Finset (Σ _ : Fin 2, Fin 2), vertexSum S = fun i => if i ∈ S then 1 else 0 :=
    fun S => funext fun i => vertexSum_apply S i
  rw [h, hv, hv]
  decide

end Published3.LinearLatticeSumSanity
