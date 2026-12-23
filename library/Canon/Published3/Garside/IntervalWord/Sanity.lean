import Canon.GarsideBaxter.IntervalComplex
import Canon.Lemmas.Links3.Garside.PermThree
import Canon.Published3.Garside.IntervalWord

/-!
# Tests of the words of the interval complex

* For the reflection length of a Coxeter group the interval words are the simplices of the interval
  complex.
* The rotation of a factorisation of `w` has the product `w`, and after as many rotations as there
  are factors each factor is conjugated by `w`.
* In a group the faces of a simplex of the bar construction arise by leaving out one vertex.
* Examples in the symmetric group of three letters.
-/

namespace Published3.IntervalWordSanity

open Equiv PermThree

/-- For the reflection length these are the simplices of the interval complex of a Coxeter group. -/
theorem isIntervalWord_ofFn {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (w : W) {d : ℕ} (x : Fin d → W) :
    IsIntervalWord (GarsideBaxter.reflectionLength cs) w (List.ofFn x) ↔
      GarsideBaxter.IsIntervalSimplex cs w x := by
  have h : ((List.ofFn x).map (GarsideBaxter.reflectionLength cs)).sum =
      ∑ i, GarsideBaxter.reflectionLength cs (x i) := by
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun i => ⟨h1 _ (List.mem_ofFn.2 ⟨i, rfl⟩), h2 _ (List.mem_ofFn.2 ⟨i, rfl⟩)⟩, h3,
      h4.trans h⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun y hy => ?_, fun y hy => ?_, h2, h3.trans h.symm⟩ <;>
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    exacts [(h1 i).1, (h1 i).2]

/-- The conditions of an interval word, listed. -/
theorem isIntervalWord_iff {G R : Type*} [Group G] [AddMonoid R] {l : G → R} {w : G}
    {L : List G} : IsIntervalWord l w L ↔ (∀ x ∈ L, x ≠ 1) ∧ (∀ x ∈ L, PrefixLE l x w) ∧
      PrefixLE l L.prod w ∧ IsLengthAdditive l L :=
  ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- For the least number of transpositions, the interval words with one letter of the three-cycle
`w = (0 1) (1 2)` are the permutations other than `1` and `w⁻¹`. -/
theorem isIntervalWord_singleton (x : Perm (Fin 3)) :
    IsIntervalWord transpositions (swap 0 1 * swap 1 2) [x] ↔
      x ≠ 1 ∧ x ≠ (swap 0 1 * swap 1 2)⁻¹ := by
  simp only [isIntervalWord_iff, IsLengthAdditive, PrefixLE, List.forall_mem_singleton,
    List.prod_singleton, List.map_cons, List.map_nil, List.sum_singleton, and_true, and_self]
  revert x
  decide

/-- The interval words with two letters are the factorisations of `w` into two transpositions. -/
theorem isIntervalWord_pair (x y : Perm (Fin 3)) :
    IsIntervalWord transpositions (swap 0 1 * swap 1 2) [x, y] ↔
      x.sign = -1 ∧ x * y = swap 0 1 * swap 1 2 := by
  simp only [isIntervalWord_iff, IsLengthAdditive, PrefixLE, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true, List.prod_cons, List.prod_nil, mul_one,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  revert x y
  decide

/-- The number of inversions gives an interval which is not balanced: the last letter of the reduced
word of a three-cycle is not below it, so that this word is not a simplex. -/
theorem not_isIntervalWord_inversions :
    ¬ IsIntervalWord inversions (swap 0 1 * swap 1 2) [swap 0 1, swap 1 2] := by
  intro h
  have h1 := h.prefixLE (swap 1 2) (by simp)
  revert h1
  unfold PrefixLE
  decide

section Rotation

variable {G : Type*} [Group G] (w : G)

/-- The rotation of a factorisation of `w` is one of `w`. -/
theorem prod_rotateFactorization {L : List G} (hL : L.prod = w) :
    (rotateFactorization w L).prod = w := by
  cases L with
  | nil => exact hL
  | cons x L =>
    rw [List.prod_cons] at hL
    subst hL
    simp [rotateFactorization, mul_assoc]

/-- After as many rotations as there are factors, every factor is conjugated by `w`. -/
theorem iterate_rotateFactorization (L L' : List G) :
    (rotateFactorization w)^[L.length] (L ++ L') = L' ++ L.map fun x => w⁻¹ * x * w := by
  induction L generalizing L' with
  | nil => simp
  | cons x L ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    simp [rotateFactorization, ih]

/-- The rotations of the factorisation of a three-cycle into two transpositions. -/
theorem rotateFactorization_swap :
    rotateFactorization (swap 0 1 * swap 1 2 : Perm (Fin 3)) [swap 0 1, swap 1 2] =
      [swap 1 2, swap 0 2] := by
  decide

end Rotation

section Faces

open scoped RightActions

section Action

variable {X M : Type*} [Monoid M] [MulAction Mᵐᵒᵖ X]

/-- The vertices `x, x m₁, x m₁ m₂, …` of a simplex `(x, [m₁, m₂, …])` of the bar construction. -/
def vertices : X → List M → List X
  | x, [] => [x]
  | x, m :: L => x :: vertices (x <• m) L

theorem vertices_inner (x : X) (L L' : List M) (m n : M) :
    vertices x (L ++ m * n :: L') = (vertices x (L ++ m :: n :: L')).eraseIdx (L.length + 1) := by
  induction L generalizing x with
  | nil =>
    rw [List.nil_append, vertices, MulOpposite.op_mul, mul_smul]
    rfl
  | cons a L ih => exact congrArg (x :: ·) (ih (x <• a))

theorem vertices_last (x : X) (L : List M) (m : M) :
    vertices x L = (vertices x (L ++ [m])).eraseIdx (L.length + 1) := by
  induction L generalizing x with
  | nil => rfl
  | cons a L ih => exact congrArg (x :: ·) (ih (x <• a))

theorem length_vertices (x : X) (L : List M) : (vertices x L).length = L.length + 1 := by
  induction L generalizing x with
  | nil => rfl
  | cons a L ih => exact congrArg (· + 1) (ih (x <• a))

/-- A face leaves out one vertex. -/
theorem exists_eraseIdx {σ τ : X × List M} (h : IsBarFace σ τ) :
    ∃ i < (vertices σ.1 σ.2).length, vertices τ.1 τ.2 = (vertices σ.1 σ.2).eraseIdx i := by
  simp only [length_vertices]
  cases h with
  | first x m L => exact ⟨0, Nat.succ_pos _, rfl⟩
  | inner x L L' m n => exact ⟨L.length + 1, by simp, vertices_inner x L L' m n⟩
  | last x L m => exact ⟨L.length + 1, by simp, vertices_last x L m⟩

end Action

section Group

variable {G : Type*} [Group G]

theorem vertices_ne_nil (x : G) (L : List G) : vertices x L ≠ [] := by
  cases L <;> simp [vertices]

/-- In a group a simplex is determined by its vertices. -/
theorem vertices_injective {x y : G} {L K : List G} (h : vertices x L = vertices y K) :
    x = y ∧ L = K := by
  induction L generalizing x y K with
  | nil =>
    cases K with
    | nil => exact ⟨(List.cons.inj h).1, rfl⟩
    | cons k K => exact absurd (List.cons.inj h).2.symm (vertices_ne_nil _ _)
  | cons m L ih =>
    cases K with
    | nil => exact absurd (List.cons.inj h).2 (vertices_ne_nil _ _)
    | cons k K =>
      obtain ⟨rfl, h2⟩ := List.cons.inj h
      obtain ⟨h3, rfl⟩ := ih h2
      exact ⟨rfl, congrArg (· :: L) (mul_left_cancel (a := x) h3)⟩

/-- A face of the simplex without its first vertex is one of the simplex. -/
theorem isBarFace_cons {σ τ : G × List G} (h : IsBarFace σ τ) (x m k : G) (hm : σ.1 = x * m)
    (hk : τ.1 = x * k) : IsBarFace (x, m :: σ.2) (x, k :: τ.2) := by
  cases h with
  | first z n L =>
    obtain rfl : m * n = k := mul_left_cancel (a := x) (by
      rw [← mul_assoc, ← hm]
      exact hk)
    exact .inner x [] L m n
  | inner z L L' a b =>
    obtain rfl : m = k := mul_left_cancel (hm.symm.trans hk)
    exact .inner x (m :: L) L' a b
  | last z L a =>
    obtain rfl : m = k := mul_left_cancel (hm.symm.trans hk)
    exact .last x (m :: L) a

theorem isBarFace_of_eraseIdx {i : ℕ} {x y : G} {L K : List G} (hi : i < (vertices x L).length)
    (h : vertices y K = (vertices x L).eraseIdx i) : IsBarFace (x, L) (y, K) := by
  induction L generalizing x y K i with
  | nil =>
    obtain rfl : i = 0 := by simpa [vertices] using hi
    exact absurd h (vertices_ne_nil _ _)
  | cons m L ih =>
    cases i with
    | zero =>
      obtain ⟨rfl, rfl⟩ := vertices_injective h
      exact .first x m K
    | succ i =>
      have hi' : i < (vertices (x <• m) L).length := Nat.lt_of_succ_lt_succ hi
      cases K with
      | nil =>
        obtain ⟨rfl, h2⟩ := List.cons.inj h
        have h3 := congrArg List.length h2
        rw [List.length_eraseIdx_of_lt hi', length_vertices] at h3
        obtain rfl := List.length_eq_zero_iff.1 h3.symm
        exact .last y [] m
      | cons k K =>
        obtain ⟨rfl, h2⟩ := List.cons.inj h
        exact isBarFace_cons (ih hi' h2) y m k rfl rfl

/-- In a group acting on itself the faces of a simplex are the simplices with one vertex less. -/
theorem isBarFace_iff (σ τ : G × List G) :
    IsBarFace σ τ ↔ ∃ i < (vertices σ.1 σ.2).length,
      vertices τ.1 τ.2 = (vertices σ.1 σ.2).eraseIdx i :=
  ⟨exists_eraseIdx, fun ⟨_, hi, h⟩ => isBarFace_of_eraseIdx hi h⟩

/-- The two faces of an edge of the bar construction of the permutations of three letters. -/
theorem isBarFace_swap :
    IsBarFace ((1 : Perm (Fin 3)), [(swap 0 1 : Perm (Fin 3))]) (swap 0 1, []) ∧
      IsBarFace ((1 : Perm (Fin 3)), [(swap 0 1 : Perm (Fin 3))]) (1, []) :=
  ⟨.first 1 (swap 0 1) [], .last 1 [] (swap 0 1)⟩

end Group

end Faces

end Published3.IntervalWordSanity
