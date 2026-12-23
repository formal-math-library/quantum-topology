import Canon.AlgebraicTopology.MasseyProduct
import Canon.Lemmas.AlgebraicTopology.TorusCup
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Published3.Massey.DefiningSystem
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic

/-!
# Tests for defining systems of Massey products

* Massey products are formed from defining systems in the sense of this file.
* A family of cochains is a defining system exactly when its matrices are multiplicative on
  triangles (Dwyer).
* An integral 1-cocycle `x` gives defining systems of any size, with binomial coefficients of the
  values of `x` as entries.
* On the torus, the two winding cocycles next to the diagonal are a defining system up to distance
  one, and no choice of the other entry makes it one up to distance two.
-/

namespace Published3.Massey.DefiningSystemSanity

universe u v

open AlgebraicTopology Simplicial

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

/-! ### Massey products -/

/-- The Massey products of classes of degree one are the classes of the last sums of the defining
systems whose entries next to the diagonal represent the classes. -/
theorem isMasseyProduct_iff {n : ℕ} (u : Fin n → singularCohomologyB R X R 1)
    (m : singularCohomologyB R X R 2) :
    IsMasseyProduct u m ↔ ∃ a : ℕ → ℕ → singularCochain X R 1, IsDefiningSystem n (n - 1) a ∧
      (∀ i : Fin n, ∃ α : singularCocyclesB R X R 1,
        (α : singularCochain X R 1) = a i (i + 1) ∧ Submodule.Quotient.mk α = u i) ∧
      ∃ b : singularCocyclesB R X R 2, (b : singularCochain X R 2) = cupSum a 0 n ∧
        Submodule.Quotient.mk b = m := by
  constructor
  · rintro ⟨a, h1, h2, h3⟩
    refine ⟨a, fun i j hij hj hd => ?_, h1, h3⟩
    rcases Nat.lt_or_ge (i + 1) j with h | h
    · exact h2 i j h hj (by omega)
    · obtain rfl : j = i + 1 := by omega
      obtain ⟨α, hα, -⟩ := h1 ⟨i, by omega⟩
      have he : Finset.Ioo i (i + 1) = ∅ := by
        ext l
        simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
        omega
      rw [cupSum, he, Finset.sum_empty, ← hα]
      exact mem_singularCocycles.1 α.2
  · rintro ⟨a, h2, h1, h3⟩
    exact ⟨a, h1, fun i j hij hj h => h2 i j (by omega) hj (by omega), h3⟩

/-! ### Matrices -/

/-- The value of a sum of cup products on a triangle, through its sides `[v₀, v₁]` and
`[v₁, v₂]`. -/
theorem cupSum_apply (a : ℕ → ℕ → singularCochain X R 1) (i j : ℕ)
    (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    cupSum a i j τ = ∑ l ∈ Finset.Ioo i j, a i l ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) *
      a l j ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) := by
  rw [cupSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => TorusCup.cochainCup_one_one_apply _ _ _ _

/-- An entry above the diagonal of the product of the matrices of two sides of a triangle. -/
theorem pathMatrix_mul_apply (n : ℕ) (a : ℕ → ℕ → singularCochain X R 1) (i j : Fin (n + 1))
    (hij : i < j) (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    (pathMatrix n a ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) *
        pathMatrix n a ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ)) i j =
      cupSum a i j τ - a i j ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) -
        a i j ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) := by
  have hij' : (i : ℕ) < j := hij
  rw [cupSum_apply, Matrix.mul_apply]
  generalize (TopCat.toSSet.obj (TopCat.of X)).δ 2 τ = σ
  generalize (TopCat.toSSet.obj (TopCat.of X)).δ 0 τ = ρ
  have h1 := Fin.sum_univ_eq_sum_range (fun l : ℕ =>
    (if (i : ℕ) < l then -a i l σ else if (i : ℕ) = l then 1 else 0) *
      (if l < (j : ℕ) then -a l j ρ else if l = (j : ℕ) then 1 else 0)) (n + 1)
  have h2 : ∑ l, pathMatrix n a σ i l * pathMatrix n a ρ l j = ∑ l : Fin (n + 1),
      (if (i : ℕ) < l then -a i l σ else if (i : ℕ) = l then 1 else 0) *
        (if (l : ℕ) < (j : ℕ) then -a l j ρ else if (l : ℕ) = (j : ℕ) then 1 else 0) :=
    Finset.sum_congr rfl fun l _ => by
      simp only [pathMatrix, Matrix.of_apply, Fin.lt_def, Fin.ext_iff]
  rw [h2, h1, ← Finset.sum_subset (s₁ := insert (i : ℕ) (insert (j : ℕ) (Finset.Ioo (i : ℕ) j)))]
  · rw [Finset.sum_insert (by simp [hij'.ne]), Finset.sum_insert (by simp),
      if_neg (lt_irrefl _), if_pos rfl, if_pos hij', if_pos hij', if_neg (lt_irrefl _), if_pos rfl,
      Finset.sum_congr rfl (g := fun l => a i l σ * a l j ρ) fun l hl => ?_]
    · ring
    · rw [if_pos (Finset.mem_Ioo.1 hl).1, if_pos (Finset.mem_Ioo.1 hl).2, neg_mul_neg]
  · intro l hl
    have := j.isLt
    simp only [Finset.mem_insert, Finset.mem_Ioo, Finset.mem_range] at hl ⊢
    omega
  · intro l _ hl
    simp only [Finset.mem_insert, Finset.mem_Ioo, not_or, not_and_or, not_lt] at hl
    obtain ⟨h3, h4, h | h⟩ := hl
    · rw [if_neg (by omega), if_neg (by omega), zero_mul]
    · rw [if_neg (by omega : ¬ l < (j : ℕ)), if_neg (by omega : ¬ l = (j : ℕ)), mul_zero]

/-- The family `a` satisfies the equations up to the distance `d` exactly when the entries up to
that distance of the product of the matrices of the sides `[v₀, v₁]` and `[v₁, v₂]` of every
triangle are those of the matrix of the side `[v₀, v₂]`. -/
theorem isDefiningSystem_iff_pathMatrix (n d : ℕ) (a : ℕ → ℕ → singularCochain X R 1) :
    IsDefiningSystem n d a ↔ ∀ (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) (i j : Fin (n + 1)),
      i < j → (j : ℕ) - i ≤ d →
        (pathMatrix n a ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) *
          pathMatrix n a ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ)) i j =
        pathMatrix n a ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) i j := by
  have key (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) (i j : Fin (n + 1)) (hij : i < j) :
      (pathMatrix n a ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) *
          pathMatrix n a ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ)) i j =
        pathMatrix n a ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) i j ↔
      singularCoboundary R X R 1 (a i j) τ = cupSum a i j τ := by
    rw [pathMatrix_mul_apply n a i j hij, singularCoboundary_one_apply, pathMatrix,
      Matrix.of_apply, if_pos hij]
    constructor <;> intro h <;> linear_combination -h
  constructor
  · intro h τ i j hij hd
    exact (key τ i j hij).2 (congrFun (h i j hij (Nat.lt_succ_iff.1 j.isLt) hd) τ)
  · intro h i j hij hj hd
    funext τ
    exact (key τ ⟨i, by omega⟩ ⟨j, by omega⟩ hij).1 (h τ ⟨i, by omega⟩ ⟨j, by omega⟩ hij hd)

/-- The matrices of paths are upper triangular with ones on the diagonal. -/
theorem pathMatrix_unitriangular (n : ℕ) (a : ℕ → ℕ → singularCochain X R 1)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    (∀ i j, j < i → pathMatrix n a σ i j = 0) ∧ ∀ i, pathMatrix n a σ i i = 1 := by
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · rw [pathMatrix, Matrix.of_apply, if_neg h.not_gt, if_neg h.ne']
  · rw [pathMatrix, Matrix.of_apply, if_neg (lt_irrefl _), if_pos rfl]

/-- The matrix of a path for three rows and columns. -/
theorem pathMatrix_two (a : ℕ → ℕ → singularCochain X R 1)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    pathMatrix 2 a σ = !![1, -a 0 1 σ, -a 0 2 σ; 0, 1, -a 1 2 σ; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pathMatrix]

/-! ### Examples -/

/-- The sum for a pair at distance three has two terms. -/
theorem cupSum_three (a : ℕ → ℕ → singularCochain X R 1) :
    cupSum a 0 3 = cochainCup (LinearMap.mul R R) 1 1 (a 0 1) (a 1 3) +
      cochainCup (LinearMap.mul R R) 1 1 (a 0 2) (a 2 3) := by
  rw [cupSum, show Finset.Ioo 0 3 = {1, 2} from rfl, Finset.sum_pair (by norm_num)]

/-- For an integral 1-cocycle `x` the cochains `σ ↦ -choose (x σ) (j - i)` satisfy all equations, by
Vandermonde's identity. The cochains next to the diagonal are all `-x`. -/
theorem isDefiningSystem_choose (x : singularCocyclesB ℤ X ℤ 1) (n d : ℕ) :
    IsDefiningSystem n d fun i j σ => -Ring.choose (x.1 σ) (j - i) := by
  intro i j hij hj hd
  funext τ
  have hx := congrFun (mem_singularCocycles.1 x.2) τ
  rw [singularCoboundary_one_apply, Pi.zero_apply] at hx
  rw [singularCoboundary_one_apply, cupSum_apply]
  have hx' : x.1 ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) =
      x.1 ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) +
        x.1 ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) := by linarith
  beta_reduce
  rw [hx']
  generalize x.1 ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) = r
  generalize x.1 ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) = s
  obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by omega⟩
  have hV := Ring.add_choose_eq (m + 1) (Commute.all r s)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => Ring.choose r a * Ring.choose s b), Finset.sum_range_succ,
    Finset.sum_range_succ'] at hV
  have hI : ∑ l ∈ Finset.Ioo i (i + (m + 1)),
      -Ring.choose r (l - i) * -Ring.choose s (i + (m + 1) - l) =
        ∑ k ∈ Finset.range m, Ring.choose r (k + 1) * Ring.choose s (m + 1 - (k + 1)) := by
    rw [show Finset.Ioo i (i + (m + 1)) = Finset.Ico (i + 1) (i + 1 + m) by
      ext l
      simp only [Finset.mem_Ioo, Finset.mem_Ico]
      omega, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_mul_neg, show i + 1 + k - i = k + 1 by omega,
      show i + (m + 1) - (i + 1 + k) = m + 1 - (k + 1) by omega]
  rw [Nat.add_sub_cancel_left, hV, hI, Nat.sub_self, Nat.sub_zero, Ring.choose_zero_right,
    Ring.choose_zero_right]
  ring

open TorusCup in
/-- On the torus the two winding cocycles next to the diagonal satisfy the equations up to distance
one, whatever the third cochain is. No third cochain makes them satisfy the equations up to distance
two, because the product of the winding classes is not zero. -/
theorem torus_winding (a : ℕ → ℕ → singularCochain Torus ℤ 1) (h1 : a 0 1 = windCochainOne)
    (h2 : a 1 2 = windCochainTwo) : IsDefiningSystem 2 1 a ∧ ¬ IsDefiningSystem 2 2 a := by
  constructor
  · intro i j hij hj hd
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 2 := by omega
    · rw [h1, mem_singularCocycles.1 windCochainOne_mem, cupSum,
        show Finset.Ioo 0 1 = ∅ from rfl, Finset.sum_empty]
    · rw [h2, mem_singularCocycles.1 windCochainTwo_mem, cupSum,
        show Finset.Ioo 1 2 = ∅ from rfl, Finset.sum_empty]
  · intro h
    have h3 := h 0 2 two_pos le_rfl le_rfl
    rw [cupSum, show Finset.Ioo 0 2 = {1} from rfl, Finset.sum_singleton, h1, h2] at h3
    refine smul_cup_notMem_singularCoboundaries 1 one_ne_zero ?_
    rw [one_smul]
    exact mem_singularCoboundaries_succ.2 ⟨a 0 2, h3⟩

open TorusCup in
/-- The array with the first winding cocycle of the torus in the row `0` and the second one below
is a defining system up to distance one and not up to distance two. -/
theorem isDefiningSystem_torus :
    IsDefiningSystem 2 1 (fun i _ => if i = 0 then windCochainOne else windCochainTwo) ∧
      ¬ IsDefiningSystem 2 2 (fun i _ => if i = 0 then windCochainOne else windCochainTwo) :=
  torus_winding _ rfl rfl

open TorusCup in
/-- Only the pairs `i < j ≤ n` count: for `n = 1` the array is a defining system up to any
distance. -/
theorem isDefiningSystem_torus_one :
    IsDefiningSystem 1 2 (fun i _ => if i = 0 then windCochainOne else windCochainTwo) := by
  intro i j hij hj hd
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  exact isDefiningSystem_torus.1 0 1 hij one_le_two le_rfl

open TorusCup in
/-- The binomial coefficients of the first winding cocycle of the torus. -/
theorem isDefiningSystem_torus_choose :
    IsDefiningSystem 2 2 (fun i j σ => -Ring.choose (windCochainOne σ) (j - i)) :=
  isDefiningSystem_choose ⟨windCochainOne, windCochainOne_mem⟩ 2 2

open TorusCup in
/-- The value on the lower triangle of the unit square of the sum for the pair `(0, 2)`, which is
the product of the winding cocycles: the first one counts the side from `(0, 0)` to `(1, 0)`, the
second one that from `(1, 0)` to `(1, 1)`. -/
theorem cupSum_torus :
    cupSum (fun i _ => if i = 0 then windCochainOne else windCochainTwo) 0 2
      (SingularSimplex.tri cover (0, 0) (1, 0) (1, 1)) = 1 := by
  rw [cupSum, show Finset.Ioo 0 2 = {1} from rfl, Finset.sum_singleton]
  exact cup_lowerTriangle

open TorusCup in
/-- The matrix of the loop of the torus in the first direction, for the first winding cocycle. -/
theorem pathMatrix_torus :
    pathMatrix 1 (fun _ _ => windCochainOne) (SingularSimplex.seg cover (0, 0) (1, 0)) =
      !![1, -1; 0, 1] := by
  have h := windCochainOne_seg _ _ cover_zero cover_one_zero 1 (by simp)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pathMatrix, h]

/-- On a space with a point, the constant family with value `1` satisfies no equation. -/
theorem not_isDefiningSystem_one [Nontrivial R] [Nonempty X] {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    ¬ IsDefiningSystem n d (fun _ _ _ => 1 : ℕ → ℕ → singularCochain X R 1) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  have h1 := congrFun (h 0 1 one_pos hn hd) ((TopCat.toSSetObjEquiv (TopCat.of X) _).symm
    (ContinuousMap.const _ x))
  rw [singularCoboundary_one_apply, cupSum, show Finset.Ioo 0 1 = ∅ from rfl,
    Finset.sum_empty] at h1
  simp at h1

end Published3.Massey.DefiningSystemSanity
