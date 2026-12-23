/-
Tests for the grading of the nil affine Hecke algebra.
-/
import Canon.RingTheory.NilAffineHecke.Grading
import Canon.Lemmas.NilAffineHecke.Grading
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Tests for `NilAffineHeckeRing.grading`

* Degrees of the generators: `X_i` is homogeneous of degree `2` and of no other degree
  (`X_mem_test`), `T_j` of degree `-2` and of no other degree (`T_mem_test`), the unit of degree
  `0` only (`one_mem_test`).
* The components form a grading of the ring: degrees add under multiplication
  (`mul_mem_test`), components of distinct degrees meet in zero (`inf_eq_bot_test`), the algebra
  is the direct sum of the components (`isInternal_test`); together, a graded ring in Mathlib's
  sense (`nonempty_gradedRing`).
* The grading is the only one with these degrees of the generators (`eq_grading_test`).
* Homogeneous elements: both terms of the relation `T_j X_{j+1} - X_j T_j = 1` have degree `0`;
  a polynomial has degree `2k` exactly when it is homogeneous of degree `k` in the usual sense
  (`ofPoly_mem_iff_isHomogeneous`); `T_w` has degree `-2 ℓ(w)`; the sum `∑_w P_w T_w` has degree
  `d` exactly when each `P_w` is homogeneous of degree `d + 2 ℓ(w)` (`polyPermSum_mem_test`).
* Elements that are not homogeneous, and vanishing: `X_i + 1` lies in no component; the
  components of odd degree vanish (`odd_test`), as do those of degree below `-2 ℓ(w₀)`, a bound
  attained by `T_{w₀}`; the component of degree `-2` is not zero when there is a `T_j`.
* The polynomial representation is graded (`polynomialRep_graded_test`).
* The form `t` of the source: its values `t(P T_w)` (`frobeniusForm_test`), which are symmetric
  polynomials; it is linear over the symmetric polynomials, and homogeneous of degree `0`
  (`frobeniusForm_homogeneous_test`); in `⁰H₂` it sends `X₁ T₀` to `1` and `T₀` to `0`.
-/

namespace NilAffineHeckeRing.GradingSanity

open MvPolynomial Garside.Perm

variable {n : ℕ}

/-! ### Degrees of the generators -/

/-- The generator `X_i` is homogeneous of degree `2`, and of no other degree. -/
theorem X_mem_test : ∀ (n : ℕ) (i : Fin (n + 1)) (d : ℤ), X i ∈ grading n d ↔ d = 2 :=
  fun _ i d => X_mem_grading_iff i d

/-- The generator `T_j` is homogeneous of degree `-2`, and of no other degree. -/
theorem T_mem_test : ∀ (n : ℕ) (j : Fin n) (d : ℤ), T j ∈ grading n d ↔ d = -2 :=
  fun _ j d => T_mem_grading_iff j d

/-- The unit is homogeneous of degree `0`, and of no other degree. -/
theorem one_mem_test : ∀ (n : ℕ) (d : ℤ), (1 : NilAffineHeckeRing n) ∈ grading n d ↔ d = 0 :=
  fun _ d => one_mem_grading_iff d

/-! ### The components form a grading of the ring -/

/-- Degrees add under multiplication. -/
theorem mul_mem_test {d e : ℤ} {a b : NilAffineHeckeRing n} (ha : a ∈ grading n d)
    (hb : b ∈ grading n e) : a * b ∈ grading n (d + e) :=
  mul_mem_grading ha hb

/-- Components of distinct degrees have only zero in common. -/
theorem inf_eq_bot_test : ∀ (n : ℕ) (d e : ℤ), d ≠ e → grading n d ⊓ grading n e = ⊥ :=
  fun n d e hde => (AddSubgroup.eq_bot_iff_forall _).2 fun h hh => by
    by_contra h0
    exact hde (eq_of_mem_grading_of_mem_grading h0 hh.1 hh.2)

/-- The nil affine Hecke algebra is the direct sum of its homogeneous components. -/
theorem isInternal_test : ∀ n : ℕ, DirectSum.IsInternal (grading n) :=
  fun _ => isInternal_grading

/-- The components make the nil affine Hecke algebra a graded ring in Mathlib's sense. -/
theorem nonempty_gradedRing : Nonempty (GradedRing (grading n)) :=
  ⟨{ gradedMonoid_grading with toDecomposition := isInternal_grading.chooseDecomposition }⟩

/-- The grading is determined by the degrees of the generators: a grading of the ring by the
integers in which every `X_i` has degree `2` and every `T_j` has degree `-2` is `grading n`. -/
theorem eq_grading_test (A : ℤ → AddSubgroup (NilAffineHeckeRing n)) [GradedRing A]
    (hX : ∀ i, X i ∈ A 2) (hT : ∀ j, T j ∈ A (-2)) : A = grading n :=
  eq_grading_of_isInternal (DirectSum.Decomposition.isInternal A) hX hT

/-! ### Homogeneous elements -/

/-- The product `T_j X_i` has degree `0`. -/
theorem T_mul_X_mem (j : Fin n) (i : Fin (n + 1)) : T j * X i ∈ grading n 0 := by
  simpa using mul_mem_grading (T_mem_grading j) (X_mem_grading i)

/-- The product `X_i T_j` has degree `0`. -/
theorem X_mul_T_mem (i : Fin (n + 1)) (j : Fin n) : X i * T j ∈ grading n 0 := by
  simpa using mul_mem_grading (X_mem_grading i) (T_mem_grading j)

/-- The `k`-th power of `X_i` has degree `2k`. -/
theorem X_pow_mem (i : Fin (n + 1)) (k : ℕ) : X i ^ k ∈ grading n (2 * k) :=
  X_pow_mem_grading i k

/-- Giving every variable the degree `2` doubles the usual degree of a homogeneous polynomial. -/
theorem isWeightedHomogeneous_two_iff (p : MvPolynomial (Fin (n + 1)) ℤ) (k : ℕ) :
    IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) p (2 * k) ↔ p.IsHomogeneous k := by
  have h : ∀ m : Fin (n + 1) →₀ ℕ, Finsupp.weight (fun _ : Fin (n + 1) => (2 : ℤ)) m =
      2 * ((Finsupp.weight (1 : Fin (n + 1) → ℕ) m : ℕ) : ℤ) := by
    intro m
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_comm]
  refine forall_congr' fun m => forall_congr' fun _ => ?_
  rw [h]
  constructor <;> intro h1 <;> omega

/-- A polynomial has degree `2k` in the nil affine Hecke algebra exactly when it is homogeneous
of degree `k` in the usual sense. -/
theorem ofPoly_mem_iff_isHomogeneous (p : MvPolynomial (Fin (n + 1)) ℤ) (k : ℕ) :
    ofPoly p ∈ grading n (2 * k) ↔ p.IsHomogeneous k := by
  rw [ofPoly_mem_grading_iff, isWeightedHomogeneous_two_iff]

/-- The element `T_w` has degree `-2 ℓ(w)`. -/
theorem permElement_mem (w : Equiv.Perm (Fin (n + 1))) :
    permElement w ∈ grading n (-(2 * (invCount w : ℤ))) :=
  permElement_mem_grading w

/-- The sum `∑_w P_w T_w` has degree `d` exactly when every `P_w` is homogeneous of degree
`d + 2 ℓ(w)`, the variables having degree `2`. -/
theorem polyPermSum_mem_test (b : Equiv.Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) ℤ)
    (d : ℤ) : (∑ w, ofPoly (b w) * permElement w) ∈ grading n d ↔
      ∀ w, IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) (b w)
        (d + 2 * (invCount w : ℤ)) :=
  polyPermSum_mem_grading_iff

/-! ### Elements that are not homogeneous, and vanishing components -/

/-- The element `X_i + 1` is not homogeneous: it lies in no component. -/
theorem X_add_one_not_mem (i : Fin (n + 1)) (d : ℤ) : X i + 1 ∉ grading n d := by
  intro h
  have h2 := gradingProj_of_mem (d := 2) h
  have h0 := gradingProj_of_mem (d := 0) h
  rw [map_add, gradingProj_of_mem (X_mem_grading i), gradingProj_of_mem one_mem_grading,
    if_pos rfl, if_neg (by norm_num), add_zero] at h2
  rw [map_add, gradingProj_of_mem (X_mem_grading i), gradingProj_of_mem one_mem_grading,
    if_pos rfl, if_neg (by norm_num), zero_add] at h0
  by_cases hd : (2 : ℤ) = d
  · rw [if_neg (by omega)] at h0
    exact one_ne_zero' h0
  · rw [if_neg hd] at h2
    exact X_ne_zero i h2

/-- The components of odd degree vanish. -/
theorem odd_test : ∀ (n : ℕ) (d : ℤ), Odd d → grading n d = ⊥ :=
  fun _ _ hd => grading_eq_bot_of_odd hd

/-- The components of degree less than `-2 ℓ(w₀)` vanish, `w₀` being the longest permutation. -/
theorem eq_bot_of_lt_test {d : ℤ}
    (hd : d < -(2 * (invCount (Fin.revPerm : Equiv.Perm (Fin (n + 1))) : ℤ))) :
    grading n d = ⊥ :=
  grading_eq_bot_of_lt hd

/-- The bound `-2 ℓ(w₀)` is attained: the component of that degree contains `T_{w₀} ≠ 0`. -/
theorem grading_neg_ne_bot :
    grading n (-(2 * (invCount (Fin.revPerm : Equiv.Perm (Fin (n + 1))) : ℤ))) ≠ ⊥ := fun h =>
  permElement_ne_zero Fin.revPerm
    ((AddSubgroup.eq_bot_iff_forall _).1 h _ (permElement_mem_grading Fin.revPerm))

/-- The component of degree `-2` is not zero as soon as there is a generator `T_j`. -/
theorem grading_neg_two_ne_bot (j : Fin n) : grading n (-2) ≠ ⊥ := fun h =>
  T_ne_zero j ((AddSubgroup.eq_bot_iff_forall _).1 h _ (T_mem_grading j))

/-! ### The polynomial representation is graded -/

/-- An element of degree `d` sends a homogeneous polynomial of degree `e`, the variables having
degree `2`, to a homogeneous polynomial of degree `e + d`. -/
theorem polynomialRep_graded_test {h : NilAffineHeckeRing n} {d e : ℤ}
    {p : MvPolynomial (Fin (n + 1)) ℤ} (hh : h ∈ grading n d)
    (hp : IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) p e) :
    IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) (polynomialRep n h p) (e + d) :=
  polynomialRep_isWeightedHomogeneous hh hp

/-! ### The form `t` -/

/-- The form `t` of the source: for a reduced word `j₁ ⋯ j_r` of the longest permutation `w₀`,
`t(P T_w) = ∂_{j₁} ⋯ ∂_{j_r}(P)` if `w = w₀`, and `t(P T_w) = 0` otherwise. -/
theorem frobeniusForm_test {u : List (Fin n)} (hu : Garside.Perm.IsReduced u)
    (hw : wordPerm u = Fin.revPerm) (p : MvPolynomial (Fin (n + 1)) ℤ)
    (w : Equiv.Perm (Fin (n + 1))) :
    frobeniusForm n (ofPoly p * permElement w) =
      if w = Fin.revPerm then (u.map demazure).prod p else 0 := by
  rw [frobeniusForm_ofPoly_mul_permElement, ← hw, polynomialRep_permElement_wordPerm hu]
  rfl

/-- The longest permutation `w₀` is the one reversing the order: no permutation has more
inversions. -/
theorem invCount_le_test (w : Equiv.Perm (Fin (n + 1))) :
    invCount w ≤ invCount (Fin.revPerm : Equiv.Perm (Fin (n + 1))) :=
  invCount_le_invCount_revPerm w

/-- The values of the form `t` are symmetric polynomials. -/
theorem frobeniusForm_isSymmetric_test (h : NilAffineHeckeRing n) :
    (frobeniusForm n h).IsSymmetric :=
  frobeniusForm_isSymmetric h

/-- The form `t` is linear over the symmetric polynomials, which are central. -/
theorem frobeniusForm_linear_test {q : MvPolynomial (Fin (n + 1)) ℤ} (hq : q.IsSymmetric)
    (h : NilAffineHeckeRing n) :
    ofPoly q * h = h * ofPoly q ∧ frobeniusForm n (ofPoly q * h) = q * frobeniusForm n h :=
  ⟨ofPoly_mul_comm hq h, frobeniusForm_ofPoly_mul hq h⟩

/-- The form `t` is homogeneous of degree `0`: it sends an element of degree `d` to a
homogeneous polynomial of degree `d`, the variables having degree `2`. -/
theorem frobeniusForm_homogeneous_test {h : NilAffineHeckeRing n} {d : ℤ}
    (hh : h ∈ grading n d) :
    IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) (frobeniusForm n h) d :=
  frobeniusForm_isWeightedHomogeneous hh

/-- In `⁰H₂` the generator `T₀` is the element `T_{w₀}` of the longest permutation. -/
theorem permElement_revPerm_two : permElement (Fin.revPerm : Equiv.Perm (Fin 2)) = T 0 := by
  rw [← permElement_adjSwap]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- In `⁰H₂` the form `t` sends the element `X₁ T₀`, of degree `0`, to `1`. -/
theorem frobeniusForm_X_mul_T : frobeniusForm 1 (X 1 * T 0) = 1 := by
  rw [← permElement_revPerm_two, ← ofPoly_X, frobeniusForm_ofPoly_mul_permElement, if_pos rfl,
    permElement_revPerm_two, polynomialRep_T]
  exact Soergel.demazure_X_left Fin.castSucc_lt_succ.ne'

/-- In `⁰H₂` the form `t` kills the generator `T₀`, of degree `-2`. -/
theorem frobeniusForm_T : frobeniusForm 1 (T 0) = 0 := by
  have h := frobeniusForm_ofPoly_mul_permElement (n := 1) 1 Fin.revPerm
  rw [map_one, one_mul, if_pos rfl, permElement_revPerm_two, polynomialRep_T] at h
  rw [h]
  exact Soergel.demazure_one Fin.castSucc_lt_succ.ne'

end NilAffineHeckeRing.GradingSanity
