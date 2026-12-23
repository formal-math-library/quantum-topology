/-
Values and properties of bracket monomials.
-/
import Canon.Published2.MatchingBracket

/-!
# Tests of the bracket monomials
-/

namespace Published2.MatchingBracket.Sanity

open Spider

variable {R : Type*} [CommRing R] {ι : Type*}

private theorem det_pair (v : Matrix ι (Fin 2) R) (i j : ι) :
    (v.submatrix ![i, j] id).det = v i 0 * v j 1 - v i 1 * v j 0 :=
  Matrix.det_fin_two _

/-- The bracket of two vectors of the plane. -/
theorem monomial_pair (v : Matrix ι (Fin 2) R) (i j : ι) :
    monomial v [![i, j]] = v i 0 * v j 1 - v i 1 * v j 0 := by
  simp [monomial, Matrix.det_fin_two]

/-- A product of two brackets of three vectors of space. -/
theorem monomial_triple :
    monomial !![1, 2, 3; 0, 1, 4; 5, 6, 0; (1 : ℤ), 1, 1] [![0, 1, 2], ![0, 1, 3]] = 2 := by
  simp [monomial, Matrix.det_fin_three]

/-- The bracket monomial of two tableaux on top of each other is the product, and the one of the
empty tableau is `1`. -/
theorem monomial_append {d : ℕ} (v : Matrix ι (Fin d) R) (S T : List (Fin d → ι)) :
    monomial v (S ++ T) = monomial v S * monomial v T ∧ monomial v [] = 1 := by
  simp [monomial]

/-- Bracket monomials are invariants of `SL(d)`: a matrix `A` multiplies them by the power of its
determinant whose exponent is the number of rows. -/
theorem monomial_mul {d : ℕ} (v : Matrix ι (Fin d) R) (A : Matrix (Fin d) (Fin d) R)
    (T : List (Fin d → ι)) : monomial (v * A) T = A.det ^ T.length * monomial v T := by
  induction T with
  | nil => simp [monomial]
  | cons i T ih =>
    have h : ((v * A).submatrix i id).det = (v.submatrix i id).det * A.det := by
      rw [← Matrix.det_mul]; rfl
    simp only [monomial, List.map_cons, List.prod_cons, List.length_cons] at ih ⊢
    rw [ih, h]
    ring

/-- The bracket monomial of a crossingless matching is the one of the tableau of its arcs. -/
theorem ofMatching_eq_monomial {n : ℕ} (v : Matrix (Fin n) (Fin 2) R) (m : CrossinglessMatching n) :
    ofMatching v m = monomial v
      (((List.finRange n).filter fun i => i < m.partner i).map fun i => ![i, m.partner i]) := by
  rw [ofMatching, monomial, List.map_map, Finset.prod_eq_multiset_prod]
  rfl

/-- The matching of two vectors gives their determinant. -/
theorem ofMatching_pair :
    ofMatching !![1, 2; (3 : ℤ), 4] (CrossinglessMatching.rainbow 1) = -2 := by
  rw [ofMatching_eq_monomial]
  exact (monomial_pair _ 0 1).trans (by simp)

/-- Joining two matchings side by side multiplies their bracket monomials. -/
theorem ofMatching_join {a b : ℕ} (v : Matrix (Fin (a + b)) (Fin 2) R)
    (m : CrossinglessMatching a) (m' : CrossinglessMatching b) :
    ofMatching v (m.join m') = ofMatching (v.submatrix (Fin.castAdd b) id) m *
      ofMatching (v.submatrix (Fin.natAdd a) id) m' := by
  simp only [ofMatching, Finset.prod_filter, Fin.prod_univ_add, CrossinglessMatching.join,
    Fin.addCases_left, Fin.addCases_right, Matrix.det_fin_two, Matrix.submatrix_apply, Fin.lt_def,
    Fin.val_castAdd, Fin.val_natAdd, add_lt_add_iff_left, id, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-- The brackets of two crossing chords are the sum of the bracket monomials of the two crossingless
matchings of their ends, two chords side by side and two nested ones. -/
theorem crossing (v : Matrix (Fin 4) (Fin 2) R) :
    monomial v [![0, 2], ![1, 3]] =
      ofMatching v ((CrossinglessMatching.rainbow 1).join (CrossinglessMatching.rainbow 1)) +
        ofMatching v (CrossinglessMatching.rainbow 2) := by
  have h : ofMatching v (CrossinglessMatching.rainbow 2) = monomial v [![0, 3], ![1, 2]] := by
    rw [ofMatching_eq_monomial]; rfl
  have h' : ofMatching v ((CrossinglessMatching.rainbow 1).join (CrossinglessMatching.rainbow 1)) =
      monomial v [![0, 1], ![2, 3]] := by
    rw [ofMatching_eq_monomial]; rfl
  rw [h, h']
  simp only [monomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Matrix.det_fin_two, Matrix.submatrix_apply, id, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Rotating a matching of at least one vector permutes the vectors cyclically and changes the
sign. -/
theorem ofMatching_rotate {k : ℕ} (v : Matrix (Fin (k + 1)) (Fin 2) R)
    (m : CrossinglessMatching (k + 1)) :
    ofMatching v m.rotate = -ofMatching (v.submatrix (finRotate (k + 1)) id) m := by
  let r := finRotate (k + 1)
  have h1 : ofMatching v m.rotate = ∏ a with r a < r (m.partner a),
      ((v.submatrix r id).submatrix ![a, m.partner a] id).det := by
    rw [ofMatching, Finset.prod_filter, Finset.prod_filter]
    refine (Fintype.prod_equiv r _ _ fun a => ?_).symm
    simp only [r, det_pair, CrossinglessMatching.rotate, Function.comp_apply,
      Equiv.symm_apply_apply, Matrix.submatrix_apply, id]
  have hr (a : Fin (k + 1)) : (r a : ℕ) = if a = Fin.last k then 0 else (a : ℕ) + 1 :=
    coe_finRotate a
  have h2 : (Finset.univ.filter fun a => r a < r (m.partner a)).erase (Fin.last k) =
      (Finset.univ.filter fun a => a < m.partner a).erase (m.partner (Fin.last k)) := by
    ext a
    have h3 : m.partner a = Fin.last k ↔ a = m.partner (Fin.last k) := m.involutive.eq_iff
    have h4 := (m.partner a).is_le
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, hr,
      Fin.ext_iff, Fin.val_last] at h3 ⊢
    grind
  have h5 : Fin.last k ∈ Finset.univ.filter fun a => r a < r (m.partner a) := by
    rw [Finset.mem_filter, Fin.lt_def, hr, hr, if_pos rfl, if_neg (m.ne_self _)]
    exact ⟨Finset.mem_univ _, Nat.succ_pos _⟩
  have h6 : m.partner (Fin.last k) ∈ Finset.univ.filter fun a => a < m.partner a := by
    simpa [m.involutive _] using lt_of_le_of_ne (Fin.le_last _) (m.ne_self (Fin.last k))
  rw [h1, ofMatching, ← Finset.mul_prod_erase _ _ h5, h2, ← Finset.mul_prod_erase _ _ h6,
    m.involutive, ← neg_mul]
  simp only [r, det_pair]
  ring

/-- Different crossingless matchings have different bracket monomials. -/
theorem ofMatching_injective (n : ℕ) :
    Function.Injective fun (m : CrossinglessMatching n) (v : Matrix (Fin n) (Fin 2) ℤ) =>
      ofMatching v m := by
  intro m m' h
  refine CrossinglessMatching.ext (funext fun i => ?_)
  by_contra hi
  let t : Fin n → ℤ := fun k => if k = m.partner i then (i : ℕ) else (k : ℕ)
  have ht (a b : Fin n) :
      ((Matrix.of fun k => ![1, t k]).submatrix ![a, b] id).det = t b - t a := by
    rw [det_pair]
    simp
  have hv := congrFun h (Matrix.of fun k => ![1, t k])
  simp only [ofMatching, ht] at hv
  have hne (a b : Fin n) (hab : t b - t a = 0) (h1 : a ≠ b) :
      a = i ∧ b = m.partner i ∨ b = i ∧ a = m.partner i := by
    have := m.ne_self i
    simp only [t] at hab
    split_ifs at hab <;> grind
  have h0 : ∏ a with a < m.partner a, (t (m.partner a) - t a) = 0 := by
    rcases lt_or_gt_of_ne (m.ne_self i) with hl | hl
    · refine Finset.prod_eq_zero (i := m.partner i) (by simpa [m.involutive i] using hl) ?_
      simp [t, m.involutive i]
    · refine Finset.prod_eq_zero (i := i) (by simpa using hl) ?_
      simp [t]
  rw [h0, eq_comm, Finset.prod_eq_zero_iff] at hv
  obtain ⟨a, -, ha⟩ := hv
  rcases hne _ _ ha (m'.ne_self a).symm with ⟨rfl, h1⟩ | ⟨h1, h2⟩
  · exact hi h1.symm
  · exact hi (by rw [← h2, ← h1, m'.involutive a])

end Published2.MatchingBracket.Sanity
