import Canon.RepresentationTheory.QuantumGroup.LusztigAlgebra.Datum
import Canon.RepresentationTheory.QuantumGroup.LusztigAlgebra.Datum.Widening.Agreement
import Canon.Lemmas.LinearAlgebra.FinsuppGramForm
import Canon.QuantumGroup.CartanDatum
import Canon.KLR.Algebra
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Int.SuccPred

/-!
# Tests for Cartan data and for the Cartan form of a graph

* The Cartan form of a graph: its values on vertices, its symmetry, the graphs `A₂`, `A₁ × A₁` and
  the infinite path `A_∞`.
* Cartan data: the data `B₂` and `A₂` with their forms, Cartan matrices and integers `d_{ij}`;
  forms that are not Cartan data; the first properties of `i · j` and of `d_{ij}`.
* `equivCartanMatrix`: on a finite set, Cartan data are the library's symmetrisable generalised
  Cartan matrices with symmetrisers, `QuantumGroup.CartanDatum`.
-/

namespace CartanDatumSanity

open Finsupp

section Graph

variable {I : Type*} (G : SimpleGraph I)

/-- The matrix of the Cartan form in the basis of vertices is the Cartan matrix. -/
theorem cartanForm_single_single (i j : I) :
    G.cartanForm (single i 1) (single j 1) = G.cartanMatrix i j := by
  simp [SimpleGraph.cartanForm]

/-- Each vertex pairs with itself to `2`. -/
theorem cartanForm_single_self (i : I) : G.cartanForm (single i 1) (single i 1) = 2 := by
  simp [cartanForm_single_single, SimpleGraph.cartanMatrix]

/-- Two adjacent vertices pair to `-1`. -/
theorem cartanForm_single_of_adj {i j : I} (h : G.Adj i j) :
    G.cartanForm (single i 1) (single j 1) = -1 := by
  simp [cartanForm_single_single, SimpleGraph.cartanMatrix, h.ne, h]

/-- Two distinct vertices that are not adjacent pair to `0`. -/
theorem cartanForm_single_of_not_adj {i j : I} (hne : i ≠ j) (h : ¬ G.Adj i j) :
    G.cartanForm (single i 1) (single j 1) = 0 := by
  simp [cartanForm_single_single, SimpleGraph.cartanMatrix, hne, h]

/-- The Cartan matrix of a graph is symmetric. -/
theorem cartanMatrix_symm (i j : I) : G.cartanMatrix i j = G.cartanMatrix j i := by
  by_cases h : i = j
  · subst h; rfl
  · by_cases ha : G.Adj i j
    · simp [SimpleGraph.cartanMatrix, h, Ne.symm h, ha, ha.symm]
    · have hb : ¬ G.Adj j i := fun h' => ha h'.symm
      simp [SimpleGraph.cartanMatrix, h, Ne.symm h, ha, hb]

/-- The Cartan form is the form whose Gram matrix is the Cartan matrix. -/
theorem cartanForm_eq_finsuppBilinForm : G.cartanForm = G.cartanMatrix.finsuppBilinForm :=
  rfl

/-- The Cartan form of a graph is symmetric. -/
theorem cartanForm_comm (x y : I →₀ ℤ) : G.cartanForm x y = G.cartanForm y x :=
  (Matrix.finsuppBilinForm_isSymm (Matrix.IsSymm.ext fun i j => cartanMatrix_symm G j i)).eq x y

/-- No vertex pairs with itself to `4`: the form of `B₂` is not the Cartan form of a graph. -/
theorem cartanForm_single_self_ne_four (i : I) : G.cartanForm (single i 1) (single i 1) ≠ 4 := by
  rw [cartanForm_single_self]; decide

/-- `A₂`: the Cartan matrix of the graph with two vertices and one edge. -/
theorem cartanMatrix_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).cartanMatrix = !![2, -1; -1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SimpleGraph.cartanMatrix]

/-- `A₁ × A₁`: the Cartan matrix of the graph with two vertices and no edge. -/
theorem cartanMatrix_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).cartanMatrix = !![2, 0; 0, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SimpleGraph.cartanMatrix]

/-- In `A₂` the sum of the two vertices has square `2`, as each vertex has. -/
theorem cartanForm_top_fin_two_add :
    (⊤ : SimpleGraph (Fin 2)).cartanForm (single 0 1 + single 1 1) (single 0 1 + single 1 1) =
      2 := by
  simp only [map_add, LinearMap.add_apply, cartanForm_single_single, cartanMatrix_top_fin_two]
  decide

/-- `A_∞`: on the infinite path with vertex set `ℤ`, neighbours pair to `-1`. -/
theorem cartanForm_hasse_int_succ (n : ℤ) :
    (SimpleGraph.hasse ℤ).cartanForm (single n 1) (single (n + 1) 1) = -1 :=
  cartanForm_single_of_adj _ ((SimpleGraph.hasse_adj).2 (Or.inl (Order.covBy_add_one n)))

/-- On the infinite path, vertices two apart pair to `0`. -/
theorem cartanForm_hasse_int_add_two (n : ℤ) :
    (SimpleGraph.hasse ℤ).cartanForm (single n 1) (single (n + 2) 1) = 0 := by
  refine cartanForm_single_of_not_adj _ (by omega) fun h => ?_
  rcases (SimpleGraph.hasse_adj).1 h with h | h
  · exact h.2 (show n < n + 1 by omega) (by omega)
  · exact absurd h.lt (by omega)

/-- The Cartan matrix of a graph is the matrix of the pairing `i · j` of the graph that grades
its Khovanov–Lauda–Rouquier algebra. -/
theorem cartanMatrix_eq_graphForm : G.cartanMatrix = Matrix.of (KLRAlgebra.graphForm G) := by
  ext i j
  simp [SimpleGraph.cartanMatrix, KLRAlgebra.graphForm]

/-- The Cartan form of a graph extends the pairing `i · j` of the graph that grades its
Khovanov–Lauda–Rouquier algebra. -/
theorem cartanForm_single_single_eq_graphForm (i j : I) :
    G.cartanForm (single i 1) (single j 1) = KLRAlgebra.graphForm G i j := by
  rw [cartanForm_single_single, cartanMatrix_eq_graphForm, Matrix.of_apply]

end Graph

section Datum

variable {I : Type*} (D : CartanDatum I)

/-- The form of a Cartan datum is symmetric on basis vectors. -/
theorem pairing_comm (i j : I) : D.pairing i j = D.pairing j i :=
  D.isSymm.eq _ _

/-- `i · i` is even. -/
theorem even_pairing_self (i : I) : Even (D.pairing i i) := by
  obtain ⟨k, -, h⟩ := D.exists_form_single_self i
  exact ⟨k, by rw [CartanDatum.pairing, h]; ring⟩

/-- `i · i ≥ 2`. -/
theorem two_le_pairing_self (i : I) : 2 ≤ D.pairing i i := by
  obtain ⟨k, hk, h⟩ := D.exists_form_single_self i
  rw [CartanDatum.pairing, h]
  omega

/-- The defining formula: `d_{ij} (i · i) = -2 (i · j)` for `i ≠ j`. -/
theorem d_mul_pairing_self {i j : I} (h : i ≠ j) :
    (D.d i j : ℤ) * D.pairing i i = -2 * D.pairing i j := by
  have h1 := D.cartanMatrix_mul_pairing_self i j
  rw [D.cartanMatrix_eq_neg_d h] at h1
  linarith

/-- Distinct elements pair to a non-positive integer. -/
theorem pairing_nonpos {i j : I} (h : i ≠ j) : D.pairing i j ≤ 0 := by
  have h1 := d_mul_pairing_self D h
  have h2 := two_le_pairing_self D i
  have h3 : (0 : ℤ) ≤ (D.d i j : ℤ) * D.pairing i i := by positivity
  linarith

/-- The stated default: on the diagonal `d` is `0`. -/
theorem d_self (i : I) : D.d i i = 0 := by
  rw [CartanDatum.d, D.cartanMatrix_self]; rfl

/-- `d_{ij} = 0` exactly when `i · j = 0`. -/
theorem d_eq_zero_iff {i j : I} (h : i ≠ j) : D.d i j = 0 ↔ D.pairing i j = 0 := by
  have h1 := d_mul_pairing_self D h
  have h2 := two_le_pairing_self D i
  constructor
  · intro h0
    rw [h0] at h1
    simp only [Nat.cast_zero, zero_mul] at h1
    linarith
  · intro h0
    rw [h0, mul_zero] at h1
    have := (mul_eq_zero.1 h1).resolve_right (by omega)
    exact_mod_cast this

/-- `d_{ij} = 0` if and only if `d_{ji} = 0`. -/
theorem d_eq_zero_symm {i j : I} (h : i ≠ j) : D.d i j = 0 ↔ D.d j i = 0 := by
  rw [d_eq_zero_iff D h, d_eq_zero_iff D (Ne.symm h), pairing_comm]

/-- The integers `d_{ij}` are symmetrised by the squares: `d_{ij} (i · i) = d_{ji} (j · j)`. -/
theorem d_mul_pairing_self_symm {i j : I} (h : i ≠ j) :
    (D.d i j : ℤ) * D.pairing i i = (D.d j i : ℤ) * D.pairing j j := by
  rw [d_mul_pairing_self D h, d_mul_pairing_self D (Ne.symm h), pairing_comm]

/-- The Cartan datum with a given Gram matrix `M`: symmetric, with positive even diagonal, and with
`-2 M i j` a natural multiple of `M i i` off the diagonal. -/
noncomputable def ofGram [Finite I] (M : Matrix I I ℤ) (hM : M.IsSymm)
    (hd : ∀ i, ∃ k : ℕ, 0 < k ∧ M i i = 2 * k)
    (ho : ∀ i j, i ≠ j → ∃ n : ℕ, -2 * M i j = n * M i i) : CartanDatum I where
  finite := inferInstance
  form := M.finsuppBilinForm
  isSymm := Matrix.finsuppBilinForm_isSymm hM
  exists_form_single_self i := by simpa using hd i
  exists_d i j h := by simpa using ho i j h

theorem ofGram_pairing [Finite I] (M : Matrix I I ℤ) (hM : M.IsSymm)
    (hd : ∀ i, ∃ k : ℕ, 0 < k ∧ M i i = 2 * k)
    (ho : ∀ i j, i ≠ j → ∃ n : ℕ, -2 * M i j = n * M i i) (i j : I) :
    (ofGram M hM hd ho).pairing i j = M i j := by
  simp [CartanDatum.pairing, ofGram]

/-- The Cartan datum `B₂`: `α₀ · α₀ = 2`, `α₁ · α₁ = 4`, `α₀ · α₁ = -2`. -/
noncomputable def b2 : CartanDatum (Fin 2) :=
  ofGram !![2, -2; -2, 4] (Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl)
    (fun i => by fin_cases i; exacts [⟨1, by decide, by decide⟩, ⟨2, by decide, by decide⟩])
    (fun i j h => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl h
      · exact ⟨2, by decide⟩
      · exact ⟨1, by decide⟩
      · exact absurd rfl h)

theorem b2_pairing (i j : Fin 2) : b2.pairing i j = (!![2, -2; -2, 4] : Matrix _ _ ℤ) i j :=
  ofGram_pairing _ _ _ _ i j

/-- In `B₂`, `d₀₁ = -2 (α₀ · α₁) / (α₀ · α₀) = 2`. -/
theorem b2_d_zero_one : b2.d 0 1 = 2 := by
  have h := d_mul_pairing_self b2 (i := 0) (j := 1) (by decide)
  rw [b2_pairing, b2_pairing] at h
  have h' : (b2.d 0 1 : ℤ) * 2 = 4 := by simpa using h
  omega

/-- In `B₂`, `d₁₀ = -2 (α₁ · α₀) / (α₁ · α₁) = 1`. -/
theorem b2_d_one_zero : b2.d 1 0 = 1 := by
  have h := d_mul_pairing_self b2 (i := 1) (j := 0) (by decide)
  rw [b2_pairing, b2_pairing] at h
  have h' : (b2.d 1 0 : ℤ) * 4 = 4 := by simpa using h
  omega

/-- The Cartan matrix of `B₂`. -/
theorem b2_cartanMatrix : b2.cartanMatrix = !![2, -2; -1, 2] := by
  ext i j
  rw [CartanDatum.cartanMatrix_eq_iff_mul_pairing_self, b2_pairing, b2_pairing]
  fin_cases i <;> fin_cases j <;> rfl

/-- The Cartan datum of a finite graph: its Cartan form. -/
noncomputable def ofGraph [Finite I] (G : SimpleGraph I) : CartanDatum I :=
  ofGram G.cartanMatrix (Matrix.IsSymm.ext fun i j => cartanMatrix_symm G j i)
    (fun i => ⟨1, one_pos, by simp [SimpleGraph.cartanMatrix]⟩)
    (fun i j h => by
      by_cases ha : G.Adj i j
      · exact ⟨1, by simp [SimpleGraph.cartanMatrix, h, ha]⟩
      · exact ⟨0, by simp [SimpleGraph.cartanMatrix, h, ha]⟩)

theorem ofGraph_form [Finite I] (G : SimpleGraph I) : (ofGraph G).form = G.cartanForm :=
  rfl

/-- `A₂`, the datum of `sl₃`: both integers `d₀₁` and `d₁₀` are `1`. -/
theorem ofGraph_top_fin_two_d :
    (ofGraph (⊤ : SimpleGraph (Fin 2))).d 0 1 = 1 ∧ (ofGraph (⊤ : SimpleGraph (Fin 2))).d 1 0 = 1 := by
  have key : ∀ i j : Fin 2, i ≠ j → ((ofGraph (⊤ : SimpleGraph (Fin 2))).d i j : ℤ) = 1 := by
    intro i j h
    have h1 := ((ofGraph (⊤ : SimpleGraph (Fin 2))).cartanMatrix_eq_pairing_of_graph ⊤ rfl i j)
    rw [CartanDatum.cartanMatrix_eq_neg_d _ h, h1.2] at h1
    have h2 := h1.1
    simp only [h, if_false, SimpleGraph.top_adj, ne_eq, not_false_eq_true, if_true] at h2
    linarith
  exact ⟨by exact_mod_cast key 0 1 (by decide), by exact_mod_cast key 1 0 (by decide)⟩

/-- A form with `i · i = 1` is not a Cartan datum: squares are even. -/
theorem not_exists_pairing_self_eq_one : ¬ ∃ D : CartanDatum (Fin 1), D.pairing 0 0 = 1 := by
  rintro ⟨D, h⟩
  have := even_pairing_self D 0
  rw [h] at this
  exact absurd this (by decide)

/-- A form with `i · i = 0` is not a Cartan datum: squares are positive. -/
theorem not_exists_pairing_self_eq_zero : ¬ ∃ D : CartanDatum (Fin 1), D.pairing 0 0 = 0 := by
  rintro ⟨D, h⟩
  have := two_le_pairing_self D 0
  omega

/-- A form with `α₀ · α₁ = 1` is not a Cartan datum: `d₀₁` would be negative. -/
theorem not_exists_pairing_eq_one : ¬ ∃ D : CartanDatum (Fin 2), D.pairing 0 1 = 1 := by
  rintro ⟨D, h⟩
  have := pairing_nonpos D (i := 0) (j := 1) (by decide)
  omega

/-- A form with `α₀ · α₀ = 4` and `α₀ · α₁ = -1` is not a Cartan datum: `d₀₁` would be `1/2`. -/
theorem not_exists_pairing_four_neg_one :
    ¬ ∃ D : CartanDatum (Fin 2), D.pairing 0 0 = 4 ∧ D.pairing 0 1 = -1 := by
  rintro ⟨D, h0, h1⟩
  have := d_mul_pairing_self D (i := 0) (j := 1) (by decide)
  rw [h0, h1] at this
  omega

/-- A form with `α₀ · α₁ = -2` and `α₁ · α₀ = 0` is not a Cartan datum: the form is symmetric. -/
theorem not_exists_pairing_asymmetric :
    ¬ ∃ D : CartanDatum (Fin 2), D.pairing 0 1 = -2 ∧ D.pairing 1 0 = 0 := by
  rintro ⟨D, h0, h1⟩
  have := pairing_comm D 0 1
  omega

/-- There is no Cartan datum on an infinite set. -/
theorem not_nonempty_cartanDatum_nat : ¬ Nonempty (CartanDatum ℕ) :=
  fun ⟨D⟩ => haveI := D.finite; not_finite ℕ

/-- The datum `B₂` exists as the page gives it. -/
theorem exists_b2 : ∃ D : CartanDatum (Fin 2),
    D.pairing 0 0 = 2 ∧ D.pairing 1 1 = 4 ∧ D.pairing 0 1 = -2 ∧ D.d 0 1 = 2 ∧ D.d 1 0 = 1 :=
  ⟨b2, b2_pairing 0 0, b2_pairing 1 1, b2_pairing 0 1, b2_d_zero_one, b2_d_one_zero⟩

end Datum

section CartanMatrix

variable {I : Type*}

/-- Half of `i · i`, as a natural number. -/
theorem two_mul_toNat_pairing_self (D : CartanDatum I) (i : I) :
    2 * ((D.pairing i i / 2).toNat : ℤ) = D.pairing i i := by
  obtain ⟨k, hk⟩ := even_pairing_self D i
  have := two_le_pairing_self D i
  omega

/-- A Cartan datum as one of the library's `QuantumGroup.CartanDatum`: the generalised Cartan
matrix `a i j = 2 (i · j) / (i · i)` with the symmetrisers `d i = (i · i) / 2`. -/
noncomputable def toCartanMatrix (D : CartanDatum I) : QuantumGroup.CartanDatum I where
  cartan := D.cartanMatrix
  d i := (D.pairing i i / 2).toNat
  cartan_diag := D.cartanMatrix_self
  cartan_nonpos i j h := by
    have h1 := D.cartanMatrix_mul_pairing_self i j
    have h2 := pairing_nonpos D h
    have h3 := D.pairing_self_pos i
    by_contra hc
    have h4 : 0 < D.cartanMatrix i j * D.pairing i i := mul_pos (not_le.1 hc) h3
    omega
  d_pos i := by
    have := two_le_pairing_self D i
    omega
  symm i j := by
    have h1 := D.cartanMatrix_mul_pairing_self i j
    have h2 := D.cartanMatrix_mul_pairing_self j i
    have h3 := two_mul_toNat_pairing_self D i
    have h4 := two_mul_toNat_pairing_self D j
    have h5 := pairing_comm D i j
    have e1 : 2 * (((D.pairing i i / 2).toNat : ℤ) * D.cartanMatrix i j) = 2 * D.pairing i j := by
      rw [← mul_assoc, h3, mul_comm, h1]
    have e2 : 2 * (((D.pairing j j / 2).toNat : ℤ) * D.cartanMatrix j i) = 2 * D.pairing i j := by
      rw [← mul_assoc, h4, mul_comm, h2, h5]
    omega

/-- The form `d i * a i j` of the library's datum is the form `i · j` of the Cartan datum. -/
theorem toCartanMatrix_pairing (D : CartanDatum I) (i j : I) :
    (toCartanMatrix D).pairing i j = D.pairing i j := by
  have h1 := D.cartanMatrix_mul_pairing_self i j
  have h3 := two_mul_toNat_pairing_self D i
  have e1 : 2 * (((D.pairing i i / 2).toNat : ℤ) * D.cartanMatrix i j) = 2 * D.pairing i j := by
    rw [← mul_assoc, h3, mul_comm, h1]
  change ((D.pairing i i / 2).toNat : ℤ) * D.cartanMatrix i j = D.pairing i j
  omega

/-- Off the diagonal, the integers `d_{ij}` are the negatives of the entries of the library's
Cartan matrix. -/
theorem toCartanMatrix_cartan {i j : I} (D : CartanDatum I) (h : i ≠ j) :
    (toCartanMatrix D).cartan i j = -(D.d i j : ℤ) :=
  D.cartanMatrix_eq_neg_d h

/-- One of the library's `QuantumGroup.CartanDatum` on a finite set as a Cartan datum: the form
with `i · j = d i * a i j`. -/
noncomputable def ofCartanMatrix [Finite I] (C : QuantumGroup.CartanDatum I) : CartanDatum I :=
  ofGram (Matrix.of C.pairing) (Matrix.IsSymm.ext fun i j => C.symm j i)
    (fun i => ⟨C.d i, C.d_pos i, by
      simp only [Matrix.of_apply, QuantumGroup.CartanDatum.pairing, C.cartan_diag]
      ring⟩)
    (fun i j h => ⟨(-C.cartan i j).toNat, by
      have := C.cartan_nonpos i j h
      simp only [Matrix.of_apply, QuantumGroup.CartanDatum.pairing, C.cartan_diag]
      rw [Int.toNat_of_nonneg (by omega)]
      ring⟩)

theorem ofCartanMatrix_pairing [Finite I] (C : QuantumGroup.CartanDatum I) (i j : I) :
    (ofCartanMatrix C).pairing i j = C.pairing i j :=
  ofGram_pairing _ _ _ _ i j

theorem toCartanMatrix_ofCartanMatrix [Finite I] (C : QuantumGroup.CartanDatum I) :
    toCartanMatrix (ofCartanMatrix C) = C := by
  have hd : (toCartanMatrix (ofCartanMatrix C)).d = C.d := funext fun i => by
    change ((ofCartanMatrix C).pairing i i / 2).toNat = C.d i
    rw [ofCartanMatrix_pairing, QuantumGroup.CartanDatum.pairing, C.cartan_diag]
    omega
  have hc : (toCartanMatrix (ofCartanMatrix C)).cartan = C.cartan := by
    ext i j
    change (ofCartanMatrix C).cartanMatrix i j = C.cartan i j
    rw [CartanDatum.cartanMatrix_eq_iff_mul_pairing_self, ofCartanMatrix_pairing,
      ofCartanMatrix_pairing, QuantumGroup.CartanDatum.pairing, QuantumGroup.CartanDatum.pairing,
      C.cartan_diag]
    ring
  generalize toCartanMatrix (ofCartanMatrix C) = C' at hd hc
  cases C
  cases C'
  simp only at hd hc
  subst hd hc
  rfl

theorem ofCartanMatrix_toCartanMatrix [Finite I] (D : CartanDatum I) :
    ofCartanMatrix (toCartanMatrix D) = D := by
  have hf : (ofCartanMatrix (toCartanMatrix D)).form = D.form := by
    refine Finsupp.lhom_ext fun i a => Finsupp.lhom_ext fun j b => ?_
    have h := toCartanMatrix_pairing D i j
    have e1 : single i a = a • single i (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have e2 : single j b = b • single j (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    simp only [ofCartanMatrix, ofGram, Matrix.finsuppBilinForm_single_single, Matrix.of_apply, h]
    rw [e1, e2, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      CartanDatum.pairing]
    ring
  generalize ofCartanMatrix (toCartanMatrix D) = D' at hf
  cases D
  cases D'
  simp only at hf
  subst hf
  rfl

/-- On a finite set, Cartan data are the library's symmetrisable generalised Cartan matrices with
symmetrisers `QuantumGroup.CartanDatum`, by `i · j = d i * a i j`. -/
noncomputable def equivCartanMatrix [Finite I] : CartanDatum I ≃ QuantumGroup.CartanDatum I where
  toFun := toCartanMatrix
  invFun := ofCartanMatrix
  left_inv := ofCartanMatrix_toCartanMatrix
  right_inv := toCartanMatrix_ofCartanMatrix

end CartanMatrix

end CartanDatumSanity
