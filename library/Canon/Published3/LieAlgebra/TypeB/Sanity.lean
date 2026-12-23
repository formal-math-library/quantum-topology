/-
Tests of the diagonal Cartan subalgebra of the split odd orthogonal Lie algebra.
-/
import Canon.Published3.LieAlgebra.TypeB
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.Sl2
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the Cartan subalgebra, simple roots and coroots of type `B_n`

* The diagonal matrices of the Lie algebra are the `diag(0, x, -x)`; over a field in which `2 ≠ 0`
  they form a Cartan subalgebra of dimension `n`.
* Every simple root is a root, with the matrix of its coroot as the bracket of two root vectors:
  the `h_i` are part of Chevalley generators.
* The values of the simple roots at the `h_i` are the entries of the Cartan matrix of type `B_n`.
-/

namespace Published3.TypeBSanity

open Matrix LieAlgebra.Orthogonal TypeB

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The condition for a matrix to lie in the split orthogonal Lie algebra of type `B_n`. -/
theorem mem_typeB_iff (a : Matrix (Unit ⊕ Fin n ⊕ Fin n) (Unit ⊕ Fin n ⊕ Fin n) R) :
    a ∈ typeB (Fin n) R ↔ aᵀ * JB (Fin n) R = JB (Fin n) R * -a := by
  rw [typeB, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]

/-- Where `2` is no zero divisor, the diagonal Cartan subalgebra consists of the matrices
`diag(0, x, -x)`. -/
theorem mem_cartanSubalgebra_iff (h2 : ∀ r : R, 2 * r = 0 → r = 0) (a : typeB (Fin n) R) :
    a ∈ cartanSubalgebra n R ↔
      ∃ x : Fin n → R, a.1 = diagonal (Sum.elim 0 (Sum.elim x (-x))) := by
  constructor
  · intro ha
    have ha' : a.1 = diagonal a.1.diag := (a.1.isDiag_iff_diagonal_diag.mp ha).symm
    have h := (mem_typeB_iff _).mp a.2
    rw [ha', diagonal_transpose] at h
    refine ⟨fun i => a.1 (.inr (.inl i)) (.inr (.inl i)), ha'.trans (congrArg diagonal ?_)⟩
    funext i
    rcases i with i | i | i
    · have := congrFun (congrFun h (.inl i)) (.inl i)
      simp [JB, JD, diagonal_mul, mul_diagonal, one_apply] at this
      exact h2 _ (h2 _ (by rw [diag_apply]; linear_combination this))
    · rfl
    · have := congrFun (congrFun h (.inr (.inl i))) (.inr (.inr i))
      simp [JB, JD, diagonal_mul, mul_diagonal, one_apply] at this
      simp [this]
  · rintro ⟨x, hx⟩
    show a.1.IsDiag
    rw [hx]
    exact isDiag_diagonal _

/-- The bracket of a diagonal matrix and any matrix. -/
theorem lie_apply_of_isDiag {a b : typeB (Fin n) R} (ha : a.1.IsDiag)
    (i j : Unit ⊕ Fin n ⊕ Fin n) : ⁅a, b⁆.1 i j = (a.1 i i - a.1 j j) * b.1 i j := by
  have ha' : a.1 = diagonal a.1.diag := (a.1.isDiag_iff_diagonal_diag.mp ha).symm
  show (a.1 * b.1 - b.1 * a.1) i j = _
  rw [ha', Matrix.sub_apply, diagonal_mul, mul_diagonal, diagonal_apply_eq, diagonal_apply_eq]
  ring

/-- Where `2` is no zero divisor, the diagonal matrices form a Cartan subalgebra. -/
theorem isCartanSubalgebra (h2 : ∀ r : R, 2 * r = 0 → r = 0) :
    (cartanSubalgebra n R).IsCartanSubalgebra where
  nilpotent := by
    have : IsLieAbelian (cartanSubalgebra n R) := ⟨fun a b => by
      ext i j
      show ⁅a.1, b.1⁆.1 i j = 0
      rw [lie_apply_of_isDiag a.2]
      by_cases hij : i = j
      · rw [hij, sub_self, zero_mul]
      · rw [b.2 hij, mul_zero]⟩
    infer_instance
  self_normalizing := by
    refine le_antisymm (fun b hb => ?_) (LieSubalgebra.le_normalizer _)
    rw [LieSubalgebra.mem_normalizer_iff'] at hb
    intro i j hij
    have key : ∀ x : Fin n → R, ((Sum.elim 0 (Sum.elim x (-x)) : Unit ⊕ Fin n ⊕ Fin n → R) i -
        (Sum.elim 0 (Sum.elim x (-x)) : Unit ⊕ Fin n ⊕ Fin n → R) j) * b.1 i j = 0 := fun x => by
      have h : ⁅(ofCoordinates x).1, b⁆.1 i j = 0 := hb _ (ofCoordinates x).2 hij
      rw [lie_apply_of_isDiag (ofCoordinates x).2] at h
      simpa [ofCoordinates] using h
    rcases i with i | i | i <;> rcases j with j | j | j
    · exact absurd rfl hij
    · simpa using key (Pi.single j 1)
    · simpa using key (Pi.single j 1)
    · simpa using key (Pi.single i 1)
    · have hij' : i ≠ j := fun h => hij (by rw [h])
      simpa [hij'] using key (Pi.single i 1)
    · by_cases h : i = j
      · subst h
        exact h2 _ (by simpa [one_add_one_eq_two] using key (Pi.single i 1))
      · simpa [h] using key (Pi.single i 1)
    · simpa using key (Pi.single i 1)
    · by_cases h : i = j
      · subst h
        exact h2 _ (by simpa [one_add_one_eq_two] using key (Pi.single i (-1)))
      · simpa [h] using key (Pi.single i 1)
    · have hij' : i ≠ j := fun h => hij (by rw [h])
      simpa [hij'] using key (Pi.single i 1)

/-- Value: the form `e_i` takes the value `x_i` at the matrix `diag(0, x, -x)`. -/
theorem coordinate_ofCoordinates (i : Fin n) (x : Fin n → R) :
    coordinate i (ofCoordinates x) = x i :=
  diagonal_apply_eq _ _

/-- Values: the simple coroots of type `B_3` are `(1, -1, 0)`, `(0, 1, -1)` and `(0, 0, 2)`. -/
theorem simpleCoroot_three : simpleCoroot ℤ (0 : Fin 3) = ![1, -1, 0] ∧
    simpleCoroot ℤ (1 : Fin 3) = ![0, 1, -1] ∧ simpleCoroot ℤ (2 : Fin 3) = ![0, 0, 2] := by
  decide

/-- Values: for `n = 1` the root is `diag(0, x, -x) ↦ x`, and its coroot is `diag(0, 2, -2)`. -/
theorem chevalleyH_one : simpleRoot ℤ (0 : Fin 1) (chevalleyH ℤ 0) = 2 ∧
    (chevalleyH ℤ (0 : Fin 1)).1.1 (.inr (.inl 0)) (.inr (.inl 0)) = 2 := by
  decide

/-- The diagonal entries of `diag(0, x, -x)`. -/
theorem ofCoordinates_apply_self (x : Fin n → R) (k : Unit ⊕ Fin n ⊕ Fin n) :
    (ofCoordinates x).1.1 k k = (Sum.elim 0 (Sum.elim x (-x)) : Unit ⊕ Fin n ⊕ Fin n → R) k :=
  diagonal_apply_eq _ _

/-- Over a field in which `2 ≠ 0` the diagonal Cartan subalgebra has dimension `n`. -/
theorem finrank_cartanSubalgebra {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Module.finrank K (cartanSubalgebra n K) = n := by
  let e : cartanSubalgebra n K ≃ₗ[K] (Fin n → K) :=
    { toFun := fun a i => coordinate i a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := ofCoordinates
      left_inv := fun a => by
        obtain ⟨x, hx⟩ := (mem_cartanSubalgebra_iff
          (fun r hr => (mul_eq_zero.mp hr).resolve_left h2) a.1).mp a.2
        obtain rfl : a = ofCoordinates x := Subtype.ext (Subtype.ext hx)
        exact congrArg ofCoordinates (funext fun i => coordinate_ofCoordinates i x)
      right_inv := fun x => funext fun i => coordinate_ofCoordinates i x }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- Values: the simple root `α_i` takes the value `a i j` at the generator `h_j`, where `a` is the
Cartan matrix of type `B_n`. -/
theorem simpleRoot_chevalleyH (i j : Fin n) :
    simpleRoot R i (chevalleyH R j) = (CartanMatrix.B n i j : R) := by
  have key : ∀ x : Fin n → R, simpleRoot R i (ofCoordinates x) =
      if h : i + 1 < n then x i - x ⟨i + 1, h⟩ else x i := fun x => by
    rw [simpleRoot]
    split_ifs with h
    · rw [LinearMap.sub_apply, coordinate_ofCoordinates, coordinate_ofCoordinates]
    · exact coordinate_ofCoordinates i x
  rw [chevalleyH, key]
  simp only [simpleCoroot, CartanMatrix.B, of_apply]
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  by_cases h1 : i + 1 < n <;> by_cases h2 : j + 1 < n <;>
    simp [h1, h2, Pi.single_apply, Fin.ext_iff] <;> split_ifs <;> first | omega | norm_num

/-- The matrix `E_{ij} - E_{j'i'}` lies in the Lie algebra, where `i` and `i'` stand for the places
of `x_i` and `-x_i` in `diag(0, x, -x)`. -/
theorem long_mem_typeB (i j : Fin n) : (single (.inr (.inl i)) (.inr (.inl j)) 1 -
    single (.inr (.inr j)) (.inr (.inr i)) 1 :
      Matrix (Unit ⊕ Fin n ⊕ Fin n) (Unit ⊕ Fin n ⊕ Fin n) R) ∈ typeB (Fin n) R := by
  rw [mem_typeB_iff]
  ext (k | k | k) (l | l | l) <;> simp [JB, JD, mul_apply, one_apply, single_apply, ite_and]
  all_goals grind

/-- The matrix `2 E_{i0} - E_{0i'}` lies in the Lie algebra. -/
theorem short_mem_typeB (i : Fin n) : (single (.inr (.inl i)) (.inl ()) 2 -
    single (.inl ()) (.inr (.inr i)) 1 :
      Matrix (Unit ⊕ Fin n ⊕ Fin n) (Unit ⊕ Fin n ⊕ Fin n) R) ∈ typeB (Fin n) R := by
  rw [mem_typeB_iff]
  ext (k | k | k) (l | l | l) <;> simp [JB, JD, mul_apply, one_apply, single_apply, ite_and]
  all_goals grind

/-- The matrix `E_{0i} - 2 E_{i'0}` lies in the Lie algebra. -/
theorem neg_short_mem_typeB (i : Fin n) : (single (.inl ()) (.inr (.inl i)) 1 -
    single (.inr (.inr i)) (.inl ()) 2 :
      Matrix (Unit ⊕ Fin n ⊕ Fin n) (Unit ⊕ Fin n ⊕ Fin n) R) ∈ typeB (Fin n) R := by
  rw [mem_typeB_iff]
  ext (k | k | k) (l | l | l) <;> simp [JB, JD, mul_apply, one_apply, single_apply, ite_and]
  all_goals grind

/-- Each simple root is a root and `h_i` is its coroot: there are root vectors `e` and `f` for `α_i`
and `-α_i` with `[e, f] = h_i`. -/
theorem exists_root_vectors (h2 : ∀ r : R, 2 * r = 0 → r = 0) (i : Fin n) :
    ∃ e f : typeB (Fin n) R, ⁅e, f⁆ = (chevalleyH R i).1 ∧
      (∀ h : cartanSubalgebra n R, ⁅h.1, e⁆ = simpleRoot R i h • e) ∧
      ∀ h : cartanSubalgebra n R, ⁅h.1, f⁆ = -simpleRoot R i h • f := by
  have key : ∀ {p : cartanSubalgebra n R → Prop}, (∀ x, p (ofCoordinates x)) → ∀ h, p h := by
    intro p hp h
    obtain ⟨x, hx⟩ := (mem_cartanSubalgebra_iff h2 h.1).mp h.2
    obtain rfl : h = ofCoordinates x := Subtype.ext (Subtype.ext hx)
    exact hp x
  by_cases hi : i + 1 < n
  · have hij : i ≠ ⟨i + 1, hi⟩ := fun h => by simpa using congrArg Fin.val h
    refine ⟨⟨_, long_mem_typeB i ⟨i + 1, hi⟩⟩, ⟨_, long_mem_typeB ⟨i + 1, hi⟩ i⟩, ?_,
      key fun x => ?_, key fun x => ?_⟩
    · ext k l
      show (_ * _ - _ * _ : Matrix _ _ R) k l = diagonal _ k l
      rcases k with k | k | k <;> rcases l with l | l | l <;>
        simp [mul_sub, sub_mul, single_mul_single_of_ne, single_apply, diagonal_apply, simpleCoroot,
          hi, Pi.single_apply]
      all_goals grind
    · ext k l
      rw [lie_apply_of_isDiag (ofCoordinates x).2]
      rcases k with k | k | k <;> rcases l with l | l | l <;>
        simp [simpleRoot, hi, coordinate_ofCoordinates, ofCoordinates_apply_self,
          single_apply]
      all_goals grind
    · ext k l
      rw [lie_apply_of_isDiag (ofCoordinates x).2]
      rcases k with k | k | k <;> rcases l with l | l | l <;>
        simp [simpleRoot, hi, coordinate_ofCoordinates, ofCoordinates_apply_self,
          single_apply]
      all_goals grind
  · refine ⟨⟨_, short_mem_typeB i⟩, ⟨_, neg_short_mem_typeB i⟩, ?_, key fun x => ?_,
      key fun x => ?_⟩
    · ext k l
      show (_ * _ - _ * _ : Matrix _ _ R) k l = diagonal _ k l
      rcases k with k | k | k <;> rcases l with l | l | l <;>
        simp [mul_sub, sub_mul, single_mul_single_of_ne, single_apply, diagonal_apply, simpleCoroot,
          hi, Pi.single_apply]
      all_goals grind
    · ext k l
      rw [lie_apply_of_isDiag (ofCoordinates x).2]
      rcases k with k | k | k <;> rcases l with l | l | l <;>
        simp [simpleRoot, hi, coordinate_ofCoordinates, ofCoordinates_apply_self,
          single_apply]
      all_goals grind
    · ext k l
      rw [lie_apply_of_isDiag (ofCoordinates x).2]
      rcases k with k | k | k <;> rcases l with l | l | l <;>
        simp [simpleRoot, hi, coordinate_ofCoordinates, ofCoordinates_apply_self,
          single_apply]
      all_goals grind

end Published3.TypeBSanity
