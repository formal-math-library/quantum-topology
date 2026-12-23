import Canon.QuantumGroup.OqSL
import Canon.QuantumGroup.QuantumDeterminant.Sanity
import Canon.QuantumGroup.OqSL2
import Canon.Lemmas.QuantumGroup.OqSL2.Basic
import Canon.Lemmas.QuantumGroup.OqSL2.Coalgebra
import Canon.RingTheory.HopfAlgebra.QuantumSLTwo
import Mathlib

/-!
# Tests for the quantized coordinate ring `O_q(SL_n)`

* The relations of `O_q(SL_n)` one by one, and its universal property; for `n = 2` and the
  parameter `q ^ 2` the relations `ca = q² ac`, `db = q² bd`, `ba = q² ab`, `dc = q² cd`,
  `bc = cb`, `ad - q⁻² bc = 1`, `da - q² cb = 1` present the algebra.
* The diagonal matrices with entries of product `1` are points of `O_q(SL_n)` for every `q`, and
  the ground ring embeds; `O_q(SL_0)` and `O_q(SL_1)` are the ground ring.
* For `q = 1` the algebra is commutative, its points are the matrices of determinant `1`, and it
  is the polynomial ring in the entries modulo `det - 1`, the coordinate ring of `SL_n`.
* A three-dimensional representation of `O_q(SL_2)` over `ZMod 7` at `q = 2`, by clock and shift
  matrices, in which no two of the four generators commute except `x 0 1` and `x 1 0`; a matrix
  of determinant `1` that is not a point at `q = 2`.
* The comultiplication and the counit on the generators, for every `n` and in the four formulas
  for `n = 2`. The comultiplication is the multiplication of matrices: the convolution of two
  points `f` and `g` with values in a commutative algebra has the matrix `f (x) * g (x)`, in this
  order, and the counit is the identity matrix. In particular the comultiplication is not
  cocommutative. The quantum determinant is group-like.
* The antipode on the generators is the matrix of the quantum cofactors; it inverts the matrix of
  generators on both sides, which has no other inverse, it reverses products, and a point
  composed with it has the inverse matrix. For `n = 2`: `S a = d`, `S d = a`, `S b = -q b`,
  `S c = -q⁻¹ c`, and with the parameter `q ^ 2` these are `S b = -q² b`, `S c = -q⁻² c`. The
  antipode is not an involution: its square multiplies `x 0 1` by `q ^ 2`.
* For `n = 2` the Hopf algebra is `QuantumGroup.OqSL2` with its comultiplication and its
  antipode.
* The quantum determinant of the generators is alternating in the columns, with two instances
  for `n = 3`; the transposition of the generators is an algebra involution that reverses the
  comultiplication.
-/

namespace QuantumGroup.OqSL.Sanity

universe u v

open QuantumGroup
open scoped TensorProduct

/-! ### The relations and the universal property -/

section Relations

variable {R : Type u} [CommRing R] {q : Rˣ} {n : ℕ}

/-- Two entries of a row `q`-commute. -/
theorem x_row (i : Fin n) {k l : Fin n} (h : k < l) :
    (x i l * x i k : (OqSL R q n).1) = (q : R) • (x i k * x i l) :=
  rel_x (Or.inl ⟨i, k, l, h, rfl, rfl⟩)

/-- Two entries of a column `q`-commute. -/
theorem x_col {i j : Fin n} (h : i < j) (k : Fin n) :
    (x j k * x i k : (OqSL R q n).1) = (q : R) • (x i k * x j k) :=
  rel_x (Or.inr (Or.inl ⟨i, j, k, h, rfl, rfl⟩))

/-- The antidiagonal entries of a `2 × 2` minor commute. -/
theorem x_anti {i j k l : Fin n} (hij : i < j) (hkl : k < l) :
    (x i l * x j k : (OqSL R q n).1) = x j k * x i l :=
  rel_x (Or.inr (Or.inr (Or.inl ⟨i, j, k, l, hij, hkl, rfl, rfl⟩)))

/-- The diagonal entries of a `2 × 2` minor commute up to the product of the antidiagonal. -/
theorem x_diag {i j k l : Fin n} (hij : i < j) (hkl : k < l) :
    (x i k * x j l : (OqSL R q n).1) = x j l * x i k + ((↑q⁻¹ : R) - q) • (x i l * x j k) :=
  rel_x (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, k, l, hij, hkl, rfl, rfl⟩))))

/-- The quantum determinant of the matrix of generators is `1`. -/
theorem qdet_x : qdet q (x : Fin n → Fin n → (OqSL R q n).1) = 1 :=
  rel_x (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))

variable {B : Type v} [Ring B] [Algebra R B]

/-- The image of the matrix of generators under an algebra homomorphism satisfies the defining
relations. -/
theorem rel_of_hom (f : (OqSL R q n).1 →ₐ[R] B) (a b : B) (h : Rel q (fun i j => f (x i j)) a b) :
    a = b := by
  rcases h with ⟨i, k, l, h, rfl, rfl⟩ | ⟨i, j, k, h, rfl, rfl⟩ | ⟨i, j, k, l, h, h', rfl, rfl⟩ |
    ⟨i, j, k, l, h, h', rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [← map_mul, ← map_mul, ← map_smul, x_row i h]
  · rw [← map_mul, ← map_mul, ← map_smul, x_col h k]
  · rw [← map_mul, ← map_mul, x_anti h h']
  · rw [← map_mul, ← map_mul, ← map_mul, ← map_smul, ← map_add, x_diag h h']
  · rw [← map_qdet, qdet_x, map_one]

/-- The universal property: the algebra homomorphisms out of `O_q(SL_n)` are the matrices that
satisfy the defining relations. -/
theorem exists_hom_iff (X : Fin n → Fin n → B) :
    (∃ f : (OqSL R q n).1 →ₐ[R] B, ∀ i j, f (x i j) = X i j) ↔ ∀ a b : B, Rel q X a b → a = b := by
  constructor
  · rintro ⟨f, hf⟩
    have hX : X = fun i j => f (x i j) := by
      funext i j
      exact (hf i j).symm
    rw [hX]
    exact rel_of_hom f
  · intro h
    exact ⟨lift X fun a b => h a b, fun i j => lift_x _ _ i j⟩

/-- A homomorphism out of `O_q(SL_n)` is determined by the images of the generators. -/
theorem hom_unique (f g : (OqSL R q n).1 →ₐ[R] B) (h : ∀ i j, f (x i j) = g (x i j)) : f = g :=
  hom_ext h

/-- The diagonal torus: for every `q`, a diagonal matrix with entries in the ground ring whose
product is `1` is a point of `O_q(SL_n)`. -/
theorem exists_hom_diagonal (q : Rˣ) (d : Fin n → R) (hd : ∏ i, d i = 1) :
    ∃ f : (OqSL R q n).1 →ₐ[R] R, ∀ i j, f (x i j) = if i = j then d i else 0 := by
  refine (exists_hom_iff _).2 ?_
  rintro a b (⟨i, k, l, h, rfl, rfl⟩ | ⟨i, j, k, h, rfl, rfl⟩ | ⟨i, j, k, l, h, h', rfl, rfl⟩ |
    ⟨i, j, k, l, h, h', rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · by_cases hik : i = k
    · subst hik
      simp [h.ne]
    · simp [hik]
  · by_cases hik : i = k
    · subst hik
      simp [h.ne']
    · simp [hik]
  · by_cases hil : i = l
    · subst hil
      have : j ≠ k := fun e => lt_asymm h (e ▸ h')
      simp [this]
    · simp [hil]
  · have h0 : (if i = l then d i else 0) * (if j = k then d j else 0) = 0 := by
      by_cases hil : i = l
      · subst hil
        have : j ≠ k := fun e => lt_asymm h (e ▸ h')
        simp [this]
      · simp [hil]
    rw [h0, smul_zero, add_zero]
    exact mul_comm _ _
  · rw [qdet_diagonal, List.prod_ofFn, hd]

/-- For every `q` and `n` the ground ring embeds in `O_q(SL_n)`: the relations do not collapse
the algebra. -/
theorem algebraMap_injective (q : Rˣ) (n : ℕ) :
    Function.Injective (algebraMap R (OqSL R q n).1) := by
  obtain ⟨f, -⟩ := exists_hom_diagonal (n := n) q (fun _ => 1) (by simp)
  intro r s h
  simpa using congrArg f h

end Relations

/-! ### Small `n` -/

section Small

variable {R : Type u} [CommRing R] (q : Rˣ)

/-- For `n = 1` the only generator is `1`. -/
theorem x_eq_one (a : (OqSL R q 1).1) (ha : a = x 0 0) : a = 1 := by
  subst ha
  have h : qdet q (x : Fin 1 → Fin 1 → (OqSL R q 1).1) = 1 := qdet_x
  rwa [QuantumDeterminant.Sanity.qdet_one] at h

/-- `O_q(SL_1)` is the ground ring. -/
theorem algebraMap_bijective_one : Function.Bijective (algebraMap R (OqSL R q 1).1) := by
  constructor
  · have hX : ∀ a b : R, Rel q (fun _ _ : Fin 1 => (1 : R)) a b → a = b := by
      rintro a b (⟨i, k, l, h, rfl, rfl⟩ | ⟨i, j, k, h, rfl, rfl⟩ | ⟨i, j, k, l, h, h', rfl, rfl⟩ |
        ⟨i, j, k, l, h, h', rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact absurd h (by simp [Subsingleton.elim k l])
      · exact absurd h (by simp [Subsingleton.elim i j])
      · exact absurd h (by simp [Subsingleton.elim i j])
      · exact absurd h (by simp [Subsingleton.elim i j])
      · rw [QuantumDeterminant.Sanity.qdet_one]
    intro r s h
    have h' := congrArg (lift (q := q) (fun _ _ : Fin 1 => (1 : R)) fun a b => hX a b) h
    simpa using h'
  · intro a
    have ha : a ∈ Algebra.adjoin R
        (Set.range fun p : Fin 1 × Fin 1 => (x p.1 p.2 : (OqSL R q 1).1)) := by
      rw [adjoin_range_x]
      exact Algebra.mem_top
    have hle : Algebra.adjoin R
        (Set.range fun p : Fin 1 × Fin 1 => (x p.1 p.2 : (OqSL R q 1).1)) ≤ ⊥ := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨⟨i, j⟩, rfl⟩
      show x i j ∈ _
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, x_eq_one q _ rfl]
      exact one_mem _
    exact Algebra.mem_bot.1 (hle ha)

/-- `O_q(SL_0)` is the ground ring: the empty matrix has quantum determinant `1`. -/
theorem algebraMap_bijective_zero : Function.Bijective (algebraMap R (OqSL R q 0).1) := by
  constructor
  · have hX : ∀ a b : R, Rel q (fun i _ : Fin 0 => i.elim0) a b → a = b := by
      rintro a b (⟨i, -⟩ | ⟨i, -⟩ | ⟨i, -⟩ | ⟨i, -⟩ | ⟨rfl, rfl⟩)
      · exact i.elim0
      · exact i.elim0
      · exact i.elim0
      · exact i.elim0
      · rw [QuantumDeterminant.Sanity.qdet_zero]
    intro r s h
    have h' := congrArg (lift (q := q) (fun i _ : Fin 0 => i.elim0) fun a b => hX a b) h
    simpa using h'
  · intro a
    have ha : a ∈ Algebra.adjoin R
        (Set.range fun p : Fin 0 × Fin 0 => (x p.1 p.2 : (OqSL R q 0).1)) := by
      rw [adjoin_range_x]
      exact Algebra.mem_top
    have hle : Algebra.adjoin R
        (Set.range fun p : Fin 0 × Fin 0 => (x p.1 p.2 : (OqSL R q 0).1)) ≤ ⊥ := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨p, rfl⟩
      exact p.1.elim0
    exact Algebra.mem_bot.1 (hle ha)

end Small

/-! ### The presentation for `n = 2` -/

section Presentation

variable {R : Type u} [CommRing R] (q : Rˣ) {B : Type v} [Ring B] [Algebra R B]

/-- For `n = 2`, a matrix `(a b; c d)` satisfies the defining relations exactly when
`ba = q ab`, `dc = q cd`, `ca = q ac`, `db = q bd`, `bc = cb`, `ad - q⁻¹ bc = 1` and
`da - q cb = 1`. -/
theorem rel_two_iff (a b c d : B) :
    (∀ s t : B, Rel q (fun i j : Fin 2 => ![![a, b], ![c, d]] i j) s t → s = t) ↔
      c * a = (q : R) • (a * c) ∧ d * b = (q : R) • (b * d) ∧ b * a = (q : R) • (a * b) ∧
        d * c = (q : R) • (c * d) ∧ b * c = c * b ∧ a * d - (↑q⁻¹ : R) • (b * c) = 1 ∧
          d * a - (q : R) • (c * b) = 1 := by
  have hq : (q : R) * (↑q⁻¹ : R) = 1 := by simp
  constructor
  · intro h
    have h1 : b * a = (q : R) • (a * b) := h _ _ (Or.inl ⟨0, 0, 1, by decide, rfl, rfl⟩)
    have h2 : d * c = (q : R) • (c * d) := h _ _ (Or.inl ⟨1, 0, 1, by decide, rfl, rfl⟩)
    have h3 : c * a = (q : R) • (a * c) := h _ _ (Or.inr (Or.inl ⟨0, 1, 0, by decide, rfl, rfl⟩))
    have h4 : d * b = (q : R) • (b * d) := h _ _ (Or.inr (Or.inl ⟨0, 1, 1, by decide, rfl, rfl⟩))
    have h5 : b * c = c * b :=
      h _ _ (Or.inr (Or.inr (Or.inl ⟨0, 1, 0, 1, by decide, by decide, rfl, rfl⟩)))
    have h6 : a * d = d * a + ((↑q⁻¹ : R) - q) • (b * c) :=
      h _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, 1, 0, 1, by decide, by decide, rfl, rfl⟩))))
    have h7 : qdet q (fun i j : Fin 2 => ![![a, b], ![c, d]] i j) = 1 :=
      h _ _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    rw [QuantumDeterminant.Sanity.qdet_two] at h7
    have h7' : a * d - (↑q⁻¹ : R) • (c * b) = 1 := h7
    refine ⟨h3, h4, h1, h2, h5, by rw [h5]; exact h7', ?_⟩
    rw [← h5]
    rw [← h5] at h7'
    linear_combination (norm := module) h7' - h6
  · rintro ⟨h3, h4, h1, h2, h5, h6, h7⟩ s t (⟨i, k, l, h, rfl, rfl⟩ | ⟨i, j, k, h, rfl, rfl⟩ |
      ⟨i, j, k, l, h, h', rfl, rfl⟩ | ⟨i, j, k, l, h, h', rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · fin_cases i <;> fin_cases k <;> fin_cases l <;>
        first | exact absurd h (by decide) | exact h1 | exact h2
    · fin_cases i <;> fin_cases j <;> fin_cases k <;>
        first | exact absurd h (by decide) | exact h3 | exact h4
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        first | exact absurd h (by decide) | exact absurd h' (by decide) | exact h5
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        first | exact absurd h (by decide) | exact absurd h' (by decide) | skip
      show a * d = d * a + ((↑q⁻¹ : R) - q) • (b * c)
      rw [← h5] at h7
      linear_combination (norm := module) h6 - h7
    · rw [QuantumDeterminant.Sanity.qdet_two]
      show a * d - (↑q⁻¹ : R) • (c * b) = 1
      rw [← h5]
      exact h6

/-- For `n = 2` and the parameter `q ^ 2`, the generators `a b c d = x 0 0, x 0 1, x 1 0, x 1 1`
satisfy `ca = q² ac`, `db = q² bd`, `ba = q² ab`, `dc = q² cd`, `bc = cb`, `ad - q⁻² bc = 1` and
`da - q² cb = 1`. -/
theorem relations_two_sq (a b c d : (OqSL R (q ^ 2) 2).1) (ha : a = x 0 0) (hb : b = x 0 1)
    (hc : c = x 1 0) (hd : d = x 1 1) :
    c * a = (q : R) ^ 2 • (a * c) ∧ d * b = (q : R) ^ 2 • (b * d) ∧
      b * a = (q : R) ^ 2 • (a * b) ∧ d * c = (q : R) ^ 2 • (c * d) ∧ b * c = c * b ∧
        a * d - (↑q⁻¹ : R) ^ 2 • (b * c) = 1 ∧ d * a - (q : R) ^ 2 • (c * b) = 1 := by
  subst ha hb hc hd
  have h := (rel_two_iff (q ^ 2) (x 0 0 : (OqSL R (q ^ 2) 2).1) (x 0 1) (x 1 0) (x 1 1)).1 (by
    intro s t hst
    refine rel_x (q := q ^ 2) ?_
    have e : (fun i j : Fin 2 => ![![(x 0 0 : (OqSL R (q ^ 2) 2).1), x 0 1], ![x 1 0, x 1 1]] i j) =
        x := by
      funext i j
      fin_cases i <;> fin_cases j <;> rfl
    rwa [e] at hst)
  simpa using h

/-- For `n = 2` and the parameter `q ^ 2`, the algebra homomorphisms out of `O_{q²}(SL_2)` are
the quadruples `a b c d` with `ca = q² ac`, `db = q² bd`, `ba = q² ab`, `dc = q² cd`, `bc = cb`,
`ad - q⁻² bc = 1` and `da - q² cb = 1`. -/
theorem exists_hom_two_sq_iff (a b c d : B) :
    (∃ f : (OqSL R (q ^ 2) 2).1 →ₐ[R] B, f (x 0 0) = a ∧ f (x 0 1) = b ∧ f (x 1 0) = c ∧
      f (x 1 1) = d) ↔
      c * a = (q : R) ^ 2 • (a * c) ∧ d * b = (q : R) ^ 2 • (b * d) ∧
        b * a = (q : R) ^ 2 • (a * b) ∧ d * c = (q : R) ^ 2 • (c * d) ∧ b * c = c * b ∧
          a * d - (↑q⁻¹ : R) ^ 2 • (b * c) = 1 ∧ d * a - (q : R) ^ 2 • (c * b) = 1 := by
  have key := rel_two_iff (q ^ 2) a b c d
  rw [← inv_pow] at key
  simp only [Units.val_pow_eq_pow_val] at key
  rw [← key]
  constructor
  · rintro ⟨f, rfl, rfl, rfl, rfl⟩ s t hst
    have e : (fun i j : Fin 2 => ![![f (x 0 0), f (x 0 1)], ![f (x 1 0), f (x 1 1)]] i j) =
        fun i j => f (x i j) := by
      funext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [e] at hst
    exact rel_map f (fun _ _ => rel_x) hst
  · intro h
    exact ⟨lift _ fun s t => h s t, by simp, by simp, by simp, by simp⟩

end Presentation

/-! ### The classical case `q = 1` -/

section Classical

variable {R : Type u} [CommRing R] {n : ℕ}

/-- For `q = 1` the algebra `O_q(SL_n)` is commutative. -/
theorem mul_comm_of_one (a b : (OqSL R 1 n).1) : a * b = b * a := by
  have hx : ∀ i j k l : Fin n, (x i j * x k l : (OqSL R 1 n).1) = x k l * x i j := by
    intro i j k l
    rcases lt_trichotomy i k with hik | rfl | hik <;>
      rcases lt_trichotomy j l with hjl | rfl | hjl
    · simpa using x_diag (q := (1 : Rˣ)) hik hjl
    · simpa using (x_col (q := (1 : Rˣ)) hik j).symm
    · exact x_anti hik hjl
    · simpa using (x_row (q := (1 : Rˣ)) i hjl).symm
    · rfl
    · simpa using x_row (q := (1 : Rˣ)) i hjl
    · exact (x_anti hik hjl).symm
    · simpa using x_col (q := (1 : Rˣ)) hik j
    · simpa using (x_diag (q := (1 : Rˣ)) hik hjl).symm
  have hcomm : ∀ a ∈ Set.range fun p : Fin n × Fin n => (x p.1 p.2 : (OqSL R 1 n).1),
      ∀ b ∈ Set.range fun p : Fin n × Fin n => (x p.1 p.2 : (OqSL R 1 n).1), a * b = b * a := by
    rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
    exact hx p.1 p.2 p'.1 p'.2
  have h := Algebra.isMulCommutative_adjoin R hcomm
  have ha : a ∈ Algebra.adjoin R
      (Set.range fun p : Fin n × Fin n => (x p.1 p.2 : (OqSL R 1 n).1)) := by
    rw [adjoin_range_x]
    exact Algebra.mem_top
  have hb : b ∈ Algebra.adjoin R
      (Set.range fun p : Fin n × Fin n => (x p.1 p.2 : (OqSL R 1 n).1)) := by
    rw [adjoin_range_x]
    exact Algebra.mem_top
  exact congrArg Subtype.val (h.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)

variable {B : Type v} [CommRing B] [Algebra R B]

/-- A matrix with commuting entries satisfies the relations at `q = 1` exactly when its
determinant is `1`. -/
theorem rel_one_iff_det (X : Fin n → Fin n → B) :
    (∀ a b : B, Rel (1 : Rˣ) X a b → a = b) ↔ Matrix.det (Matrix.of X) = 1 := by
  constructor
  · intro h
    rw [← QuantumDeterminant.Sanity.qdet_one_eq_det (R := R)]
    exact h _ _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  · rintro h a b (⟨i, k, l, -, rfl, rfl⟩ | ⟨i, j, k, -, rfl, rfl⟩ | ⟨i, j, k, l, -, -, rfl, rfl⟩ |
      ⟨i, j, k, l, -, -, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [mul_comm]
    · simp [mul_comm]
    · simp [mul_comm]
    · simp [mul_comm]
    · rw [QuantumDeterminant.Sanity.qdet_one_eq_det, h]

/-- For `q = 1`, every matrix of determinant `1` over a commutative algebra `B` is the image of
the generators under exactly one algebra homomorphism `O_q(SL_n) → B`. -/
theorem existsUnique_hom_of_det_eq_one (A : Matrix.SpecialLinearGroup (Fin n) B) :
    ∃! f : (OqSL R 1 n).1 →ₐ[R] B, ∀ i j, f (x i j) = A i j := by
  refine ⟨lift (fun i j => A i j) fun a b h => (rel_one_iff_det (R := R) _).2 A.2 a b h,
    fun i j => lift_x _ _ i j, fun g hg => ?_⟩
  ext i j
  rw [hg, lift_x]

/-- For `q = 1`, the image of the generators under an algebra homomorphism to a commutative
algebra is a matrix of determinant `1`: the points of `O_1(SL_n)` are those of `SL_n`. -/
theorem det_hom_eq_one (f : (OqSL R 1 n).1 →ₐ[R] B) :
    Matrix.det (Matrix.of fun i j => f (x i j)) = 1 :=
  (rel_one_iff_det (R := R) _).1 (rel_of_hom f)

/-- For `q = 1` the algebra `O_q(SL_n)` is the coordinate ring of `SL_n`: the polynomial ring in
the entries of a matrix modulo `det - 1`, the generator `x i j` being the class of the entry. -/
theorem exists_algEquiv_mvPolynomial_quotient :
    ∃ e : (OqSL R 1 n).1 ≃ₐ[R] MvPolynomial (Fin n × Fin n) R ⧸
        Ideal.span {Matrix.det (Matrix.of fun i j : Fin n =>
          (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) R)) - 1},
      ∀ i j, e (x i j) = Ideal.Quotient.mk _ (MvPolynomial.X (i, j)) := by
  classical
  set I : Ideal (MvPolynomial (Fin n × Fin n) R) :=
    Ideal.span {Matrix.det (Matrix.of fun i j : Fin n =>
      (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) R)) - 1} with hI
  have hdet : Matrix.det (Matrix.of fun i j : Fin n =>
      (Ideal.Quotient.mk I (MvPolynomial.X (i, j)) : MvPolynomial (Fin n × Fin n) R ⧸ I)) = 1 := by
    have h := RingHom.map_det (Ideal.Quotient.mk I) (Matrix.of fun i j : Fin n =>
      (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) R))
    have h1 : Ideal.Quotient.mk I (Matrix.det (Matrix.of fun i j : Fin n =>
        (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) R))) = 1 := by
      rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
      exact Ideal.subset_span rfl
    rw [h1] at h
    rw [h]
    rfl
  let f : (OqSL R 1 n).1 →ₐ[R] MvPolynomial (Fin n × Fin n) R ⧸ I :=
    lift (fun i j => Ideal.Quotient.mk I (MvPolynomial.X (i, j)))
      fun a b h => (rel_one_iff_det (R := R) _).2 hdet a b h
  let _ : CommRing (OqSL R 1 n).1 := { (inferInstance : Ring (OqSL R 1 n).1) with
    mul_comm := mul_comm_of_one }
  let g₀ : MvPolynomial (Fin n × Fin n) R →ₐ[R] (OqSL R 1 n).1 :=
    MvPolynomial.aeval fun p : Fin n × Fin n => (x p.1 p.2 : (OqSL R 1 n).1)
  have hg₀ : ∀ a ∈ I, g₀ a = 0 := by
    have hle : I ≤ RingHom.ker g₀.toRingHom := by
      rw [hI, Ideal.span_le, Set.singleton_subset_iff]
      show g₀ _ = 0
      rw [map_sub, map_one, AlgHom.map_det, sub_eq_zero]
      have h := QuantumDeterminant.Sanity.qdet_one_eq_det (R := R)
        (x : Fin n → Fin n → (OqSL R 1 n).1)
      rw [qdet_x] at h
      rw [h]
      congr 1
      ext i j
      simp [g₀]
    exact fun a ha => hle ha
  let g : MvPolynomial (Fin n × Fin n) R ⧸ I →ₐ[R] (OqSL R 1 n).1 := Ideal.Quotient.liftₐ I g₀ hg₀
  have hf : ∀ i j, f (x i j) = Ideal.Quotient.mk I (MvPolynomial.X (i, j)) := fun i j =>
    lift_x _ _ i j
  have hg : ∀ p : Fin n × Fin n, g (Ideal.Quotient.mk I (MvPolynomial.X p)) = x p.1 p.2 := by
    intro p
    show g₀ (MvPolynomial.X p) = _
    exact MvPolynomial.aeval_X _ p
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hf⟩
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro p
    show f (g (Ideal.Quotient.mk I (MvPolynomial.X p))) = Ideal.Quotient.mk I (MvPolynomial.X p)
    rw [hg, hf]
  · apply hom_ext
    intro i j
    show g (f (x i j)) = x i j
    rw [hf, hg]

end Classical

/-! ### A representation that is sharp for the relations

Over `ZMod 7` the scalar `2` has order `3`. The shift matrix `S` and the clock matrix
`Z = diag(1, 2, 4)` satisfy `Z * S = 2 • S * Z`, and the matrix with entries `S`, `Z`, `Z` and
`S⁻¹ * (1 + 4 • Z ^ 2)` satisfies the relations of `O_q(SL_2)` at `q = 2`. -/

theorem exists_hom_clock_shift :
    ∃ f : (OqSL (ZMod 7) (⟨2, 4, by decide, by decide⟩ : (ZMod 7)ˣ) 2).1 →ₐ[ZMod 7]
        Matrix (Fin 3) (Fin 3) (ZMod 7),
      f (x 0 0) = !![0, 0, 1; 1, 0, 0; 0, 1, 0] ∧ f (x 0 1) = !![1, 0, 0; 0, 2, 0; 0, 0, 4] ∧
        f (x 1 0) = !![1, 0, 0; 0, 2, 0; 0, 0, 4] ∧ f (x 1 1) = !![0, 3, 0; 0, 0, 2; 5, 0, 0] := by
  refine ⟨lift (fun i j => ![![!![0, 0, 1; 1, 0, 0; 0, 1, 0], !![1, 0, 0; 0, 2, 0; 0, 0, 4]],
    ![!![1, 0, 0; 0, 2, 0; 0, 0, 4], !![0, 3, 0; 0, 0, 2; 5, 0, 0]]] i j) ?_, ?_⟩
  · rintro a b (⟨i, k, l, h, rfl, rfl⟩ | ⟨i, j, k, h, rfl, rfl⟩ | ⟨i, j, k, l, h, h', rfl, rfl⟩ |
      ⟨i, j, k, l, h, h', rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · fin_cases i <;> fin_cases k <;> fin_cases l <;>
        first | exact absurd h (by decide) | decide
    · fin_cases i <;> fin_cases j <;> fin_cases k <;>
        first | exact absurd h (by decide) | decide
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        first | exact absurd h (by decide) | exact absurd h' (by decide) | decide
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        first | exact absurd h (by decide) | exact absurd h' (by decide) | decide
    · rw [QuantumDeterminant.Sanity.qdet_two]
      decide
  · simp

/-- At `q = 2` over `ZMod 7` the generators `x 0 0` and `x 0 1` do not commute. -/
theorem x_mul_x_ne_row (a b : (OqSL (ZMod 7) (⟨2, 4, rfl, rfl⟩ : (ZMod 7)ˣ) 2).1)
    (ha : a = x 0 0) (hb : b = x 0 1) : b * a ≠ a * b := by
  subst ha hb
  obtain ⟨f, h00, h01, -, -⟩ := exists_hom_clock_shift
  intro h
  have h' := congrArg f h
  rw [map_mul, map_mul, h00, h01] at h'
  exact absurd h' (by decide)

/-- At `q = 2` over `ZMod 7` the diagonal generators `x 0 0` and `x 1 1` do not commute. -/
theorem x_mul_x_ne_diag (a d : (OqSL (ZMod 7) (⟨2, 4, rfl, rfl⟩ : (ZMod 7)ˣ) 2).1)
    (ha : a = x 0 0) (hd : d = x 1 1) : a * d ≠ d * a := by
  subst ha hd
  obtain ⟨f, h00, -, -, h11⟩ := exists_hom_clock_shift
  intro h
  have h' := congrArg f h
  rw [map_mul, map_mul, h00, h11] at h'
  exact absurd h' (by decide)

/-- A matrix of determinant `1` with commuting entries that is not a point of `O_q(SL_2)` at
`q = 2`: no algebra homomorphism to `ℚ` sends the generators to `2, 1, 1, 1`. -/
theorem not_exists_hom_of_commuting :
    ¬ ∃ f : (OqSL ℚ (Units.mk0 2 two_ne_zero) 2).1 →ₐ[ℚ] ℚ,
      f (x 0 0) = 2 ∧ f (x 0 1) = 1 ∧ f (x 1 0) = 1 ∧ f (x 1 1) = 1 := by
  rintro ⟨f, h00, h01, -, -⟩
  have h := congrArg f (x_row (R := ℚ) (q := Units.mk0 2 two_ne_zero) (0 : Fin 2)
    (show (0 : Fin 2) < 1 by decide))
  rw [map_smul, map_mul, map_mul, h00, h01] at h
  norm_num at h

/-! ### The link with `O_q(SL(2))` -/

section Link

variable {R : Type u} [CommRing R] (q : Rˣ)

/-- For `n = 2` the algebra is `QuantumGroup.OqSL2` with its generators `a`, `b`, `c`, `d`. -/
theorem exists_algEquiv_oqSL2 :
    ∃ e : (OqSL R q 2).1 ≃ₐ[R] OqSL2 R q, e (x 0 0) = OqSL2.a ∧ e (x 0 1) = OqSL2.b ∧
      e (x 1 0) = OqSL2.c ∧ e (x 1 1) = OqSL2.d := by
  have hX : ∀ a b : OqSL2 R q, Rel q (fun i j : Fin 2 =>
      ![![(OqSL2.a : OqSL2 R q), OqSL2.b], ![OqSL2.c, OqSL2.d]] i j) a b → a = b := by
    rintro a b (⟨i, k, l, h, rfl, rfl⟩ | ⟨i, j, k, h, rfl, rfl⟩ | ⟨i, j, k, l, h, h', rfl, rfl⟩ |
      ⟨i, j, k, l, h, h', rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · fin_cases i <;> fin_cases k <;> fin_cases l <;>
        first
        | exact absurd h (by decide)
        | simpa [Units.smul_def] using OqSL2.b_mul_a (q := q)
        | simpa [Units.smul_def] using OqSL2.d_mul_c (q := q)
    · fin_cases i <;> fin_cases j <;> fin_cases k <;>
        first
        | exact absurd h (by decide)
        | simpa [Units.smul_def] using OqSL2.c_mul_a (q := q)
        | simpa [Units.smul_def] using OqSL2.d_mul_b (q := q)
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        first
        | exact absurd h (by decide)
        | exact absurd h' (by decide)
        | simpa using OqSL2.b_mul_c (q := q)
    · have h1 := OqSL2.a_mul_d_sub (q := q)
      have h2 := OqSL2.d_mul_a_sub (q := q)
      rw [← OqSL2.b_mul_c] at h2
      simp only [Units.smul_def] at h1 h2
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        first
        | exact absurd h (by decide)
        | exact absurd h' (by decide)
        | skip
      show (OqSL2.a * OqSL2.d : OqSL2 R q) =
        OqSL2.d * OqSL2.a + ((↑q⁻¹ : R) - ↑q) • (OqSL2.b * OqSL2.c)
      linear_combination (norm := module) h1 - h2
    · rw [QuantumDeterminant.Sanity.qdet_two]
      have h1 := OqSL2.a_mul_d_sub (q := q)
      simp only [Units.smul_def, OqSL2.b_mul_c] at h1
      simpa using h1
  have had : (x 0 0 * x 1 1 - q⁻¹ • (x 0 1 * x 1 0) : (OqSL R q 2).1) = 1 := by
    have h := qdet_x (R := R) (q := q) (n := 2)
    rw [QuantumDeterminant.Sanity.qdet_two,
      ← x_anti (show (0 : Fin 2) < 1 by decide) (show (0 : Fin 2) < 1 by decide)] at h
    rwa [Units.smul_def]
  have hda : (x 1 1 * x 0 0 - q • (x 1 0 * x 0 1) : (OqSL R q 2).1) = 1 := by
    have h := x_diag (R := R) (q := q) (show (0 : Fin 2) < 1 by decide)
      (show (0 : Fin 2) < 1 by decide)
    rw [Units.smul_def] at had ⊢
    rw [← x_anti (show (0 : Fin 2) < 1 by decide) (show (0 : Fin 2) < 1 by decide)]
    linear_combination (norm := module) had - h
  refine ⟨AlgEquiv.ofAlgHom (lift _ fun a b => hX a b)
    (OqSL2.lift q (x 0 0) (x 0 1) (x 1 0) (x 1 1)
      (by rw [Units.smul_def]; exact x_col (by decide) 0)
      (by rw [Units.smul_def]; exact x_col (by decide) 1)
      (by rw [Units.smul_def]; exact x_row 0 (by decide))
      (by rw [Units.smul_def]; exact x_row 1 (by decide))
      (x_anti (by decide) (by decide)) had hda) ?_ ?_, ?_, ?_, ?_, ?_⟩
  · apply OqSL2.algHom_ext <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp
  · simp
  · simp
  · simp

/-- For `n = 2` the algebra is `QuantumSLTwo`, generator by generator, and the comultiplications
correspond. -/
theorem exists_algEquiv_quantumSLTwo :
    ∃ e : QuantumSLTwo R q ≃ₐ[R] (OqSL R q 2).1, (∀ i j, e (QuantumSLTwo.gen i j) = x i j) ∧
      ∀ y, Coalgebra.comul (R := R) (e y) =
        Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (Coalgebra.comul (R := R) y) := by
  have hr {a b : FreeAlgebra R (Fin 2 × Fin 2)} (h : QuantumSLTwo.Rel R q a b) :=
    RingQuot.mkAlgHom_rel R h
  obtain ⟨hca, hdb, hba, hdc, hbc, had, hda⟩ :=
    (rel_two_iff q (x 0 0 : (OqSL R q 2).1) (x 0 1) (x 1 0) (x 1 1)).1 fun s t h =>
      rel_x (by convert h using 1; funext i j; fin_cases i <;> fin_cases j <;> rfl)
  have hX := (rel_two_iff q (QuantumSLTwo.gen 0 0 : QuantumSLTwo R q) (.gen 0 1) (.gen 1 0)
    (.gen 1 1)).2 ⟨by simpa using hr .ca, by simpa using hr .db, by simpa using hr .ba,
      by simpa using hr .dc, by simpa using (hr .cb).symm,
      by simpa [sub_eq_iff_eq_add] using hr .ad, by
        have h := hr .da
        have h' := hr .cb
        simp only [map_mul, map_smul, map_add, map_one] at h h'
        rw [h, h', add_sub_cancel_right]⟩
  let e : QuantumSLTwo R q ≃ₐ[R] (OqSL R q 2).1 := AlgEquiv.ofAlgHom
    (RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun p => x p.1 p.2, by
      rintro _ _ ⟨⟩ <;> simp only [map_mul, map_smul, map_add, map_one, FreeAlgebra.lift_ι_apply]
      exacts [hba, hca, hdb, hdc, hbc.symm, sub_eq_iff_eq_add.1 had,
        hbc ▸ sub_eq_iff_eq_add.1 hda]⟩)
    (lift _ fun a b => hX a b)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by
      apply RingQuot.ringQuot_ext'
      apply FreeAlgebra.hom_ext
      funext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp)
  have he (i j) : e (QuantumSLTwo.gen i j) = x i j := by simp [e]
  refine ⟨e, he, DFunLike.congr_fun (?_ : (Bialgebra.comulAlgHom R _).comp e.toAlgHom =
    (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom).comp (Bialgebra.comulAlgHom R _))⟩
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext ⟨i, j⟩
  show Coalgebra.comul (e (QuantumSLTwo.gen i j)) = Algebra.TensorProduct.map e.toAlgHom e.toAlgHom
    (QuantumSLTwo.comulAlgHom (QuantumSLTwo.gen i j))
  rw [he, coalgebra_comul_x]
  simp [he, Fin.sum_univ_two, QuantumSLTwo.comulAlgHom]

end Link

/-! ### The comultiplication and the counit -/

section Coalgebra

variable {R : Type u} [CommRing R] {q : Rˣ} {n : ℕ}

/-- The comultiplication on the generators: the product of two copies of the matrix. -/
theorem comul_generator (i j : Fin n) :
    Coalgebra.comul (R := R) (x i j : (OqSL R q n).1) = ∑ k, x i k ⊗ₜ[R] x k j :=
  coalgebra_comul_x i j

/-- The counit on the generators: the identity matrix. -/
theorem counit_generator (i j : Fin n) :
    Coalgebra.counit (R := R) (x i j : (OqSL R q n).1) = if i = j then 1 else 0 :=
  coalgebra_counit_x i j

variable {B : Type v} [CommRing B] [Algebra R B]

/-- The comultiplication is the multiplication of matrices: the convolution of two points `f`
and `g` has the matrix `f (x) * g (x)`. -/
theorem productMap_comul_x (f g : (OqSL R q n).1 →ₐ[R] B) (i j : Fin n) :
    Algebra.TensorProduct.productMap f g (Coalgebra.comul (R := R) (x i j)) =
      (Matrix.of (fun i j => f (x i j)) * Matrix.of fun i j => g (x i j)) i j := by
  simp [coalgebra_comul_x, Matrix.mul_apply]

/-- The counit is the point given by the identity matrix, the unit for the convolution of
points. -/
theorem counit_eq_lift :
    Bialgebra.counitAlgHom R (OqSL R q n).1 =
      lift (fun i j => if i = j then 1 else 0) (rel_one q) := by
  ext i j
  rw [lift_x]
  exact coalgebra_counit_x i j

/-- The quantum determinant is group-like: the product `∑ k, x i k ⊗ₜ x k j` of two copies of
the matrix of generators, the image of the generators under the comultiplication, has quantum
determinant `1` again. -/
theorem qdet_comul_x :
    qdet q (fun i j : Fin n => Coalgebra.comul (R := R) (x i j : (OqSL R q n).1)) = 1 := by
  have h : (fun i j : Fin n => Coalgebra.comul (R := R) (x i j : (OqSL R q n).1)) =
      fun i j => ∑ k, x i k ⊗ₜ[R] x k j := by
    funext i j
    exact coalgebra_comul_x i j
  rw [h, IsQMatrix.qdet_tmul isQMatrix_x, OqSL.qdet_x]
  rfl

end Coalgebra

/-! ### The comultiplication for `n = 2` -/

section Two

variable {R : Type u} [CommRing R] {q : Rˣ}

/-- For `n = 2`: `Δ a = a ⊗ a + b ⊗ c` for `a = x 0 0`. -/
theorem comul_a (a : (OqSL R q 2).1) (ha : a = x 0 0) :
    Coalgebra.comul (R := R) a = x 0 0 ⊗ₜ x 0 0 + x 0 1 ⊗ₜ x 1 0 := by
  subst ha
  simp [coalgebra_comul_x, Fin.sum_univ_two]

/-- For `n = 2`: `Δ b = a ⊗ b + b ⊗ d` for `b = x 0 1`. -/
theorem comul_b (b : (OqSL R q 2).1) (hb : b = x 0 1) :
    Coalgebra.comul (R := R) b = x 0 0 ⊗ₜ x 0 1 + x 0 1 ⊗ₜ x 1 1 := by
  subst hb
  simp [coalgebra_comul_x, Fin.sum_univ_two]

/-- For `n = 2`: `Δ c = c ⊗ a + d ⊗ c` for `c = x 1 0`. -/
theorem comul_c (c : (OqSL R q 2).1) (hc : c = x 1 0) :
    Coalgebra.comul (R := R) c = x 1 0 ⊗ₜ x 0 0 + x 1 1 ⊗ₜ x 1 0 := by
  subst hc
  simp [coalgebra_comul_x, Fin.sum_univ_two]

/-- For `n = 2`: `Δ d = c ⊗ b + d ⊗ d` for `d = x 1 1`. -/
theorem comul_d (d : (OqSL R q 2).1) (hd : d = x 1 1) :
    Coalgebra.comul (R := R) d = x 1 0 ⊗ₜ x 0 1 + x 1 1 ⊗ₜ x 1 1 := by
  subst hd
  simp [coalgebra_comul_x, Fin.sum_univ_two]

/-- An algebra homomorphism from `O_q(SL_2)` to `QuantumGroup.OqSL2` that matches the generators
intertwines the two comultiplications. -/
theorem comul_oqSL2 (e : (OqSL R q 2).1 →ₐ[R] OqSL2 R q) (ha : e (x 0 0) = OqSL2.a)
    (hb : e (x 0 1) = OqSL2.b) (hc : e (x 1 0) = OqSL2.c) (hd : e (x 1 1) = OqSL2.d) :
    (Algebra.TensorProduct.map e e).comp (Bialgebra.comulAlgHom R (OqSL R q 2).1) =
      OqSL2.comul.comp e := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coalgebra_comul_x, Fin.sum_univ_two, ha, hb, hc, hd, OqSL2.comul_a, OqSL2.comul_b,
      OqSL2.comul_c, OqSL2.comul_d]

end Two

/-! ### The comultiplication is not cocommutative -/

/-- Over `ZMod 7` at `q = 1`, the upper and the lower unipotent matrices are points of
`O_q(SL_2)`. -/
theorem exists_unipotent_points :
    ∃ f g : (OqSL (ZMod 7) 1 2).1 →ₐ[ZMod 7] ZMod 7,
      (f (x 0 0) = 1 ∧ f (x 0 1) = 1 ∧ f (x 1 0) = 0 ∧ f (x 1 1) = 1) ∧
        g (x 0 0) = 1 ∧ g (x 0 1) = 0 ∧ g (x 1 0) = 1 ∧ g (x 1 1) = 1 := by
  refine ⟨lift (fun i j => ![![1, 1], ![0, 1]] i j) ?_,
    lift (fun i j => ![![1, 0], ![1, 1]] i j) ?_, by simp, by simp⟩
  · rintro a b (⟨i, k, l, h, rfl, rfl⟩ | ⟨i, j, k, h, rfl, rfl⟩ | ⟨i, j, k, l, h, h', rfl, rfl⟩ |
      ⟨i, j, k, l, h, h', rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · fin_cases i <;> fin_cases k <;> fin_cases l <;> decide
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide
    · decide
  · rintro a b (⟨i, k, l, h, rfl, rfl⟩ | ⟨i, j, k, h, rfl, rfl⟩ | ⟨i, j, k, l, h, h', rfl, rfl⟩ |
      ⟨i, j, k, l, h, h', rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · fin_cases i <;> fin_cases k <;> fin_cases l <;> decide
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide
    · decide

/-- The comultiplication is not cocommutative: over `ZMod 7` at `q = 1`, swapping the factors
changes the comultiplication of `x 0 0`. -/
theorem comm_comul_ne (a : (OqSL (ZMod 7) 1 2).1) (ha : a = x 0 0) :
    Algebra.TensorProduct.comm (ZMod 7) (OqSL (ZMod 7) 1 2).1 (OqSL (ZMod 7) 1 2).1
        (Coalgebra.comul (R := ZMod 7) a) ≠ Coalgebra.comul (R := ZMod 7) a := by
  subst ha
  obtain ⟨f, g, ⟨hf00, hf01, hf10, -⟩, hg00, hg01, hg10, -⟩ := exists_unipotent_points
  intro h
  have h' := congrArg (Algebra.TensorProduct.productMap f g) h
  simp [coalgebra_comul_x, Fin.sum_univ_two, hf00, hf01, hf10, hg00, hg01, hg10] at h'
  exact absurd h' (by decide)

/-! ### The antipode -/

section Antipode

variable {R : Type u} [CommRing R] {q : Rˣ} {n : ℕ}

/-- The antipode on the generators: the matrix of the quantum cofactors. -/
theorem antipode_generator (i j : Fin n) :
    HopfAlgebra.antipode R (x i j : (OqSL R q n).1) = qcofactor q x i j :=
  antipode_x i j

/-- The antipode inverts the matrix of generators: `∑ k, S (x i k) * x k j = δ i j`. -/
theorem sum_antipode_mul_x (i j : Fin n) :
    ∑ k, HopfAlgebra.antipode R (x i k : (OqSL R q n).1) * x k j = if i = j then 1 else 0 := by
  simp only [antipode_x]
  exact sum_qcofactor_mul (fun _ _ => rel_x) i j

/-- The antipode inverts the matrix of generators: `∑ k, x i k * S (x k j) = δ i j`. -/
theorem sum_x_mul_antipode (i j : Fin n) :
    ∑ k, (x i k : (OqSL R q n).1) * HopfAlgebra.antipode R (x k j) = if i = j then 1 else 0 := by
  simp only [antipode_x]
  exact sum_mul_qcofactor (fun _ _ => rel_x) i j

/-- The matrix of generators has only one inverse: a right inverse of it is the matrix of the
antipodes of the generators. -/
theorem eq_antipode_of_sum_x_mul (Y : Fin n → Fin n → (OqSL R q n).1)
    (hY : ∀ i j, ∑ k, x i k * Y k j = if i = j then 1 else 0) (i j : Fin n) :
    Y i j = HopfAlgebra.antipode R (x i j) := by
  have h1 : Matrix.of (fun i j => HopfAlgebra.antipode R (x i j : (OqSL R q n).1)) *
      Matrix.of (x : Fin n → Fin n → (OqSL R q n).1) = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact sum_antipode_mul_x i j
  have h2 : Matrix.of (x : Fin n → Fin n → (OqSL R q n).1) * Matrix.of Y = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hY i j
  have h3 : Matrix.of Y = Matrix.of fun i j => HopfAlgebra.antipode R (x i j : (OqSL R q n).1) := by
    calc Matrix.of Y
        = Matrix.of (fun i j => HopfAlgebra.antipode R (x i j : (OqSL R q n).1)) *
            Matrix.of (x : Fin n → Fin n → (OqSL R q n).1) * Matrix.of Y := by rw [h1, one_mul]
      _ = Matrix.of (fun i j => HopfAlgebra.antipode R (x i j : (OqSL R q n).1)) *
            (Matrix.of (x : Fin n → Fin n → (OqSL R q n).1) * Matrix.of Y) := mul_assoc _ _ _
      _ = Matrix.of fun i j => HopfAlgebra.antipode R (x i j : (OqSL R q n).1) := by
          rw [h2, mul_one]
  exact congrFun (congrFun h3 i) j

/-- The antipode reverses products. -/
theorem antipode_mul (a b : (OqSL R q n).1) :
    HopfAlgebra.antipode R (a * b) = HopfAlgebra.antipode R b * HopfAlgebra.antipode R a :=
  HopfAlgebra.antipode_mul_antidistrib a b

variable {B : Type v} [CommRing B] [Algebra R B]

/-- The antipode is the inversion of matrices: a point `f` with values in a commutative algebra,
composed with the antipode, has the inverse of the matrix of `f`. -/
theorem map_antipode_x (f : (OqSL R q n).1 →ₐ[R] B) :
    Matrix.of (fun i j => f (HopfAlgebra.antipode R (x i j))) =
      (Matrix.of fun i j => f (x i j))⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply, ← map_mul, ← map_sum, sum_antipode_mul_x]
  split_ifs <;> simp

end Antipode

/-! ### The antipode for `n = 2` -/

section AntipodeTwo

variable {R : Type u} [CommRing R] {q : Rˣ}

/-- The quantum cofactors of a `2 × 2` matrix `!![a, b; c, d]` are `!![d, -q b; -q⁻¹ c, a]`. -/
theorem qcofactor_two {B : Type v} [Ring B] [Algebra R B] (X : Fin 2 → Fin 2 → B) :
    qcofactor q X 0 0 = X 1 1 ∧ qcofactor q X 0 1 = -((q : R) • X 0 1) ∧
      qcofactor q X 1 0 = -((↑q⁻¹ : R) • X 1 0) ∧ qcofactor q X 1 1 = X 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [qcofactor, QuantumDeterminant.Sanity.qdet_one]

/-- For `n = 2`: `S a = d` for `a = x 0 0`. -/
theorem antipode_a (a : (OqSL R q 2).1) (ha : a = x 0 0) : HopfAlgebra.antipode R a = x 1 1 := by
  subst ha
  rw [antipode_x, (qcofactor_two _).1]

/-- For `n = 2`: `S b = -q b` for `b = x 0 1`. -/
theorem antipode_b (b : (OqSL R q 2).1) (hb : b = x 0 1) :
    HopfAlgebra.antipode R b = -((q : R) • x 0 1) := by
  subst hb
  rw [antipode_x, (qcofactor_two _).2.1]

/-- For `n = 2`: `S c = -q⁻¹ c` for `c = x 1 0`. -/
theorem antipode_c (c : (OqSL R q 2).1) (hc : c = x 1 0) :
    HopfAlgebra.antipode R c = -((↑q⁻¹ : R) • x 1 0) := by
  subst hc
  rw [antipode_x, (qcofactor_two _).2.2.1]

/-- For `n = 2`: `S d = a` for `d = x 1 1`. -/
theorem antipode_d (d : (OqSL R q 2).1) (hd : d = x 1 1) : HopfAlgebra.antipode R d = x 0 0 := by
  subst hd
  rw [antipode_x, (qcofactor_two _).2.2.2]

/-- For `n = 2` and the parameter `q ^ 2`: `S a = d`, `S d = a`, `S b = -q² b`, `S c = -q⁻² c`. -/
theorem antipode_two_sq (a b c d : (OqSL R (q ^ 2) 2).1) (ha : a = x 0 0) (hb : b = x 0 1)
    (hc : c = x 1 0) (hd : d = x 1 1) :
    HopfAlgebra.antipode R a = d ∧ HopfAlgebra.antipode R d = a ∧
      HopfAlgebra.antipode R b = -((q : R) ^ 2 • b) ∧
      HopfAlgebra.antipode R c = -((↑q⁻¹ : R) ^ 2 • c) := by
  subst ha hb hc hd
  refine ⟨antipode_a _ rfl, antipode_d _ rfl, ?_, ?_⟩
  · rw [antipode_b _ rfl, Units.val_pow_eq_pow_val]
  · rw [antipode_c _ rfl, ← inv_pow, Units.val_pow_eq_pow_val]

/-- An algebra homomorphism from `O_q(SL_2)` to `QuantumGroup.OqSL2` that matches the generators
intertwines the two antipodes. -/
theorem antipode_oqSL2 (e : (OqSL R q 2).1 →ₐ[R] OqSL2 R q) (ha : e (x 0 0) = OqSL2.a)
    (hb : e (x 0 1) = OqSL2.b) (hc : e (x 1 0) = OqSL2.c) (hd : e (x 1 1) = OqSL2.d)
    (u : (OqSL R q 2).1) :
    e (HopfAlgebra.antipode R u) = HopfAlgebra.antipode R (e u) := by
  have h : (AlgHom.op e).comp (HopfAlgebra.antipodeAlgHomOp R (OqSL R q 2).1) =
      OqSL2.antipode.comp e := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [HopfAlgebra.antipodeAlgHomOp, antipode_a, antipode_b, antipode_c, antipode_d, ha, hb,
        hc, hd, OqSL2.antipode_a, OqSL2.antipode_b, OqSL2.antipode_c, OqSL2.antipode_d,
        Units.smul_def]
  exact congrArg MulOpposite.unop (DFunLike.congr_fun h u)

/-- The square of the antipode multiplies `x 0 1` by `q ^ 2`. -/
theorem antipode_antipode_b (b : (OqSL R q 2).1) (hb : b = x 0 1) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R b) = (q : R) ^ 2 • b := by
  subst hb
  rw [antipode_b _ rfl, map_neg, map_smul, antipode_b _ rfl, smul_neg, neg_neg, smul_smul, sq]

/-- The antipode is not an involution: at `q = 2` over `ZMod 7` its square moves `x 0 1`. -/
theorem antipode_antipode_ne (b : (OqSL (ZMod 7) (⟨2, 4, rfl, rfl⟩ : (ZMod 7)ˣ) 2).1)
    (hb : b = x 0 1) :
    HopfAlgebra.antipode (ZMod 7) (HopfAlgebra.antipode (ZMod 7) b) ≠ b := by
  subst hb
  obtain ⟨f, -, h01, -, -⟩ := exists_hom_clock_shift
  rw [antipode_antipode_b _ rfl]
  intro h
  have h' := congrArg f h
  rw [map_smul, h01] at h'
  have h'' := congrFun (congrFun h' 0) 0
  revert h''
  decide

end AntipodeTwo

/-! ### The quantum determinant of the generators is alternating in the columns -/

section Alternating

variable {R : Type u} [CommRing R] {q : Rˣ} {n : ℕ}

/-- The quantum determinant of the matrix of generators with its columns taken along a sequence
`C` is `0` if a column repeats and `(-q)⁻¹` to the number of inversions of `C` if `C` is a
permutation: the relations `D_I = δ (-q)^(-ℓ(I)) D` and `D = 1` of Lauve and Taft's one-sided
quantum group hold in `O_q(SL_n)`. -/
theorem qdet_x_comp (C : Fin n → Fin n) :
    qdet q (fun i j => (x i (C j) : (OqSL R q n).1)) =
      if Function.Injective C then (-(↑q⁻¹ : R)) ^ inversions C • 1 else 0 := by
  have h := (isQMatrix_x (R := R) (q := q) (n := n)).sum_perm_prod_col C
  rw [OqSL.qdet_x] at h
  exact h

/-- For `n = 3` and the columns `(2, 1, 2)`: the relation (212′) of Lauve and Taft. -/
theorem qdet_x_three_repeat :
    (x 0 1 * x 1 0 * x 2 1 - (↑q⁻¹ : R) • (x 0 1 * x 2 0 * x 1 1)
      - (↑q⁻¹ : R) • (x 1 1 * x 0 0 * x 2 1) + (↑q⁻¹ : R) ^ 2 • (x 1 1 * x 2 0 * x 0 1)
      + (↑q⁻¹ : R) ^ 2 • (x 2 1 * x 0 0 * x 1 1)
      - (↑q⁻¹ : R) ^ 3 • (x 2 1 * x 1 0 * x 0 1) : (OqSL R q 3).1) = 0 := by
  have h := qdet_x_comp (R := R) (q := q) (![1, 0, 1] : Fin 3 → Fin 3)
  rw [QuantumDeterminant.Sanity.qdet_three, if_neg (by decide)] at h
  simpa using h

/-- For `n = 3` and the columns `(1, 3, 2)`: the relation (132′) of Lauve and Taft. -/
theorem qdet_x_three_swap :
    (x 0 0 * x 1 2 * x 2 1 - (↑q⁻¹ : R) • (x 0 0 * x 2 2 * x 1 1)
      - (↑q⁻¹ : R) • (x 1 0 * x 0 2 * x 2 1) + (↑q⁻¹ : R) ^ 2 • (x 1 0 * x 2 2 * x 0 1)
      + (↑q⁻¹ : R) ^ 2 • (x 2 0 * x 0 2 * x 1 1)
      - (↑q⁻¹ : R) ^ 3 • (x 2 0 * x 1 2 * x 0 1) : (OqSL R q 3).1) = -(↑q⁻¹ : R) • 1 := by
  have h := qdet_x_comp (R := R) (q := q) (![0, 2, 1] : Fin 3 → Fin 3)
  have hinv : inversions (![0, 2, 1] : Fin 3 → Fin 3) = 1 := by decide
  rw [QuantumDeterminant.Sanity.qdet_three, if_pos (by decide), hinv] at h
  simpa using h

end Alternating

/-! ### The transposition -/

section Transpose

variable {R : Type u} [CommRing R] {q : Rˣ} {n : ℕ}

/-- The transposition `x i j ↦ x j i` of the matrix of generators is an algebra involution `r` of
`O_q(SL_n)` and an antimorphism of coalgebras: `(r ⊗ r) ∘ Δᵒᵖ = Δ ∘ r`. For `n = 2` it fixes
`a` and `d` and exchanges `b` and `c`. -/
theorem exists_transpose :
    ∃ r : (OqSL R q n).1 →ₐ[R] (OqSL R q n).1, (∀ i j, r (x i j) = x j i) ∧
      r.comp r = AlgHom.id R (OqSL R q n).1 ∧
      (Algebra.TensorProduct.map r r).comp
          ((Algebra.TensorProduct.comm R (OqSL R q n).1 (OqSL R q n).1).toAlgHom.comp
            (Bialgebra.comulAlgHom R (OqSL R q n).1)) =
        (Bialgebra.comulAlgHom R (OqSL R q n).1).comp r := by
  refine ⟨lift (fun i j => x j i)
    (rel_iff.2 ⟨isQMatrix_x.transpose, (qdet_transpose isQMatrix_x).trans OqSL.qdet_x⟩),
    fun i j => lift_x _ _ i j, ?_, ?_⟩
  · ext i j
    simp
  · ext i j
    simp [coalgebra_comul_x]

end Transpose

end QuantumGroup.OqSL.Sanity
