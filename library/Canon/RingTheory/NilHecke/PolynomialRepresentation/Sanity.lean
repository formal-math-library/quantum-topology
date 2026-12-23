/-
Tests for the polynomial representation of the nilHecke ring.
-/
import Canon.RingTheory.NilHecke.PolynomialRepresentation
import Canon.RingTheory.NilHecke.GradedPolynomialRing
import Canon.RingTheory.NilHecke.Idempotent

/-!
# Tests for `NilHeckeRing.polynomialRep`

* The generators act as the source says: `χ_i` multiplies by `x_i` (`polynomialRep_χ_apply`), and
  the operator `∂_j` of `u_j` satisfies `(x_j - x_{j+1}) ∂_j f = f - s_j f`
  (`sub_mul_polynomialRep_u_apply`); this equation determines `∂_j f`
  (`polynomialRep_u_apply_eq_of_sub_mul_eq`).
* Values: `∂_j x_j = 1`, `∂_j x_{j+1} = -1`, `∂_j x_k = 0` for the other variables, `∂_j c = 0`
  for an integer `c`; in two variables `∂₀ (x₀²) = x₀ + x₁` and `∂₀ (x₀ x₁) = 0`; in three
  variables `∂₀ ∂₁ ∂₀ (x₀² x₁) = 1`; `χ₀ u₀` sends `x₀` to `x₀`, and `u₀ χ₀` sends `1` to `1`.
* The operators `∂_j` satisfy the nilCoxeter relations (`polynomialRep_u_u_apply`,
  `polynomialRep_u_braid_apply`, `polynomialRep_u_comm_apply`), so the polynomial representation
  extends a representation of the nilCoxeter ring (`exists_nilCoxeterAlgebra_algHom`); they obey
  the twisted Leibniz rule (`polynomialRep_u_mul_apply`).
* Degrees: in the graded polynomial ring `P_{n+1}` every variable has degree `2`
  (`X_mem_degreeComponent`, `degreeComponent_natCast`) and a nonzero polynomial has at most one
  degree (`eq_of_mem_degreeComponent`); the generator `χ_i` acts with degree `2` and with no
  other, the generator `u_j` with degree `-2` and with no other
  (`isHomogeneousOfDegree_polynomialRep_χ_iff`, `isHomogeneousOfDegree_polynomialRep_u_iff`,
  `polynomialRep_χ_mem_polynomialComponent`, `polynomialRep_u_mem_polynomialComponent`), degrees
  add under products (`isHomogeneousOfDegree_polynomialRep_χ_mul_u`), and `χ_i + 1` has no degree
  (`not_isHomogeneousOfDegree_polynomialRep_χ_add_one`).
* The nilHecke ring: its defining relations (`χ_mul_χ`, `u_mul_u`, `u_braid`, `u_mul_u_of_lt`,
  `u_mul_χ_of_ne`, `u_mul_χ_castSucc`, `χ_castSucc_mul_u`); the generators `χ_i` are pairwise
  distinct (`χ_injective`), no `u_j` is zero (`u_ne_zero`), and the ring is not commutative
  (`u_mul_χ_castSucc_ne`).
* The ring and its representation agree with `NilHeckeAlgebra ℤ n` and
  `NilHeckeAlgebra.polynomialRep ℤ n` (`exists_algEquiv_nilHeckeAlgebra`), and `∂_j` is the
  negative of `MvPolynomial.demazure ℤ j`, which divides by `x_{j+1} - x_j`
  (`polynomialRep_u_eq_neg_demazure`).
-/

namespace NilHeckeRing

open MvPolynomial

variable {n : ℕ}

/-! ### The action of the generators -/

/-- The generator `χ_i` acts on a polynomial as multiplication by the variable `x_i`. -/
theorem polynomialRep_χ_apply (i : Fin (n + 1)) (f : MvPolynomial (Fin (n + 1)) ℤ) :
    polynomialRep n (χ i) f = X i * f := by
  rw [polynomialRep_χ, LinearMap.mulLeft_apply]

/-- The generator `χ_i` sends the polynomial `1` to the variable `x_i`. -/
theorem polynomialRep_χ_one (i : Fin (n + 1)) : polynomialRep n (χ i) 1 = X i := by
  rw [polynomialRep_χ_apply, mul_one]

/-- The operator `∂_j` by which `u_j` acts satisfies `(x_j - x_{j+1}) ∂_j f = f - s_j f`, where
`s_j f` is `f` with the variables `x_j` and `x_{j+1}` exchanged. -/
theorem sub_mul_polynomialRep_u_apply (j : Fin n) (f : MvPolynomial (Fin (n + 1)) ℤ) :
    (X j.castSucc - X j.succ) * polynomialRep n (u j) f =
      f - rename (Equiv.swap j.castSucc j.succ) f := by
  rw [polynomialRep_u]
  exact Soergel.demazure_spec _ _ f

/-- The quotient `(f - s_j f) / (x_j - x_{j+1})` is unique: a polynomial `g` with
`(x_j - x_{j+1}) g = f - s_j f` is the value at `f` of the operator by which `u_j` acts. -/
theorem polynomialRep_u_apply_eq_of_sub_mul_eq (j : Fin n) {f g : MvPolynomial (Fin (n + 1)) ℤ}
    (h : (X j.castSucc - X j.succ) * g = f - rename (Equiv.swap j.castSucc j.succ) f) :
    polynomialRep n (u j) f = g := by
  rw [polynomialRep_u]
  exact Soergel.demazure_eq_of_mul_eq Fin.castSucc_lt_succ.ne h

/-! ### Values -/

/-- `∂_j x_j = 1`. -/
theorem polynomialRep_u_X_castSucc (j : Fin n) : polynomialRep n (u j) (X j.castSucc) = 1 :=
  polynomialRep_u_apply_eq_of_sub_mul_eq j (by rw [rename_X, Equiv.swap_apply_left, mul_one])

/-- `∂_j x_{j+1} = -1`. -/
theorem polynomialRep_u_X_succ (j : Fin n) : polynomialRep n (u j) (X j.succ) = -1 :=
  polynomialRep_u_apply_eq_of_sub_mul_eq j (by rw [rename_X, Equiv.swap_apply_right]; ring)

/-- `∂_j x_k = 0` for a variable `x_k` other than `x_j` and `x_{j+1}`. -/
theorem polynomialRep_u_X_of_ne (j : Fin n) {k : Fin (n + 1)} (h₁ : k ≠ j.castSucc)
    (h₂ : k ≠ j.succ) : polynomialRep n (u j) (X k) = 0 :=
  polynomialRep_u_apply_eq_of_sub_mul_eq j
    (by rw [rename_X, Equiv.swap_apply_of_ne_of_ne h₁ h₂, sub_self, mul_zero])

/-- `∂_j c = 0` for an integer `c`. -/
theorem polynomialRep_u_C (j : Fin n) (c : ℤ) : polynomialRep n (u j) (C c) = 0 :=
  polynomialRep_u_apply_eq_of_sub_mul_eq j (by rw [rename_C, sub_self, mul_zero])

/-- In two variables, `∂₀ (x₀²) = x₀ + x₁`. -/
theorem polynomialRep_u_X_zero_sq :
    polynomialRep 1 (u 0) (X 0 ^ 2) = (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) :=
  polynomialRep_u_apply_eq_of_sub_mul_eq 0 (by
    rw [map_pow, rename_X]
    change (X 0 - X 1) * (X 0 + X 1) = X 0 ^ 2 - X (Equiv.swap (0 : Fin 2) 1 0) ^ 2
    rw [Equiv.swap_apply_left]
    ring)

/-- In two variables, `∂₀ (x₀ x₁) = 0`: the polynomial `x₀ x₁` is symmetric. -/
theorem polynomialRep_u_X_zero_mul_X_one :
    polynomialRep 1 (u 0) (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) = 0 :=
  polynomialRep_u_apply_eq_of_sub_mul_eq 0 (by
    rw [map_mul, rename_X, rename_X]
    change (X 0 - X 1) * 0 = X 0 * X 1 - X (Equiv.swap (0 : Fin 2) 1 0) * X (Equiv.swap 0 1 1)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring)

/-- In three variables, `∂₀ ∂₁ ∂₀ (x₀² x₁) = 1`: the element `u₀ u₁ u₀` of the longest
permutation sends the staircase monomial to `1`. -/
theorem polynomialRep_u_u_u_staircase :
    polynomialRep 2 (u 0 * u 1 * u 0) (X 0 ^ 2 * X 1 : MvPolynomial (Fin 3) ℤ) = 1 := by
  have h₁ : polynomialRep 2 (u 0) (X 0 ^ 2 * X 1 : MvPolynomial (Fin 3) ℤ) = X 0 * X 1 :=
    polynomialRep_u_apply_eq_of_sub_mul_eq 0 (by
      rw [map_mul, map_pow, rename_X, rename_X]
      change (X 0 - X 1) * (X 0 * X 1) =
        X 0 ^ 2 * X 1 - X (Equiv.swap (0 : Fin 3) 1 0) ^ 2 * X (Equiv.swap 0 1 1)
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring)
  have h₂ : polynomialRep 2 (u 1) (X 0 * X 1 : MvPolynomial (Fin 3) ℤ) = X 0 :=
    polynomialRep_u_apply_eq_of_sub_mul_eq 1 (by
      rw [map_mul, rename_X, rename_X]
      change (X 1 - X 2) * X 0 =
        X 0 * X 1 - X (Equiv.swap (1 : Fin 3) 2 0) * X (Equiv.swap 1 2 1)
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      ring)
  have h₃ : polynomialRep 2 (u 0) (X 0 : MvPolynomial (Fin 3) ℤ) = 1 :=
    polynomialRep_u_X_castSucc 0
  rw [map_mul (polynomialRep 2) (u 0 * u 1), map_mul (polynomialRep 2) (u 0),
    Module.End.mul_apply, Module.End.mul_apply, h₁, h₂, h₃]

/-- In two variables, `χ₀ u₀` sends `x₀` to `x₀`. -/
theorem polynomialRep_χ_mul_u_X_zero :
    polynomialRep 1 (χ 0 * u 0) (X 0 : MvPolynomial (Fin 2) ℤ) = X 0 := by
  rw [map_mul, Module.End.mul_apply, polynomialRep_χ_apply]
  have h : polynomialRep 1 (u 0) (X 0 : MvPolynomial (Fin 2) ℤ) = 1 := polynomialRep_u_X_castSucc 0
  rw [h, mul_one]

/-- In two variables, `u₀ χ₀` sends `1` to `1`, while `χ₀ u₀` sends `1` to `0`. -/
theorem polynomialRep_u_mul_χ_one :
    polynomialRep 1 (u 0 * χ 0) (1 : MvPolynomial (Fin 2) ℤ) = 1 ∧
      polynomialRep 1 (χ 0 * u 0) (1 : MvPolynomial (Fin 2) ℤ) = 0 := by
  have h : polynomialRep 1 (u 0) (X 0 : MvPolynomial (Fin 2) ℤ) = 1 := polynomialRep_u_X_castSucc 0
  have h' : polynomialRep 1 (u 0) (1 : MvPolynomial (Fin 2) ℤ) = 0 := polynomialRep_u_C 0 1
  constructor
  · rw [map_mul, Module.End.mul_apply, polynomialRep_χ_one, h]
  · rw [map_mul, Module.End.mul_apply, h', map_zero]

/-! ### The nilHecke ring -/

/-- The generators `χ_i` commute with one another. -/
theorem χ_mul_χ (i k : Fin (n + 1)) : (χ i * χ k : NilHeckeRing n) = χ k * χ i := by
  rw [χ, χ, ← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel ℤ (Or.inl ⟨i, k, rfl, rfl⟩)

/-- `u_j² = 0`. -/
theorem u_mul_u (j : Fin n) : (u j * u j : NilHeckeRing n) = 0 := by
  rw [u, ← map_mul, ← map_zero (RingQuot.mkAlgHom ℤ (Rel n))]
  exact RingQuot.mkAlgHom_rel ℤ (Or.inr (Or.inl ⟨j, rfl, rfl⟩))

/-- The braid relation `u_j u_{j+1} u_j = u_{j+1} u_j u_{j+1}`. -/
theorem u_braid (j k : Fin n) (h : (k : ℕ) = j + 1) :
    (u j * u k * u j : NilHeckeRing n) = u k * u j * u k := by
  rw [u, u, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel ℤ (Or.inr (Or.inr (Or.inl ⟨j, k, h, rfl, rfl⟩)))

/-- `u_j u_k = u_k u_j` when `j + 1 < k`. -/
theorem u_mul_u_of_lt (j k : Fin n) (h : (j : ℕ) + 1 < k) :
    (u j * u k : NilHeckeRing n) = u k * u j := by
  rw [u, u, ← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel ℤ (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, k, h, rfl, rfl⟩))))

/-- `u_j u_k = u_k u_j` when `|j - k| > 1`. -/
theorem u_mul_u_of_one_lt_abs_sub (j k : Fin n) (h : 1 < |((j : ℕ) : ℤ) - ((k : ℕ) : ℤ)|) :
    (u j * u k : NilHeckeRing n) = u k * u j := by
  rcases lt_abs.1 h with h | h
  · exact (u_mul_u_of_lt k j (by omega)).symm
  · exact u_mul_u_of_lt j k (by omega)

/-- `u_j` commutes with `χ_k` for `k` other than `j` and `j + 1`. -/
theorem u_mul_χ_of_ne (j : Fin n) (k : Fin (n + 1)) (h₁ : k ≠ j.castSucc) (h₂ : k ≠ j.succ) :
    (u j * χ k : NilHeckeRing n) = χ k * u j := by
  rw [u, χ, ← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel ℤ
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, k, h₁, h₂, rfl, rfl⟩)))))

/-- `u_j χ_j = 1 + χ_{j+1} u_j`. -/
theorem u_mul_χ_castSucc (j : Fin n) :
    (u j * χ j.castSucc : NilHeckeRing n) = 1 + χ j.succ * u j := by
  rw [u, χ, χ, ← map_mul, ← map_mul, ← map_one (RingQuot.mkAlgHom ℤ (Rel n)), ← map_add]
  exact RingQuot.mkAlgHom_rel ℤ
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl, rfl⟩))))))

/-- `χ_j u_j = 1 + u_j χ_{j+1}`. -/
theorem χ_castSucc_mul_u (j : Fin n) :
    (χ j.castSucc * u j : NilHeckeRing n) = 1 + u j * χ j.succ := by
  rw [u, χ, χ, ← map_mul, ← map_mul, ← map_one (RingQuot.mkAlgHom ℤ (Rel n)), ← map_add]
  exact RingQuot.mkAlgHom_rel ℤ
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl, rfl⟩))))))

/-- The generators `χ_i` are pairwise distinct. -/
theorem χ_injective : Function.Injective (χ : Fin (n + 1) → NilHeckeRing n) := fun i k h => by
  have h' : polynomialRep n (χ i) 1 = polynomialRep n (χ k) 1 := by rw [h]
  rw [polynomialRep_χ_one, polynomialRep_χ_one] at h'
  exact X_injective h'

/-- No generator `u_j` is zero. -/
theorem u_ne_zero (j : Fin n) : (u j : NilHeckeRing n) ≠ 0 := fun h => by
  have h' := polynomialRep_u_X_castSucc j
  rw [h, map_zero, LinearMap.zero_apply] at h'
  exact zero_ne_one h'

/-- The nilHecke ring is not commutative: `u_j χ_j ≠ χ_j u_j`. -/
theorem u_mul_χ_castSucc_ne (j : Fin n) :
    (u j * χ j.castSucc : NilHeckeRing n) ≠ χ j.castSucc * u j := fun h => by
  have h' : polynomialRep n (u j * χ j.castSucc) 1 = polynomialRep n (χ j.castSucc * u j) 1 := by
    rw [h]
  have h0 : polynomialRep n (u j) 1 = 0 := polynomialRep_u_C j 1
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, polynomialRep_χ_one,
    polynomialRep_u_X_castSucc, h0, map_zero] at h'
  exact one_ne_zero h'

/-! ### The nilCoxeter relations, the Leibniz rule and symmetric polynomials -/

/-- `∂_j ∂_j = 0`. -/
theorem polynomialRep_u_u_apply (j : Fin n) (f : MvPolynomial (Fin (n + 1)) ℤ) :
    polynomialRep n (u j) (polynomialRep n (u j) f) = 0 := by
  rw [← Module.End.mul_apply, ← map_mul, u_mul_u, map_zero, LinearMap.zero_apply]

/-- `∂_j ∂_{j+1} ∂_j = ∂_{j+1} ∂_j ∂_{j+1}`. -/
theorem polynomialRep_u_braid_apply (j k : Fin n) (h : (k : ℕ) = j + 1)
    (f : MvPolynomial (Fin (n + 1)) ℤ) :
    polynomialRep n (u j) (polynomialRep n (u k) (polynomialRep n (u j) f)) =
      polynomialRep n (u k) (polynomialRep n (u j) (polynomialRep n (u k) f)) := by
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
    ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, u_braid j k h]

/-- `∂_j ∂_k = ∂_k ∂_j` when `|j - k| > 1`. -/
theorem polynomialRep_u_comm_apply (j k : Fin n) (h : 1 < |((j : ℕ) : ℤ) - ((k : ℕ) : ℤ)|)
    (f : MvPolynomial (Fin (n + 1)) ℤ) :
    polynomialRep n (u j) (polynomialRep n (u k) f) =
      polynomialRep n (u k) (polynomialRep n (u j) f) := by
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
    u_mul_u_of_one_lt_abs_sub j k h]

/-- The twisted Leibniz rule `∂_j (f g) = ∂_j f · g + s_j f · ∂_j g`. -/
theorem polynomialRep_u_mul_apply (j : Fin n) (f g : MvPolynomial (Fin (n + 1)) ℤ) :
    polynomialRep n (u j) (f * g) = polynomialRep n (u j) f * g +
      rename (Equiv.swap j.castSucc j.succ) f * polynomialRep n (u j) g := by
  rw [polynomialRep_u]
  exact Soergel.demazure_mul Fin.castSucc_lt_succ.ne f g

/-- The kernel of `∂_j` consists of the polynomials which are symmetric in `x_j` and
`x_{j+1}`. -/
theorem polynomialRep_u_apply_eq_zero_iff (j : Fin n) (f : MvPolynomial (Fin (n + 1)) ℤ) :
    polynomialRep n (u j) f = 0 ↔ rename (Equiv.swap j.castSucc j.succ) f = f := by
  constructor
  · intro h
    have h' := sub_mul_polynomialRep_u_apply j f
    rw [h, mul_zero] at h'
    exact (sub_eq_zero.1 h'.symm).symm
  · intro h
    exact polynomialRep_u_apply_eq_of_sub_mul_eq j (by rw [h, sub_self, mul_zero])

/-- The values of `∂_j` are symmetric in `x_j` and `x_{j+1}`. -/
theorem rename_swap_polynomialRep_u_apply (j : Fin n) (f : MvPolynomial (Fin (n + 1)) ℤ) :
    rename (Equiv.swap j.castSucc j.succ) (polynomialRep n (u j) f) = polynomialRep n (u j) f :=
  (polynomialRep_u_apply_eq_zero_iff j _).1 (polynomialRep_u_u_apply j f)

/-- Every polynomial `g` which is symmetric in `x_j` and `x_{j+1}` is a value of `∂_j`, namely
`g = ∂_j (x_j g)`. -/
theorem polynomialRep_u_X_castSucc_mul (j : Fin n) {g : MvPolynomial (Fin (n + 1)) ℤ}
    (hg : rename (Equiv.swap j.castSucc j.succ) g = g) :
    polynomialRep n (u j) (X j.castSucc * g) = g := by
  rw [polynomialRep_u_mul_apply, polynomialRep_u_X_castSucc,
    (polynomialRep_u_apply_eq_zero_iff j g).2 hg, mul_zero, add_zero, one_mul]

/-! ### Degrees -/

/-- For a natural number `d`, the polynomials of degree `d` form the component of degree `d` of
the graded polynomial ring `P_{n+1}` (`NilHecke.gradedPolynomialRing`). -/
theorem degreeComponent_natCast (d : ℕ) :
    degreeComponent n d = NilHecke.polynomialComponent (n + 1) d := by
  rw [degreeComponent, if_pos (Int.natCast_nonneg d), Int.toNat_natCast]

/-- Only the zero polynomial has a negative degree. -/
theorem degreeComponent_of_neg {e : ℤ} (he : e < 0) : degreeComponent n e = ⊥ := by
  rw [degreeComponent, if_neg (by omega)]

/-- The constant polynomial `1` has degree `0`. -/
theorem one_mem_degreeComponent : (1 : MvPolynomial (Fin (n + 1)) ℤ) ∈ degreeComponent n 0 := by
  rw [degreeComponent, if_pos le_rfl]
  exact isWeightedHomogeneous_one ℤ (fun _ : Fin (n + 1) => 2)

/-- Every variable has degree `2`. -/
theorem X_mem_degreeComponent (i : Fin (n + 1)) :
    (X i : MvPolynomial (Fin (n + 1)) ℤ) ∈ degreeComponent n 2 := by
  rw [degreeComponent, if_pos (by norm_num)]
  exact isWeightedHomogeneous_X ℤ (fun _ : Fin (n + 1) => 2) i

/-- A nonzero polynomial has at most one degree. -/
theorem eq_of_mem_degreeComponent {f : MvPolynomial (Fin (n + 1)) ℤ} (hf : f ≠ 0) {d e : ℤ}
    (hd : f ∈ degreeComponent n d) (he : f ∈ degreeComponent n e) : d = e := by
  by_cases hd0 : 0 ≤ d
  · by_cases he0 : 0 ≤ e
    · rw [degreeComponent, if_pos hd0] at hd
      rw [degreeComponent, if_pos he0] at he
      have h : d.toNat = e.toNat :=
        IsWeightedHomogeneous.inj_right hf hd he
      omega
    · rw [degreeComponent, if_neg he0, Submodule.mem_bot] at he
      exact absurd he hf
  · rw [degreeComponent, if_neg hd0, Submodule.mem_bot] at hd
    exact absurd hd hf

/-- The generator `χ_i` acts by an operator homogeneous of degree `2`. -/
theorem isHomogeneousOfDegree_polynomialRep_χ (i : Fin (n + 1)) :
    IsHomogeneousOfDegree (polynomialRep n (χ i)) 2 :=
  (gradedPolynomialRep n).2.1 i

/-- The generator `u_j` acts by an operator homogeneous of degree `-2`. -/
theorem isHomogeneousOfDegree_polynomialRep_u (j : Fin n) :
    IsHomogeneousOfDegree (polynomialRep n (u j)) (-2) :=
  (gradedPolynomialRep n).2.2 j

/-- The degree `2` of `χ_i` is its only degree. -/
theorem isHomogeneousOfDegree_polynomialRep_χ_iff (i : Fin (n + 1)) (k : ℤ) :
    IsHomogeneousOfDegree (polynomialRep n (χ i)) k ↔ k = 2 := by
  refine ⟨fun h => ?_, fun h => h ▸ isHomogeneousOfDegree_polynomialRep_χ i⟩
  have h₁ := h 0 1 one_mem_degreeComponent
  rw [polynomialRep_χ_one] at h₁
  have := eq_of_mem_degreeComponent (X_ne_zero i) h₁ (X_mem_degreeComponent i)
  omega

/-- The degree `-2` of `u_j` is its only degree. -/
theorem isHomogeneousOfDegree_polynomialRep_u_iff (j : Fin n) (k : ℤ) :
    IsHomogeneousOfDegree (polynomialRep n (u j)) k ↔ k = -2 := by
  refine ⟨fun h => ?_, fun h => h ▸ isHomogeneousOfDegree_polynomialRep_u j⟩
  have h₁ := h 2 (X j.castSucc) (X_mem_degreeComponent _)
  rw [polynomialRep_u_X_castSucc] at h₁
  have := eq_of_mem_degreeComponent one_ne_zero h₁ one_mem_degreeComponent
  omega

/-- The identity operator is homogeneous of degree `0`. -/
theorem isHomogeneousOfDegree_one :
    IsHomogeneousOfDegree (1 : Module.End ℤ (MvPolynomial (Fin (n + 1)) ℤ)) 0 := by
  intro e f hf
  rwa [Module.End.one_apply, add_zero]

/-- The degrees of homogeneous operators add under composition. -/
theorem IsHomogeneousOfDegree.mul {S T : Module.End ℤ (MvPolynomial (Fin (n + 1)) ℤ)} {k l : ℤ}
    (hS : IsHomogeneousOfDegree S k) (hT : IsHomogeneousOfDegree T l) :
    IsHomogeneousOfDegree (S * T) (k + l) := by
  intro e f hf
  rw [Module.End.mul_apply, show e + (k + l) = e + l + k by ring]
  exact hS _ _ (hT e f hf)

/-- The element `χ_i u_j` of the nilHecke ring acts by an operator homogeneous of degree `0`. -/
theorem isHomogeneousOfDegree_polynomialRep_χ_mul_u (i : Fin (n + 1)) (j : Fin n) :
    IsHomogeneousOfDegree (polynomialRep n (χ i * u j)) 0 := by
  rw [map_mul]
  exact (isHomogeneousOfDegree_polynomialRep_χ i).mul (isHomogeneousOfDegree_polynomialRep_u j)

/-- Something that is not homogeneous: the element `χ_i + 1` of the nilHecke ring acts as
multiplication by `x_i + 1`, which sends `1` to a sum of polynomials of the degrees `2` and `0`,
so it has no degree. -/
theorem not_isHomogeneousOfDegree_polynomialRep_χ_add_one (i : Fin (n + 1)) (k : ℤ) :
    ¬ IsHomogeneousOfDegree (polynomialRep n (χ i + 1)) k := by
  intro h
  have h₁ := h 0 1 one_mem_degreeComponent
  rw [map_add, map_one (polynomialRep n), LinearMap.add_apply, polynomialRep_χ_one,
    Module.End.one_apply, zero_add] at h₁
  have hk : 0 ≤ k := by
    by_contra hk
    rw [degreeComponent, if_neg hk, Submodule.mem_bot] at h₁
    have h₂ := congrArg (coeff (0 : Fin (n + 1) →₀ ℕ)) h₁
    rw [coeff_add, coeff_zero_X, coeff_zero_one, zero_add, coeff_zero] at h₂
    exact one_ne_zero h₂
  rw [degreeComponent, if_pos hk] at h₁
  have h0 : Finsupp.weight (fun _ : Fin (n + 1) => 2) (0 : Fin (n + 1) →₀ ℕ) = k.toNat :=
    h₁ (by rw [coeff_add, coeff_zero_X, coeff_zero_one, zero_add]; exact one_ne_zero)
  have hc : coeff (Finsupp.single i 1) (X i + 1 : MvPolynomial (Fin (n + 1)) ℤ) ≠ 0 := by
    rw [coeff_add, coeff_one,
      if_neg fun h0 => (one_ne_zero : (1 : ℕ) ≠ 0) (Finsupp.single_eq_zero.1 h0.symm),
      add_zero, coeff_X, if_pos rfl]
    exact one_ne_zero
  have h2 : Finsupp.weight (fun _ : Fin (n + 1) => 2) (Finsupp.single i 1) = k.toNat := h₁ hc
  rw [map_zero] at h0
  rw [Finsupp.weight_single, ← h0] at h2
  exact absurd h2 (by norm_num)

/-- The generator `χ_i` raises degrees by `2` in the graded polynomial ring `P_{n+1}`. -/
theorem polynomialRep_χ_mem_polynomialComponent (i : Fin (n + 1)) {d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℤ} (hf : f ∈ NilHecke.polynomialComponent (n + 1) d) :
    polynomialRep n (χ i) f ∈ NilHecke.polynomialComponent (n + 1) (d + 2) := by
  rw [← degreeComponent_natCast] at hf ⊢
  exact isHomogeneousOfDegree_polynomialRep_χ i _ f hf

/-- The generator `u_j` lowers degrees by `2` in the graded polynomial ring `P_{n+1}`. -/
theorem polynomialRep_u_mem_polynomialComponent (j : Fin n) {d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℤ} (hf : f ∈ NilHecke.polynomialComponent (n + 1) (d + 2)) :
    polynomialRep n (u j) f ∈ NilHecke.polynomialComponent (n + 1) d := by
  rw [← degreeComponent_natCast] at hf ⊢
  have h := isHomogeneousOfDegree_polynomialRep_u j _ f hf
  rwa [show ((d + 2 : ℕ) : ℤ) + -2 = d by push_cast; ring] at h

/-- The generator `u_j` kills the polynomials of degree `0`. -/
theorem polynomialRep_u_eq_zero_of_mem_polynomialComponent_zero (j : Fin n)
    {f : MvPolynomial (Fin (n + 1)) ℤ} (hf : f ∈ NilHecke.polynomialComponent (n + 1) 0) :
    polynomialRep n (u j) f = 0 := by
  rw [← degreeComponent_natCast] at hf
  have h := isHomogeneousOfDegree_polynomialRep_u j _ f hf
  rwa [degreeComponent_of_neg (by norm_num), Submodule.mem_bot] at h

/-! ### Agreement with the other nilHecke declarations of the library -/

/-- The operator by which `u_j` acts is the negative of `MvPolynomial.demazure ℤ j`, the operator
`f ↦ (f - s_j f) / (x_{j+1} - x_j)`, and so it is `MvPolynomial.divDiff ℤ j`. -/
theorem polynomialRep_u_eq_neg_demazure (j : Fin n) :
    polynomialRep n (u j) = -MvPolynomial.demazure ℤ j ∧
      polynomialRep n (u j) = MvPolynomial.divDiff ℤ j := by
  have h : polynomialRep n (u j) = -MvPolynomial.demazure ℤ j := by
    refine LinearMap.ext fun f => ?_
    have hex : ∃ g, (X j.succ - X j.castSucc) * g = f - rename (Equiv.Perm.coxeterGen n j) f :=
      ⟨-polynomialRep n (u j) f, by
        have h := sub_mul_polynomialRep_u_apply j f
        rw [show Equiv.Perm.coxeterGen n j = Equiv.swap j.castSucc j.succ from rfl]
        linear_combination h⟩
    have hspec : (X j.succ - X j.castSucc) * MvPolynomial.demazure ℤ j f =
        f - rename (Equiv.Perm.coxeterGen n j) f := Classical.epsilon_spec hex
    refine polynomialRep_u_apply_eq_of_sub_mul_eq j ?_
    rw [LinearMap.neg_apply, show Equiv.swap j.castSucc j.succ = Equiv.Perm.coxeterGen n j from rfl]
    linear_combination hspec
  exact ⟨h, h⟩

/-- The polynomial representation extends a representation of the nilCoxeter ring: there is a
ring homomorphism from `NilCoxeterAlgebra ℤ n` to the nilHecke ring which sends the generator
`T_j` to `u_j`, and the polynomial representation restricts along it to
`MvPolynomial.nilCoxeterAction ℤ`, in which `T_j` acts as the divided difference operator. -/
theorem exists_nilCoxeterAlgebra_algHom (n : ℕ) :
    ∃ φ : NilCoxeterAlgebra ℤ n →ₐ[ℤ] NilHeckeRing n,
      (∀ j : Fin n, φ (NilCoxeterAlgebra.T ℤ j) = u j) ∧
        (polynomialRep n).comp φ = MvPolynomial.nilCoxeterAction ℤ := by
  have hrel : ∀ ⦃x y : FreeAlgebra ℤ (Fin n)⦄, NilCoxeterAlgebra.Rel ℤ n x y →
      FreeAlgebra.lift ℤ (fun j : Fin n => (u j : NilHeckeRing n)) x =
        FreeAlgebra.lift ℤ (fun j : Fin n => (u j : NilHeckeRing n)) y := by
    rintro _ _ (⟨j⟩ | ⟨j, k, h⟩ | ⟨j, k, h⟩)
    · simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, u_mul_u]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, u_mul_u_of_lt j k h]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, u_braid j k h]
  refine ⟨RingQuot.liftAlgHom ℤ ⟨FreeAlgebra.lift ℤ fun j : Fin n => (u j : NilHeckeRing n), hrel⟩,
    fun j => ?_, ?_⟩
  · rw [NilCoxeterAlgebra.T, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  · refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun j => ?_))
    simp only [Function.comp_apply, AlgHom.comp_apply, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply, MvPolynomial.nilCoxeterAction]
    exact (polynomialRep_u_eq_neg_demazure j).2

/-- The nilHecke ring and its polynomial representation agree with `NilHeckeAlgebra ℤ n` and
`NilHeckeAlgebra.polynomialRep ℤ n`: there is an isomorphism of rings which matches the
generators `χ_i` and `u_j` with `NilHeckeAlgebra.x ℤ i` and `NilHeckeAlgebra.u ℤ j` and
intertwines the two representations. -/
theorem exists_algEquiv_nilHeckeAlgebra (n : ℕ) :
    ∃ e : NilHeckeRing n ≃ₐ[ℤ] NilHeckeAlgebra ℤ n,
      (∀ i : Fin (n + 1), e (χ i) = NilHeckeAlgebra.x ℤ i) ∧
        (∀ j : Fin n, e (u j) = NilHeckeAlgebra.u ℤ j) ∧
          ∀ a : NilHeckeRing n, NilHeckeAlgebra.polynomialRep ℤ n (e a) = polynomialRep n a := by
  have h₁ : ∀ ⦃x y : FreeAlgebra ℤ (Fin (n + 1) ⊕ Fin n)⦄, Rel n x y →
      RingQuot.mkAlgHom ℤ (NilHeckeAlgebra.Rel ℤ n) x =
        RingQuot.mkAlgHom ℤ (NilHeckeAlgebra.Rel ℤ n) y := by
    rintro _ _ (⟨i, k, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨j, k, h, rfl, rfl⟩ | ⟨j, k, h, rfl, rfl⟩ |
      ⟨j, k, h, h', rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩)
    · exact RingQuot.mkAlgHom_rel ℤ (NilHeckeAlgebra.Rel.x_comm i k)
    · exact RingQuot.mkAlgHom_rel ℤ (NilHeckeAlgebra.Rel.u_sq j)
    · exact RingQuot.mkAlgHom_rel ℤ (NilHeckeAlgebra.Rel.u_braid j k h)
    · exact RingQuot.mkAlgHom_rel ℤ (NilHeckeAlgebra.Rel.u_comm j k h)
    · exact RingQuot.mkAlgHom_rel ℤ (NilHeckeAlgebra.Rel.u_x_comm j k h h')
    · exact (RingQuot.mkAlgHom_rel ℤ (NilHeckeAlgebra.Rel.u_x j)).trans
        (congrArg _ (add_comm _ _))
    · exact (RingQuot.mkAlgHom_rel ℤ (NilHeckeAlgebra.Rel.x_u j)).trans
        (congrArg _ (add_comm _ _))
  have h₂ : ∀ ⦃x y : FreeAlgebra ℤ (Fin (n + 1) ⊕ Fin n)⦄, NilHeckeAlgebra.Rel ℤ n x y →
      RingQuot.mkAlgHom ℤ (Rel n) x = RingQuot.mkAlgHom ℤ (Rel n) y := by
    rintro _ _ (⟨i, k⟩ | ⟨j⟩ | ⟨j, k, h⟩ | ⟨j, k, h⟩ | ⟨j, k, h, h'⟩ | ⟨j⟩ | ⟨j⟩)
    · rw [map_mul, map_mul]
      exact χ_mul_χ i k
    · rw [map_mul, map_zero]
      exact u_mul_u j
    · rw [map_mul, map_mul]
      exact u_mul_u_of_lt j k h
    · rw [map_mul, map_mul, map_mul, map_mul]
      exact u_braid j k h
    · rw [map_mul, map_mul]
      exact u_mul_χ_of_ne j k h h'
    · rw [map_mul, map_add, map_mul, map_one]
      exact (χ_castSucc_mul_u j).trans (add_comm _ _)
    · rw [map_mul, map_add, map_mul, map_one]
      exact (u_mul_χ_castSucc j).trans (add_comm _ _)
  let f : NilHeckeRing n →ₐ[ℤ] NilHeckeAlgebra ℤ n :=
    RingQuot.liftAlgHom ℤ ⟨RingQuot.mkAlgHom ℤ (NilHeckeAlgebra.Rel ℤ n), h₁⟩
  let g : NilHeckeAlgebra ℤ n →ₐ[ℤ] NilHeckeRing n :=
    RingQuot.liftAlgHom ℤ ⟨RingQuot.mkAlgHom ℤ (Rel n), h₂⟩
  have hf : ∀ x, f (RingQuot.mkAlgHom ℤ (Rel n) x) =
      RingQuot.mkAlgHom ℤ (NilHeckeAlgebra.Rel ℤ n) x := fun x =>
    RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ x
  have hg : ∀ x, g (RingQuot.mkAlgHom ℤ (NilHeckeAlgebra.Rel ℤ n) x) =
      RingQuot.mkAlgHom ℤ (Rel n) x := fun x =>
    RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ x
  have hfg : f.comp g = AlgHom.id ℤ _ :=
    RingQuot.ringQuot_ext' _ _ _ (AlgHom.ext fun x => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hg, hf, AlgHom.id_comp])
  have hgf : g.comp f = AlgHom.id ℤ _ :=
    RingQuot.ringQuot_ext' _ _ _ (AlgHom.ext fun x => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hf, hg, AlgHom.id_comp])
  have hrep : (NilHeckeAlgebra.polynomialRep ℤ n).comp f = polynomialRep n := by
    refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun s => ?_))
    rcases s with i | j
    · change NilHeckeAlgebra.polynomialRep ℤ n (f (χ i)) = polynomialRep n (χ i)
      rw [χ, hf, NilHeckeAlgebra.polynomialRep, RingQuot.liftAlgHom_mkAlgHom_apply,
        ← χ, polynomialRep_χ]
      exact FreeAlgebra.lift_ι_apply _ _
    · change NilHeckeAlgebra.polynomialRep ℤ n (f (u j)) = polynomialRep n (u j)
      rw [u, hf, NilHeckeAlgebra.polynomialRep, RingQuot.liftAlgHom_mkAlgHom_apply,
        ← u, (polynomialRep_u_eq_neg_demazure j).2]
      exact FreeAlgebra.lift_ι_apply _ _
  exact ⟨AlgEquiv.ofAlgHom f g hfg hgf, fun i => hf _, fun j => hf _,
    fun a => AlgHom.congr_fun hrep a⟩

end NilHeckeRing
