import Canon.Ptolemy.BoundaryUnipotent
import Mathlib.Data.Sigma.Order
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Squared Ptolemy coordinates for `SL(n, ℂ)` modulo signs

Let `N` be the group of upper unitriangular matrices. A decoration of a representation in
`SL(n, ℂ) / {±1}` assigns cosets of `N` to the vertices of a lifted triangulation. The Ptolemy
coordinates of a tuple of cosets are the determinants of the matrices of initial columns of
representatives. They are defined up to sign, and their squares are numbers.

## Main definitions

* `Published.Ptolemy.signs n`: the group `{±1}` in `SL(n, ℂ)`.
* `Published.Ptolemy.unipotentModSigns n`: the group `N` in `SL(n, ℂ) / {±1}`.
* `Published.Ptolemy.sqCoordinate x t ht`: the square of the Ptolemy coordinate with index `t` of a
  tuple `x` of cosets of `N`.

## Main results

* `Published.Ptolemy.sqCoordinate_coset`: the square does not depend on the representatives.
* `Published.Ptolemy.sqCoordinate_edge`: the square for an edge and `n = 2`.
-/

open Matrix MatrixGroups

namespace Published.Ptolemy

variable {n k : ℕ}

/-- The subgroup of `SL(n, ℂ)` with the elements `1` and, if `n` is even, `-1`. -/
def signs (n : ℕ) : Subgroup SL(n, ℂ) where
  carrier := {a | (a : Matrix (Fin n) (Fin n) ℂ) = 1 ∨ (a : Matrix (Fin n) (Fin n) ℂ) = -1}
  one_mem' := .inl rfl
  mul_mem' := by rintro a b (ha | ha) (hb | hb) <;> simp [ha, hb]
  inv_mem' := by
    intro a ha
    have h : a * a = 1 := Subtype.ext (by rcases ha with ha | ha <;> simp [ha])
    rwa [inv_eq_of_mul_eq_one_left h]

instance : (signs n).Normal where
  conj_mem a ha b := by
    have h : b * a = a * b := Subtype.ext (by rcases ha with ha | ha <;> simp [ha])
    rwa [h, mul_inv_cancel_right]

/-- For `n = 2` the group `{±1}` is the centre, so that `SL(2, ℂ) / {±1}` is `PSL(2, ℂ)`. -/
theorem signs_two : signs 2 = Subgroup.center SL(2, ℂ) := by
  ext a
  rw [SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro (h | h)
    · exact ⟨1, one_pow _, by rw [map_one, h]⟩
    · exact ⟨-1, neg_one_sq, by rw [map_neg, map_one, h]⟩
  · rintro ⟨r, hr, h⟩
    rcases sq_eq_one_iff.1 hr with rfl | rfl
    · exact .inl (by rw [← h, map_one])
    · exact .inr (by rw [← h, map_neg, map_one])

/-- The group `PSL(2, ℂ)` is `SL(2, ℂ) / {±1}`. -/
def pslEquiv : PSL(2, ℂ) ≃* SL(2, ℂ) ⧸ signs 2 :=
  QuotientGroup.quotientMulEquivOfEq signs_two.symm

/-- The group `N` in `SL(n, ℂ) / {±1}`: the classes of the upper triangular matrices with `1`s on
the diagonal. -/
def unipotentModSigns (n : ℕ) : Subgroup (SL(n, ℂ) ⧸ signs n) :=
  (Ptolemy.unipotentSubgroup n).map (QuotientGroup.mk' _)

/-- The coset of `N` in `SL(n, ℂ) / {±1}` that a matrix represents. -/
def coset (a : SL(n, ℂ)) : (SL(n, ℂ) ⧸ signs n) ⧸ unipotentModSigns n :=
  QuotientGroup.mk (QuotientGroup.mk a)

/-- Each of finitely many natural numbers with sum `n` is at most `n`. -/
theorem le_of_sum_eq {t : Fin k → ℕ} (ht : ∑ i, t i = n) (i : Fin k) : t i ≤ n :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ht.le

/-- The first `t i` columns of the matrices `a i`. -/
def initialColumns (a : Fin k → SL(n, ℂ)) (t : Fin k → ℕ) (ht : ∑ i, t i = n) :
    Matrix (Fin n) (Σ i, Fin (t i)) ℂ :=
  of fun r c => a c.1 r (Fin.castLE (le_of_sum_eq ht c.1) c.2)

/-- The determinant of the first `t 0` columns of `a 0`, followed by the first `t 1` columns of
`a 1`, and so on. -/
def detColumns (a : Fin k → SL(n, ℂ)) (t : Fin k → ℕ) (ht : ∑ i, t i = n) : ℂ :=
  ((initialColumns a t ht).submatrix id ((finCongr ht.symm).trans finSigmaFinEquiv.symm)).det

/-- The square of the Ptolemy coordinate with index `t` of a tuple of cosets `x i = a i N` in
`SL(n, ℂ) / {±1}`, for natural numbers `t i` with sum `n`. The coordinate is the determinant of the
first `t i` columns of the matrices `a i`, and it is defined up to sign.

For an edge of a triangulation with a decorated representation and `n = 2` it is the determinant of
the vectors `a e₁` and `b e₁`, where `x = a N` and `y = b N` are the cosets at the ends of the edge.
If each coset is given in a frame at its own end, then `y` is first transported along the edge, so
that the square is `sqCoordinate ![x, g • y] ![1, 1]` for the holonomy `g` of the edge.

See more: gtz-complex-volume-sl p.24 ; gtz-complex-volume-sl p.17
See more: standard notion (C. K. Zickert, The volume and Chern–Simons invariant of a representation)
Convention: a class of nonzero numbers up to sign is given by their common square; the value is `0` for cosets that are not generic; for odd `n`, where `-1` is not in the group, it is the square of the coordinate for `SL(n, ℂ)`. -/
noncomputable def sqCoordinate (x : Fin k → (SL(n, ℂ) ⧸ signs n) ⧸ unipotentModSigns n)
    (t : Fin k → ℕ) (ht : ∑ i, t i = n) : ℂ :=
  detColumns (fun i => (x i).out.out) t ht ^ 2

/-- Two matrices with the same coset differ by an upper triangular matrix with diagonal entries
`1` or `-1`. -/
theorem exists_mul_eq {a b : SL(n, ℂ)} (h : coset a = coset b) :
    ∃ c : SL(n, ℂ), b = a * c ∧ (∀ i j, j < i → c i j = 0) ∧ ∀ i, c i i ^ 2 = 1 := by
  obtain ⟨_, ⟨u, hu, rfl⟩, hua⟩ := QuotientGroup.eq.1 h
  have hs : (u : SL(n, ℂ))⁻¹ * (a⁻¹ * b) ∈ signs n := QuotientGroup.eq.1 hua
  refine ⟨a⁻¹ * b, (mul_inv_cancel_left _ _).symm, ?_⟩
  have h1 : ∀ i, (u : SL(n, ℂ)) i i = 1 := congrFun (MonoidHom.mem_ker.1 hu)
  have h2 : ∀ i j, j < i → (u : SL(n, ℂ)) i j = 0 := fun i j hij => u.2 hij
  rw [← mul_inv_cancel_left (u : SL(n, ℂ)) (a⁻¹ * b), SpecialLinearGroup.coe_mul]
  rcases hs with hs | hs
  · rw [hs, mul_one]
    exact ⟨h2, fun i => by rw [h1, one_pow]⟩
  · rw [hs, mul_neg, mul_one]
    exact ⟨fun i j hij => by rw [neg_apply, h2 i j hij, neg_zero],
      fun i => by rw [neg_apply, h1, neg_one_sq]⟩

/-- The determinant of a block diagonal matrix with upper triangular blocks. -/
theorem det_blockDiagonal'_of_upper {t : Fin k → ℕ} {M : ∀ i, Matrix (Fin (t i)) (Fin (t i)) ℂ}
    (h : ∀ i r s, s < r → M i r s = 0) :
    (blockDiagonal' M).det = ∏ x : Σ i, Fin (t i), M x.1 x.2 x.2 := by
  let D : Matrix (Σₗ i, Fin (t i)) (Σₗ i, Fin (t i)) ℂ := (blockDiagonal' M).submatrix ofLex ofLex
  have hD : D.IsUpperTriangular := by
    rintro ⟨i, r⟩ ⟨j, s⟩ (⟨_, _, hij⟩ | ⟨_, _, hrs⟩)
    · exact blockDiagonal'_apply_ne _ _ _ hij.ne'
    · exact (blockDiagonal'_apply_eq _ _ _ _).trans (h _ _ _ hrs)
  exact (det_submatrix_equiv_self ofLex _).symm.trans ((det_of_isUpperTriangular hD).trans
    (Finset.prod_congr rfl fun i _ => blockDiagonal'_apply_eq _ _ _ _))

/-- If the matrices are multiplied on the right by upper triangular matrices with diagonal entries
`1` or `-1`, then the determinant of their initial columns is multiplied by `1` or `-1`. -/
theorem sq_detColumns_mul (a c : Fin k → SL(n, ℂ)) (t : Fin k → ℕ) (ht : ∑ i, t i = n)
    (hc : ∀ i r s, s < r → c i r s = 0) (hc' : ∀ i r, c i r r ^ 2 = 1) :
    detColumns (fun i => a i * c i) t ht ^ 2 = detColumns a t ht ^ 2 := by
  let B : ∀ i, Matrix (Fin (t i)) (Fin (t i)) ℂ := fun i =>
    (c i).1.submatrix (Fin.castLE (le_of_sum_eq ht i)) (Fin.castLE (le_of_sum_eq ht i))
  have h : initialColumns (fun i => a i * c i) t ht = initialColumns a t ht * blockDiagonal' B := by
    ext r ⟨i, s⟩
    rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp only [initialColumns, of_apply, SpecialLinearGroup.coe_mul, mul_apply, B,
        blockDiagonal'_apply_eq, submatrix_apply]
      refine (Fintype.sum_of_injective _ (Fin.castLE_injective (le_of_sum_eq ht i)) _ _
        (fun l hl => ?_) fun l => rfl).symm
      rw [hc i l _ ?_, mul_zero]
      by_contra! h
      exact hl ⟨⟨l, lt_of_le_of_lt (Fin.le_def.1 h) s.2⟩, rfl⟩
    · intro j _ hj
      exact Finset.sum_eq_zero fun l _ => by rw [blockDiagonal'_apply_ne _ _ _ hj, mul_zero]
    · simp
  have hB : (blockDiagonal' B).det ^ 2 = 1 := by
    rw [det_blockDiagonal'_of_upper (M := B) fun i r s hrs => hc i _ _ hrs, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun x _ => hc' x.1 _
  rw [detColumns, h, ← submatrix_mul_equiv _ _ _ ((finCongr ht.symm).trans finSigmaFinEquiv.symm),
    det_mul, det_submatrix_equiv_self, mul_pow, hB, mul_one, detColumns]

/-- The square of a Ptolemy coordinate does not depend on the representatives of the cosets. -/
theorem sqCoordinate_coset (a : Fin k → SL(n, ℂ)) (t : Fin k → ℕ) (ht : ∑ i, t i = n) :
    sqCoordinate (fun i => coset (a i)) t ht = detColumns a t ht ^ 2 := by
  have h : ∀ i, coset (a i) = coset (coset (a i)).out.out := fun i => by
    rw [coset, coset, QuotientGroup.out_eq', QuotientGroup.out_eq']
  choose c hc hc' hc'' using fun i => exists_mul_eq (h i)
  rw [← sq_detColumns_mul a c t ht hc' hc'', sqCoordinate]
  simp_rw [← hc]

/-- The two ends of an edge give one column each. -/
theorem sum_edge : ∑ i, ![1, 1] i = 2 :=
  Fin.sum_univ_two _

/-- The square of the Ptolemy coordinate of an edge for `n = 2`. -/
theorem sqCoordinate_edge (a b : SL(2, ℂ)) :
    sqCoordinate ![coset a, coset b] ![1, 1] sum_edge =
      (a 0 0 * b 1 0 - b 0 0 * a 1 0) ^ 2 := by
  have h' : ![coset a, coset b] = fun i => coset (![a, b] i) :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [h', sqCoordinate_coset, detColumns, det_fin_two]
  rfl

end Published.Ptolemy
