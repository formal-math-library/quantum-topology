import Canon.Published.Subfactor.ImplementedExpectation
import Canon.Algebra.Algebra.Subalgebra.ConditionalExpectation
import Canon.Lemmas.Subfactor.JonesTowerStructure
import Mathlib

/-!
# Tests for the conditional expectation implemented by an element

Let `E` be the conditional expectation of `B` onto `A` implemented by `e`.

* `E b` is the only element `a` of `A` with `e * b * e = a * e`.
* `E` is a map of `A`-bimodules. It fixes `A` if `e` is idempotent, and multiplies it by `δ` if
  `e * e = δ • e`.
* Every conditional expectation is implemented by an element: by itself, in the algebra of the
  linear endomorphisms of `B`.
* The Jones projections of a subfactor of finite index implement the conditional expectations
  between the levels of its tower that preserve the trace.
* For the scalars in the diagonal matrices of size two over `ℚ` and the matrix `e` with all entries
  `1`, the value of `E` at a diagonal matrix is the sum of its entries; for `e / 2` it is their mean
  value.
* Neither the unit nor zero implements a conditional expectation of the diagonal matrices onto the
  scalars. An invertible matrix that is not central implements no conditional expectation of the
  algebra of all matrices onto itself.
-/

namespace Published.Subfactor

namespace ImplementedExpectationSanity

section General

variable {R C : Type*} [CommSemiring R] [Semiring C] [Algebra R C] {A B : Subalgebra R C} {e : C}

/-- The defining property of the conditional expectation. -/
theorem implementedExpectation_mul (h : ImplementsExpectation A B e) (b : B) :
    (implementedExpectation h b : C) * e = e * b * e :=
  (h.exists_mul_eq b b.2).choose_spec.2

/-- The defining property determines the conditional expectation. -/
theorem implementedExpectation_eq_iff (h : ImplementsExpectation A B e) (b : B) (a : A) :
    implementedExpectation h b = a ↔ (a : C) * e = e * b * e := by
  refine ⟨fun hab => hab ▸ implementedExpectation_mul h b, fun hab => Subtype.ext ?_⟩
  exact h.injOn (implementedExpectation h b).2 a.2 ((implementedExpectation_mul h b).trans hab.symm)

/-- The conditional expectation is linear over `A` from the left. -/
theorem implementedExpectation_mul_left (h : ImplementsExpectation A B e) (a : A) (b : B) :
    implementedExpectation h (Subalgebra.inclusion h.le a * b) = a * implementedExpectation h b := by
  rw [implementedExpectation_eq_iff]
  simp only [Subalgebra.coe_mul, Subalgebra.coe_inclusion, mul_assoc, implementedExpectation_mul]
  rw [← mul_assoc, (h.commute a a.2).eq, mul_assoc]

/-- The conditional expectation is linear over `A` from the right. -/
theorem implementedExpectation_mul_right (h : ImplementsExpectation A B e) (b : B) (a : A) :
    implementedExpectation h (b * Subalgebra.inclusion h.le a) = implementedExpectation h b * a := by
  rw [implementedExpectation_eq_iff]
  simp only [Subalgebra.coe_mul, Subalgebra.coe_inclusion, mul_assoc, (h.commute a a.2).eq]
  simp only [← mul_assoc, implementedExpectation_mul]

/-- If the square of the element is a multiple of it, the conditional expectation multiplies the
smaller subalgebra by the same scalar. -/
theorem implementedExpectation_inclusion (h : ImplementsExpectation A B e) {δ : R}
    (he : e * e = δ • e) (a : A) :
    implementedExpectation h (Subalgebra.inclusion h.le a) = δ • a := by
  rw [implementedExpectation_eq_iff, Subalgebra.coe_inclusion, ← (h.commute a a.2).eq, mul_assoc, he]
  simp

/-- The conditional expectation implemented by an idempotent fixes the smaller subalgebra. -/
theorem implementedExpectation_of_isIdempotentElem (h : ImplementsExpectation A B e)
    (he : IsIdempotentElem e) (a : A) :
    implementedExpectation h (Subalgebra.inclusion h.le a) = a := by
  simpa using implementedExpectation_inclusion h (δ := 1) (by rw [he.eq, one_smul]) a

end General

/-- Over a field and for a finite-dimensional algebra `B`, the map is a conditional expectation in
the sense of `Subalgebra.IsConditionalExpectation`. -/
theorem isConditionalExpectation {F C : Type*} [Field F] [Ring C] [Algebra F C]
    {A B : Subalgebra F C} [FiniteDimensional F B] {e : C} (h : ImplementsExpectation A B e) :
    (Subalgebra.inclusion h.le).range.IsConditionalExpectation
      ((Subalgebra.inclusion h.le).rangeRestrict.toLinearMap ∘ₗ implementedExpectation h) := by
  constructor
  rintro b ⟨_, a, rfl⟩ ⟨_, a', rfl⟩
  refine Subtype.ext ?_
  simp [implementedExpectation_mul_left, implementedExpectation_mul_right]

/-! ### The basic construction -/

section BasicConstruction

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B] {A : Subalgebra R B} {E : B →ₗ[R] A}

/-- A unital conditional expectation of an algebra `B` onto a subalgebra `A` is an endomorphism of
the module `B`. It implements a conditional expectation of `B` onto `A` in the algebra of all these
endomorphisms, in which `B` acts by left multiplication. -/
theorem implementsExpectation_end (h1 : E 1 = 1) (hl : ∀ (a : A) (b : B), E (a * b) = a * E b)
    (hr : ∀ (b : B) (a : A), E (b * a) = E b * a) :
    ImplementsExpectation (A.map (Algebra.lmul R B)) (Algebra.lmul R B).range
      (A.val.toLinearMap ∘ₗ E) where
  le := by
    rintro _ ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  commute := by
    rintro _ ⟨a, ha, rfl⟩
    exact LinearMap.ext fun b => by simpa using congrArg Subtype.val (hl ⟨a, ha⟩ b).symm
  injOn := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ haa'
    have h : a = a' := by simpa [h1] using LinearMap.congr_fun haa' 1
    rw [h]
  exists_mul_eq := by
    rintro _ ⟨b, rfl⟩
    exact ⟨_, ⟨E b, (E b).2, rfl⟩, LinearMap.ext fun x => by
      simpa using congrArg Subtype.val (hr b (E x)).symm⟩

/-- The conditional expectation of the previous theorem is the given one. -/
theorem implementedExpectation_end (h1 : E 1 = 1) (hl : ∀ (a : A) (b : B), E (a * b) = a * E b)
    (hr : ∀ (b : B) (a : A), E (b * a) = E b * a) (b : B) :
    implementedExpectation (implementsExpectation_end h1 hl hr) ⟨Algebra.lmul R B b, b, rfl⟩ =
      ⟨Algebra.lmul R B (E b), E b, (E b).2, rfl⟩ := by
  rw [implementedExpectation_eq_iff]
  exact LinearMap.ext fun x => by simpa using congrArg Subtype.val (hr b (E x)).symm

end BasicConstruction

/-! ### Subfactors -/

section Subfactor

open _root_.Subfactor

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- In the tower of a subfactor of finite index, the Jones projection `e (k + 1)` implements a
conditional expectation of the level `T (k + 1)` onto the level `T k`. -/
theorem implementsExpectation_tower (h : IsJonesTower N M T e tr) (k : ℕ) :
    ImplementsExpectation (T k).toSubalgebra (T (k + 1)).toSubalgebra (e (k + 1)) where
  le := h.level_le_succ k
  commute a ha := (h.isAlgebraic.e_commute k ha).symm
  injOn a ha a' ha' haa' := sub_eq_zero.1 <| h.isAlgebraic.eq_zero_of_mul_e k
    (h.level_le_succ k (sub_mem ha ha')) (by simpa [sub_mul, sub_eq_zero] using haa')
  exists_mul_eq b hb := by
    obtain ⟨a, ha, -, hab⟩ := h.isAlgebraic.e_mul_mul_e k b hb
    exact ⟨a, ha, hab.symm⟩

/-- The conditional expectation of the previous theorem preserves the trace. -/
theorem tr_implementedExpectation (h : IsJonesTower N M T e tr) (k : ℕ)
    (b : (T (k + 1)).toSubalgebra) :
    tr (implementedExpectation (implementsExpectation_tower h k) b) = tr b := by
  obtain ⟨a, ha, htr, hab⟩ := h.isAlgebraic.e_mul_mul_e k b b.2
  rw [(implementedExpectation_eq_iff (implementsExpectation_tower h k) b ⟨a, ha⟩).2 hab.symm]
  simpa using htr 1 (one_mem _)

/-- The conditional expectation of the previous theorem is unital. -/
theorem implementedExpectation_tower_one (h : IsJonesTower N M T e tr) (k : ℕ) :
    implementedExpectation (implementsExpectation_tower h k) 1 = 1 := by
  simpa using implementedExpectation_of_isIdempotentElem (implementsExpectation_tower h k)
    (h.isAlgebraic.e_mul_self k) 1

end Subfactor

/-! ### Diagonal matrices of size two -/

section Matrix

open Matrix

/-- The compression of a diagonal matrix by the matrix with all entries `c`. -/
theorem algebraMap_mul_matrix (c : ℚ) (d : Fin 2 → ℚ) :
    algebraMap ℚ _ (c * (d 0 + d 1)) * !![c, c; c, c] =
      !![c, c; c, c] * diagonal d * !![c, c; c, c] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, vecMul_diagonal] <;> ring

/-- Every nonzero multiple of the matrix with all entries `1` implements a conditional expectation
of the diagonal matrices onto the scalars. -/
theorem implementsExpectation_matrix {c : ℚ} (hc : c ≠ 0) :
    ImplementsExpectation ⊥ (diagonalAlgHom (n := Fin 2) (α := ℚ) ℚ).range !![c, c; c, c] where
  le := bot_le
  commute := by
    rintro _ ⟨a, rfl⟩
    exact Algebra.commutes a _
  injOn := by
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ haa'
    have h := congrFun (congrFun haa' 0) 0
    have : a = a' := by simpa [Algebra.algebraMap_eq_smul_one, hc] using h
    rw [this]
  exists_mul_eq := by
    rintro _ ⟨d, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, algebraMap_mul_matrix c d⟩

/-- The conditional expectation of the previous theorem is the sum of the entries, times `c`. For
`c = 1 / 2` the matrix is idempotent and the conditional expectation is the mean value. -/
theorem implementedExpectation_matrix {c : ℚ} (hc : c ≠ 0) (d : Fin 2 → ℚ) :
    implementedExpectation (implementsExpectation_matrix hc) ⟨diagonal d, d, rfl⟩ =
      algebraMap ℚ _ (c * (d 0 + d 1)) := by
  rw [implementedExpectation_eq_iff]
  exact algebraMap_mul_matrix c d

/-- Zero implements no conditional expectation: multiplication by it is not injective. -/
theorem not_implementsExpectation_zero :
    ¬ImplementsExpectation ⊥ (diagonalAlgHom (n := Fin 2) (α := ℚ) ℚ).range 0 := fun h =>
  zero_ne_one (h.injOn (zero_mem _) (one_mem _) (by simp))

/-- The unit implements no conditional expectation onto a proper subalgebra. -/
theorem not_implementsExpectation_one :
    ¬ImplementsExpectation ⊥ (diagonalAlgHom (n := Fin 2) (α := ℚ) ℚ).range 1 := by
  intro h
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := h.exists_mul_eq _ ⟨![0, 1], rfl⟩
  have h0 := congrFun (congrFun ha 0) 0
  have h1 := congrFun (congrFun ha 1) 1
  simp [Algebra.algebraMap_eq_smul_one] at h0 h1
  simp_all

/-- A matrix that is not central implements no conditional expectation of the algebra of all
matrices onto itself, even if it is invertible. -/
theorem not_implementsExpectation_top :
    ¬ImplementsExpectation (R := ℚ) ⊤ ⊤ !![(1 : ℚ), 0; 0, 2] := by
  intro h
  have := congrFun (congrFun (h.commute !![0, 1; 0, 0] trivial).eq 0) 1
  simp at this

end Matrix

end ImplementedExpectationSanity

end Published.Subfactor
