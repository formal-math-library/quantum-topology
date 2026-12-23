import Canon.Skein.LensSubspace
import Canon.Skein.LensTensor
import Canon.Lemmas.Skein.LensSpace
import Canon.Lemmas.Skein.LensTensor
import Mathlib.Tactic.NormNum

/-!
# Tests for the subspace `V` of the skein module of a lens space

The subspace `Skein.LensSkein.coreSubspace R A a b p q` is the span of the classes `1 ⊗ αᵏ`
with `k ≤ [p/2]` in the skein module of the lens space `L(p, q)`.  The tests check:

* which elements it contains: the classes `1 ⊗ αᵏ` with `k ≤ [p/2]`, the empty link, their
  combinations and nothing else, and for `p = 1` only the multiples of the empty link;
* Theorem 5 of the source and the lemma before it: for `p > 0` and a matrix of determinant `-1`
  the subspace is the whole skein module, so it contains the classes `1 ⊗ x_{ma+kp, mb+kq}` and
  all powers `1 ⊗ αᵏ`;
* its dimension `[p/2] + 1` for a generic parameter, computed from the independence of the
  spanning classes and not from Theorem 5, with the values for `L(2, 1)` and `L(5, 2)`;
* that a smaller span is not `V`: in the projective space the line of the empty link is not;
* the same subspace in `Skein.LensTensor`, the skein module written as a balanced tensor
  product.
-/

namespace Skein

namespace LensSkein

open QuantumTorus TensorProduct

variable (R : Type*) [CommRing R] (A : Rˣ) (a b : ℤ) (p : ℕ) (q : ℤ)

/-- The classes `1 ⊗ αᵏ` with `k ≤ [p/2]` lie in `V`. -/
theorem corePow_mem_coreSubspace {k : ℕ} (hk : k ≤ p / 2) :
    corePow R A a b p q k ∈ coreSubspace R A a b p q :=
  Submodule.subset_span ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩

/-- The class `1 ⊗ 1` of the empty link lies in `V`, whatever `p` is. -/
theorem mk_one_tmul_one_mem_coreSubspace :
    mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R] SolidTorusSkein.mk R A 1)
      ∈ coreSubspace R A a b p q := by
  have h := corePow_mem_coreSubspace R A a b p q (k := 0) (Nat.zero_le _)
  rwa [corePow, pow_zero] at h

/-- The elements of `V` are the combinations `c₀ (1 ⊗ 1) + c₁ (1 ⊗ α) + ⋯ + c_[p/2]
(1 ⊗ α^[p/2])`, and no others. -/
theorem mem_coreSubspace_iff (x : LensSkein R A a b p q) :
    x ∈ coreSubspace R A a b p q ↔
      ∃ c : Fin (p / 2 + 1) → R, ∑ k, c k • corePow R A a b p q k = x :=
  Submodule.mem_span_range_iff_exists_fun R

/-- `V` is the span of the classes `1 ⊗ αᵏ` over the natural numbers `k ≤ [p/2]`. -/
theorem coreSubspace_eq_span_image :
    coreSubspace R A a b p q = Submodule.span R (corePow R A a b p q '' Set.Iic (p / 2)) := by
  rw [coreSubspace]
  congr 1
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, Nat.le_of_lt_succ k.2, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩

/-- For `p = 1`, where the lens space is the three-sphere and `[p/2] = 0`, the subspace `V` is
the line of the empty link. -/
theorem coreSubspace_one :
    coreSubspace R A a b 1 q = Submodule.span R {corePow R A a b ((1 : ℕ) : ℤ) q 0} := by
  rw [coreSubspace_eq_span_image]
  have h : Set.Iic (1 / 2) = ({0} : Set ℕ) := by
    ext k
    simp
  rw [h, Set.image_singleton]

/-- Theorem 5 of the source: for `p > 0` and a gluing matrix `(a p; b q)` of determinant `-1`
the subspace `V` is the whole skein module of the lens space. -/
theorem coreSubspace_eq_top (hp : 0 < p) (hdet : a * q - b * p = -1) :
    coreSubspace R A a b p q = ⊤ :=
  lens_span_corePow R A a b q p hp hdet

/-- Lemma 5 of the source: the classes `1 ⊗ x_{ma+kp, mb+kq}` lie in `V`. -/
theorem mk_one_tmul_lattice_mem_coreSubspace (hp : 0 < p) (hdet : a * q - b * p = -1)
    (m k : ℤ) :
    mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R]
        SolidTorusSkein.mk R A (threaded A detForm (m * a + k * p, m * b + k * q)))
      ∈ coreSubspace R A a b p q := by
  rw [coreSubspace_eq_top R A a b p q hp hdet]
  exact Submodule.mem_top

/-- All powers of the core lie in `V`, also those above `[p/2]`, for `p > 0` and a matrix of
determinant `-1`. -/
theorem corePow_mem_coreSubspace_of_det (hp : 0 < p) (hdet : a * q - b * p = -1) (k : ℕ) :
    corePow R A a b p q k ∈ coreSubspace R A a b p q := by
  rw [coreSubspace_eq_top R A a b p q hp hdet]
  exact Submodule.mem_top

/-- For a generic parameter the dimension of `V` is `[p/2] + 1`: over a field in which `2 ≠ 0`
and `A ^ (4 m) ≠ 1` for `1 ≤ m ≤ p`, the spanning classes `1 ⊗ αᵏ` are linearly independent. -/
theorem finrank_coreSubspace {F : Type*} [Field F] (A : Fˣ) (a b q : ℤ) (p : ℕ) (hp : 0 < p)
    (hdet : a * q - b * p = -1) (h2 : (2 : F) ≠ 0)
    (hA : ∀ m : ℕ, 0 < m → m ≤ p → (A : F) ^ (4 * m) ≠ 1) :
    Module.finrank F (coreSubspace F A a b p q) = p / 2 + 1 := by
  rw [coreSubspace, finrank_span_eq_card (linearIndependent_lens_corePow A a b q p hp hdet h2 hA),
    Fintype.card_fin]

/-- In the projective space `L(2, 1)`, glued by the matrix `(1 2; 1 1)`, the subspace `V` is
spanned by `1 ⊗ 1` and `1 ⊗ α`: over the rationals at `A = 2` its dimension is two. -/
theorem finrank_coreSubspace_projective :
    Module.finrank ℚ (coreSubspace ℚ (Units.mk0 2 two_ne_zero) 1 1 2 1) = 2 :=
  finrank_coreSubspace (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 1 2 (by norm_num) (by norm_num)
    two_ne_zero fun m hm _ => (one_lt_pow₀ (by norm_num) (by omega)).ne'

/-- In the lens space `L(5, 2)`, glued by the matrix `(2 5; 1 2)`, the subspace `V` is spanned
by `1 ⊗ 1`, `1 ⊗ α` and `1 ⊗ α²`: over the rationals at `A = 2` its dimension is three. -/
theorem finrank_coreSubspace_five_two :
    Module.finrank ℚ (coreSubspace ℚ (Units.mk0 2 two_ne_zero) 2 1 5 2) = 3 :=
  finrank_coreSubspace (Units.mk0 (2 : ℚ) two_ne_zero) 2 1 2 5 (by norm_num) (by norm_num)
    two_ne_zero fun m hm _ => (one_lt_pow₀ (by norm_num) (by omega)).ne'

/-- A smaller span is not `V`: in the projective space, over the rationals at `A = 2`, the line
of the empty link is a proper subspace of `V`. -/
theorem span_corePow_zero_ne_coreSubspace_projective :
    Submodule.span ℚ {corePow ℚ (Units.mk0 2 two_ne_zero) 1 1 ((2 : ℕ) : ℤ) 1 0}
      ≠ coreSubspace ℚ (Units.mk0 2 two_ne_zero) 1 1 2 1 := by
  intro h
  have h1 := finrank_coreSubspace_projective
  rw [← h] at h1
  have h2 := finrank_span_le_card (R := ℚ)
    ({corePow ℚ (Units.mk0 2 two_ne_zero) 1 1 ((2 : ℕ) : ℤ) 1 0} : Set _)
  rw [h1] at h2
  simp at h2

/-- The same subspace in `Skein.LensTensor`, the skein module of the lens space written as a
balanced tensor product: under the isomorphism of `Skein.LensTensor` with `Skein.LensSkein` that
matches the classes of the tensors, the span of the classes `1 ⊗ αᵏ` with `k ≤ [p/2]` is sent
onto `V`. -/
theorem exists_linearEquiv_lensTensor_map_eq_coreSubspace (hdet : a * q - b * p = -1) :
    ∃ e : LensTensor R A a b p q ≃ₗ[R] LensSkein R A a b p q,
      (∀ t, e (LensTensor.mk R A a b p q t) = mk R A a b p q t) ∧
      Submodule.map (e : LensTensor R A a b p q →ₗ[R] LensSkein R A a b p q)
        (Submodule.span R (Set.range fun k : Fin (p / 2 + 1) =>
          LensTensor.mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R]
            SolidTorusSkein.mk R A (threaded A detForm (1, 0) ^ (k : ℕ)))))
        = coreSubspace R A a b p q := by
  have e1 : -q * a + (p : ℤ) * b = 1 := by linear_combination (-1 : ℤ) * hdet
  have e2 : b * (p : ℤ) + -a * q = 1 := by linear_combination (-1 : ℤ) * hdet
  have h : !![-q, (p : ℤ); b, -a] * !![a, (p : ℤ); b, q] = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two, e1, e2, show -q * (p : ℤ) + p * q = 0 by ring,
      show b * a + -a * b = 0 by ring]
  refine ⟨Submodule.quotEquivOfEq _ _ (span_torusGluing_balanced R A h), fun _ => rfl, ?_⟩
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

end LensSkein

end Skein
