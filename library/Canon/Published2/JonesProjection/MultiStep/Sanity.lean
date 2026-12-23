/-
Tests of the multi-step Jones projections.
-/
import Canon.Lemmas.LambdaLattice.TemperleyLieb
import Canon.Lemmas.Links3.LambdaLattice.MultistepProjection
import Canon.Lemmas.Subfactor.TowerRotationExpectation
import Canon.Published2.JonesProjection.MultiStep

/-!
# Tests of the multi-step Jones projections

* The words for up to two steps are written out.
* In the Jones tower of a subfactor the word is a projection of the level `i + 2 k`. It implements
  the conditional expectation of the level `i + k` onto the level `i`, and its own expectation on the
  level `i + k` is `d ^ (-2 k)`.
* In a λ-lattice it does the same for the first row, and the level `i` consists of the elements of
  the level `i + k` that commute with it. The Temperley-Lieb lattice of index `4` is an example.
* With another power of the modulus in front, the word is no projection.
-/

namespace Published2.MultiStepJonesProjectionTest

section Words

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (d : R) (e : ℕ → A) (i : ℕ)

/-- Over no step it is the unit. -/
theorem zero_steps : multiStepJonesProjection d e i 0 = 1 := by
  simp [multiStepJonesProjection]

/-- Over one step it is the Jones projection of this step. -/
theorem one_step : multiStepJonesProjection d e i 1 = e (i + 1) := by
  simp [multiStepJonesProjection]

/-- The word for two steps. -/
theorem two_steps : multiStepJonesProjection d e i 2 =
    d ^ 2 • (e (i + 2) * e (i + 1) * (e (i + 3) * e (i + 2))) := by
  simp [multiStepJonesProjection, List.range_succ]

end Words

/-! ### In the Jones tower of a subfactor -/

section JonesTower

open Subfactor Published3

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The Jones tower has the laws on which the theory of the projection rests. -/
theorem isMarkovTower_of_isJonesTower (h : IsJonesTower N M T e tr) :
    IsMarkovTower T e tr (jonesDelta N M) := by
  have h1 := jonesDelta_sq_mul_tr_e_one h
  have h0 : jonesDelta N M ≠ 0 := fun h0 => by simp [h0] at h1
  refine isMarkovTower_of_isAlgebraicJonesTower h.isAlgebraic
    (lt_of_le_of_ne (Real.sqrt_nonneg _) h0.symm) ?_
  rw [inv_pow]
  exact eq_inv_of_mul_eq_one_right h1

/-- **In the Jones tower of a subfactor** it is a projection of the level `i + 2 k`. -/
theorem isStarProjection_mem (h : IsJonesTower N M T e tr) (i k : ℕ) :
    IsStarProjection (multiStepJonesProjection (jonesDelta N M : ℂ) e i k) ∧
      multiStepJonesProjection (jonesDelta N M : ℂ) e i k ∈ T (i + 2 * k) :=
  have h := isMarkovTower_of_isJonesTower h
  ⟨h.isStarProjection_multiStepJonesProjection i k, h.multiStepJonesProjection_mem i k⟩

/-- **In the Jones tower of a subfactor it implements the conditional expectation** of the level
`i + k` onto the level `i`. -/
theorem exists_mul_mul (h : IsJonesTower N M T e tr) (i k : ℕ) (x : B) (hx : x ∈ T (i + k)) :
    ∃ y ∈ T i, (∀ z ∈ T i, tr (y * z) = tr (x * z)) ∧
      multiStepJonesProjection (jonesDelta N M : ℂ) e i k * x *
          multiStepJonesProjection (jonesDelta N M : ℂ) e i k =
        y * multiStepJonesProjection (jonesDelta N M : ℂ) e i k :=
  (isMarkovTower_of_isJonesTower h).exists_multiStepJonesProjection_mul_mul i k hx

/-- In the Jones tower of a subfactor its expectation on the level `i + k` is the scalar
`[M : N] ^ (-k)`. -/
theorem tr_mul (h : IsJonesTower N M T e tr) (i k : ℕ) (x : B) (hx : x ∈ T (i + k)) :
    tr (multiStepJonesProjection (jonesDelta N M : ℂ) e i k * x) =
      ((jonesDelta N M : ℂ)⁻¹ ^ 2) ^ k * tr x :=
  (isMarkovTower_of_isJonesTower h).tr_multiStepJonesProjection_mul i k hx

end JonesTower

/-! ### In a λ-lattice -/

section LambdaLattice

open _root_.LambdaLattice Published3

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)
  (i k : ℕ)

/-- It lies in the relative commutant of the level `i` in the level `i + 2 k`. -/
theorem multiStepJonesProjection_mem :
    multiStepJonesProjection (L.modulus : ℂ) L.e i k ∈ L.alg i (i + 2 * k) :=
  Published3.multiStepJonesProjection_mem (S := (L.alg i (i + 2 * k)).toSubalgebra) fun j hj hk =>
    L.alg_mono _ _ _ _ (by omega) (by omega) (L.e_mem j (by omega))

/-- It is a projection. -/
theorem isStarProjection_multiStepJonesProjection :
    IsStarProjection (multiStepJonesProjection (L.modulus : ℂ) L.e i k) :=
  (isMarkovTower_lambdaLattice L).isStarProjection_multiStepJonesProjection i k

/-- It implements the expectation of the level `i + k` onto the level `i`. -/
theorem multiStepJonesProjection_mul_mul {x : 𝔄} (hx : x ∈ L.alg 0 (i + k)) :
    multiStepJonesProjection (L.modulus : ℂ) L.e i k * x *
      multiStepJonesProjection (L.modulus : ℂ) L.e i k =
        L.cond 0 i x * multiStepJonesProjection (L.modulus : ℂ) L.e i k := by
  obtain ⟨y, hy, hyx, h⟩ :=
    (isMarkovTower_lambdaLattice L).exists_multiStepJonesProjection_mul_mul i k hx
  rw [h, L.cond_eq_of_tr_mul_eq hy hyx]

/-- Its expectation on the level `i + k` is the scalar `d ^ (-2 k)`. -/
theorem cond_multiStepJonesProjection :
    L.cond 0 (i + k) (multiStepJonesProjection (L.modulus : ℂ) L.e i k) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ k • 1 :=
  L.cond_eq_of_tr_mul_eq (SMulMemClass.smul_mem _ (one_mem _)) fun z hz => by
    rw [(isMarkovTower_lambdaLattice L).tr_multiStepJonesProjection_mul i k hz, smul_one_mul,
      map_smul, smul_eq_mul]

/-- An element of the level `i + k` commutes with it exactly when it lies in the level `i`. -/
theorem commute_multiStepJonesProjection_iff {x : 𝔄} (hx : x ∈ L.alg 0 (i + k)) :
    Commute (multiStepJonesProjection (L.modulus : ℂ) L.e i k) x ↔ x ∈ L.alg 0 i := by
  have hf := (isStarProjection_multiStepJonesProjection L i k).isIdempotentElem.eq
  constructor
  · intro h
    have h1 := multiStepJonesProjection_mul_mul L i k hx
    rw [h.eq, mul_assoc, hf] at h1
    have h2 := congrArg (L.cond 0 (i + k)) h1
    rw [L.cond_mul_of_mem_left hx, L.cond_mul_of_mem_left
      (L.alg_mono _ _ _ _ le_rfl (by omega) (L.cond_mem 0 i x)), cond_multiStepJonesProjection,
      mul_smul_comm, mul_smul_comm, mul_one, mul_one] at h2
    have h3 := smul_right_injective 𝔄 (pow_ne_zero k L.inv_modulus_sq_ne_zero) h2
    rw [h3]
    exact L.cond_mem 0 i x
  · intro h
    refine Commute.smul_left (Commute.list_prod_left _ _ fun y hy => ?_) _
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    refine Commute.list_prod_left _ _ fun z hz => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hz
    have hj := List.mem_range.1 hj
    have hl := List.mem_range.1 hl
    exact L.e_mul_comm_of_mem (by omega) h

/-- In the Temperley-Lieb lattice of index `4` the Jones projection for two steps is a projection of
trace `1 / 16`. -/
theorem temperleyLieb_two_steps :
    IsStarProjection (multiStepJonesProjection (2 : ℂ) (temperleyLieb 2).e 0 2) ∧
      (temperleyLieb 2).tr (multiStepJonesProjection (2 : ℂ) (temperleyLieb 2).e 0 2) = 1 / 16 := by
  have hd : ((temperleyLieb 2).modulus : ℂ) = 2 := by simp [temperleyLieb]
  have h₁ := isStarProjection_multiStepJonesProjection (temperleyLieb 2) 0 2
  have h₂ := (isMarkovTower_lambdaLattice (temperleyLieb 2)).tr_multiStepJonesProjection_mul 0 2
    (one_mem _)
  rw [hd] at h₁ h₂
  rw [mul_one, (temperleyLieb 2).tr_one] at h₂
  exact ⟨h₁, h₂.trans (by norm_num)⟩

/-- **The power of `d`**: without the factor `d ^ 2` the word of two steps is no projection, unless
the modulus is `1`. -/
theorem not_isStarProjection_word_two (h : L.modulus ≠ 1) :
    ¬ IsStarProjection (L.e 2 * L.e 1 * (L.e 3 * L.e 2)) := by
  intro hp
  have hd : (L.modulus : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')
  have h2 := two_steps (L.modulus : ℂ) L.e 0
  have hf := (isStarProjection_multiStepJonesProjection L 0 2).isIdempotentElem.eq
  rw [h2, smul_mul_smul_comm, hp.isIdempotentElem.eq, mul_smul] at hf
  have h1 := smul_right_injective 𝔄 hd hf
  have ht := (isMarkovTower_lambdaLattice L).tr_multiStepJonesProjection_mul 0 2 (one_mem _)
  rw [h2, h1, mul_one, L.tr_one, mul_one] at ht
  have h0 : ((L.modulus : ℂ) ^ 2 - 1) • (L.e 2 * L.e 1 * (L.e 3 * L.e 2)) = 0 := by
    rw [sub_smul, h1, one_smul, sub_self]
  rcases smul_eq_zero.1 h0 with h0 | h0
  · have h3 : L.modulus ^ 2 = 1 := by exact_mod_cast sub_eq_zero.1 h0
    exact h ((pow_eq_one_iff_of_nonneg L.modulus_pos.le two_ne_zero).1 h3)
  · rw [h0, map_zero] at ht
    exact pow_ne_zero 2 L.inv_modulus_sq_ne_zero ht.symm

end LambdaLattice

end Published2.MultiStepJonesProjectionTest
