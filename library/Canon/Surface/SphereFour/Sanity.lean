/-
Tests for the mapping class group of the four-punctured sphere and its pseudo-Anosov classes.
-/
import Canon.Surface.SphereFour
import Canon.Lemmas.Matrix.HyperbolicSL2
import Canon.Lemmas.Surface.NielsenThurston
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Data.Fintype.Parity
import Mathlib.Tactic.Group

/-!
# Tests for the mapping class group of the four-punctured sphere

* The relations of Birman's presentation hold between the half-twists, and so do two
  consequences known from the topology: the full twist `(σ₁ σ₂) ^ 3` of three punctures is
  trivial, and `σ₁ ^ 2 = σ₃ ^ 2`, both squares being the Dehn twist about the same curve.
* The half-twists generate the group; the group maps onto the symmetric group of the four
  punctures, a half-twist going to a transposition; the first half-twist has infinite order.
  So the group is infinite and not abelian, and the class `σ₁ σ₂ σ₃` has order exactly four.
* The matrix of a class in `SL₂(ℤ)` is well defined up to sign, so the word chosen in the
  definition of a pseudo-Anosov class does not matter.  Every matrix of `SL₂(ℤ)` occurs, and
  the class `σ₁ σ₃⁻¹`, a non-trivial involution, has the matrix `1`.
* The class `σ₁ σ₂⁻¹` is pseudo-Anosov; the trivial class, the half-twists and the class
  `σ₁ σ₂` of order three are not.  Pseudo-Anosov classes are stable under conjugation, inversion
  and non-trivial powers, and have infinite order.
* A class is pseudo-Anosov exactly when the linear diffeomorphism of the torus given by its
  matrix has a pseudo-Anosov mapping class in the sense of `Surface.Mod.IsPseudoAnosov`.
* The mapping class of the torus given by the matrix of a class is well defined up to the
  hyperelliptic involution, and this lift is a homomorphism to the mapping class group
  `Surface.Mod` of the torus taken modulo the involution.
-/

namespace Surface.SphereFour.Sanity

/-! ### The relations between the half-twists -/

/-- Every relator of the presentation is trivial in the mapping class group. -/
theorem mk_eq_one_of_mem_relators {r : FreeGroup (Fin 3)} (hr : r ∈ relators) : Mod.mk r = 1 :=
  PresentedGroup.one_of_mem hr

/-- The braid relation between the first two half-twists. -/
theorem halfTwist_braid_zero_one :
    halfTwist 0 * halfTwist 1 * halfTwist 0 = halfTwist 1 * halfTwist 0 * halfTwist 1 := by
  have h : Mod.mk (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹) = 1 :=
    mk_eq_one_of_mem_relators (by simp [relators])
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  simpa only [halfTwist, map_mul] using h

/-- The braid relation between the last two half-twists. -/
theorem halfTwist_braid_one_two :
    halfTwist 1 * halfTwist 2 * halfTwist 1 = halfTwist 2 * halfTwist 1 * halfTwist 2 := by
  have h : Mod.mk (FreeGroup.of 1 * FreeGroup.of 2 * FreeGroup.of 1 *
      (FreeGroup.of 2 * FreeGroup.of 1 * FreeGroup.of 2)⁻¹) = 1 :=
    mk_eq_one_of_mem_relators (by simp [relators])
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  simpa only [halfTwist, map_mul] using h

/-- The half-twists of disjoint pairs of punctures commute. -/
theorem halfTwist_comm_zero_two : halfTwist 0 * halfTwist 2 = halfTwist 2 * halfTwist 0 := by
  have h : Mod.mk (FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 2 * FreeGroup.of 0)⁻¹) = 1 :=
    mk_eq_one_of_mem_relators (by simp [relators])
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  simpa only [halfTwist, map_mul] using h

/-- Carrying the first puncture once around the three others is trivial on the sphere. -/
theorem halfTwist_sphere :
    halfTwist 0 * halfTwist 1 * halfTwist 2 * halfTwist 2 * halfTwist 1 * halfTwist 0 = 1 := by
  have h : Mod.mk (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2 * FreeGroup.of 2 *
      FreeGroup.of 1 * FreeGroup.of 0) = 1 :=
    mk_eq_one_of_mem_relators (by simp [relators])
  simpa [halfTwist] using h

/-- The full twist of the four punctures is trivial. -/
theorem halfTwist_fullTwist : (halfTwist 0 * halfTwist 1 * halfTwist 2) ^ 4 = 1 := by
  have h : Mod.mk ((FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2) ^ 4) = 1 :=
    mk_eq_one_of_mem_relators (by simp [relators])
  simpa [halfTwist] using h

/-! ### Consequences of the relations -/

/-- The full twist of the first three punctures is trivial: its curve bounds a disc with one
puncture on the other side. -/
theorem halfTwist_mul_pow_three : (halfTwist 0 * halfTwist 1) ^ 3 = 1 := by
  have key : ∀ a b c : Mod, a * b * a = b * a * b → b * c * b = c * b * c → a * c = c * a →
      (a * b * c) ^ 4 = (a * b) ^ 3 * (c * b * a * a * b * c) := by
    intro a b c h1 h2 h3
    calc (a * b * c) ^ 4 = a * b * c * a * b * c * a * b * c * a * b * c := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = a * b * a * c * b * c * a * b * c * a * b * c := by
        rw [show a * b * c * a * b * c * a * b * c * a * b * c =
            a * b * (c * a) * b * c * a * b * c * a * b * c by
          simp only [mul_assoc], h3.symm]
        simp only [mul_assoc]
      _ = a * b * a * b * c * b * a * b * c * a * b * c := by
        rw [show a * b * a * c * b * c * a * b * c * a * b * c =
            a * b * a * (c * b * c) * a * b * c * a * b * c by
          simp only [mul_assoc], h2.symm]
        simp only [mul_assoc]
      _ = a * b * a * b * c * a * b * a * c * a * b * c := by
        rw [show a * b * a * b * c * b * a * b * c * a * b * c =
            a * b * a * b * c * (b * a * b) * c * a * b * c by
          simp only [mul_assoc], h1.symm]
        simp only [mul_assoc]
      _ = a * b * a * b * a * c * b * a * c * a * b * c := by
        rw [show a * b * a * b * c * a * b * a * c * a * b * c =
            a * b * a * b * (c * a) * b * a * c * a * b * c by
          simp only [mul_assoc], h3.symm]
        simp only [mul_assoc]
      _ = a * b * a * b * a * c * b * c * a * a * b * c := by
        rw [show a * b * a * b * a * c * b * a * c * a * b * c =
            a * b * a * b * a * c * b * (a * c) * a * b * c by
          simp only [mul_assoc], h3]
        simp only [mul_assoc]
      _ = a * b * a * b * a * b * c * b * a * a * b * c := by
        rw [show a * b * a * b * a * c * b * c * a * a * b * c =
            a * b * a * b * a * (c * b * c) * a * a * b * c by
          simp only [mul_assoc], h2.symm]
        simp only [mul_assoc]
      _ = (a * b) ^ 3 * (c * b * a * a * b * c) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have h4 := key _ _ _ halfTwist_braid_zero_one halfTwist_braid_one_two halfTwist_comm_zero_two
  have h5 : halfTwist 1 * halfTwist 0 * halfTwist 0 * halfTwist 1 * (halfTwist 2 * halfTwist 2) =
      1 := by
    have h := halfTwist_sphere
    rw [show halfTwist 0 * halfTwist 1 * halfTwist 2 * halfTwist 2 * halfTwist 1 * halfTwist 0 =
      halfTwist 0 * halfTwist 1 * halfTwist 2 * halfTwist 2 * (halfTwist 1 * halfTwist 0) by
        simp only [mul_assoc], mul_eq_one_comm] at h
    rw [← h]
    simp only [mul_assoc]
  have h6 : halfTwist 2 * halfTwist 1 * halfTwist 0 * halfTwist 0 * halfTwist 1 * halfTwist 2 =
      1 := by
    rw [show halfTwist 2 * halfTwist 1 * halfTwist 0 * halfTwist 0 * halfTwist 1 * halfTwist 2 =
      halfTwist 2 * (halfTwist 1 * halfTwist 0 * halfTwist 0 * halfTwist 1 *
        (halfTwist 2 * halfTwist 2)) * (halfTwist 2)⁻¹ by group, h5]
    group
  rw [halfTwist_fullTwist, h6, mul_one] at h4
  exact h4.symm

/-- The squares of the first and the third half-twist agree: both are the Dehn twist about the
curve separating the first two punctures from the last two. -/
theorem halfTwist_zero_sq : halfTwist 0 ^ 2 = halfTwist 2 ^ 2 := by
  have h5 : halfTwist 1 * halfTwist 0 * halfTwist 0 * halfTwist 1 * (halfTwist 2 * halfTwist 2) =
      1 := by
    have h := halfTwist_sphere
    rw [show halfTwist 0 * halfTwist 1 * halfTwist 2 * halfTwist 2 * halfTwist 1 * halfTwist 0 =
      halfTwist 0 * halfTwist 1 * halfTwist 2 * halfTwist 2 * (halfTwist 1 * halfTwist 0) by
        simp only [mul_assoc], mul_eq_one_comm] at h
    rw [← h]
    simp only [mul_assoc]
  have h3 : halfTwist 0 * halfTwist 0 * (halfTwist 1 * halfTwist 0 * halfTwist 0 * halfTwist 1) =
      1 := by
    rw [← halfTwist_mul_pow_three]
    rw [show halfTwist 0 * halfTwist 0 * (halfTwist 1 * halfTwist 0 * halfTwist 0 * halfTwist 1) =
      halfTwist 0 * (halfTwist 0 * halfTwist 1 * halfTwist 0) * (halfTwist 0 * halfTwist 1) by
        simp only [mul_assoc], halfTwist_braid_zero_one]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [sq, sq, eq_inv_of_mul_eq_one_left h3, eq_inv_of_mul_eq_one_right h5]

/-- The half-twists generate the mapping class group. -/
theorem closure_range_halfTwist : Subgroup.closure (Set.range halfTwist) = ⊤ :=
  PresentedGroup.closure_range_of relators

/-- A mapping class permutes the four punctures: there is a surjective homomorphism to the
symmetric group on four letters sending the half-twist `σ_{i+1}` to the transposition of `i`
and `i + 1`. -/
theorem exists_hom_perm : ∃ f : Mod →* Equiv.Perm (Fin 4),
    (∀ i : Fin 3, f (halfTwist i) = Equiv.swap i.castSucc i.succ) ∧ Function.Surjective f := by
  have h : ∀ r ∈ relators,
      FreeGroup.lift (fun i : Fin 3 => Equiv.swap i.castSucc i.succ) r = 1 := by
    intro r hr
    simp only [relators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of] <;> decide
  obtain ⟨f, hf⟩ : ∃ f : Mod →* Equiv.Perm (Fin 4),
      ∀ i : Fin 3, f (halfTwist i) = Equiv.swap i.castSucc i.succ :=
    ⟨PresentedGroup.toGroup h, fun i => PresentedGroup.toGroup.of h⟩
  refine ⟨f, hf, ?_⟩
  rw [← MonoidHom.range_eq_top, ← top_le_iff,
    ← Subgroup.closure_eq_top_of_mclosure_eq_top (Equiv.Perm.mclosure_swap_castSucc_succ 3),
    Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨halfTwist i, hf i⟩

/-- The first two half-twists do not commute, so the group is not abelian: their images in the
symmetric group of the punctures are two transpositions with a common point. -/
theorem halfTwist_zero_mul_one_ne : halfTwist 0 * halfTwist 1 ≠ halfTwist 1 * halfTwist 0 := by
  obtain ⟨f, hf, -⟩ := exists_hom_perm
  intro h
  have h2 := congrArg f h
  rw [map_mul, map_mul, hf, hf] at h2
  revert h2
  decide

/-- The class `σ₁ σ₂ σ₃`, which turns the four punctures cyclically, has order exactly four: its
square is not trivial, as it exchanges the punctures in pairs. -/
theorem halfTwist_mul_mul_sq_ne_one : (halfTwist 0 * halfTwist 1 * halfTwist 2) ^ 2 ≠ 1 := by
  obtain ⟨f, hf, -⟩ := exists_hom_perm
  intro h
  have h2 := congrArg f h
  rw [map_pow, map_mul, map_mul, hf, hf, hf, map_one] at h2
  revert h2
  decide

/-! ### The matrix of a class -/

/-- The matrices of the relators are `1` or `-1`. -/
theorem homologyMatrix_eq_one_or_neg_one_of_mem_relators {r : FreeGroup (Fin 3)}
    (hr : r ∈ relators) : homologyMatrix r = 1 ∨ homologyMatrix r = -1 := by
  simp only [relators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    simp only [map_mul, map_inv, map_pow, homologyMatrix, FreeGroup.lift_apply_of] <;> decide

/-- The matrix of a mapping class is well defined up to sign: two words with the same class
have matrices in `SL₂(ℤ)` that are equal or opposite. -/
theorem homologyMatrix_eq_or_eq_neg_of_mk_eq {v w : FreeGroup (Fin 3)}
    (h : Mod.mk v = Mod.mk w) :
    homologyMatrix w = homologyMatrix v ∨ homologyMatrix w = -homologyMatrix v := by
  have hneg : (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∈
      Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
    Subgroup.mem_center_iff.mpr fun g => by simp
  have hle : Subgroup.normalClosure relators ≤
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ)).comap homologyMatrix := by
    refine Subgroup.normalClosure_le_normal fun r hr => ?_
    rcases homologyMatrix_eq_one_or_neg_one_of_mem_relators hr with h1 | h1
    · exact Subgroup.mem_comap.mpr (h1 ▸ Subgroup.one_mem _)
    · exact Subgroup.mem_comap.mpr (h1 ▸ hneg)
  have hmem : v⁻¹ * w ∈ Subgroup.normalClosure relators := QuotientGroup.eq.mp h
  obtain ⟨r, hr, hz⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp (hle hmem)
  have hr' : (r - 1) * (r + 1) = 0 := by
    rw [Fintype.card_fin] at hr
    linear_combination hr
  have hw : homologyMatrix w = homologyMatrix v * homologyMatrix (v⁻¹ * w) := by
    rw [map_mul, map_inv, mul_inv_cancel_left]
  rcases mul_eq_zero.mp hr' with h1 | h1
  · left
    have h2 : homologyMatrix (v⁻¹ * w) = 1 := by
      apply Subtype.ext
      rw [← hz, sub_eq_zero.mp h1]
      simp
    rw [hw, h2, mul_one]
  · right
    have h2 : homologyMatrix (v⁻¹ * w) = -1 := by
      apply Subtype.ext
      rw [← hz, eq_neg_of_add_eq_zero_left h1]
      simp
    rw [hw, h2, mul_neg, mul_one]

/-- The absolute value of the trace of the matrix of a mapping class does not depend on the
word chosen to represent the class. -/
theorem abs_trace_homologyMatrix_eq_of_mk_eq {v w : FreeGroup (Fin 3)}
    (h : Mod.mk v = Mod.mk w) :
    |Matrix.trace (homologyMatrix w).1| = |Matrix.trace (homologyMatrix v).1| := by
  rcases homologyMatrix_eq_or_eq_neg_of_mk_eq h with h1 | h1
  · rw [h1]
  · rw [h1, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, abs_neg]

/-- The class of a word is pseudo-Anosov exactly when the matrix of this very word is
hyperbolic: the choice of the word in the definition is harmless. -/
theorem isPseudoAnosov_mk_iff (w : FreeGroup (Fin 3)) :
    IsPseudoAnosov (Mod.mk w) ↔ 2 < |Matrix.trace (homologyMatrix w).1| := by
  constructor
  · rintro ⟨v, hv, h⟩
    rwa [abs_trace_homologyMatrix_eq_of_mk_eq hv]
  · exact fun h => ⟨w, rfl, h⟩

/-- The first half-twist has infinite order. -/
theorem halfTwist_zero_pow_ne_one {n : ℕ} (hn : n ≠ 0) : halfTwist 0 ^ n ≠ 1 := by
  intro h
  have h1 : Mod.mk 1 = Mod.mk (FreeGroup.of 0 ^ n) := by
    rw [map_one, map_pow]
    exact h.symm
  have hT : homologyMatrix (FreeGroup.of 0 ^ n) = ModularGroup.T ^ (n : ℤ) := by
    rw [map_pow, zpow_natCast, homologyMatrix, FreeGroup.lift_apply_of]
    rfl
  have h01 := ModularGroup.coe_T_zpow (n : ℤ)
  rcases homologyMatrix_eq_or_eq_neg_of_mk_eq h1 with h2 | h2
  · rw [hT, map_one] at h2
    have := congrFun (congrFun (congrArg Subtype.val h2) 0) 1
    rw [h01] at this
    simp at this
    exact hn this
  · rw [hT, map_one] at h2
    have := congrFun (congrFun (congrArg Subtype.val h2) 0) 1
    rw [h01] at this
    simp at this
    exact hn this

/-- Every mapping class is the class of a word in the half-twists. -/
theorem mk_surjective : Function.Surjective Mod.mk :=
  PresentedGroup.mk_surjective relators

/-- The mapping class group of the four-punctured sphere is infinite. -/
theorem infinite_mod : Infinite Mod := by
  refine Infinite.of_injective (fun n : ℕ => halfTwist 0 ^ n) ?_
  intro m n h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · refine halfTwist_zero_pow_ne_one (Nat.sub_ne_zero_of_lt hlt) ?_
    have h2 : halfTwist 0 ^ n = halfTwist 0 ^ m * halfTwist 0 ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    have h3 : halfTwist 0 ^ m * halfTwist 0 ^ (n - m) = halfTwist 0 ^ m * 1 := by
      rw [← h2, mul_one]; exact h.symm
    exact mul_left_cancel h3
  · refine halfTwist_zero_pow_ne_one (Nat.sub_ne_zero_of_lt hlt) ?_
    have h2 : halfTwist 0 ^ m = halfTwist 0 ^ n * halfTwist 0 ^ (m - n) := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    have h3 : halfTwist 0 ^ n * halfTwist 0 ^ (m - n) = halfTwist 0 ^ n * 1 := by
      rw [← h2, mul_one]; exact h
    exact mul_left_cancel h3

/-- Every matrix of `SL₂(ℤ)` is the matrix of a word in the half-twists: the lifts of the
mapping classes of the four-punctured sphere give all linear maps of the double cover torus. -/
theorem homologyMatrix_surjective : Function.Surjective homologyMatrix := by
  rw [← MonoidHom.range_eq_top, ← top_le_iff, ← _root_.SpecialLinearGroup.SL2Z_generators,
    Subgroup.closure_le]
  intro A hA
  rcases hA with rfl | rfl
  · refine ⟨(FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0)⁻¹, ?_⟩
    simp only [map_mul, map_inv, homologyMatrix, FreeGroup.lift_apply_of]
    decide
  · refine ⟨FreeGroup.of 0, ?_⟩
    simp only [homologyMatrix, FreeGroup.lift_apply_of]
    decide

/-- The lift to the double cover torus forgets the classes that exchange the punctures in pairs:
the class `σ₁ σ₃⁻¹` is not trivial and its square is, although the matrix of this word is `1`.
So the group is larger than its image in `SL₂(ℤ)` modulo sign. -/
theorem halfTwist_zero_mul_inv_two :
    halfTwist 0 * (halfTwist 2)⁻¹ ≠ 1 ∧ (halfTwist 0 * (halfTwist 2)⁻¹) ^ 2 = 1 ∧
      homologyMatrix (FreeGroup.of 0 * (FreeGroup.of 2)⁻¹) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨f, hf, -⟩ := exists_hom_perm
    intro h
    have h2 := congrArg f h
    rw [map_mul, map_inv, hf, hf, map_one] at h2
    revert h2
    decide
  · have hc : Commute (halfTwist 0) (halfTwist 2) := halfTwist_comm_zero_two
    rw [hc.inv_right.mul_pow, inv_pow, halfTwist_zero_sq, mul_inv_cancel]
  · simp only [map_mul, map_inv, homologyMatrix, FreeGroup.lift_apply_of]
    decide

/-! ### Pseudo-Anosov classes: examples -/

/-- The class `σ₁ σ₂⁻¹` is pseudo-Anosov: its matrix is `!![2, 1; 1, 1]`, of trace `3`. -/
theorem isPseudoAnosov_halfTwist_mul_inv : IsPseudoAnosov (halfTwist 0 * (halfTwist 1)⁻¹) := by
  refine ⟨FreeGroup.of 0 * (FreeGroup.of 1)⁻¹, by simp [halfTwist], ?_⟩
  simp only [map_mul, map_inv, homologyMatrix, FreeGroup.lift_apply_of]
  decide

/-- The trivial class is not pseudo-Anosov. -/
theorem not_isPseudoAnosov_one : ¬ IsPseudoAnosov 1 := by
  rw [← map_one Mod.mk, isPseudoAnosov_mk_iff, map_one]
  decide

/-- A half-twist is not pseudo-Anosov: it preserves a curve, and its matrix has trace `2`. -/
theorem not_isPseudoAnosov_halfTwist (i : Fin 3) : ¬ IsPseudoAnosov (halfTwist i) := by
  rw [halfTwist, isPseudoAnosov_mk_iff, homologyMatrix, FreeGroup.lift_apply_of]
  fin_cases i <;> decide

/-- The class `σ₁ σ₂` is not pseudo-Anosov: it has order three, and its matrix has trace `1`. -/
theorem not_isPseudoAnosov_halfTwist_mul : ¬ IsPseudoAnosov (halfTwist 0 * halfTwist 1) := by
  rw [halfTwist, halfTwist, ← map_mul, isPseudoAnosov_mk_iff]
  simp only [map_mul, homologyMatrix, FreeGroup.lift_apply_of]
  decide

/-! ### Pseudo-Anosov classes: properties -/

/-- Conjugate classes are pseudo-Anosov together. -/
theorem isPseudoAnosov_conj_iff (ψ φ : Mod) :
    IsPseudoAnosov (ψ * φ * ψ⁻¹) ↔ IsPseudoAnosov φ := by
  obtain ⟨u, rfl⟩ := mk_surjective ψ
  obtain ⟨w, rfl⟩ := mk_surjective φ
  rw [← map_inv, ← map_mul, ← map_mul, isPseudoAnosov_mk_iff, isPseudoAnosov_mk_iff, map_mul,
    map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, one_mul]

/-- A class and its inverse are pseudo-Anosov together. -/
theorem isPseudoAnosov_inv_iff (φ : Mod) : IsPseudoAnosov φ⁻¹ ↔ IsPseudoAnosov φ := by
  obtain ⟨w, rfl⟩ := mk_surjective φ
  rw [← map_inv, isPseudoAnosov_mk_iff, isPseudoAnosov_mk_iff, map_inv,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
    Matrix.trace_fin_two, add_comm]
  rfl

/-- The non-trivial powers of a pseudo-Anosov class are pseudo-Anosov. -/
theorem isPseudoAnosov_pow {φ : Mod} (h : IsPseudoAnosov φ) {n : ℕ} (hn : n ≠ 0) :
    IsPseudoAnosov (φ ^ n) := by
  obtain ⟨w, rfl⟩ := mk_surjective φ
  rw [isPseudoAnosov_mk_iff] at h
  rw [← map_pow, isPseudoAnosov_mk_iff, map_pow, Matrix.SpecialLinearGroup.coe_pow]
  exact Matrix.two_lt_abs_trace_pow _ (homologyMatrix w).2 h (Nat.pos_of_ne_zero hn)

/-- A pseudo-Anosov class has infinite order. -/
theorem pow_ne_one_of_isPseudoAnosov {φ : Mod} (h : IsPseudoAnosov φ) {n : ℕ} (hn : n ≠ 0) :
    φ ^ n ≠ 1 :=
  fun h1 => not_isPseudoAnosov_one (h1 ▸ isPseudoAnosov_pow h hn)

/-! ### The double cover torus -/

open scoped Manifold in
/-- The link with the Nielsen–Thurston type of mapping classes of surfaces: a class of the
four-punctured sphere is pseudo-Anosov in the sense of this file exactly when the linear
diffeomorphism of the torus given by its matrix, to which the class lifts on the double cover,
has a pseudo-Anosov mapping class in the sense of `Surface.Mod.IsPseudoAnosov`. -/
theorem isPseudoAnosov_mk_iff_torus
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) (w : FreeGroup (Fin 3)) :
    IsPseudoAnosov (Mod.mk w) ↔
      Surface.Mod.IsPseudoAnosov (Torus.modHom o (homologyMatrix w)) := by
  rw [isPseudoAnosov_mk_iff, Torus.isPseudoAnosov_modHom_iff]

open scoped Manifold in
/-- The lift of a mapping class to the double cover torus is a well defined mapping class of
the torus, in the sense of `Surface.Mod`, up to the hyperelliptic involution, the class of the
matrix `-1`: two words with the same class have matrices whose linear diffeomorphisms of the
torus have the same mapping class, or mapping classes that differ by the involution. -/
theorem modHom_homologyMatrix_eq_or_of_mk_eq
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) {v w : FreeGroup (Fin 3)}
    (h : Mod.mk v = Mod.mk w) :
    Torus.modHom o (homologyMatrix w) = Torus.modHom o (homologyMatrix v) ∨
      Torus.modHom o (homologyMatrix w) =
        Torus.modHom o (-1) * Torus.modHom o (homologyMatrix v) := by
  rcases homologyMatrix_eq_or_eq_neg_of_mk_eq h with h1 | h1
  · exact Or.inl (by rw [h1])
  · exact Or.inr (by rw [h1, ← map_mul, neg_one_mul])

open scoped Manifold in
/-- The lift to the double cover torus as a homomorphism: the mapping class group of the
four-punctured sphere maps to the mapping class group `Surface.Mod` of the torus taken modulo
the hyperelliptic involution, the class of a word going to the class of the linear
diffeomorphism given by its matrix. -/
theorem exists_hom_torus
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    ∃ f : Mod →* Surface.Mod o (∅ : Set (Circle × Circle)) ⧸
        Subgroup.normalClosure {Torus.modHom o (-1)},
      ∀ w : FreeGroup (Fin 3),
        f (Mod.mk w) = QuotientGroup.mk (Torus.modHom o (homologyMatrix w)) := by
  set N : Subgroup (Surface.Mod o (∅ : Set (Circle × Circle))) :=
    Subgroup.normalClosure {Torus.modHom o (-1)} with hN
  let g : FreeGroup (Fin 3) →* Surface.Mod o (∅ : Set (Circle × Circle)) ⧸ N :=
    (QuotientGroup.mk' N).comp ((Torus.modHom o).comp homologyMatrix)
  have hle : Subgroup.normalClosure relators ≤ g.ker := by
    refine Subgroup.normalClosure_le_normal fun r hr => ?_
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    change QuotientGroup.mk' N (Torus.modHom o (homologyMatrix r)) = 1
    rcases homologyMatrix_eq_one_or_neg_one_of_mem_relators hr with h1 | h1
    · rw [h1, map_one, map_one]
    · rw [h1, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact Subgroup.subset_normalClosure (Set.mem_singleton _)
  exact ⟨QuotientGroup.lift (Subgroup.normalClosure relators) g hle, fun w => rfl⟩

end Surface.SphereFour.Sanity
