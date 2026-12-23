import Canon.RepresentationTheory.Hecke.IwahoriStandardBasis

noncomputable section

namespace CoxeterSystem.IwahoriStandardBasisSanity

open CoxeterSystem LaurentPolynomial

section General

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable {R : Type*} [CommRing R] (p : M.HeckeParameters R)

/-- `ℓ(s_i s_j) = ℓ(s_j) + 1` when `s_i ≠ s_j`. -/
theorem length_simple_mul_simple {i j : B} (h : cs.simple i ≠ cs.simple j) :
    cs.length (cs.simple i * cs.simple j) = cs.length (cs.simple j) + 1 := by
  rcases cs.length_simple_mul (cs.simple j) i with h1 | h1
  · exact h1
  · exfalso
    rw [cs.length_simple, Nat.add_eq_right, cs.length_eq_zero_iff, mul_eq_one_iff_eq_inv,
      inv_simple] at h1
    exact h h1

/-- SIDE, ascent branch: `δ_1 T_t = δ_{1·t}`, literally `w * cs.simple j`. -/
theorem rightOperator_single_one (j : B) :
    cs.rightOperator p j (Finsupp.single 1 1) = Finsupp.single (1 * cs.simple j) 1 :=
  cs.rightOperator_single_of_length p (by rw [one_mul, cs.length_simple, cs.length_one])

/-- SIDE, `s_i ≠ s_j`: `δ_{s_i} T_{s_j} = δ_{s_i s_j}`. -/
theorem rightOperator_single_simple {i j : B} (h : cs.simple i ≠ cs.simple j) :
    cs.rightOperator p j (Finsupp.single (cs.simple i) 1) =
      Finsupp.single (cs.simple i * cs.simple j) 1 :=
  cs.rightOperator_single_of_length p (by
    rw [length_simple_mul_simple cs h, cs.length_simple, cs.length_simple])

/-- a/b placing, descent branch: `δ_{s_j} T_{s_j} = a_j δ_{s_j} + b_j δ_1`. -/
theorem rightOperator_single_simple_self (j : B) :
    cs.rightOperator p j (Finsupp.single (cs.simple j) 1) =
      p.a j • Finsupp.single (cs.simple j) 1 + p.b j • Finsupp.single 1 1 := by
  rw [cs.rightOperator_single_of_length_add p (by
    rw [simple_mul_simple_self, cs.length_one, cs.length_simple]), simple_mul_simple_self]

/-- The standard basis vector at `1` is `1`, any `p`. -/
theorem standardBasis_one : cs.standardBasis p 1 = 1 := by
  rw [standardBasis_apply, ← cs.wordProd_nil, ← cs.iwahoriHeckeWord_eq_standard p [] (by
    rw [IsReduced, wordProd_nil, length_one, List.length_nil])]
  rfl

end General

/-- `A₂` → `S₃`, `s_0 ↦ (0 1)`, `s_1 ↦ (1 2)`. -/
def a2Perm : (CoxeterMatrix.A 2).Group →* Equiv.Perm (Fin 3) :=
  (CoxeterMatrix.A 2).toCoxeterSystem.lift
    ⟨![Equiv.swap 0 1, Equiv.swap 1 2], by unfold CoxeterMatrix.IsLiftable; decide⟩

/-- `a2Perm` on the simple reflections. -/
theorem a2Perm_simple (i : Fin 2) :
    a2Perm ((CoxeterMatrix.A 2).toCoxeterSystem.simple i) =
      ![Equiv.swap 0 1, Equiv.swap 1 2] i :=
  lift_apply_simple _ _ i

/-- In type `A₂`, `s_0 s_1 ≠ s_1 s_0`. -/
theorem A2_simple_mul_ne :
    (CoxeterMatrix.A 2).toCoxeterSystem.simple 0 * (CoxeterMatrix.A 2).toCoxeterSystem.simple 1 ≠
      (CoxeterMatrix.A 2).toCoxeterSystem.simple 1 *
        (CoxeterMatrix.A 2).toCoxeterSystem.simple 0 := by
  intro h
  have := congrArg a2Perm h
  rw [map_mul, map_mul, a2Perm_simple, a2Perm_simple] at this
  revert this
  decide

/-- In type `A₂`, `s_0 ≠ s_1`. -/
theorem A2_simple_ne :
    (CoxeterMatrix.A 2).toCoxeterSystem.simple 0 ≠ (CoxeterMatrix.A 2).toCoxeterSystem.simple 1 :=
  fun h ↦ A2_simple_mul_ne (by rw [h])

/-- Kills SIDE (`rightOperator` acting on the left): `δ_{s_0} T_{s_1} = δ_{s_0 s_1}` in `A₂`. -/
theorem A2_rightOperator_row {R : Type*} [CommRing R]
    (q : (CoxeterMatrix.A 2).HeckeParameters R) :
    (CoxeterMatrix.A 2).toCoxeterSystem.rightOperator q 1
        (Finsupp.single ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0) 1) =
      Finsupp.single ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0 *
        (CoxeterMatrix.A 2).toCoxeterSystem.simple 1) 1 :=
  rightOperator_single_simple _ q A2_simple_ne

/-- Kills ORDER (`rightWordOperator` unreversed): `δ_1 T_{s_0} T_{s_1} = δ_{s_0 s_1}` in `A₂`. -/
theorem A2_rightWordOperator_row {R : Type*} [CommRing R]
    (q : (CoxeterMatrix.A 2).HeckeParameters R) :
    (CoxeterMatrix.A 2).toCoxeterSystem.rightWordOperator q [0, 1] (Finsupp.single 1 1) =
      Finsupp.single ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0 *
        (CoxeterMatrix.A 2).toCoxeterSystem.simple 1) 1 := by
  rw [rightWordOperator, List.map_cons, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.prod_cons,
    List.prod_singleton, Module.End.mul_apply, rightOperator_single_one, one_mul,
    rightOperator_single_simple _ q A2_simple_ne]

/-- In type `A₂`, `ℓ(s_0 s_1) = 2`. -/
theorem A2_length_01 :
    (CoxeterMatrix.A 2).toCoxeterSystem.length ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0 *
      (CoxeterMatrix.A 2).toCoxeterSystem.simple 1) = 2 := by
  rw [length_simple_mul_simple _ A2_simple_ne, length_simple]

/-- In type `A₂`, `ℓ(s_0 s_1 s_0) = 3` (the longest element; not a simple reflection in `S₃`). -/
theorem A2_length_010 :
    (CoxeterMatrix.A 2).toCoxeterSystem.length ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0 *
      (CoxeterMatrix.A 2).toCoxeterSystem.simple 1 *
        (CoxeterMatrix.A 2).toCoxeterSystem.simple 0) = 3 := by
  rcases (CoxeterMatrix.A 2).toCoxeterSystem.length_mul_simple
    ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0 *
      (CoxeterMatrix.A 2).toCoxeterSystem.simple 1) 0 with h | h
  · rw [h, A2_length_01]
  · exfalso
    rw [A2_length_01] at h
    obtain ⟨k, hk⟩ := (CoxeterMatrix.A 2).toCoxeterSystem.length_eq_one_iff.mp
      (show (CoxeterMatrix.A 2).toCoxeterSystem.length
        ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0 *
          (CoxeterMatrix.A 2).toCoxeterSystem.simple 1 *
            (CoxeterMatrix.A 2).toCoxeterSystem.simple 0) = 1 by omega)
    have := congrArg a2Perm hk
    rw [map_mul, map_mul, a2Perm_simple, a2Perm_simple, a2Perm_simple] at this
    revert this
    fin_cases k <;> decide

/-- The braid relation of `A₂` in `W`: `s_0 s_1 s_0 = s_1 s_0 s_1`. -/
theorem A2_braid :
    (CoxeterMatrix.A 2).toCoxeterSystem.simple 0 * (CoxeterMatrix.A 2).toCoxeterSystem.simple 1 *
        (CoxeterMatrix.A 2).toCoxeterSystem.simple 0 =
      (CoxeterMatrix.A 2).toCoxeterSystem.simple 1 *
        (CoxeterMatrix.A 2).toCoxeterSystem.simple 0 *
          (CoxeterMatrix.A 2).toCoxeterSystem.simple 1 := by
  have h := (CoxeterMatrix.A 2).toCoxeterSystem.simple_mul_simple_pow 0 1
  rw [show (CoxeterMatrix.A 2) 0 1 = 3 from rfl, pow_three] at h
  have h' : (CoxeterMatrix.A 2).toCoxeterSystem.simple 0 *
      (CoxeterMatrix.A 2).toCoxeterSystem.simple 1 *
        (CoxeterMatrix.A 2).toCoxeterSystem.simple 0 *
      ((CoxeterMatrix.A 2).toCoxeterSystem.simple 1 *
        (CoxeterMatrix.A 2).toCoxeterSystem.simple 0 *
          (CoxeterMatrix.A 2).toCoxeterSystem.simple 1) = 1 := by
    rw [← h]
    group
  rw [eq_inv_of_mul_eq_one_left h', mul_inv_rev, mul_inv_rev, inv_simple, inv_simple,
    mul_assoc]

/-- Rank 2, the braid relation in `H` at the printed data (`A₂`): `T_0 T_1 T_0 = T_1 T_0 T_1`,
from the length relation and the braid relation of `W`. -/
theorem A2_generic_braid :
    (CoxeterMatrix.A 2).toCoxeterSystem.genericIwahoriHeckeGenerator 0 *
        (CoxeterMatrix.A 2).toCoxeterSystem.genericIwahoriHeckeGenerator 1 *
          (CoxeterMatrix.A 2).toCoxeterSystem.genericIwahoriHeckeGenerator 0 =
      (CoxeterMatrix.A 2).toCoxeterSystem.genericIwahoriHeckeGenerator 1 *
        (CoxeterMatrix.A 2).toCoxeterSystem.genericIwahoriHeckeGenerator 0 *
          (CoxeterMatrix.A 2).toCoxeterSystem.genericIwahoriHeckeGenerator 1 := by
  have hb := A2_braid
  have l2 : (CoxeterMatrix.A 2).toCoxeterSystem.length
      ((CoxeterMatrix.A 2).toCoxeterSystem.simple 1 *
        (CoxeterMatrix.A 2).toCoxeterSystem.simple 0) = 2 := by
    rw [length_simple_mul_simple _ (Ne.symm A2_simple_ne), length_simple]
  simp only [genericIwahoriHeckeGenerator, ← iwahoriHeckeStandard_simple]
  rw [iwahoriHeckeStandard_mul_of_length _ _ _ _
      (by rw [A2_length_01, length_simple, length_simple]),
    iwahoriHeckeStandard_mul_of_length _ _ _ _ (by rw [A2_length_010, A2_length_01, length_simple]),
    iwahoriHeckeStandard_mul_of_length _ _ _ _ (by rw [l2, length_simple, length_simple]),
    iwahoriHeckeStandard_mul_of_length _ _ _ _ (by rw [← hb, A2_length_010, l2, length_simple]),
    hb]

/-- Rank 2, `H` is not commutative (`A₂`, printed data): `T_0 T_1 ≠ T_1 T_0`, read off the
standard basis (`T_0 T_1 = T_{s_0 s_1}` and `s_0 s_1 ≠ s_1 s_0`). -/
theorem A2_generic_generators_not_commute :
    (CoxeterMatrix.A 2).toCoxeterSystem.genericIwahoriHeckeGenerator 0 *
        (CoxeterMatrix.A 2).toCoxeterSystem.genericIwahoriHeckeGenerator 1 ≠
      (CoxeterMatrix.A 2).toCoxeterSystem.genericIwahoriHeckeGenerator 1 *
        (CoxeterMatrix.A 2).toCoxeterSystem.genericIwahoriHeckeGenerator 0 := by
  simp only [genericIwahoriHeckeGenerator, ← iwahoriHeckeStandard_simple]
  rw [iwahoriHeckeStandard_mul_of_length _ _ _ _
      (by rw [A2_length_01, length_simple, length_simple]),
    iwahoriHeckeStandard_mul_of_length _ _ _ _ (by
      rw [length_simple_mul_simple _ (Ne.symm A2_simple_ne), length_simple, length_simple]),
    ← standardBasis_apply, ← standardBasis_apply]
  exact ((CoxeterMatrix.A 2).toCoxeterSystem.standardBasis _).injective.ne A2_simple_mul_ne

/-- Rank 2, coordinates (`A₂`, printed data): `T_0 T_1` has coordinates `δ_{s_0 s_1}`. -/
theorem A2_standardBasis_repr :
    ((CoxeterMatrix.A 2).toCoxeterSystem.standardBasis (.generic _)).repr
        ((CoxeterMatrix.A 2).toCoxeterSystem.genericIwahoriHeckeGenerator 0 *
          (CoxeterMatrix.A 2).toCoxeterSystem.genericIwahoriHeckeGenerator 1) =
      Finsupp.single ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0 *
        (CoxeterMatrix.A 2).toCoxeterSystem.simple 1) 1 := by
  simp only [genericIwahoriHeckeGenerator, ← iwahoriHeckeStandard_simple]
  rw [iwahoriHeckeStandard_mul_of_length _ _ _ _
      (by rw [A2_length_01, length_simple, length_simple]),
    ← standardBasis_apply, Module.Basis.repr_self]

/-- Rank 2, the printed descent relation (`A₂`):
`T_0 T_{s_0 s_1} = (q − 1) T_{s_0 s_1} + q T_{s_1}`. -/
theorem A2_generic_descent :
    (CoxeterMatrix.A 2).toCoxeterSystem.genericIwahoriHeckeGenerator 0 *
        (CoxeterMatrix.A 2).toCoxeterSystem.iwahoriHeckeStandard (.generic _)
          ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0 *
            (CoxeterMatrix.A 2).toCoxeterSystem.simple 1) =
      (T 2 - 1 : ℤ[T;T⁻¹]) • (CoxeterMatrix.A 2).toCoxeterSystem.iwahoriHeckeStandard (.generic _)
          ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0 *
            (CoxeterMatrix.A 2).toCoxeterSystem.simple 1) +
        (T 2 : ℤ[T;T⁻¹]) • (CoxeterMatrix.A 2).toCoxeterSystem.iwahoriHeckeStandard (.generic _)
          ((CoxeterMatrix.A 2).toCoxeterSystem.simple 1) := by
  rw [genericIwahoriHeckeGenerator_mul_of_isLeftDescent _ 0 _ (by
    rw [IsLeftDescent, ← mul_assoc, simple_mul_simple_self, one_mul, A2_length_01, length_simple]
    omega), ← mul_assoc, simple_mul_simple_self, one_mul]

/-- Unequal parameters in type `B₂` (`m = 4` even): `a = (1, 2)`, `b = (3, 5)`. -/
def b2Params : (CoxeterMatrix.B 2).HeckeParameters ℤ :=
  ⟨![1, 2], ![3, 5], fun i j h ↦ by rw [Nat.odd_iff] at h; revert i j; decide⟩

/-- Rank 2, unequal parameters (`B₂`): T3 holds at `(0, 1)` and the quadratic relation
`T_1² = 2 T_1 + 5` carries the parameters of `s_1`. -/
theorem B2_rows :
    Commute ((CoxeterMatrix.B 2).toCoxeterSystem.iwahoriHeckeOperator b2Params 0)
        ((CoxeterMatrix.B 2).toCoxeterSystem.rightOperator b2Params 1) ∧
      (CoxeterMatrix.B 2).toCoxeterSystem.iwahoriHeckeGenerator b2Params 1 *
          (CoxeterMatrix.B 2).toCoxeterSystem.iwahoriHeckeGenerator b2Params 1 =
        (2 : ℤ) • (CoxeterMatrix.B 2).toCoxeterSystem.iwahoriHeckeGenerator b2Params 1 +
          (5 : ℤ) • 1 :=
  ⟨iwahoriHeckeOperator_commute_rightOperator _ _ 0 1,
    IwahoriStandardBasis.iwahoriHeckeGenerator_mul_self _ b2Params 1⟩

/-- Integer parameters in type `A₁`: `a = 2`, `b = 3`. -/
def a1Params : (CoxeterMatrix.A 1).HeckeParameters ℤ :=
  ⟨fun _ ↦ 2, fun _ ↦ 3, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

/-- Kills a/b SWAPPED in `rightOperator`: `δ_s T_s = 2 δ_s + 3 δ_1` in `A₁` at `a = 2`, `b = 3`. -/
theorem A1_rightOperator_row :
    (CoxeterMatrix.A 1).toCoxeterSystem.rightOperator a1Params 0
        (Finsupp.single ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) 1) =
      (2 : ℤ) • Finsupp.single ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) 1 +
        (3 : ℤ) • Finsupp.single 1 1 :=
  rightOperator_single_simple_self _ a1Params 0

/-- At `B = ∅`: the basis vector at `1` is `1`, and `evalOne` is bijective. -/
theorem empty_rows {W : Type*} [Group W] {M₀ : CoxeterMatrix Empty} (cs₀ : CoxeterSystem M₀ W)
    {R : Type*} [CommRing R] (p₀ : M₀.HeckeParameters R) :
    cs₀.standardBasis p₀ 1 = 1 ∧ Function.Bijective (cs₀.evalOne p₀) :=
  ⟨standardBasis_one cs₀ p₀, cs₀.evalOne_bijective p₀⟩

end CoxeterSystem.IwahoriStandardBasisSanity
