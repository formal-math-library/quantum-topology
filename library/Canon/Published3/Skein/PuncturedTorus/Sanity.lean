/-
Tests for the pairs of curves of the once-punctured torus.
-/
import Canon.Published3.Skein.PuncturedTorus
import Canon.Lemmas.Skein.TorusPresentation
import Canon.Lemmas.Skein.TorusThreadedBasis
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Tests for the pairs of curves of the once-punctured torus

* The relations written out (`relators_subset_iff`), and the third curve as the bracket of the
  first two when `δ` is invertible (`isCurvePair_iff`).
* The loop around the puncture is central (`boundary_commute`) and the same for the three curves
  in cyclic order (`boundary_cyclic`).
* The two twists keep the relations and the loop around the puncture (`isCurvePair_twistFirst`,
  `isCurvePair_twistSecond`), and the bracket in the other order undoes the first one
  (`bracket_twistFirst`).
* Examples: the curves of slopes `(1, 0)` and `(0, 1)` in the skein algebra of the closed torus,
  where the loop around the filled puncture is `-A² - A⁻²` (`isCurvePair_torus`); three by three
  matrices over `ℤ/7` at `A = 3` (`isCurvePair_matrices`); the scalar `A + A⁻¹`, twice, with
  `-A⁴ - A⁻⁴` (`isCurvePair_scalars`).
* Computed values for matrices and for numbers, and a pair that is none for any scalar
  (`not_isCurvePair_one`).
-/

namespace Published3.PuncturedTorus.Sanity

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]

/-! ### The relations -/

/-- The bracket times `δ` is the deformed commutator. -/
theorem delta_smul_bracket (A : Rˣ) [Invertible (Kauffman.delta A)] (a b : B) :
    Kauffman.delta A • bracket A a b = deformedCommutator A a b := by
  rw [bracket, smul_smul, mul_invOf_self, one_smul]

/-- An element which times `δ` is the deformed commutator is the bracket. -/
theorem eq_bracket (A : Rˣ) [Invertible (Kauffman.delta A)] {a b c : B}
    (h : deformedCommutator A a b = Kauffman.delta A • c) : c = bracket A a b := by
  rw [bracket, h, smul_smul, invOf_mul_self, one_smul]

/-- For elements that commute the bracket is the product divided by `A + A⁻¹`. -/
theorem add_smul_bracket_of_commute (A : Rˣ) [Invertible (Kauffman.delta A)] {a b : B}
    (h : Commute a b) : ((A : R) + ↑A⁻¹) • bracket A a b = a * b := by
  have hA : Kauffman.delta A = ((A : R) + ↑A⁻¹) * ((A : R) - ↑A⁻¹) := by
    rw [Kauffman.delta]; ring
  have e : deformedCommutator A a b = ((A : R) - ↑A⁻¹) • (a * b) := by
    rw [deformedCommutator, ← h.eq, sub_smul]
  have h₁ : ((A : R) + ↑A⁻¹) * ⅟(Kauffman.delta A) * ((A : R) - ↑A⁻¹) = 1 := by
    rw [← invOf_mul_self (Kauffman.delta A)]
    linear_combination -⅟(Kauffman.delta A) * hA
  rw [bracket, e, smul_smul, smul_smul, h₁, one_smul]

/-- The three relations, written out. -/
theorem relators_subset_iff (A : Rˣ) (a b c : B) :
    Skein.cyclicCommutatorRelators A ![a, b, c] ⊆ {0} ↔
      deformedCommutator A a b = Kauffman.delta A • c ∧
        deformedCommutator A b c = Kauffman.delta A • a ∧
          deformedCommutator A c a = Kauffman.delta A • b := by
  have h : Skein.cyclicCommutatorRelators A ![a, b, c] ⊆ {0} ↔ ∀ i : Fin 3,
      deformedCommutator A (![a, b, c] i) (![a, b, c] (i + 1)) -
        Kauffman.delta A • ![a, b, c] (i + 2) = 0 := Set.range_subset_iff
  rw [h, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [sub_eq_zero]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, fun i => i.elim0⟩⟩

/-- When `δ` is invertible the third element of a pair of curves is the bracket. -/
theorem isCurvePair_iff (A : Rˣ) [Invertible (Kauffman.delta A)] (e : R) (a b : B) :
    IsCurvePair A e a b ↔
      bracket A b (bracket A a b) = a ∧ bracket A (bracket A a b) a = b ∧
        boundary A a b (bracket A a b) = algebraMap R B e := by
  constructor
  · rintro ⟨c, hc, he⟩
    obtain ⟨h₁, h₂, h₃⟩ := (relators_subset_iff A a b c).mp hc
    obtain rfl := eq_bracket A h₁
    exact ⟨(eq_bracket A h₂).symm, (eq_bracket A h₃).symm, he⟩
  · rintro ⟨h₁, h₂, he⟩
    refine ⟨bracket A a b, (relators_subset_iff A a b _).mpr ⟨?_, ?_, ?_⟩, he⟩
    · exact (delta_smul_bracket A a b).symm
    · rw [← delta_smul_bracket, h₁]
    · rw [← delta_smul_bracket, h₂]

/-! ### The loop around the puncture -/

/-- The loop around the puncture has the same expression in the three curves in cyclic order. -/
theorem boundary_cyclic (A : Rˣ) {a b c : B}
    (h₁ : deformedCommutator A a b = Kauffman.delta A • c)
    (h₃ : deformedCommutator A c a = Kauffman.delta A • b) :
    boundary A b c a = boundary A a b c := by
  have e₁ : (A : R) • (a * b * c) - (↑A⁻¹ : R) • (b * a * c) = Kauffman.delta A • c ^ 2 := by
    have := congrArg (· * c) h₁
    simpa only [deformedCommutator, sub_mul, smul_mul_assoc, pow_two] using this
  have e₃ : (A : R) • (b * c * a) - (↑A⁻¹ : R) • (b * a * c) = Kauffman.delta A • b ^ 2 := by
    have := congrArg (b * ·) h₃
    simpa only [deformedCommutator, mul_sub, mul_smul_comm, pow_two, mul_assoc] using this
  have e : (A : R) • (b * c * a) = (A : R) • (a * b * c) - Kauffman.delta A • c ^ 2 +
      Kauffman.delta A • b ^ 2 := by
    rw [← e₁, ← e₃]; abel
  rw [boundary, boundary, e, Kauffman.delta]
  module

/-- The loop around the puncture commutes with the first curve. -/
theorem boundary_commute (A : Rˣ) {a b c : B}
    (h₁ : deformedCommutator A a b = Kauffman.delta A • c)
    (h₃ : deformedCommutator A c a = Kauffman.delta A • b) :
    Commute (boundary A a b c) a := by
  have key : boundary A a b c * a - a * boundary A a b c =
      a * b * (deformedCommutator A c a - Kauffman.delta A • b) -
        a * (deformedCommutator A a b - Kauffman.delta A • c) * c +
        (A : R) • ((deformedCommutator A a b - Kauffman.delta A • c) * b) +
        (↑A⁻¹ : R) • (b * (deformedCommutator A a b - Kauffman.delta A • c)) -
        (A : R) • (c * (deformedCommutator A c a - Kauffman.delta A • b)) -
        (↑A⁻¹ : R) • ((deformedCommutator A c a - Kauffman.delta A • b) * c) := by
    simp only [boundary, deformedCommutator, Kauffman.delta, Algebra.algebraMap_eq_smul_one,
      add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, pow_two,
      one_mul, mul_one]
    module
  rw [h₁, h₃, sub_self, sub_self] at key
  exact sub_eq_zero.mp (by simpa using key)

/-- The loop around the puncture is central: it commutes with the three curves. -/
theorem boundary_commute_curves (A : Rˣ) {a b c : B}
    (h : Skein.cyclicCommutatorRelators A ![a, b, c] ⊆ {0}) :
    Commute (boundary A a b c) a ∧ Commute (boundary A a b c) b ∧
      Commute (boundary A a b c) c := by
  obtain ⟨h₁, h₂, h₃⟩ := (relators_subset_iff A a b c).mp h
  refine ⟨boundary_commute A h₁ h₃, ?_, ?_⟩
  · rw [← boundary_cyclic A h₁ h₃]
    exact boundary_commute A h₂ h₁
  · rw [← boundary_cyclic A h₁ h₃, ← boundary_cyclic A h₂ h₁]
    exact boundary_commute A h₃ h₂

/-! ### The twists -/

/-- Two ways of twisting a curve twice. -/
theorem bracket_bracket (A : Rˣ) [Invertible (Kauffman.delta A)] (a b : B) :
    bracket A a (bracket A b a) = bracket A (bracket A a b) a := by
  simp only [bracket, deformedCommutator, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    mul_assoc]
  module

/-- The product of two curves that meet once, resolved at the crossing. -/
theorem mul_eq_bracket_add_bracket (A : Rˣ) [Invertible (Kauffman.delta A)] (a b : B) :
    a * b = (A : R) • bracket A a b + (↑A⁻¹ : R) • bracket A b a := by
  have hA : (A : R) * ↑A⁻¹ = 1 := A.mul_inv
  have e : (A : R) • deformedCommutator A a b + (↑A⁻¹ : R) • deformedCommutator A b a =
      Kauffman.delta A • (a * b) := by
    rw [deformedCommutator, deformedCommutator, Kauffman.delta]
    match_scalars <;> ring
  rw [bracket, bracket, smul_comm (A : R), smul_comm (↑A⁻¹ : R), ← smul_add, e, smul_smul,
    invOf_mul_self, one_smul]

/-- The first twist is undone by the bracket in the other order: `b` is the bracket of the twisted
curve and `a`. -/
theorem bracket_twistFirst (A : Rˣ) [Invertible (Kauffman.delta A)] {e : R} {a b : B}
    (h : IsCurvePair A e a b) :
    bracket A (twistFirst A (a, b)).2 (twistFirst A (a, b)).1 = b :=
  ((isCurvePair_iff A e a b).mp h).2.1

/-- The first twist keeps the relations and the loop around the puncture. -/
theorem isCurvePair_twistFirst (A : Rˣ) [Invertible (Kauffman.delta A)] {e : R} {a b : B}
    (h : IsCurvePair A e a b) :
    IsCurvePair A e (twistFirst A (a, b)).1 (twistFirst A (a, b)).2 := by
  obtain ⟨h₁, h₂, he⟩ := (isCurvePair_iff A e a b).mp h
  set c := bracket A a b with hc
  refine (isCurvePair_iff A e a c).mpr ⟨?_, ?_, ?_⟩
  · rw [bracket_bracket, h₂, h₁]
  · rw [← bracket_bracket, h₂]
  · rw [← he]
    have hA : (A : R) * ↑A⁻¹ = 1 := A.mul_inv
    have e₁ : a * c = (A : R) • bracket A a c + (↑A⁻¹ : R) • b := by
      rw [mul_eq_bracket_add_bracket A a c, h₂]
    have e₂ : a * b = (A : R) • c + (↑A⁻¹ : R) • bracket A b a :=
      mul_eq_bracket_add_bracket A a b
    have e₃ : b * a = (A : R) • bracket A b a + (↑A⁻¹ : R) • c :=
      mul_eq_bracket_add_bracket A b a
    -- the two products of `b` with the two curves into which `a c` is resolved
    have e₄ : b * bracket A a c = (↑A⁻¹ : R) • (b * (a * c)) - (↑A⁻¹ : R) ^ 2 • b ^ 2 := by
      rw [e₁, mul_add, mul_smul_comm, mul_smul_comm, ← pow_two]
      match_scalars
      · linear_combination -hA
      · ring
    have e₅ : b * (a * c) = (A : R) • (bracket A b a * c) + (↑A⁻¹ : R) • c ^ 2 := by
      rw [← mul_assoc, e₃, add_mul, smul_mul_assoc, smul_mul_assoc, pow_two]
    rw [boundary, boundary, e₁, e₂, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, smul_mul_assoc, e₄, e₅, ← pow_two, ← pow_two]
    match_scalars
    · ring
    · linear_combination (A : R) * ↑A⁻¹ * hA
    · linear_combination (↑A⁻¹ : R) ^ 2 * hA
    · linear_combination -(↑A⁻¹ : R) ^ 2 * hA
    · ring
    · ring

/-- The second twist keeps the relations and the loop around the puncture. -/
theorem isCurvePair_twistSecond (A : Rˣ) [Invertible (Kauffman.delta A)] {e : R} {a b : B}
    (h : IsCurvePair A e a b) :
    IsCurvePair A e (twistSecond A (a, b)).1 (twistSecond A (a, b)).2 := by
  obtain ⟨h₁, h₂, he⟩ := (isCurvePair_iff A e a b).mp h
  set c := bracket A a b with hc
  refine (isCurvePair_iff A e c b).mpr ⟨?_, ?_, ?_⟩
  · rw [bracket_bracket, h₁]
  · rw [← bracket_bracket, h₁, h₂]
  · rw [← he]
    have hA : (A : R) * ↑A⁻¹ = 1 := A.mul_inv
    have e₁ : c * b = (A : R) • bracket A c b + (↑A⁻¹ : R) • a := by
      rw [mul_eq_bracket_add_bracket A c b, h₁]
    have e₂ : b * c = (A : R) • a + (↑A⁻¹ : R) • bracket A c b := by
      rw [mul_eq_bracket_add_bracket A b c, h₁]
    rw [boundary, boundary, e₁, mul_assoc a b c, e₂, add_mul, mul_add, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, mul_smul_comm, ← pow_two, ← pow_two]
    module

/-! ### Examples -/

/-- In the Kauffman bracket skein algebra of the closed torus, at any unit of any commutative
ring, the curves of slopes `(1, 0)` and `(0, 1)` satisfy the relations, and the loop around the
puncture, which bounds a disc once the puncture is filled, is `-A² - A⁻²`. -/
theorem isCurvePair_torus (R : Type*) [CommRing R] (A : Rˣ) :
    IsCurvePair A (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) (Skein.torusThreaded R A (1, 0))
      (Skein.torusThreaded R A (0, 1)) := by
  have h := (Skein.torusThreaded_isThreadedFamily R A).torusRelations
  have hz₁ : Skein.TorusProductToSum.zp A 1 = (A : R) := Skein.TorusProductToSum.zp_one A
  have hz₂ : Skein.TorusProductToSum.zp A (-1) = (↑A⁻¹ : R) := Skein.TorusProductToSum.zp_neg_one A
  have hz₃ : Skein.TorusProductToSum.zp A 2 = (A : R) ^ 2 := by
    simp [Skein.TorusProductToSum.zp, zpow_ofNat]
  have hz₄ : Skein.TorusProductToSum.zp A (-2) = (↑A⁻¹ : R) ^ 2 := by
    rw [Skein.TorusProductToSum.zp, zpow_neg, ← inv_zpow, zpow_ofNat, Units.val_pow_eq_pow_val]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  rw [hz₁, hz₂, hz₃, hz₄] at h₁ h₂ h₃
  rw [hz₁, hz₃, hz₄] at h₄
  refine ⟨Skein.torusThreaded R A (1, 1), (relators_subset_iff A _ _ _).mpr ⟨h₁, h₂, h₃⟩, ?_⟩
  have h₅ := congrArg (fun x => -x + algebraMap R _ ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) h₄
  rw [boundary]
  refine Eq.trans ?_ (h₅.trans ?_)
  · abel
  · rw [← map_neg, ← map_add]
    congr 1
    ring

/-- The unit `3` of `ℤ/7`. -/
def three : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩

/-- At `A = 3` in `ℤ/7` the element `δ = 5` has the inverse `3`. -/
local instance invertibleDelta : Invertible (Kauffman.delta three) := ⟨3, by decide, by decide⟩

/-- The bracket of two matrix units. -/
theorem bracket_matrixUnits :
    bracket three (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 7)) !![0, 0; 1, 0] =
      !![2, 0; 0, 6] := by
  decide

/-- The first twist of a pair of matrix units. -/
theorem twistFirst_matrixUnits :
    twistFirst three ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 7)), !![0, 0; 1, 0]) =
      (!![0, 1; 0, 0], !![2, 0; 0, 6]) := by
  decide

/-- The second twist of a pair of matrix units. -/
theorem twistSecond_matrixUnits :
    twistSecond three ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 7)), !![0, 0; 1, 0]) =
      (!![2, 0; 0, 6], !![0, 0; 1, 0]) := by
  decide

/-- The value of the loop around the puncture at three matrix units. -/
theorem boundary_matrixUnits :
    boundary three (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 7)) !![0, 0; 1, 0]
      !![1, 0; 0, 0] = !![0, 0; 0, 6] := by
  decide

/-- The value of the loop around the puncture at three numbers. -/
theorem boundary_numbers : boundary three (1 : ZMod 7) 2 3 = 2 := by
  decide

/-- The action of the skein algebra of the torus on the functions on three points, over `ℤ/7` at
`A = 3`: the first curve acts by `X + X⁻¹`, the second by `Y + Y⁻¹`, where `X` multiplies by
`1, 2, 4` and `Y` is the cyclic shift; the loop around the puncture acts by `-A² - A⁻² = 1`. -/
theorem isCurvePair_matrices :
    IsCurvePair three 1 (!![2, 0, 0; 0, 6, 0; 0, 0, 6] : Matrix (Fin 3) (Fin 3) (ZMod 7))
      !![0, 1, 1; 1, 0, 1; 1, 1, 0] := by
  refine (isCurvePair_iff three 1 _ _).mpr ⟨by decide, by decide, by decide⟩

/-- The scalar `A + A⁻¹`, taken twice, satisfies the relations, and the loop around the puncture
is `-A⁴ - A⁻⁴`. -/
theorem isCurvePair_scalars (A : Rˣ) :
    IsCurvePair A (-(A : R) ^ 4 - (↑A⁻¹ : R) ^ 4) ((A : R) + ↑A⁻¹) ((A : R) + ↑A⁻¹) := by
  have hA : (A : R) * ↑A⁻¹ = 1 := A.mul_inv
  have h : deformedCommutator A ((A : R) + ↑A⁻¹) ((A : R) + ↑A⁻¹) =
      Kauffman.delta A • ((A : R) + ↑A⁻¹) := by
    rw [deformedCommutator, Kauffman.delta]
    simp only [smul_eq_mul]
    ring
  refine ⟨(A : R) + ↑A⁻¹, (relators_subset_iff A _ _ _).mpr ⟨h, h, h⟩, ?_⟩
  rw [boundary]
  simp only [smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
  linear_combination -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) * hA

/-- The numbers `1` and `2` of `ℤ/7` do not satisfy the relations at `A = 3`, for any value of the
loop around the puncture. -/
theorem not_isCurvePair_numbers (e : ZMod 7) : ¬ IsCurvePair three e (1 : ZMod 7) 2 := by
  rw [isCurvePair_iff]
  rintro ⟨h, -, -⟩
  exact absurd h (by decide)

end Published3.PuncturedTorus.Sanity
