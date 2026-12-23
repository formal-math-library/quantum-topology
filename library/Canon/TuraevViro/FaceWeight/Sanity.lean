/-
Tests of the weight of a face of a coloured triangulation.
-/
import Canon.TuraevViro.FaceWeight
import Canon.TuraevViro.StateSum.Sanity
import Canon.Lemmas.TuraevViro.Values

/-!
# Tests of the weight of a face

The weight of a face written out with quantum factorials; that it does not depend on the side from
which the three edges of the face are read; its value `1` at the colouring zero; its values on the
two faces of a tetrahedron glued to itself, for every unit `A` and at `A = 2` in the rational
numbers; its value `1` at the level `3` at a primitive sixth root of unity; that it is the factor
by which the state sum of Kauffman and Lins divides; and its relation with the face symbol, the
weight of a face in the form of the state sum with quantum `6j`-symbols.
-/

namespace TuraevViro.FaceWeightSanity

open GluedTetrahedra QuantumGroup GluedTetrahedraSanity

variable {K : Type*} [Field K] {M : Type*} [TopologicalSpace M]

/-- The trihedral coefficient depends only on the multiset of its three colours. -/
theorem theta_congr (A : Kˣ) {i j k i' j' k' : ℕ}
    (h : ({i, j, k} : Multiset ℕ) = {i', j', k'}) : theta A i j k = (theta A i' j' k' : K) := by
  have hs : i + j + k = i' + j' + k' := by
    have := congrArg Multiset.sum h
    simpa [Multiset.insert_eq_cons, add_assoc] using this
  rw [theta_eq, theta_eq, h, hs]

/-- The weight of a face written out: with `(c₁, c₂, c₃)` the colours of the three edges of the
face and `s = (c₁ + c₂ + c₃) / 2`, it is
`(-1)^s [(c₁+c₂-c₃)/2]! [(c₂+c₃-c₁)/2]! [(c₃+c₁-c₂)/2]! [s+1]! / ([c₁]! [c₂]! [c₃]!)`. -/
theorem trihedralFaceWeight_eq (T : GluedTetrahedra M) (A : Kˣ) (c : T.Edge → ℕ) (f : T.Face)
    (c₁ c₂ c₃ : ℕ) (h : T.sideColours c (T.side (f, false)) = (c₁, c₂, c₃)) :
    T.trihedralFaceWeight A c f =
      ((-1) ^ ((c₁ + c₂ + c₃) / 2) * qFactorial (A ^ 2) ((c₁ + c₂ - c₃) / 2) *
          qFactorial (A ^ 2) ((c₂ + c₃ - c₁) / 2) * qFactorial (A ^ 2) ((c₃ + c₁ - c₂) / 2) *
          qFactorial (A ^ 2) ((c₁ + c₂ + c₃) / 2 + 1) /
        (qFactorial (A ^ 2) c₁ * qFactorial (A ^ 2) c₂ * qFactorial (A ^ 2) c₃) : K) := by
  rw [trihedralFaceWeight, h]
  rfl

/-- The weight of a face does not depend on the side from which its three edges are read: the
second side gives the same trihedral coefficient as the first. -/
theorem trihedralFaceWeight_eq_side_true (T : GluedTetrahedra M) (A : Kˣ) (c : T.Edge → ℕ)
    (f : T.Face) :
    T.trihedralFaceWeight A c f = (theta A (T.sideColours c (T.side (f, true))).1
      (T.sideColours c (T.side (f, true))).2.1 (T.sideColours c (T.side (f, true))).2.2 : K) := by
  refine theta_congr A ?_
  rw [T.sideColours_multiset, T.sideColours_multiset]
  exact (T.sideMultiset_glue c f).symm

/-- The weight of a face under the colouring with all colours zero is `1`. -/
theorem trihedralFaceWeight_zero (T : GluedTetrahedra M) (A : Kˣ) (f : T.Face) :
    T.trihedralFaceWeight A (fun _ => 0) f = (1 : K) := by
  simp [trihedralFaceWeight, sideColours, colour, theta]

/-- Value. On the rotated tetrahedron `rotatedTetrahedron`, one tetrahedron glued to itself with
two faces and two edges, under the colouring with the colours `a` and `b` of the two edges, the
first face has the weight of the triple `(a, b, a)` and the second that of `(a, a, b)`. -/
theorem trihedralFaceWeight_rotated (A : Kˣ) (a b : ℕ) :
    rotatedTetrahedron.trihedralFaceWeight A (rotatedTetrahedron.colouring a b) (0 : Fin 2) =
        (theta A a b a : K) ∧
      rotatedTetrahedron.trihedralFaceWeight A (rotatedTetrahedron.colouring a b) (1 : Fin 2) =
        (theta A a a b : K) :=
  ⟨rfl, rfl⟩

/-- Value. On the rotated tetrahedron with the colours `1` and `0` both faces have the weight
`-[2]`, for every unit `A`. -/
theorem trihedralFaceWeight_rotated_one_zero (A : Kˣ) (f : rotatedTetrahedron.Face) :
    rotatedTetrahedron.trihedralFaceWeight A (rotatedTetrahedron.colouring 1 0) f =
      (-qInt (A ^ 2) 2 : K) := by
  have h1 : (theta A 1 0 1 : K) = -qInt (A ^ 2) 2 := by
    simp [theta, qFactorial, Finset.prod_range_succ]
  have h2 : (theta A 1 1 0 : K) = -qInt (A ^ 2) 2 := by
    simp [theta, qFactorial, Finset.prod_range_succ]
  have key : ∀ g : Fin 2, g = 0 ∨ g = 1 := by decide
  rcases key f with rfl | rfl
  · exact (trihedralFaceWeight_rotated A 1 0).1.trans h1
  · exact (trihedralFaceWeight_rotated A 1 0).2.trans h2

/-- Value. On the rotated tetrahedron with the colours `1` and `0`, at `A = 2` in the rational
numbers, both faces have the weight `-[2] = -17/4`. -/
theorem trihedralFaceWeight_rotated_rat :
    ∀ f : rotatedTetrahedron.Face,
      rotatedTetrahedron.trihedralFaceWeight (Units.mk0 (2 : ℚ) two_ne_zero)
        (rotatedTetrahedron.colouring 1 0) f = -17 / 4 := by
  intro f
  rw [trihedralFaceWeight_rotated_one_zero]
  simp [qInt, Finset.sum_range_succ, Units.val_zpow_eq_zpow_val]
  norm_num

/-- Value. On the rotated tetrahedron with the colours `2` and `2`, at `A = 2` in the rational
numbers, both faces have the weight `-[3] [4] / [2]² = -70161/1088` of the triple `(2, 2, 2)`. -/
theorem trihedralFaceWeight_rotated_two_two_rat :
    ∀ f : rotatedTetrahedron.Face,
      rotatedTetrahedron.trihedralFaceWeight (Units.mk0 (2 : ℚ) two_ne_zero)
        (rotatedTetrahedron.colouring 2 2) f = -70161 / 1088 := by
  intro f
  have h : (theta (Units.mk0 (2 : ℚ) two_ne_zero) 2 2 2 : ℚ) = -70161 / 1088 := by
    simp [theta, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
      Units.val_zpow_eq_zpow_val]
    norm_num
  have key : ∀ g : Fin 2, g = 0 ∨ g = 1 := by decide
  rcases key f with rfl | rfl
  · exact (trihedralFaceWeight_rotated _ 2 2).1.trans h
  · exact (trihedralFaceWeight_rotated _ 2 2).2.trans h

/-- At the level `3`, at a primitive sixth root of unity, every face of a triangulation has the
weight `1` under every admissible colouring: its colours are `0, 0, 0` or `1, 1, 0` in some order,
and `-[2] = 1`. -/
theorem trihedralFaceWeight_level_three {A : Kˣ} (hA : IsPrimitiveRoot A 6) (T : GluedTetrahedra M)
    {c : T.Edge → ℕ} (hc : c ∈ T.admissibleColourings 3) (f : T.Face) :
    T.trihedralFaceWeight A c f = (1 : K) := by
  classical
  have h2 := CoefficientSanity.qInt_two_of_isPrimitiveRoot_six hA
  simp only [admissibleColourings, Finset.mem_filter] at hc
  have h := hc.2 (T.side (f, false))
  rw [trihedralFaceWeight]
  generalize (T.sideColours c (T.side (f, false))).1 = i at h ⊢
  generalize (T.sideColours c (T.side (f, false))).2.1 = j at h ⊢
  generalize (T.sideColours c (T.side (f, false))).2.2 = k at h ⊢
  obtain ⟨hi, hj, hk, h1, h2', h3, he, -⟩ := h
  have hi' : i ≤ 1 := by omega
  have hj' : j ≤ 1 := by omega
  have hk' : k ≤ 1 := by omega
  interval_cases i <;> interval_cases j <;> interval_cases k <;>
    first
    | (exfalso; revert he; decide)
    | simp [theta, qFactorial, Finset.prod_range_succ, h2]

/-- The weight of a face is the factor by which the weight of a colouring in the state sum of
Kauffman and Lins divides: that weight is the product of the weights `(-1)^(c e) [c e + 1]` of the
edges, times the product of the tetrahedral coefficients of the tetrahedra, divided by the product
of the weights of the faces. -/
theorem kauffmanLinsWeight_eq_div_prod_trihedralFaceWeight (T : GluedTetrahedra M) (A : Kˣ)
    (c : T.Edge → ℕ) :
    T.kauffmanLinsWeight A c =
      ((∏ e : T.Edge, (-1) ^ c e * qInt (A ^ 2) (c e + 1)) *
          (∏ t : T.Tet, tet A (T.colour c t 0 1 (by decide)) (T.colour c t 0 2 (by decide))
            (T.colour c t 1 2 (by decide)) (T.colour c t 2 3 (by decide))
            (T.colour c t 1 3 (by decide)) (T.colour c t 0 3 (by decide))) /
        ∏ f : T.Face, T.trihedralFaceWeight A c f : K) :=
  rfl

/-- Link with the weight of a face in the state sum with quantum `6j`-symbols, the face symbol
`faceWeight`: where `[s + 1]!` does not vanish, `s` being half the sum of the three colours
`(c₁, c₂, c₃)` of the face, the product of the two weights is
`([(c₁+c₂-c₃)/2]! [(c₂+c₃-c₁)/2]! [(c₃+c₁-c₂)/2]!)² / ([c₁]! [c₂]! [c₃]!)`. -/
theorem trihedralFaceWeight_mul_faceWeight (T : GluedTetrahedra M) (A : Kˣ) (c : T.Edge → ℕ)
    (f : T.Face) (c₁ c₂ c₃ : ℕ) (h : T.sideColours c (T.side (f, false)) = (c₁, c₂, c₃))
    (hs : qFactorial (A ^ 2) ((c₁ + c₂ + c₃) / 2 + 1) ≠ (0 : K)) :
    T.trihedralFaceWeight A c f * T.faceWeight A c f =
      ((qFactorial (A ^ 2) ((c₁ + c₂ - c₃) / 2) * qFactorial (A ^ 2) ((c₂ + c₃ - c₁) / 2) *
          qFactorial (A ^ 2) ((c₃ + c₁ - c₂) / 2)) ^ 2 /
        (qFactorial (A ^ 2) c₁ * qFactorial (A ^ 2) c₂ * qFactorial (A ^ 2) c₃) : K) := by
  rw [trihedralFaceWeight, faceWeight, h]
  simp only [theta, faceSymbol]
  have hsign : ((-1 : K) ^ ((c₁ + c₂ + c₃) / 2)) * (-1) ^ ((c₁ + c₂ + c₃) / 2) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [div_mul_div_comm,
    show ((-1 : K) ^ ((c₁ + c₂ + c₃) / 2) * qFactorial (A ^ 2) ((c₁ + c₂ - c₃) / 2) *
          qFactorial (A ^ 2) ((c₂ + c₃ - c₁) / 2) * qFactorial (A ^ 2) ((c₃ + c₁ - c₂) / 2) *
          qFactorial (A ^ 2) ((c₁ + c₂ + c₃) / 2 + 1)) *
        ((-1) ^ ((c₁ + c₂ + c₃) / 2) * qFactorial (A ^ 2) ((c₁ + c₂ - c₃) / 2) *
          qFactorial (A ^ 2) ((c₂ + c₃ - c₁) / 2) * qFactorial (A ^ 2) ((c₃ + c₁ - c₂) / 2)) =
      ((-1 : K) ^ ((c₁ + c₂ + c₃) / 2) * (-1) ^ ((c₁ + c₂ + c₃) / 2)) *
        (qFactorial (A ^ 2) ((c₁ + c₂ - c₃) / 2) * qFactorial (A ^ 2) ((c₂ + c₃ - c₁) / 2) *
          qFactorial (A ^ 2) ((c₃ + c₁ - c₂) / 2)) ^ 2 *
        qFactorial (A ^ 2) ((c₁ + c₂ + c₃) / 2 + 1) by ring,
    hsign, one_mul, mul_div_mul_right _ _ hs]

/-- The weight of a face is not the face symbol: on the rotated tetrahedron with the colours `1`
and `0` at `A = 2` in the rational numbers the faces have the face symbol `-4/17`, the inverse of
their weight `-17/4`. -/
theorem faceWeight_rotated_rat_ne :
    ∀ f : rotatedTetrahedron.Face,
      rotatedTetrahedron.faceWeight (Units.mk0 (2 : ℚ) two_ne_zero)
          (rotatedTetrahedron.colouring 1 0) f = -4 / 17 ∧
        rotatedTetrahedron.trihedralFaceWeight (Units.mk0 (2 : ℚ) two_ne_zero)
            (rotatedTetrahedron.colouring 1 0) f ≠
          rotatedTetrahedron.faceWeight (Units.mk0 (2 : ℚ) two_ne_zero)
            (rotatedTetrahedron.colouring 1 0) f := by
  intro f
  have h1 : (faceSymbol (Units.mk0 (2 : ℚ) two_ne_zero) 1 0 1 : ℚ) = -4 / 17 := by
    simp [faceSymbol, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
      Units.val_zpow_eq_zpow_val]
    norm_num
  have h2 : (faceSymbol (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 0 : ℚ) = -4 / 17 := by
    simp [faceSymbol, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
      Units.val_zpow_eq_zpow_val]
    norm_num
  have key : ∀ g : Fin 2, g = 0 ∨ g = 1 := by decide
  have h : rotatedTetrahedron.faceWeight (Units.mk0 (2 : ℚ) two_ne_zero)
      (rotatedTetrahedron.colouring 1 0) f = -4 / 17 := by
    rcases key f with rfl | rfl
    · exact h1
    · exact h2
  refine ⟨h, ?_⟩
  rw [trihedralFaceWeight_rotated_rat, h]
  norm_num

end TuraevViro.FaceWeightSanity
