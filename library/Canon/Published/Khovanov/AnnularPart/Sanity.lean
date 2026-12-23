/-
Tests for the homogeneous parts of a map of Khovanov chains in the annular grading.
-/
import Canon.Published.Khovanov.AnnularPart
import Canon.Diagram.AnnularCode.Sanity
import Canon.Khovanov.AnnularComplex.Sanity
import Canon.Khovanov.CurrentAlgebraAction
import Canon.Khovanov.LeePhi.Sanity
import Canon.Published2.AnnularKhovanov.Matrix
import Canon.StandardForms.AnnularFiltration

/-!
# Tests for `Published.Khovanov.annularPart`

* A map is the sum of its parts, and the parts are the only homogeneous maps of different degrees
  with this sum.
* The Khovanov differential has a part of degree `0`, the differential of sutured annular Khovanov
  homology, and a part of degree `-2`, and no others; Lee's map `Φ` has parts of the degrees `0` and
  `2`, and no others.
* On the closure of the braid with two strands and one crossing both parts of the differential are
  different from zero, and Lee's map has a part of degree `2`.
-/

namespace Published.Khovanov.AnnularPartSanity

open KhovanovB KhovanovB.AnnularComplexSanity Diagram Diagram.Example CircleWeight HomogeneousPart

variable (R : Type) [CommRing R] (A : AnnularPD)

/-- Value: the coefficients of the part of degree `r` on the generators. -/
theorem annularPart_single (r : ℤ) (d : Module.End R (EnhancedState A.toPD → R))
    (x y : EnhancedState A.toPD) :
    annularPart R A r d (Pi.single x 1) y =
      if kDegree A y = kDegree A x + r then d (Pi.single x 1) y else 0 := by
  simp only [annularPart, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul, Matrix.row,
    Matrix.of_apply]

/-- Two endomorphisms of the chains with the same coefficients on the generators are equal. -/
theorem end_ext {d e : Module.End R (EnhancedState A.toPD → R)}
    (h : ∀ x y, d (Pi.single x 1) y = e (Pi.single x 1) y) : d = e :=
  LinearMap.pi_ext' fun x => LinearMap.ext_ring (funext fun y => h x y)

/-- The part of degree `r` is the map itself exactly when the map changes the annular grading of
every generator by `r`. -/
theorem annularPart_eq_self_iff (r : ℤ) (d : Module.End R (EnhancedState A.toPD → R)) :
    annularPart R A r d = d ↔
      ∀ x y, d (Pi.single x 1) y ≠ 0 → kDegree A y = kDegree A x + r := by
  refine ⟨fun h x y hxy => ?_, fun h => end_ext R A fun x y => ?_⟩
  · by_contra hk
    exact hxy (by rw [← h, annularPart_single, if_neg hk])
  · rw [annularPart_single]
    split_ifs with hk
    · rfl
    · by_contra hxy
      exact hk (h x y (Ne.symm hxy))

/-- A map has only finitely many parts different from zero, and it is their sum. -/
theorem exists_sum_annularPart (d : Module.End R (EnhancedState A.toPD → R)) :
    ∃ s : Finset ℤ, (∀ r ∉ s, annularPart R A r d = 0) ∧ ∑ r ∈ s, annularPart R A r d = d := by
  refine ⟨Finset.univ.image fun p : EnhancedState A.toPD × EnhancedState A.toPD =>
    kDegree A p.2 - kDegree A p.1, fun r hr => end_ext R A fun x y => ?_,
    end_ext R A fun x y => ?_⟩
  · rw [annularPart_single, if_neg fun h => hr ?_]
    · rfl
    · exact Finset.mem_image.2 ⟨(x, y), Finset.mem_univ _, by simp [h]⟩
  · rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single (kDegree A y - kDegree A x)]
    · rw [annularPart_single, if_pos (by ring)]
    · intro r _ hr
      rw [annularPart_single, if_neg (by omega)]
    · exact fun h => absurd (Finset.mem_image.2 ⟨(x, y), Finset.mem_univ _, rfl⟩) h

/-- The parts are determined by the decomposition: if a map is a sum of maps `e r`, where `e r`
changes the annular grading of every generator by `r`, then the `e r` are its parts. -/
theorem eq_annularPart (s : Finset ℤ) (e : ℤ → Module.End R (EnhancedState A.toPD → R))
    (he : ∀ r ∈ s, ∀ x y, e r (Pi.single x 1) y ≠ 0 → kDegree A y = kDegree A x + r) (r : ℤ)
    (hr : r ∈ s) : e r = annularPart R A r (∑ t ∈ s, e t) := by
  refine end_ext R A fun x y => ?_
  rw [annularPart_single, LinearMap.sum_apply, Finset.sum_apply]
  have h0 : ∀ t ∈ s, kDegree A y ≠ kDegree A x + t → e t (Pi.single x 1) y = 0 :=
    fun t ht h => by_contra fun h' => h (he t ht x y h')
  split_ifs with hk
  · rw [Finset.sum_eq_single_of_mem r hr fun t ht htr => h0 t ht (by omega)]
  · exact h0 r hr hk

/-! ### The Khovanov differential -/

/-- The parts of the Khovanov differential, entry by entry. -/
theorem annularPart_differential (r : ℤ) :
    annularPart R A r (differential R A.toPD) = kComponent R mulCoeff comulCoeff A r := by
  refine end_ext R A fun x y => ?_
  rw [annularPart_single, kComponent_single, differential_single]
  rfl

/-- The part of degree `0` of the Khovanov differential is the differential of sutured annular
Khovanov homology. -/
theorem annularPart_zero_differential :
    annularPart R A 0 (differential R A.toPD) = annularDifferential R A :=
  annularPart_differential R A 0

/-- For any signs the part of degree `0` of the Khovanov differential is the differential that
`StandardForms.AnnularFiltration` takes from the entries between generators of equal grading. -/
theorem annularPart_zero_signedDifferential (σ : A.toPD.State → A.toPD.Crossing → ℤ) :
    annularPart R A 0 (signedDifferential R A.toPD σ) =
      StandardForms.AnnularFiltration.signedAnnularDifferential R A σ := by
  simp only [annularPart, add_zero]
  rfl

/-- The entries of the part of degree `0` between the generators of annular grading `k` are those of
the matrix `Published2.AnnularKhovanov.annularMatrix A k`. -/
theorem annularPart_zero_differential_single (k : ℤ)
    (x y : {x : EnhancedState A.toPD // kDegree A x = k}) :
    annularPart ℤ A 0 (differential ℤ A.toPD) (Pi.single x.1 1) y.1 =
      Published2.AnnularKhovanov.annularMatrix A k x y := by
  rw [annularPart_zero_differential]
  rfl

/-- The part of degree `-2` of the Khovanov differential is the operator `∂₋`. -/
theorem annularPart_neg_two_differential :
    annularPart ℂ A (-2) (differential ℂ A.toPD) = lowerOperator A :=
  annularPart_differential ℂ A (-2)

/-- The Khovanov differential is the sum of its parts of the degrees `0` and `-2`. -/
theorem differential_eq_add :
    differential R A.toPD = annularPart R A 0 (differential R A.toPD) +
      annularPart R A (-2) (differential R A.toPD) := by
  rw [annularPart_differential, annularPart_differential]
  exact (annularDifferential_bicomplex R A).1

/-- The Khovanov differential has no parts of other degrees. -/
theorem annularPart_differential_eq_zero {r : ℤ} (h0 : r ≠ 0) (h2 : r ≠ -2) :
    annularPart R A r (differential R A.toPD) = 0 := by
  refine end_ext R A fun x y => ?_
  rw [annularPart_single, differential_single]
  split_ifs with hk
  · by_cases h : incidence A.toPD x y = 0
    · rw [h, Int.cast_zero]
      rfl
    · have := kDegree_eq_or_of_incidence A x y h
      omega
  · rfl

/-- Example: on the closure of the braid with two strands and one positive crossing the part of
degree `-2` sends `v₊ ⊗ v₊` to the generator of grading `0` to which the part of degree `0` does not
send it; the part of degree `0` sends `v₊ ⊗ v₋` to the other generator over the second smoothing. -/
theorem annularPart_differential_braid :
    annularPart ℤ annularBraid (-2) (differential ℤ _) (Pi.single (braidGen false []) 1)
        (braidGen true []) = 1 ∧
      annularPart ℤ annularBraid 0 (differential ℤ _) (Pi.single (braidGen false []) 1)
        (braidGen true []) = 0 ∧
      annularPart ℤ annularBraid 0 (differential ℤ _) (Pi.single (braidGen false [1]) 1)
        (braidGen true [1]) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [annularPart_single, differential_single] <;> decide

/-! ### Lee's deformation -/

/-- An entry of Lee's map `Φ` keeps the annular grading or raises it by two. -/
theorem kDegree_eq_or_of_phi (x y : EnhancedState A.toPD)
    (h : cubeIncidence phiMulCoeff phiComulCoeff A.toPD x y ≠ 0) :
    kDegree A y = kDegree A x ∨ kDegree A y = kDegree A x + 2 := by
  rw [cubeIncidence_phi_eq] at h
  by_cases hq : y.qDegree = x.qDegree
  · exact absurd (if_pos hq) h
  · rw [if_neg hq] at h
    have hd := (isLeeCube_planar A.toPD A.arcSign
      fun s C => A.abs_circleWeight_arcSign_le_one s C).degree_mem _ _ h
    simp only [biDeg, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_sub,
      Prod.snd_sub, kDegree_eq_annularDeg, ← qDegree_eq_cube] at hd
    omega

/-- The parts of Lee's map `Φ`, entry by entry. -/
theorem annularPart_leePhi (r : ℤ) :
    annularPart ℚ A r (leePhi A.toPD) = kComponent ℚ phiMulCoeff phiComulCoeff A r := by
  refine end_ext ℚ A fun x y => ?_
  rw [annularPart_single, kComponent_single, LeePhiSanity.leePhi_single]

/-- Lee's map `Φ` has no parts of degrees other than `0` and `2`. -/
theorem annularPart_leePhi_eq_zero {r : ℤ} (h0 : r ≠ 0) (h2 : r ≠ 2) :
    annularPart ℚ A r (leePhi A.toPD) = 0 := by
  refine end_ext ℚ A fun x y => ?_
  rw [annularPart_single, LeePhiSanity.leePhi_single]
  split_ifs with hk
  · by_cases h : cubeIncidence phiMulCoeff phiComulCoeff A.toPD x y = 0
    · rw [h, Int.cast_zero]
      rfl
    · have := kDegree_eq_or_of_phi A x y h
      omega
  · rfl

/-- Lee's map `Φ` is the sum of its parts of the degrees `0` and `2`. -/
theorem leePhi_eq_add :
    leePhi A.toPD = annularPart ℚ A 0 (leePhi A.toPD) + annularPart ℚ A 2 (leePhi A.toPD) := by
  refine end_ext ℚ A fun x y => ?_
  rw [LinearMap.add_apply, Pi.add_apply, annularPart_single, annularPart_single,
    LeePhiSanity.leePhi_single]
  by_cases h : cubeIncidence phiMulCoeff phiComulCoeff A.toPD x y = 0
  · simp [h]
  · rcases kDegree_eq_or_of_phi A x y h with hk | hk
    · rw [if_pos (by omega), if_neg (by omega), add_zero]
    · rw [if_neg (by omega), if_pos hk, zero_add]

/-- With complex coefficients the part of degree `2` of Lee's deformation is the operator
`∂₊^Lee`. -/
theorem annularPart_two_lee :
    annularPart ℂ A 2 (Matrix.vecMulLinear (Matrix.of fun x y =>
      (cubeIncidence phiMulCoeff phiComulCoeff A.toPD x y : ℂ))) = raiseOperator A := by
  refine end_ext ℂ A fun x y => ?_
  rw [annularPart_single, raiseOperator, kComponent_single]
  simp only [Matrix.vecMulLinear_apply, Matrix.single_one_vecMul, Matrix.row, Matrix.of_apply]

/-- Example: on the closure of the braid with two strands and one positive crossing the part of
degree `2` of Lee's map sends `v₋ ⊗ v₋` to a generator, and its part of degree `0` sends `v₋ ⊗ v₋`
to zero. -/
theorem annularPart_leePhi_braid :
    annularPart ℚ annularBraid 2 (leePhi _) (Pi.single (braidGen false [1, 2]) 1)
        (braidGen true []) = 1 ∧
      annularPart ℚ annularBraid 0 (leePhi _) (Pi.single (braidGen false [1, 2]) 1) = 0 := by
  refine ⟨?_, funext fun y => ?_⟩
  · rw [annularPart_single, LeePhiSanity.leePhi_single, if_pos (by decide)]
    exact_mod_cast (by decide : cubeIncidence phiMulCoeff phiComulCoeff annularBraid.toPD
      (braidGen false [1, 2]) (braidGen true []) = 1)
  · rw [annularPart_single, LeePhiSanity.leePhi_single]
    split_ifs with h
    · have h0 : ∀ y, kDegree annularBraid y = kDegree annularBraid (braidGen false [1, 2]) + 0 →
          cubeIncidence phiMulCoeff phiComulCoeff annularBraid.toPD (braidGen false [1, 2]) y =
            0 := by
        decide
      rw [h0 y h, Int.cast_zero]
      rfl
    · rfl

end Published.Khovanov.AnnularPartSanity
