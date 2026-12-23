/-
Tests for the vectors of a Weyl module given by the divided powers of a generator.
-/
import Canon.Lemmas.QuantumGroup.RestrictedCommutation
import Canon.Lemmas.Tilting.RankOneTilting
import Canon.Published3.QuantumGroup.WeylDividedVector
import Mathlib.Tactic

/-!
# Tests for divided powers on the highest weight vector

In rank one, at every unit of every commutative ring, the vectors `v, F v, …, F^(n) v` are a basis
of the Weyl module of highest weight `n`; `F^(j) v` has the weight `n - 2 j`, is zero for `j > n`,
and `F F^(j) v = [j + 1] F^(j + 1) v`.
-/

namespace Published3.QuantumGroup.WeylDividedVectorSanity

open _root_.QuantumGroup Tilting

/-- The vector `F_i^(0) v` is the highest weight vector. -/
theorem weylDividedVector_zero {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
    (x : I → ℤ) (i : I) :
    weylDividedVector C B ζ x i 0 = WeylModule.highestWeightVector C B ζ x := by
  rw [weylDividedVector, RestrictedUq.F_zero, one_smul]

/-- The divided power `F_i^(r)` sends `F_i^(s) v` to the multiple of `F_i^(r + s) v` by the Gaussian
binomial coefficient of `r + s` and `r`. -/
theorem F_smul_weylDividedVector {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
    (x : I → ℤ) (i : I) (r s : ℕ) :
    RestrictedUq.F (RootDatum.rootLattice C) B ζ i r • weylDividedVector C B ζ x i s =
      qBinomial (ζ ^ C.d i) (r + s) r • weylDividedVector C B ζ x i (r + s) := by
  rw [weylDividedVector, weylDividedVector, smul_smul, RestrictedUq.F_mul_F, smul_assoc]

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ) (x : I → ℤ)
  (n : ℕ) (hx : x default = n)

/-- In rank one `F^(j) v` is the `j`-th vector of the standard basis. -/
theorem weylDividedVector_eq_symm_single (i : I) (j : Fin (n + 1)) :
    weylDividedVector C B ζ x i j =
      (WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1) := by
  rw [LinearEquiv.eq_symm_apply]
  ext j'
  have h := rankOneCoord_F_smul_symm_single C B ζ x n hx i j 0 j'
  rw [← WeylModule.rankOneCoord_highestWeightVector C B ζ x n hx, LinearEquiv.symm_apply_apply] at h
  rw [weylDividedVector, h, Fin.val_zero, zero_add, Pi.single_apply]
  by_cases hj : j' = j
  · rw [hj, if_pos rfl, if_pos rfl, qBinomial_self]
  · rw [if_neg fun h => hj (Fin.ext h), if_neg hj]

include hx in
/-- In rank one `F^(j) v` vanishes for `j > n`. -/
theorem weylDividedVector_eq_zero (i : I) {j : ℕ} (hj : n < j) :
    weylDividedVector C B ζ x i j = 0 := by
  apply (WeylModule.rankOneCoord C B ζ x n hx).injective
  ext j'
  have h := rankOneCoord_F_smul_symm_single C B ζ x n hx i j 0 j'
  rw [← WeylModule.rankOneCoord_highestWeightVector C B ζ x n hx, LinearEquiv.symm_apply_apply] at h
  rw [weylDividedVector, h, if_neg (by have := j'.2; simp only [Fin.val_zero]; omega), map_zero,
    Pi.zero_apply]

include hx in
/-- In rank one the vectors `v, F v, …, F^(n) v` form a basis. -/
theorem exists_basis (i : I) : ∃ b : Module.Basis (Fin (n + 1)) B (WeylModule C B ζ x),
    ∀ j, b j = weylDividedVector C B ζ x i j :=
  ⟨(Pi.basisFun B (Fin (n + 1))).map (WeylModule.rankOneCoord C B ζ x n hx).symm, fun j => by
    rw [weylDividedVector_eq_symm_single C B ζ x n hx, Module.Basis.map_apply, Pi.basisFun_apply]⟩

include hx in
/-- In rank one `F^(j) v` has the weight `n - 2 j`. -/
theorem weylDividedVector_mem_weightSpace (i : I) (j : Fin (n + 1)) :
    weylDividedVector C B ζ x i j ∈ RestrictedUq.weightSpace (WeylModule.action C B ζ x)
      fun _ => (n : ℤ) - 2 * ((j : ℕ) : ℤ) := by
  rw [weylDividedVector_eq_symm_single C B ζ x n hx]
  exact rankOneCoord_symm_single_mem_weightSpace C B ζ x n hx j

/-- In the two-dimensional representation of the quantum group of `sl₂` the generator `F` does not
kill the highest weight vector. -/
theorem weylDividedVector_one_ne_zero : weylDividedVector (CartanDatum.typeA 1) ℚ 1 1 0 1 ≠ 0 := by
  intro h
  have h1 := weylDividedVector_eq_symm_single (CartanDatum.typeA 1) ℚ 1 1 1 rfl 0 1
  rw [Fin.val_one, h] at h1
  have h2 := congrFun ((LinearEquiv.eq_symm_apply _).1 h1) 1
  rw [map_zero, Pi.single_eq_same] at h2
  exact zero_ne_one h2

/-- In the three-dimensional representation of the quantum group of `sl₂` at `ζ = 1` the vector
`F^(2) v` is half of `F (F v)`. -/
theorem two_smul_weylDividedVector_two :
    (2 : ℚ) • weylDividedVector (CartanDatum.typeA 1) ℚ 1 2 0 2 =
      RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ 1 0 1 •
        weylDividedVector (CartanDatum.typeA 1) ℚ 1 2 0 1 := by
  rw [F_smul_weylDividedVector, one_pow]
  congr 1
  norm_num [qBinomial]

end Published3.QuantumGroup.WeylDividedVectorSanity
