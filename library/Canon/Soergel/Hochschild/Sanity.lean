import Canon.Soergel.Hochschild
import Canon.Lemmas.Checks.Soergel.TripleExt
import Canon.Lemmas.Soergel.Basic
import Canon.Lemmas.Soergel.Hochschild
import Canon.Lemmas.Soergel.CochainComplex
import Canon.Lemmas.Soergel.Crossing
import Canon.Lemmas.Soergel.BottSamelson
import Canon.Lemmas.Soergel.TwoStrandUnknot

/-!
# Tests for Hochschild cohomology and triply graded homology

The sign rule and the square of the Koszul differential; Hochschild cohomology in degree zero as
the module of invariants; the values on the regular bimodule, whose Poincaré series is
`((1 + a) / (1 - q)) ^ n` in the variables `q = Q²`, `a = A Q⁻²`; the values on the bimodule
`B_i` on `n` strands, the first bimodule with a nonzero Koszul differential, whose Poincaré
series is `(1 - Q²)⁻ⁿ (1 + Q⁻² A)ⁿ⁻¹ (Q + Q⁻³ A)`; a twisted bimodule on the same
underlying module with different answers in Hochschild degrees zero and one, the latter
depending on the signs of the Koszul differential; the triply graded homology in Hochschild degree
zero as the homology of the complex of invariants; its behaviour under homotopy equivalences
and grading shifts; the comparison with Hochschild homology and
with the triply graded homology defined from it, with the homology of cochain complexes in
Mathlib, and with `Ext` of the polynomial ring `R` over `R ⊗ R`; the triply graded homology of a crossing on two strands, which is that of the
unknot (the second Markov move); and the triply graded homology of the powers of a crossing on
two strands, whose closures are the torus links `T(2, n)`: for odd `n` it has the rank of `n`
shifted copies of the homology of the unknot, the value found by Khovanov, with the trefoil
and the Hopf link as first cases.
-/

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-! ### The Koszul differential -/

/-- Removing the smallest element of a set carries the sign `+1`. -/
theorem koszulSign_pair_fst : koszulSign ({0, 1} : Finset (Fin 2)) 0 = 1 := by
  decide

/-- Removing an element with exactly one smaller element in the set carries the sign `-1`. -/
theorem koszulSign_pair_snd : koszulSign ({0, 1} : Finset (Fin 2)) 1 = -1 := by
  decide

/-- In a three-element set the signs alternate. -/
theorem koszulSign_triple :
    koszulSign ({0, 1, 2} : Finset (Fin 3)) 0 = 1 ∧ koszulSign ({0, 1, 2} : Finset (Fin 3)) 1 = -1 ∧
      koszulSign ({0, 1, 2} : Finset (Fin 3)) 2 = 1 := by
  decide

/-- The Koszul differential of a family concentrated on the empty set, on the set `{i}`, is
`x_i m - m x_i`. -/
theorem koszulD_single_empty_apply (M : BimoduleComplex k n) (m : M.carrier) (i : Fin n) :
    M.koszulD (Pi.single ∅ m) {i} = M.xl i m - M.xr i m :=
  M.koszulD_single_empty m i

/-- The Koszul differential for two variables, on the two-element set:
`(δ φ){0, 1} = (x_0 φ{1} - φ{1} x_0) - (x_1 φ{0} - φ{0} x_1)`. -/
theorem koszulD_pair_apply (M : BimoduleComplex k 2) (φ : Finset (Fin 2) → M.carrier) :
    M.koszulD φ {0, 1} =
      (M.xl 0 (φ {1}) - M.xr 0 (φ {1})) - (M.xl 1 (φ {0}) - M.xr 1 (φ {0})) := by
  have h0 : ({0, 1} : Finset (Fin 2)).erase 0 = {1} := by decide
  have h1 : ({0, 1} : Finset (Fin 2)).erase 1 = {0} := by decide
  have hne : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  rw [koszulD_apply, Finset.sum_insert hne, Finset.sum_singleton, h0, h1, koszulSign_pair_fst,
    koszulSign_pair_snd, one_smul, neg_one_smul, theta_apply, theta_apply]
  abel

/-- The Koszul differential squares to zero. -/
theorem koszulD_koszulD_eq_zero (M : BimoduleComplex k n) (φ : Finset (Fin n) → M.carrier) :
    M.koszulD (M.koszulD φ) = 0 :=
  M.koszulD_koszulD φ

/-- Koszul coboundaries are cocycles. -/
theorem hochschildCoboundary_le (M : BimoduleComplex k n) (a j b : ℤ) :
    M.hochschildCoboundary a j b ≤ M.hochschildCocycle a j b :=
  M.hochschildCoboundary_le_hochschildCocycle a j b

/-! ### Hochschild cohomology -/

/-- A family concentrated on one set of variables is a Koszul cochain of tridegree `(a, j, b)`
exactly when its value lies in internal degree `a + 2 j` and homological degree `b` and, unless
the value is zero, the set has `j` elements. -/
theorem single_mem_hochschildCochain_iff (M : BimoduleComplex k n) (I₀ : Finset (Fin n))
    (m : M.carrier) (a j b : ℤ) :
    Pi.single I₀ m ∈ M.hochschildCochain a j b ↔
      m ∈ M.piece (a + 2 * j) b ∧ (m ≠ 0 → (I₀.card : ℤ) = j) := by
  constructor
  · intro h
    have h1 := h I₀
    rw [Pi.single_eq_same] at h1
    exact ⟨h1.1, fun hm => by_contra fun hc => hm (h1.2 hc)⟩
  · rintro ⟨h1, h2⟩ I
    by_cases hI : I = I₀
    · subst hI
      rw [Pi.single_eq_same]
      exact ⟨h1, fun hc => by_contra fun hm => hc (h2 hm)⟩
    · rw [Pi.single_eq_of_ne hI]
      exact ⟨zero_mem _, fun _ => rfl⟩

/-- The unit of the polynomial ring is a Hochschild cocycle of degree zero of the regular
bimodule, in internal degree zero. -/
theorem single_empty_one_mem_hochschildCocycle_regular (k : Type) [CommRing k] (n : ℕ) :
    Pi.single ∅ (show (regular k n).carrier from (1 : MvPolynomial (Fin n) k)) ∈
      (regular k n).hochschildCocycle 0 0 0 := by
  refine (regular k n).single_empty_mem_hochschildCocycle
    ((regular k n).mem_center.mpr ⟨?_, fun _ => rfl⟩)
  rw [regular_piece_zero]
  exact one_mem_polyPiece k n

/-- The generator of Hochschild degree one dual to a variable, with coefficient `1` in the
regular bimodule, is a cochain of internal degree `-2`: in the variables of the sources it has
degree `a = A Q⁻²`. -/
theorem single_singleton_one_mem_hochschildCochain_regular (k : Type) [CommRing k] (n : ℕ)
    (i : Fin n) :
    Pi.single {i} (show (regular k n).carrier from (1 : MvPolynomial (Fin n) k)) ∈
      (regular k n).hochschildCochain (-2) 1 0 := by
  rw [single_mem_hochschildCochain_iff]
  refine ⟨?_, fun _ => by simp⟩
  rw [regular_piece_zero, show (-2 : ℤ) + 2 * 1 = 0 by norm_num]
  exact one_mem_polyPiece k n

/-- The same generator is not a cochain of internal degree zero. -/
theorem single_singleton_one_not_mem_hochschildCochain_regular (k : Type) [CommRing k]
    [Nontrivial k] (n : ℕ) (i : Fin n) :
    Pi.single {i} (show (regular k n).carrier from (1 : MvPolynomial (Fin n) k)) ∉
      (regular k n).hochschildCochain 0 1 0 := by
  rw [single_mem_hochschildCochain_iff]
  rintro ⟨h1, -⟩
  rw [regular_piece_zero] at h1
  have h2 := eq_of_mem_polyPiece k n one_ne_zero h1 (one_mem_polyPiece k n)
  norm_num at h2

/-- Hochschild cohomology of degree zero is the module of invariants: the homogeneous elements on
which the left and the right multiplication by every variable agree. -/
theorem hochschildCohomology_zero_equiv_invariants (M : BimoduleComplex k n) (a b : ℤ) :
    Nonempty (M.hochschildCohomology a 0 b ≃ₗ[k]
      ↥(M.piece a b ⊓ ⨅ i, LinearMap.ker (M.xl i - M.xr i))) :=
  ⟨M.hochschildCohomologyZeroEquiv a b⟩

/-- Hochschild cohomology vanishes in negative degrees. -/
theorem hochschildCohomology_subsingleton_neg (M : BimoduleComplex k n) (a b : ℤ) {j : ℤ}
    (hj : j < 0) : Subsingleton (M.hochschildCohomology a j b) :=
  M.hochschildCohomology_subsingleton_of_neg a hj b

/-- Hochschild cohomology vanishes in degrees above the number of variables. -/
theorem hochschildCohomology_subsingleton_gt (M : BimoduleComplex k n) (a b : ℤ) {j : ℤ}
    (hj : (n : ℤ) < j) : Subsingleton (M.hochschildCohomology a j b) :=
  M.hochschildCohomology_subsingleton_of_gt a hj b

/-- The Hochschild cohomology of the polynomial ring: the part of Hochschild degree `j` with
polynomial coefficients of ordinary degree `d` is free of rank `C(n, j)` times the number of
monomials of degree `d`. -/
theorem finrank_hochschildCohomology_regular (k : Type) [CommRing k] [Nontrivial k] (n j d : ℕ) :
    Module.finrank k ((regular k n).hochschildCohomology (2 * (d : ℤ) - 2 * (j : ℤ)) j 0) =
      n.choose j * Nat.multichoose n d := by
  rw [← HHH.finrank_regular k n j d]
  exact (HHH.equivOfD (regular k n) rfl _ _ 0).finrank_eq.symm

/-- The Hochschild cohomology of the bimodule `B_i` on `n` strands, in all internal degrees: its
Poincaré series is `(1 - Q²)⁻ⁿ (1 + Q⁻² A)ⁿ⁻¹ (Q + Q⁻³ A)` (Elias and Hogancamp, Example 4.1).
In Hochschild degree zero the coefficient of `Q ^ (2 d + 1)` is the number of monomials of
degree `d`: the centre of `B_i` consists of the multiples of `x_i ⊗ 1 - 1 ⊗ x_{i+1}`, of degree
one. In Hochschild degree `j + 1` the coefficient of `Q ^ (2 d - 1 - 2 j)` has one summand from
`Q (1 + Q⁻² A)ⁿ⁻¹` and one from `Q⁻³ A (1 + Q⁻² A)ⁿ⁻¹`, and the lowest internal degree is
`-3 - 2 j`, with coefficient `C(n - 1, j)`. There is nothing in even internal degrees. -/
theorem finrank_hochschildCohomology_soergel (k : Type) [CommRing k] [Nontrivial k] (n : ℕ)
    (i : Fin (n - 1)) (j d : ℕ) :
    Module.finrank k ((soergel k n i).hochschildCohomology (2 * (d : ℤ) + 1) 0 0) =
        Nat.multichoose n d ∧
      Module.finrank k ((soergel k n i).hochschildCohomology (2 * (d : ℤ) - 1 - 2 * (j : ℤ))
          ((j : ℤ) + 1) 0) =
        (n - 1).choose (j + 1) * Nat.multichoose n d +
          (n - 1).choose j * Nat.multichoose n (d + 1) ∧
      Module.finrank k ((soergel k n i).hochschildCohomology (-3 - 2 * (j : ℤ))
          ((j : ℤ) + 1) 0) = (n - 1).choose j ∧
      Module.finrank k ((soergel k n i).hochschildCohomology (2 * (d : ℤ)) j 0) = 0 :=
  ⟨BottSamelson.finrank_hochschildCohomology_zero k n i d,
    BottSamelson.finrank_hochschildCohomology_succ k n i j d,
    BottSamelson.finrank_hochschildCohomology_bottom k n i j,
    BottSamelson.finrank_hochschildCohomology_of_even k n i (even_two_mul _) j⟩

/-- Two strands, low degrees: the coefficients `1` of `Q`, `1` of `Q⁻³ A`, `3` of `Q⁻¹ A`, `5` of
`Q A`, `1` of `Q⁻⁵ A²` and `2` of `Q⁻³ A²` in `(1 - Q²)⁻² (1 + Q⁻² A) (Q + Q⁻³ A)`. For the
regular bimodule the coefficient of `Q⁻² A` is `2` and that of `A` is `4`. -/
theorem finrank_hochschildCohomology_soergel_two :
    Module.finrank ℚ ((soergel ℚ 2 0).hochschildCohomology 1 0 0) = 1 ∧
      Module.finrank ℚ ((soergel ℚ 2 0).hochschildCohomology (-3) 1 0) = 1 ∧
      Module.finrank ℚ ((soergel ℚ 2 0).hochschildCohomology (-1) 1 0) = 3 ∧
      Module.finrank ℚ ((soergel ℚ 2 0).hochschildCohomology 1 1 0) = 5 ∧
      Module.finrank ℚ ((soergel ℚ 2 0).hochschildCohomology (-5) 2 0) = 1 ∧
      Module.finrank ℚ ((soergel ℚ 2 0).hochschildCohomology (-3) 2 0) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := BottSamelson.finrank_hochschildCohomology_zero ℚ 2 0 0
    simpa [Nat.multichoose] using h
  · have h := BottSamelson.finrank_hochschildCohomology_bottom ℚ 2 0 0
    simpa using h
  · have h := BottSamelson.finrank_hochschildCohomology_succ ℚ 2 0 0 0
    simpa [Nat.multichoose] using h
  · have h := BottSamelson.finrank_hochschildCohomology_succ ℚ 2 0 0 1
    simpa [Nat.multichoose] using h
  · have h := BottSamelson.finrank_hochschildCohomology_bottom ℚ 2 0 1
    norm_num at h
    exact h
  · have h := BottSamelson.finrank_hochschildCohomology_succ ℚ 2 0 1 0
    norm_num [Nat.multichoose] at h
    exact h

/-- Over the rationals, the polynomial ring in two variables twisted by the transposition has
the same underlying graded module as the regular bimodule but no Hochschild cohomology in degree
zero, whereas the regular bimodule has the polynomial ring itself. -/
theorem hochschildCohomology_zero_twistedRegular_subsingleton (a b : ℤ) :
    Subsingleton ((twistedRegular ℚ 2 (Equiv.swap 0 1)).hochschildCohomology a 0 b) := by
  have e := (twistedRegular ℚ 2 (Equiv.swap 0 1)).hochschildCohomologyZeroEquiv a b
  have hσ : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
  rw [center_twistedRegular_eq_bot ℚ 2 hσ a b] at e
  exact e.toEquiv.subsingleton

/-- Hochschild cohomology of degree one of the polynomial ring in two variables twisted by the
transposition, for cochains with coefficients of ordinary degree one. By the sign rule of the
Koszul differential the cocycles are the antisymmetric pairs `(ℓ, -ℓ)` of linear forms, and
modulo the coboundaries `(c (x_0 - x_1), -c (x_0 - x_1))` the cohomology has rank one, the part
of degree one of `R / (x_0 - x_1)`. For the regular bimodule the rank in this bidegree is
four. -/
theorem hochschildCohomology_one_twistedRegular (k : Type) [Field k] :
    (∀ φ ∈ (twistedRegular k 2 (Equiv.swap 0 1)).hochschildCocycle 0 1 0, φ {0} + φ {1} = 0) ∧
      Module.finrank k ((twistedRegular k 2 (Equiv.swap 0 1)).hochschildCohomology 0 1 0) = 1 :=
  ⟨fun _ hφ => twistedRegular_swap_cocycle_add k hφ,
    finrank_hochschildCohomology_one_twistedRegular_swap k⟩

/-! ### Triply graded homology -/

/-- The triply graded homology of the regular bimodule, that is of the identity braid on `n`
strands, in all tridegrees. Its Poincaré series is `((1 + a) / (1 - q)) ^ n` in the variables
`q = Q²` and `a = A Q⁻²`: the coefficient of `a ^ j q ^ d` is `C(n, j)` times the number of
monomials of degree `d` in `n` variables. -/
theorem finrank_HHH_regular (k : Type) [CommRing k] [Nontrivial k] (n : ℕ) (a j b : ℤ) :
    Module.finrank k (HHH (regular k n) a j b) =
      if b = 0 ∧ 0 ≤ j ∧ 0 ≤ a + 2 * j ∧ Even a then
        n.choose j.toNat * Nat.multichoose n ((a + 2 * j) / 2).toNat
      else 0 :=
  HHH.finrank_regular_eq k n a j b

/-- One strand: the unknot has Poincaré series `(1 + a) / (1 - q)`, so one class in each of the
tridegrees `Q ^ (2 d)` and `Q ^ (2 d - 2) A`. -/
theorem finrank_HHH_regular_one (d : ℕ) :
    Module.finrank ℚ (HHH (regular ℚ 1) (2 * (d : ℤ)) 0 0) = 1 ∧
      Module.finrank ℚ (HHH (regular ℚ 1) (2 * (d : ℤ) - 2) 1 0) = 1 := by
  constructor
  · have h := HHH.finrank_regular ℚ 1 0 d
    rw [Nat.cast_zero, mul_zero, sub_zero] at h
    rw [h]
    simp
  · have h := HHH.finrank_regular ℚ 1 1 d
    rw [Nat.cast_one, mul_one] at h
    rw [h]
    simp

/-- Two strands, low degrees: the coefficients `2` of `q`, `2` of `a`, `1` of `a²` and `4` of
`a q` in `((1 + a) / (1 - q))²`. -/
theorem finrank_HHH_regular_two :
    Module.finrank ℚ (HHH (regular ℚ 2) 2 0 0) = 2 ∧
      Module.finrank ℚ (HHH (regular ℚ 2) (-2) 1 0) = 2 ∧
      Module.finrank ℚ (HHH (regular ℚ 2) (-4) 2 0) = 1 ∧
      Module.finrank ℚ (HHH (regular ℚ 2) 0 1 0) = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := HHH.finrank_regular ℚ 2 0 1
    simpa [Nat.multichoose] using this
  · have := HHH.finrank_regular ℚ 2 1 0
    simpa [Nat.multichoose] using this
  · have := HHH.finrank_regular ℚ 2 2 0
    simpa [Nat.multichoose] using this
  · have := HHH.finrank_regular ℚ 2 1 1
    simpa [Nat.multichoose] using this

/-- The regular bimodule has no triply graded homology in odd internal degree, and none outside
homological degree zero. -/
theorem finrank_HHH_regular_eq_zero (k : Type) [CommRing k] [Nontrivial k] (n : ℕ) :
    Module.finrank k (HHH (regular k n) 1 0 0) = 0 ∧
      Module.finrank k (HHH (regular k n) 0 0 1) = 0 := by
  constructor
  · rw [HHH.finrank_regular_eq]
    norm_num
  · rw [HHH.finrank_regular_eq]
    norm_num

/-- If the differential of the complex vanishes, the triply graded homology is the Hochschild
cohomology of its terms. -/
theorem HHH_equiv_hochschildCohomology_of_d_eq_zero (M : BimoduleComplex k n) (h : M.d = 0)
    (a j b : ℤ) : Nonempty (HHH M a j b ≃ₗ[k] M.hochschildCohomology a j b) :=
  ⟨HHH.equivOfD M h a j b⟩

/-- In Hochschild degree zero the triply graded homology is the homology of the complex of
invariants: the invariant elements killed by the differential, modulo the differentials of
invariant elements. -/
theorem HHH_zero_equiv_homology_invariants (M : BimoduleComplex k n) (a b : ℤ) :
    Nonempty (HHH M a 0 b ≃ₗ[k]
      (↥((M.piece a b ⊓ ⨅ i, LinearMap.ker (M.xl i - M.xr i)) ⊓ LinearMap.ker M.d) ⧸
        ((M.piece a (b - 1) ⊓ ⨅ i, LinearMap.ker (M.xl i - M.xr i)).map M.d).submoduleOf
          ((M.piece a b ⊓ ⨅ i, LinearMap.ker (M.xl i - M.xr i)) ⊓ LinearMap.ker M.d))) :=
  ⟨HHH.zeroEquiv M a b⟩

/-- The class of a closed invariant element vanishes in the triply graded homology exactly when
the element is the differential of an invariant element of the previous homological degree. -/
theorem HHH_ofCentral_eq_zero_iff (M : BimoduleComplex k n) (a b : ℤ)
    (m : M.closedCenter a b) :
    HHH.ofCentral M a b m = 0 ↔
      ∃ m' : M.carrier, (m' ∈ M.piece a (b - 1) ∧ ∀ i, M.xl i m' = M.xr i m') ∧ M.d m' = m.1 := by
  rw [HHH.ofCentral_eq_zero_iff]
  simp only [mem_center]

/-! ### The differential of the complex, homotopy invariance and grading shifts -/

/-- The complex `R → R` given by the identity of the polynomial ring is contractible, so its
triply graded homology vanishes in every tridegree. -/
theorem HHH_identityCone_subsingleton (k : Type) [CommRing k] (n : ℕ) (a j b : ℤ) :
    Subsingleton (HHH (identityCone k n) a j b) :=
  HHH.subsingleton_of_contraction (identityConeHomotopy k n) (isHom_identityConeHomotopy k n)
    (identityCone_d_comp_homotopy k n) a j b

/-- The Hochschild cohomology of the term of homological degree zero of the complex `R → R` is
not zero: the triply graded homology takes the differential of the complex into account. -/
theorem hochschildCohomology_identityCone_nontrivial (k : Type) [CommRing k] [Nontrivial k]
    (n : ℕ) : Nontrivial ((identityCone k n).hochschildCohomology 0 0 0) := by
  have hm : ((0, 1) : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) ∈
      (identityCone k n).center 0 0 := by
    refine (identityCone k n).mem_center.mpr ⟨?_, fun _ => rfl⟩
    refine (mem_identityCone_piece k n 0 0 (0, 1)).mpr ⟨zero_mem _, ?_⟩
    rw [if_pos rfl]
    exact one_mem_polyPiece k n
  have hne : (⟨(0, 1), hm⟩ : (identityCone k n).center 0 0) ≠ 0 := by
    intro h
    have h1 := congrArg (fun m : (identityCone k n).center 0 0 =>
      (m.1 : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k).2) h
    exact one_ne_zero h1
  have := nontrivial_of_ne _ _ hne
  exact ((identityCone k n).hochschildCohomologyZeroEquiv 0 0).symm.injective.nontrivial

/-- Homotopy equivalent complexes of graded bimodules have isomorphic triply graded homology in
every tridegree. -/
theorem HHH_linearEquiv_of_homotopyEquivalent (M N : BimoduleComplex k n)
    (h : M.HomotopyEquivalent N) (a j b : ℤ) : Nonempty (HHH M a j b ≃ₗ[k] HHH N a j b) :=
  h.nonempty_linearEquiv_HHH a j b

/-- The triply graded homology of the shifted complex `Q^a T^b M` in tridegree `(p, j, q)` is
that of `M` in tridegree `(p - a, j, q - b)`: the group of homological degree `q` is the homology
at the term of homological degree `q` itself. -/
theorem HHH_shift_linearEquiv (M : BimoduleComplex k n) (a b p j q : ℤ) :
    Nonempty (HHH (M.shift a b) p j q ≃ₗ[k] HHH M (p - a) j (q - b)) :=
  Crossing.HHH_shift_nonempty_linearEquiv M a b p j q

/-- The polynomial ring in one variable placed in homological degree one, `T R`: the class of
the unknot of tridegree `(0, 0, 0)` sits in homological degree one, and there is none in
homological degree zero. -/
theorem finrank_HHH_shift_regular_one :
    Module.finrank ℚ (HHH ((regular ℚ 1).shift 0 1) 0 0 1) = 1 ∧
      Module.finrank ℚ (HHH ((regular ℚ 1).shift 0 1) 0 0 0) = 0 := by
  constructor
  · rw [Crossing.finrank_HHH_shift, HHH.finrank_regular_eq]
    norm_num [Nat.multichoose]
  · rw [Crossing.finrank_HHH_shift, HHH.finrank_regular_eq]
    norm_num

/-! ### Comparison with Hochschild homology -/

/-- For a bimodule over the polynomial ring in `n` variables, Hochschild cohomology and Hochschild
homology are isomorphic, `HH^j ≅ HH_{n - j}`: the classes of internal degree `a` of `HH^j`
correspond to the classes of `HH_{n - j}` whose Koszul coefficients have internal degree
`a + 2 j`. -/
theorem hochschildCohomology_linearEquiv_hochschildHomology (M : BimoduleComplex k n)
    (a j b : ℤ) :
    Nonempty (M.hochschildCohomology a j b ≃ₗ[k]
      hochschildHomology M ((n : ℤ) - j) (a + 2 * j) b) :=
  ⟨M.hochschildCohomologyEquivHomology a j b⟩

/-- The triply graded homology defined from Hochschild cohomology is isomorphic to the one defined
from Hochschild homology, in Hochschild degree `n - j` and polynomial degree `a + 2 j`. -/
theorem HHH_linearEquiv_tripleHomology (M : BimoduleComplex k n) (a j b : ℤ) :
    Nonempty (HHH M a j b ≃ₗ[k] tripleHomology M ((n : ℤ) - j) (a + 2 * j) b) :=
  ⟨HHH.equivTripleHomology M a j b⟩

/-! ### Comparison with the homology of cochain complexes in Mathlib -/

/-- Hochschild cohomology is the homology of the cochain complex of Koszul cochains. -/
theorem hochschildCohomology_linearEquiv_homology (M : BimoduleComplex k n) (a j b : ℤ) :
    Nonempty (M.hochschildCohomology a j b ≃ₗ[k] (M.koszulComplex a b).homology j) :=
  M.hochschildCohomology_nonempty_linearEquiv_homology a j b

/-- The triply graded homology is the homology of the cochain complex formed by the Hochschild
cohomology groups of the terms, with the maps induced by the differential. -/
theorem HHH_linearEquiv_homology (M : BimoduleComplex k n) (a j b : ℤ) :
    Nonempty (HHH M a j b ≃ₗ[k] (M.hochschildComplex a j).homology b) :=
  HHH.nonempty_linearEquiv_homology M a j b

/-! ### Comparison with `Ext` -/

section Ext

open CategoryTheory.Abelian DirectSum Checks.Hochschild
open scoped ModuleCat.Algebra

/-- Hochschild cohomology is `Ext`: the sum over the internal degrees of the Hochschild cohomology of
degree `j` of the term of `M` in homological degree `b` is the group `Ext` of degree `j` of the
polynomial ring `R` by this term, in the category of modules over `R ⊗ R`. -/
theorem hochschildCohomology_linearEquiv_ext (M : BimoduleComplex k n) (j : ℕ) (b : ℤ) :
    Nonempty ((⨁ a : ℤ, M.hochschildCohomology a j b) ≃ₗ[k] Ext (ringModule k n) (term M b) j) :=
  ⟨cohomologyEquivExt M j b⟩

/-- The triply graded homology of `M` comes from `Ext`: apply the functor `Ext` of degree `j` of the
polynomial ring `R`, over `R ⊗ R`, to every term of `M` and take the homology of the resulting
complex. -/
theorem HHH_linearEquiv_homology_ext (M : BimoduleComplex k n) (j : ℕ) (b : ℤ) :
    Nonempty ((⨁ a : ℤ, HHH M a j b) ≃ₗ[k]
      (((extFunctor k n j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (termComplex M)).homology b) :=
  ⟨tripleEquivExt M j b⟩

end Ext

/-! ### A crossing: the second Markov move on two strands -/

/-- The Rouquier complex of the positive crossing on two strands, in the normalisation of
Hogancamp and Mellit, has a nonzero differential and non-symmetric terms. Its triply graded
homology has in every tridegree the dimension of that of the identity braid on one strand, with
no shift: the positive Markov move. -/
theorem finrank_HHH_rouquierHM_crossing (k : Type) [CommRing k] [Nontrivial k] (a j b : ℤ) :
    Module.finrank k (HHH (rouquierHM k 2 [(0, true)]) a j b) =
      Module.finrank k (HHH (regular k 1) a j b) := by
  rw [Crossing.finrank_HHH_rouquierHM_crossing, HHH.finrank_regular_eq]
  by_cases hb : b = 0
  · by_cases hj0 : j = 0
    · subst hj0
      by_cases h : 0 ≤ a + 2 * 0 ∧ Even a
      · rw [if_pos ⟨hb, Or.inl rfl, h⟩, if_pos ⟨hb, le_refl _, h⟩]
        simp
      · rw [if_neg (fun h' => h h'.2.2), if_neg (fun h' => h h'.2.2)]
    · by_cases hj1 : j = 1
      · subst hj1
        by_cases h : 0 ≤ a + 2 * 1 ∧ Even a
        · rw [if_pos ⟨hb, Or.inr rfl, h⟩, if_pos ⟨hb, zero_le_one, h⟩]
          simp
        · rw [if_neg (fun h' => h h'.2.2), if_neg (fun h' => h h'.2.2)]
      · rw [if_neg (fun h' => h'.2.1.elim hj0 hj1)]
        split_ifs with h
        · obtain ⟨-, hj, -, -⟩ := h
          have h2 : 2 ≤ j.toNat := by omega
          rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
        · rfl
  · rw [if_neg (fun h' => hb h'.1), if_neg (fun h' => hb h'.1)]

/-- The negative Markov move: the triply graded homology of the Rouquier complex of the negative
crossing on two strands is that of the identity braid on one strand shifted by `Q⁻⁴ A T`. -/
theorem finrank_HHH_rouquierHM_inverse_crossing (k : Type) [CommRing k] [Nontrivial k]
    (a j b : ℤ) :
    Module.finrank k (HHH (rouquierHM k 2 [(0, false)]) a j b) =
      Module.finrank k (HHH (regular k 1) (a + 4) (j - 1) (b - 1)) := by
  rw [Crossing.finrank_HHH_rouquierHM_inverse_crossing_eq, finrank_HHH_rouquierHM_crossing]

/-- The classes of the positive crossing sit in homological degree zero, in the tridegrees
`Q ^ (2 d)` and `Q ^ (2 d - 2) A` of the unknot. The term `B_s` in homological degree `-1`
contributes nothing, and the class of Hochschild degree two of the polynomial ring in two
variables is killed. -/
theorem finrank_HHH_rouquierHM_crossing_values :
    Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true)]) 0 0 0) = 1 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true)]) 2 0 0) = 1 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true)]) (-2) 1 0) = 1 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true)]) 0 1 0) = 1 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true)]) (-4) 2 0) = 0 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true)]) 0 0 (-1)) = 0 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true)]) 2 0 (-1)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Crossing.finrank_HHH_rouquierHM_crossing] <;>
    decide

/-- The classes of the negative crossing sit in homological degree one, in the tridegrees
`Q ^ (2 d - 4) A T` and `Q ^ (2 d - 6) A² T`. -/
theorem finrank_HHH_rouquierHM_inverse_crossing_values :
    Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, false)]) (-4) 1 1) = 1 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, false)]) (-2) 1 1) = 1 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, false)]) (-6) 2 1) = 1 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, false)]) 0 0 0) = 0 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, false)]) 0 0 1) = 0 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, false)]) (-4) 1 0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Crossing.finrank_HHH_rouquierHM_inverse_crossing] <;>
    decide

/-! ### Powers of a crossing: the torus links on two strands -/

/-- The torus knots `T(2, n)` for odd `n = 2 r + 1`, the closures of the braid words `σ_1ⁿ` on
two strands: in every tridegree the triply graded homology has the rank of `n` shifted copies of
the homology of the unknot, the copies `Q^(4 l) T^(-2 l)` for `0 ≤ l ≤ r` and
`Q^(4 l) A T^(-2 l - 2)` for `0 ≤ l < r`. In the normalisation of Hogancamp and Mellit and in
the variables `q = Q²`, `a = A Q⁻²`, `t = T² Q⁻²` the Poincaré series is
`(1 + a) / (1 - q) * (1 + (q + a) * ∑ l ∈ {1, …, r}, q ^ (l - 1) / t ^ l)`. -/
theorem finrank_HHH_rouquierHM_replicate_odd (k : Type) [CommRing k] [Nontrivial k] (r : ℕ)
    (a j b : ℤ) :
    Module.finrank k (HHH (rouquierHM k 2 (List.replicate (2 * r + 1) (0, true))) a j b) =
      ∑ l ∈ Finset.range (r + 1),
          Module.finrank k (HHH (regular k 1) (a - 4 * l) j (b + 2 * l)) +
        ∑ l ∈ Finset.range r,
          Module.finrank k (HHH (regular k 1) (a - 4 * l) (j - 1) (b + 2 * l + 2)) :=
  TwoStrand.finrank_HHH_rouquierHM_replicate_odd k r a j b

/-- The torus links `T(2, n)` for even `n = 2 r + 2`, the closures of the braid words `σ_1ⁿ` on
two strands: in every tridegree the triply graded homology has the rank of `n` shifted copies of
the homology of the unknot and of one copy, shifted by `Q^(2 n) T^(-n)`, of the homology of the
unlink of two components. -/
theorem finrank_HHH_rouquierHM_replicate_even (k : Type) [CommRing k] [Nontrivial k] (r : ℕ)
    (a j b : ℤ) :
    Module.finrank k (HHH (rouquierHM k 2 (List.replicate (2 * r + 2) (0, true))) a j b) =
      ∑ l ∈ Finset.range (r + 1),
          Module.finrank k (HHH (regular k 1) (a - 4 * l) j (b + 2 * l)) +
        ∑ l ∈ Finset.range (r + 1),
          Module.finrank k (HHH (regular k 1) (a - 4 * l) (j - 1) (b + 2 * l + 2)) +
        Module.finrank k (HHH (regular k 2) (a - 4 * (r + 1 : ℕ)) j (b + 2 * (r + 1 : ℕ))) :=
  TwoStrand.finrank_HHH_rouquierHM_replicate_even k r a j b

/-- The trefoil, the closure of `σ_1³` on two strands: three copies of the homology of the
unknot, shifted by `1`, `Q⁴ T⁻²` and `A T⁻²`; the Poincaré series is
`(1 + a) / (1 - q) * (1 + q / t + a / t)`. -/
theorem finrank_HHH_rouquierHM_trefoil (k : Type) [CommRing k] [Nontrivial k] (a j b : ℤ) :
    Module.finrank k (HHH (rouquierHM k 2 [(0, true), (0, true), (0, true)]) a j b) =
      Module.finrank k (HHH (regular k 1) a j b) +
        Module.finrank k (HHH (regular k 1) (a - 4) j (b + 2)) +
        Module.finrank k (HHH (regular k 1) a (j - 1) (b + 2)) :=
  TwoStrand.finrank_HHH_rouquierHM_trefoil k a j b

/-- The Hopf link, the closure of `σ_1²` on two strands: the homology of the unknot, its shift
by `A T⁻²`, and the homology of the unlink of two components shifted by `Q⁴ T⁻²`; the Poincaré
series is `(1 + a) / (1 - q) * (1 + a / t) + q / t * ((1 + a) / (1 - q)) ^ 2`. -/
theorem finrank_HHH_rouquierHM_hopf (k : Type) [CommRing k] [Nontrivial k] (a j b : ℤ) :
    Module.finrank k (HHH (rouquierHM k 2 [(0, true), (0, true)]) a j b) =
      Module.finrank k (HHH (regular k 1) a j b) +
        Module.finrank k (HHH (regular k 1) a (j - 1) (b + 2)) +
        Module.finrank k (HHH (regular k 2) (a - 4) j (b + 2)) :=
  TwoStrand.finrank_HHH_rouquierHM_hopf k a j b

/-- Low degrees of the trefoil: the classes `1`, `Q⁴ T⁻²` and `A T⁻²` that generate the three
copies of the unknot, two classes in the tridegree `Q² A T⁻²` (one from each of the shifted
copies) and one class `Q⁻² A² T⁻²`. -/
theorem finrank_HHH_rouquierHM_trefoil_values :
    Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true), (0, true), (0, true)]) 0 0 0) = 1 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true), (0, true), (0, true)]) 4 0 (-2)) = 1 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true), (0, true), (0, true)]) 0 1 (-2)) = 1 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true), (0, true), (0, true)]) 2 1 (-2)) = 2 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true), (0, true), (0, true)]) (-2) 2 (-2)) =
        1 := by
  simp only [finrank_HHH_rouquierHM_trefoil, finrank_HHH_regular]
  norm_num [Nat.multichoose, Int.even_iff, Int.toNat]

/-- The trefoil has no class in the tridegree `T⁻²`, none in odd homological degree and none in
homological degree `-4`. -/
theorem finrank_HHH_rouquierHM_trefoil_eq_zero :
    Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true), (0, true), (0, true)]) 0 0 (-2)) = 0 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true), (0, true), (0, true)]) 4 0 (-1)) = 0 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true), (0, true), (0, true)]) 8 0 (-4)) = 0 := by
  simp only [finrank_HHH_rouquierHM_trefoil, finrank_HHH_regular]
  norm_num [Nat.multichoose, Int.even_iff, Int.toNat]

/-- Low degrees of the Hopf link: the class `1`; in homological degree `-2` the classes of the
unlink shifted by `Q⁴ T⁻²` (one in `Q⁴ T⁻²`, two in `Q⁶ T⁻²`) together with those of the unknot
shifted by `A T⁻²` (three classes in all in `Q² A T⁻²`, two in `A² T⁻²`). -/
theorem finrank_HHH_rouquierHM_hopf_values :
    Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true), (0, true)]) 0 0 0) = 1 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true), (0, true)]) 4 0 (-2)) = 1 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true), (0, true)]) 6 0 (-2)) = 2 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true), (0, true)]) 2 1 (-2)) = 3 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true), (0, true)]) 0 2 (-2)) = 2 := by
  simp only [finrank_HHH_rouquierHM_hopf, finrank_HHH_regular]
  norm_num [Nat.multichoose, Int.even_iff, Int.toNat]

/-- The Hopf link has no class in the tridegree `T⁻²` and none in odd homological degree. -/
theorem finrank_HHH_rouquierHM_hopf_eq_zero :
    Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true), (0, true)]) 0 0 (-2)) = 0 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true), (0, true)]) 4 0 (-1)) = 0 := by
  simp only [finrank_HHH_rouquierHM_hopf, finrank_HHH_regular]
  norm_num [Nat.multichoose, Int.even_iff, Int.toNat]

end Soergel
