import Canon.Subfactor.Witnesses.RelativeCommutantTracial

/-!
# The standard λ-lattice of an extremal inclusion

For the Jones tower of an extremal inclusion `N ≤ M` of factors of type II₁ of finite index, the
lattice of relative commutants lies under a tracial λ-lattice
(`Subfactor.Tower.exists_lambdaLattice_of_isExtremal`). This file records that this λ-lattice is
standard and that the square of its modulus is the index.

## Main results

* `Subfactor.Tower.isStandard_of_toCommutingSquareLattice_eq`: a tracial λ-lattice over the
  lattice of relative commutants is standard.
* `Subfactor.Tower.modulus_sq_of_toCommutingSquareLattice_eq`: the square of its modulus is the
  index.
* `Subfactor.Tower.exists_lambdaLattice_isStandard_of_isExtremal`: the λ-lattice of an extremal
  inclusion, with both properties.
-/

universe u v

namespace Subfactor

namespace Tower

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- A tracial λ-lattice over the lattice of relative commutants of a Jones tower is standard. -/
theorem isStandard_of_toCommutingSquareLattice_eq (hJ : IsJonesTower N M T e tr)
    {L : LambdaLattice (relativeCommutantUnion T)}
    (hL : L.toCommutingSquareLattice = lattice hJ) : L.IsStandard := by
  rw [← L.isStandard_toCommutingSquareLattice, hL]
  exact lattice_isStandard hJ

/-- The square of the modulus of a tracial λ-lattice over the lattice of relative commutants of
a Jones tower of `N ≤ M` is the index of `N` in `M`. -/
theorem modulus_sq_of_toCommutingSquareLattice_eq (hJ : IsJonesTower N M T e tr)
    {L : LambdaLattice (relativeCommutantUnion T)}
    (hL : L.toCommutingSquareLattice = lattice hJ) {r : ℝ} (hr : 0 < r)
    (hidx : VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal r) : L.modulus ^ 2 = r := by
  have h1 := lattice_modulus_sq hJ
  rw [hidx, ← hL, L.toCommutingSquareLattice_modulus] at h1
  exact ((ENNReal.ofReal_eq_ofReal_iff hr.le (sq_nonneg _)).1 h1).symm

/-- **The standard λ-lattice of an extremal inclusion.** For a Jones tower of an extremal
inclusion `N ≤ M` of factors of type II₁ of index `r`, the lattice of relative commutants lies
under a tracial λ-lattice that is standard, has the trace of the tower as its trace, and has
modulus `√r`. -/
theorem exists_lambdaLattice_isStandard_of_isExtremal (hJ : IsJonesTower N M T e tr)
    (hext : IsExtremal N M) {r : ℝ} (hr : 0 < r)
    (hidx : VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal r) :
    ∃ L : LambdaLattice (relativeCommutantUnion T),
      L.toCommutingSquareLattice = lattice hJ ∧
        (∀ x : relativeCommutantUnion T, L.tr x = tr (x : B)) ∧
          L.IsStandard ∧ L.modulus ^ 2 = r := by
  obtain ⟨L, hL, htr⟩ := exists_lambdaLattice_of_isExtremal hJ hext
  exact ⟨L, hL, htr, isStandard_of_toCommutingSquareLattice_eq hJ hL,
    modulus_sq_of_toCommutingSquareLattice_eq hJ hL hr hidx⟩

end Tower

end Subfactor
