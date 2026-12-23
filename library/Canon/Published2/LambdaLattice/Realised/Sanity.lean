/-
Tests of the λ-lattices that come from subfactors.
-/
import Canon.Published2.LambdaLattice.Realised
import Canon.Subfactor.StandardInvariant.Sanity
import Canon.Lemmas.LambdaLattice.Clifford

/-!
# Tests of the λ-lattices realised by subfactors

The tensor λ-lattice of modulus `2` is realised.  A λ-lattice that is not standard is not realised.
The subfactors that realise a tracial λ-lattice are extremal, and some realised λ-lattice carries no
trace.  The modulus of a realised λ-lattice is the square root of the index.
-/

namespace Published2.LambdaLattice.RealisedSanity

open Subfactor

universe u v

variable {𝔄 𝔅 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]

/-- **Example**: the tensor λ-lattice of modulus `2` is realised, by a factor in the `2 × 2` matrices
over it. -/
theorem isRealised_tensorLattice :
    IsRealised.{0, 0} (LambdaLattice.tensorLattice 2).toCommutingSquareLattice :=
  StandardInvariantSanity.exists_isStandardInvariant_tensorLattice

/-- A realised λ-lattice is standard. -/
theorem isStandard {G : CommutingSquareLattice 𝔄} (h : IsRealised.{u, v} G) : G.IsStandard := by
  obtain ⟨H, _, _, _, N, M, h⟩ := h
  exact h.1

/-- **Non-example**: the λ-lattice of the Clifford algebras is not standard, so no subfactor has it. -/
theorem not_isRealised_clifford :
    ¬ IsRealised.{0, v} LambdaLattice.clifford.toCommutingSquareLattice :=
  fun h => LambdaLattice.clifford_not_isStandard (isStandard h)

/-- A tracial λ-lattice is realised exactly when it is the standard invariant of an extremal
subfactor. -/
theorem isRealised_iff_of_tracial {L : LambdaLattice 𝔄} :
    IsRealised.{u, v} L.toCommutingSquareLattice ↔
      ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (N M : VonNeumannAlgebra H),
        IsExtremal N M ∧ IsStandardInvariant N M L.toCommutingSquareLattice :=
  ⟨fun ⟨H, i1, i2, i3, N, M, h⟩ =>
      ⟨H, i1, i2, i3, N, M, StandardInvariantSanity.isExtremal h, h⟩,
    fun ⟨H, i1, i2, i3, N, M, _, h⟩ => ⟨H, i1, i2, i3, N, M, h⟩⟩

/-- **Example**: some realised λ-lattice carries no trace that all its expectations preserve.  It is
the standard invariant of a subfactor that is not extremal. -/
theorem exists_isRealised_not_tracial :
    ∃ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
      (G : CommutingSquareLattice 𝔄), IsRealised.{0, 0} G ∧
        ¬ ∃ L : LambdaLattice 𝔄, L.toCommutingSquareLattice = G := by
  obtain ⟨𝔄, i1, i2, i3, i4, G, hG, -, -, hL⟩ :=
    StandardInvariantSanity.exists_isStandardInvariant_subalgN_one_third
  exact ⟨𝔄, i1, i2, i3, i4, G, ⟨_, _, _, _, _, _, hG⟩, hL⟩

/-- The square of the modulus is the index of the subfactor. -/
theorem exists_jonesIndex_eq {G : CommutingSquareLattice 𝔄} (h : IsRealised.{u, v} G) :
    ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsStandardInvariant N M G ∧
        VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (G.modulus ^ 2) := by
  obtain ⟨H, i1, i2, i3, N, M, h⟩ := h
  exact ⟨H, i1, i2, i3, N, M, h, StandardInvariantSanity.jonesIndex_eq h⟩

/-- A λ-lattice isomorphic to a realised one is realised. -/
theorem isRealised_of_isomorphic {G : CommutingSquareLattice 𝔄} {G' : CommutingSquareLattice 𝔅}
    (h : IsRealised.{u, v} G) (hG : G.Isomorphic G') : IsRealised.{u, v} G' := by
  obtain ⟨H, i1, i2, i3, N, M, h⟩ := h
  exact ⟨H, i1, i2, i3, N, M, StandardInvariantSanity.of_isomorphic h hG⟩

end Published2.LambdaLattice.RealisedSanity
