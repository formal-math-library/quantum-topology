import Canon.Lemmas.Subfactor.Chirality.Dynkin
import Canon.Subfactor.ADE.Proofs.GraphIndex
import Canon.Subfactor.ADE.Proofs.Lattice

/-!
# Uniqueness of the subfactors with a principal graph of type `A`

The lattice of a subfactor with principal graph `Aₙ` has Catalan dimensions below the first zero
of the Chebyshev values at its modulus `2 cos (π / (n + 1))`, so the Jones projections generate it.

## Main results

* `Subfactor.ArmAngle.modulus_eq`: the modulus from the index.
* `Subfactor.areConjugate_of_dynkinTypeA`: the uniqueness.
-/

open Module Polynomial PointedGraph
open scoped Real

universe u v

namespace Subfactor

namespace ArmAngle

variable {p q r : ℕ} (A : ArmAngle p q r)

/-- The modulus of a lattice whose square is the index of a tree with three arms. -/
theorem modulus_eq {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (L : LambdaLattice 𝔄)
    (h : ENNReal.ofReal ((2 * Real.cos A.x) ^ 2) = ENNReal.ofReal (L.modulus ^ 2)) :
    L.modulus = 2 * Real.cos A.x :=
  (sq_eq_sq₀ L.modulus_pos.le A.two_cos_pos.le).1
    ((ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).1 h.symm)

end ArmAngle

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}

/-- Two subfactors of hyperfinite factors with principal graph `Aₙ`, `n ≥ 2`, are conjugate. -/
theorem areConjugate_of_dynkinTypeA {n : ℕ} (hn : 2 ≤ n) (hM : M.IsHyperfiniteB)
    (hQ : Q.IsHyperfiniteB) (h : VonNeumannAlgebra.IsPrincipalGraph N M (dynkinTypeA n))
    (h' : VonNeumannAlgebra.IsPrincipalGraph P Q (dynkinTypeA n)) : AreConjugate N M P Q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨f, -, hadj⟩ := dynkinTypeA_isomorphic_threeArm (m + 2)
  set A := ArmAngle.typeA m
  have hx : A.x = π / (m + 3) := rfl
  have hu : (dynkinTypeA (m + 2)).UnderlyingIsomorphic (threeArmTree (m + 1) 0 0) := ⟨f, hadj⟩
  obtain ⟨B, _, _, _, _, T, e, tr, L, hJ, -, -, hind, hdim, φ, hφ, hφe, hφtr⟩ :=
    exists_realised_lattice h (A.jonesIndex_lt_four h hu)
  obtain ⟨B', _, _, _, _, T', e', tr', L', hJ', -, -, hind', hdim', φ', hφ', hφe', hφtr'⟩ :=
    exists_realised_lattice h' (A.jonesIndex_lt_four h' hu)
  rw [A.jonesIndex_eq h hu] at hind
  rw [A.jonesIndex_eq h' hu] at hind'
  have hd := A.modulus_eq L hind
  have hd' := A.modulus_eq L' hind'
  refine areConjugate_of_realisations hM hQ (A.jonesIndex_lt_four h hu)
    (A.jonesIndex_lt_four h' hu) hJ φ hφ hφe hφtr hJ' φ' hφ' hφe' hφtr' ?_
  refine LambdaLattice.isomorphic_of_walkCount_dynkinTypeA hn ?_ (hd'.trans hd.symm) hdim hdim'
  rw [hd, hx]
  congr 3
  push_cast
  ring

end Subfactor
