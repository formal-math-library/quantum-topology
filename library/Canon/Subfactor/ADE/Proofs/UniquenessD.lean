import Canon.Lemmas.Subfactor.ADE.ArmAngles
import Canon.Lemmas.Subfactor.Chirality.Dynkin
import Canon.Subfactor.ADE.Proofs.Uniqueness

/-!
# Uniqueness of the subfactors with a principal graph of type `D` of even index

The lattice of a subfactor with principal graph `D₂ₙ` has the closed walks of the diagram as
dimensions and `2 cos (π / (4 n - 2))` as modulus, and there is one such lattice.

## Main results

* `Subfactor.areConjugate_of_dynkinTypeD`: the uniqueness.
-/

open PointedGraph
open scoped Real

universe u v

namespace Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}

/-- Two subfactors of hyperfinite factors with principal graph `D₂ₙ`, `n ≥ 2`, are conjugate. -/
theorem areConjugate_of_dynkinTypeD {n : ℕ} (hn : 2 ≤ n) (hM : M.IsHyperfiniteB)
    (hQ : Q.IsHyperfiniteB) (h : VonNeumannAlgebra.IsPrincipalGraph N M (dynkinTypeD (2 * n)))
    (h' : VonNeumannAlgebra.IsPrincipalGraph P Q (dynkinTypeD (2 * n))) :
    AreConjugate N M P Q := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 4 := ⟨2 * n - 4, by omega⟩
  set A := ArmAngle.typeD m
  have hu : (dynkinTypeD (2 * n)).UnderlyingIsomorphic (threeArmTree (m + 1) 1 1) := by
    rw [hm]
    exact ⟨Equiv.refl _, fun _ _ => rfl⟩
  have hcox : A.x = π / (4 * n - 2 : ℕ) := by
    rw [show 4 * n - 2 = 2 * m + 6 by omega]
    show π / (2 * (m : ℝ) + 6) = _
    push_cast
    ring
  obtain ⟨B, _, _, _, _, T, e, tr, L, hJ, -, -, hind, hdim, φ, hφ, hφe, hφtr⟩ :=
    exists_realised_lattice h (A.jonesIndex_lt_four h hu)
  obtain ⟨B', _, _, _, _, T', e', tr', L', hJ', -, -, hind', hdim', φ', hφ', hφe', hφtr'⟩ :=
    exists_realised_lattice h' (A.jonesIndex_lt_four h' hu)
  rw [A.jonesIndex_eq h hu] at hind
  rw [A.jonesIndex_eq h' hu] at hind'
  have hd := A.modulus_eq L hind
  have hd' := A.modulus_eq L' hind'
  exact areConjugate_of_realisations hM hQ (A.jonesIndex_lt_four h hu)
    (A.jonesIndex_lt_four h' hu) hJ φ hφ hφe hφtr hJ' φ' hφ' hφe' hφtr'
    (LambdaLattice.isomorphic_of_walkCount_dynkinTypeD hn (hd.trans (by rw [hcox]))
      (hd'.trans hd.symm) hdim hdim')

end Subfactor
