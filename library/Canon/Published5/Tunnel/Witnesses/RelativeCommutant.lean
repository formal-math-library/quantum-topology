import Canon.Lemmas.Published5.Tunnel.JonesTower
import Canon.Subfactor.Witnesses.RelativeCommutantFinite

/-!
# The relative commutants of a tunnel are finite-dimensional
-/

namespace Published5

open VonNeumannAlgebra Subfactor

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {P : ℕ → VonNeumannAlgebra H} {p : ℕ → H →L[ℂ] H}

/-- **The relative commutants of a tunnel are finite-dimensional.** -/
theorem IsTunnel.finite_relativeCommutant (h : IsTunnel N M P p) (k : ℕ) :
    Module.Finite ℂ (relativeCommutant (P k).toStarSubalgebra M.toStarSubalgebra) := by
  have h2 : Module.Finite ℂ
      (relativeCommutant (P (k + 1)).toStarSubalgebra M.toStarSubalgebra) := by
    obtain ⟨T, f, tr, hT, -, hTP, -⟩ := h.exists_isJonesTower k
    have h3 := hT.finite_relativeCommutant (k + 1)
    rwa [hTP 0 (Nat.zero_le _), hTP (k + 1) le_rfl, Nat.sub_zero, Nat.sub_self, h.2.2.2.1] at h3
  have hle : relativeCommutant (P k).toStarSubalgebra M.toStarSubalgebra ≤
      relativeCommutant (P (k + 1)).toStarSubalgebra M.toStarSubalgebra :=
    inf_le_inf_right _ (StarSubalgebra.centralizer_le ℂ _ _ (h.2.2.2.2.2.1 k))
  exact Module.Finite.of_injective (StarSubalgebra.inclusion hle).toAlgHom.toLinearMap
    (StarSubalgebra.inclusion_injective hle)

end Published5
