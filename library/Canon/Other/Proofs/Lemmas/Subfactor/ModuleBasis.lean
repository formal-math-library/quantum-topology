import Canon.Other.Proofs.Subfactor.ModuleBasis
import Canon.Other.Proofs.Lemmas.Subfactor.Intertwiner

/-!
# Independence of the coupling constant from the chosen basis

## Main results

* `Canon.FiniteVonNeumannAlgebra.exists_isModuleBasis_of_total`: a basis exists as soon as the
  intertwiners from `L²(N)` have total range.
* `Canon.FiniteVonNeumannAlgebra.moduleDim_eq_tsum`: every basis computes the coupling constant.
-/

open ContinuousLinearMap
open scoped ENNReal InnerProductSpace

universe u v w

namespace Canon.FiniteVonNeumannAlgebra

variable {N : Type u} [CStarAlgebra N] [FiniteVonNeumannAlgebra N]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem leftMul_star (a : N) : leftMul (star a) = adjoint (leftMul a) :=
  map_star leftMul a

/-- The commutant of the standard representation has the trace vector `1̂`. -/
theorem norm_adjoint_apply_one {T : L2 N →L[ℂ] L2 N}
    (hT : ∀ a, T * leftMul a = leftMul a * T) : ‖adjoint T (toL2 1)‖ = ‖T (toL2 1)‖ := by
  have hcyc : Dense ((fun a : L2 N →L[ℂ] L2 N => a (toL2 1)) '' Set.range (leftMul (M := N))) := by
    rw [← Set.range_comp]
    rw [show (fun a : L2 N →L[ℂ] L2 N => a (toL2 1)) ∘ leftMul (M := N) = toL2 from
      funext fun a => by simp]
    exact denseRange_toL2
  have htr : ∀ a ∈ Set.range (leftMul (M := N)), ‖adjoint a (toL2 1)‖ = ‖a (toL2 1)‖ := by
    rintro _ ⟨a, rfl⟩
    rw [← leftMul_star, leftMul_toL2, leftMul_toL2, mul_one, mul_one, norm_toL2_star]
  refine le_antisymm
    (Intertwiner.norm_apply_adjoint_le _ _ hcyc htr T ?_) ?_
  · rintro _ ⟨a, rfl⟩; exact hT a
  · have h : ∀ a, adjoint T * leftMul a = leftMul a * adjoint T := fun a => by
      have := congrArg star (hT (star a))
      simpa [star_mul, ← map_star, star_eq_adjoint] using this.symm
    simpa using Intertwiner.norm_apply_adjoint_le _ _ hcyc htr (adjoint T)
      (by rintro _ ⟨a, rfl⟩; exact h a)

variable {π : N →⋆ₐ[ℂ] (H →L[ℂ] H)} {ι : Type w} {L : ι → L2 N →L[ℂ] H}

theorem exists_isModuleBasis_of_total
    (htot : ∀ η : H,
      (∀ L : L2 N →L[ℂ] H, (∀ a, L ∘L leftMul a = π a ∘L L) → adjoint L η = 0) → η = 0) :
    ∃ s : Set (ℕ × (L2 N →L[ℂ] H)), IsModuleBasis π fun p : s => p.1.2 := by
  obtain ⟨s, hs, hs'⟩ := Intertwiner.exists_hasSum_intertwiner (leftMul (M := N)) π
    (fun a => ⟨star a, map_star π a, leftMul_star a⟩) htot
  exact ⟨s, fun p => hs p.1 p.2, hs'⟩

theorem IsModuleBasis.tsum_eq (h : IsModuleBasis π L) {κ : Type*} {L' : κ → L2 N →L[ℂ] H}
    (h' : IsModuleBasis π L') :
    ∑' i, ENNReal.ofReal (‖L i (toL2 1)‖ ^ 2) = ∑' j, ENNReal.ofReal (‖L' j (toL2 1)‖ ^ 2) :=
  Intertwiner.tsum_sq_norm_apply_eq (leftMul (M := N)) π
    (fun a => ⟨star a, map_star π a, leftMul_star a⟩) _ (fun _ hT => norm_adjoint_apply_one hT)
    L L' h.1 h'.1 h.2 h'.2

/-- Every family as in `IsModuleBasis` computes the coupling constant. -/
theorem moduleDim_eq_tsum (h : IsModuleBasis π L) :
    moduleDim π = ∑' i, ENNReal.ofReal (‖L i (toL2 1)‖ ^ 2) := by
  obtain ⟨s, hs⟩ := exists_isModuleBasis_of_total (π := π) fun η hη => by
    refine (h.2 η).unique ?_
    simp only [fun i => hη (L i) (h.1 i), map_zero, hasSum_zero]
  refine le_antisymm (iInf₂_le_of_le s hs (hs.tsum_eq h).le) ?_
  exact le_iInf₂ fun t ht => (h.tsum_eq ht).le

end Canon.FiniteVonNeumannAlgebra
