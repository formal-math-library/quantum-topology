/-
Tests of the poles of the eigenvalues of the commuting currents.
-/
import Canon.Lemmas.QuantumGroup.GTL.EigenvalueZeros
import Canon.QuantumGroup.Yangian.EigenvaluePoles
import Canon.QuantumGroup.Yangian.Poles.Sanity

/-!
# Tests of the poles of the eigenvalues

On the evaluation module at `a` of the Yangian of `𝔰𝔩₂` the eigenvalues `(u - a ± ħ)/(u - a)` have
the one pole `a`, while their zeros `a ± ħ` do not count.  A set stable under `± ħ/2` contains the
poles exactly when it contains the zeros and the poles.  The poles for a direct sum are those for
the two summands, and every pole of an eigenvalue of `ξ_i(u)` is a pole of `ξ_i(u)`.
-/

noncomputable section

namespace YangianEigenvaluePolesTests

open QuantumGroup QuantumGroup.Yangian YangianEvalSlTwo

variable {h a : ℂ}

/-- Example: the eigenvalues `(u - a + ħ)/(u - a)` and `(u - a - ħ)/(u - a)` of the evaluation
module have the one pole `a`. -/
theorem eigenvaluePoles_eval (hh : h ≠ 0) :
    eigenvaluePoles CartanDatum.slTwo h (Eval h a) = {a} := by
  have poles : ∀ e : ℂ, e ≠ 0 → RationalSeries.poles (fun r : ℕ => h * a ^ r • e) = {a} := by
    intro e he
    rw [show (fun r : ℕ => h * a ^ r • e) = fun r : ℕ => a ^ r • (h * e) from
      funext fun r => mul_smul_comm _ _ _]
    exact RationalSeries.Sanity.poles_geometric a (mul_ne_zero hh he)
  ext z
  constructor
  · rintro ⟨i, γ, v, hv, hγ, hz⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have e0 : ∀ r, a ^ r * (v : Fin 2 → ℂ) 0 = γ r * (v : Fin 2 → ℂ) 0 := fun r => by
      have := congrFun ((xiOp_eval_apply r v).symm.trans (hγ r)) 0
      simpa using this.trans (Pi.smul_apply (γ r) (v : Fin 2 → ℂ) 0)
    have e1 : ∀ r, -(a ^ r * (v : Fin 2 → ℂ) 1) = γ r * (v : Fin 2 → ℂ) 1 := fun r => by
      have := congrFun ((xiOp_eval_apply r v).symm.trans (hγ r)) 1
      simpa using this.trans (Pi.smul_apply (γ r) (v : Fin 2 → ℂ) 1)
    by_cases hv0 : (v : Fin 2 → ℂ) 0 = 0
    · have hv1 : (v : Fin 2 → ℂ) 1 ≠ 0 := fun hv1 => hv <| by
        funext j
        fin_cases j <;> assumption
      rwa [show γ = fun r : ℕ => a ^ r • (-1 : ℂ) from funext fun r => by
        apply mul_right_cancel₀ hv1
        rw [← e1 r, smul_eq_mul]; ring, poles _ (by norm_num)] at hz
    · rwa [show γ = fun r : ℕ => a ^ r • (1 : ℂ) from funext fun r => by
        apply mul_right_cancel₀ hv0
        rw [← e0 r, smul_eq_mul]; ring, poles _ one_ne_zero] at hz
  · intro hz
    refine ⟨0, fun r => a ^ r • (1 : ℂ), topVector h a,
      fun e => by simpa using congrFun (show (![1, 0] : Fin 2 → ℂ) = 0 from e) 0, fun r => ?_,
      by rwa [poles 1 one_ne_zero]⟩
    refine (xiOp_eval_apply r (topVector h a)).trans ?_
    change _ = (a ^ r • (1 : ℂ)) • (![1, 0] : Fin 2 → ℂ)
    ext j
    fin_cases j <;> simp [topVector]

/-- The zeros do not count: `a + ħ` is a zero of an eigenvalue, and no pole. -/
theorem zero_notMem_eigenvaluePoles (hh : h ≠ 0) :
    a + h ∈ eigenvalueZerosPoles CartanDatum.slTwo h (Eval h a) ∧
      a + h ∉ eigenvaluePoles CartanDatum.slTwo h (Eval h a) := by
  rw [YangianPolesTests.eigenvalueZerosPoles_eval hh, eigenvaluePoles_eval hh]
  simp [hh]

variable {I : Type} {C : CartanDatum I} {ħ : ℂ} {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- For `ħ = 0` the eigenvalue `1` has no pole. -/
theorem eigenvaluePoles_zero [Module (Yangian C 0) V] [IsScalarTower ℂ (Yangian C 0) V] :
    eigenvaluePoles C 0 V = ∅ := by
  simp [eigenvaluePoles, RationalSeries.poles_zero]

variable [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W]

/-- A pole of an eigenvalue of `ξ_i(u)` is a pole of `ξ_i(u)`. -/
theorem eigenvaluePoles_subset_xiPoles : eigenvaluePoles C ħ V ⊆ ⋃ i, xiPoles C ħ V i := by
  rintro z ⟨i, γ, v, hv, hγ, hz⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ V, φ v = 1 := by
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ V, φ v ≠ 0 := by
      by_contra! hall
      exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 hall)
    exact ⟨(φ v)⁻¹ • φ, by simp [hφ]⟩
  refine Set.mem_iUnion.2 ⟨i, ?_⟩
  refine YangianPolesTests.poles_comp_subset (φ ∘ₗ LinearMap.applyₗ v) _ ?_
  convert hz using 3 with r
  simp [hγ r, hφ]

/-- **The condition of the source**: on a finite-dimensional module a set stable under `± ħ/2`
contains the poles of the eigenvalues exactly when it contains their zeros and poles. -/
theorem eigenvaluePoles_subset_iff [FiniteDimensional ℂ V] (hħ : ħ ≠ 0) {S : Set ℂ}
    (hS : ∀ z ∈ S, z + ħ / 2 ∈ S ∧ z - ħ / 2 ∈ S) :
    eigenvaluePoles C ħ V ⊆ S ↔ eigenvalueZerosPoles C ħ V ⊆ S := by
  refine ⟨?_, fun h z ⟨i, γ, v, hv, hγ, hz⟩ => h ⟨i, γ, v, hv, hγ, Or.inl hz⟩⟩
  rintro h z ⟨i, γ, v, hv, hγ, hz | hz⟩
  · exact h ⟨i, γ, v, hv, hγ, hz⟩
  · exact GTL.zero_mem_of_poles_subset hħ hS hv hγ (fun w hw => h ⟨i, γ, v, hv, hγ, hw⟩) hz

/-- The poles for a direct sum are those for the summands. -/
theorem eigenvaluePoles_prod :
    eigenvaluePoles C ħ (V × W) = eigenvaluePoles C ħ V ∪ eigenvaluePoles C ħ W := by
  have e : ∀ i r (v : V) (w : W),
      xiOp C ħ (V × W) i r (v, w) = (xiOp C ħ V i r v, xiOp C ħ W i r w) := fun _ _ _ _ => rfl
  ext z
  constructor
  · rintro ⟨i, γ, ⟨v, w⟩, hv, hγ, hz⟩
    simp only [e, Prod.smul_mk, Prod.mk.injEq, forall_and] at hγ
    by_cases h0 : v = 0
    · exact Or.inr ⟨i, γ, w, fun h1 => hv (by rw [h0, h1]; rfl), hγ.2, hz⟩
    · exact Or.inl ⟨i, γ, v, h0, hγ.1, hz⟩
  · rintro (⟨i, γ, v, hv, hγ, hz⟩ | ⟨i, γ, w, hw, hγ, hz⟩)
    · exact ⟨i, γ, (v, 0), fun h0 => hv (congrArg Prod.fst h0), fun r => by simp [e, hγ r], hz⟩
    · exact ⟨i, γ, (0, w), fun h0 => hw (congrArg Prod.snd h0), fun r => by simp [e, hγ r], hz⟩

end YangianEigenvaluePolesTests

end
