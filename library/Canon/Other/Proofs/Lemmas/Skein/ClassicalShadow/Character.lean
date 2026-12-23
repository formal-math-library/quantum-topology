import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterScheme
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.AlgebraPoints
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.SurfaceAlgebraEquiv

/-!
# The characters of the skein algebra of a surface at `A = -1`

Through the isomorphism of that algebra with the character ring, the trace homomorphism of a
representation is evaluation at its point of the character scheme. Hence representations with
equal trace homomorphisms have equal characters.
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups
open Module

namespace Canon.SkeinAlgebra

open CharacterVariety Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] [PathConnectedSpace F]
  {o : ManifoldOrientation I F} {x : F}

/-- The trace homomorphisms are the evaluations of the isomorphism with the character ring. -/
theorem exists_algEquiv_traceHom_eq_characterPoint (hE : finrank ℝ E = 2) :
    ∃ φ : SkeinAlgebra o ℂ (-1) ≃ₐ[ℂ] characterRing (FundamentalGroup F x),
      ∀ (ρ : FundamentalGroup F x →* SL(2, ℂ)) (u : SkeinAlgebra o ℂ (-1)),
        traceHom ρ o u = characterPoint ρ (φ u) := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_characterRing hE o x
  refine ⟨φ, fun ρ u => ?_⟩
  induction u using induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk r L =>
    choose g hg using fun i => exists_loopRepresents
      ((thickeningProjection F).comp (curveMap L i))
      ((isCircuit_curveMap L i).periodic.comp Prod.fst) x
    rw [map_smul, map_smul, map_smul, traceHom_mk ρ o L g hg, hφ L g hg, map_mul, map_pow,
      map_neg, map_one, map_prod, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    refine congrArg (fun z : ℂ => r • ((-1) ^ L.numComponents * z))
      (Finset.prod_congr rfl fun i _ => ?_)
    exact (evalRepresentation_trace ρ (g i)).symm

/-- Representations with equal trace homomorphisms have equal characters. -/
theorem character_eq_of_traceHom_eq (hE : finrank ℝ E = 2)
    {ρ ρ' : FundamentalGroup F x →* SL(2, ℂ)} (h : traceHom ρ o = traceHom (S := ℂ) ρ' o) :
    character ρ = character ρ' := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_traceHom_eq_characterPoint (o := o) (x := x) hE
  exact (characterPoint_eq_iff _ _).1
    (AlgHom.ext fun w => by rw [← φ.apply_symm_apply w, ← hφ, ← hφ, h])

end Canon.SkeinAlgebra

end
