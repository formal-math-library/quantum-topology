import Canon.Other.Proofs.Lemmas.Skein.Spin.TangentLoops
import Canon.Other.Proofs.Skein.CurveLift
import Canon.Other.Proofs.Skein.SkeinAlgebra
import Canon.Other.Proofs.Skein.TwistedCharacter
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Twisted characters from a single spin structure

With one spin structure `σ₀` every twisted character of a connected surface is the class of a
character and `σ₀`. So an algebra map at `A = 1` whose values on simple curves are those of a map at
`A = -1` times the sign of `σ₀` at their velocities gives a unique twisted character, when
characters are told apart by simple curves.
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups
open Canon.CharacterVariety

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace CharacterVariety

/-- The product of a character with a homomorphism to `{±1}` is a character. -/
theorem sign_mul_mem_characterVariety {G : Type*} [Group G] (α : G →* ℤˣ)
    (χ : characterVariety G) : (fun g => ((α g : ℤ) : ℂ) * χ.1 g) ∈ characterVariety G := by
  obtain ⟨ρ, hρ⟩ := χ.2
  have hdet : ∀ g, ((((α g : ℤ) : ℂ)) • (ρ g : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 := fun g => by
    rw [Matrix.det_smul, (ρ g).2, Fintype.card_fin, mul_one, ← Int.cast_pow,
      ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
  refine ⟨⟨⟨fun g => ⟨((α g : ℤ) : ℂ) • (ρ g : Matrix (Fin 2) (Fin 2) ℂ), hdet g⟩, ?_⟩, ?_⟩, ?_⟩
  · exact Subtype.ext (by simp)
  · intro g h
    refine Subtype.ext ?_
    show ((α (g * h) : ℤ) : ℂ) • (ρ (g * h) : Matrix (Fin 2) (Fin 2) ℂ) =
      (((α g : ℤ) : ℂ) • (ρ g : Matrix (Fin 2) (Fin 2) ℂ)) *
        (((α h : ℤ) : ℂ) • (ρ h : Matrix (Fin 2) (Fin 2) ℂ))
    rw [map_mul, map_mul, Units.val_mul, Int.cast_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · funext g
    rw [← hρ]
    exact Matrix.trace_smul ((α g : ℤ) : ℂ) (ρ g : Matrix (Fin 2) (Fin 2) ℂ)

end CharacterVariety

variable [IsManifold I ∞ F]

/-- The velocities of a simple closed curve form a loop of nonzero vectors. -/
theorem SimpleClosedCurve.exists_loopRepresents_velocityLift {v₀ : NonzeroTangent I F}
    [PathConnectedSpace (NonzeroTangent I F)] (γ : SimpleClosedCurve I F) :
    ∃ g : FundamentalGroup (NonzeroTangent I F) v₀, LoopRepresents γ.velocityLift g := by
  have hc : Continuous γ.velocityLift := Continuous.subtype_mk
    ((γ.contMDiff_toFun.continuous_tangentMap (by simp)).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        (continuous_id.prodMk (continuous_const (y := (1 : ℝ)))))) _
  have hd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => s + 1) 0 (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id _).add_const _).hasMFDerivAt
  have e := ((γ.contMDiff_toFun.mdifferentiableAt (by simp)
    (x := (0 : ℝ) + 1)).hasMFDerivAt.comp (0 : ℝ) hd).mfderiv
  rw [show γ.toFun ∘ (fun s => s + 1) = γ.toFun from funext γ.periodic] at e
  have hper : γ.velocityLift 1 = γ.velocityLift 0 := by
    refine Subtype.ext (Bundle.TotalSpace.ext (show γ.toFun 1 = γ.toFun 0 by
      simpa using γ.periodic 0) (heq_of_eq ?_))
    refine Eq.trans ?_ (DFunLike.congr_fun e (1 : ℝ)).symm
    show mfderiv 𝓘(ℝ) I γ.toFun 1 (1 : ℝ) = mfderiv 𝓘(ℝ) I γ.toFun (0 + 1) (1 : ℝ)
    rw [zero_add]
  let ℓ : Path (γ.velocityLift 0) (γ.velocityLift 0) :=
    ⟨⟨fun t => γ.velocityLift t, by fun_prop⟩, by simp, by simpa using hper⟩
  exact ⟨_, ℓ, PathConnectedSpace.somePath _ _, fun _ => rfl, rfl⟩

variable [FiniteDimensional ℝ E] [T2Space F]

namespace TwistedCharacterVariety

variable {v₀ : NonzeroTangent I F}

/-- Every twisted character of a surface is the class of a character with a given spin
structure. -/
theorem exists_mk_eq (hE : Module.finrank ℝ E = 2) (σ₀ : SpinStructure v₀)
    (r : TwistedCharacterVariety v₀) : ∃ χ, TwistedCharacterVariety.mk χ σ₀ = r := by
  induction r using Quot.ind with
  | mk p =>
    obtain ⟨α, hα, -⟩ := σ₀.existsUnique_twist_eq hE p.2
    refine ⟨⟨_, sign_mul_mem_characterVariety α p.1⟩, Quot.sound ⟨α, fun g => ?_, hα.symm⟩⟩
    show p.1.1 g = _ * (_ * p.1.1 g)
    rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp

end TwistedCharacterVariety

/-- Existence and uniqueness of the twisted character of a representation `ρ`, from a character
`χ` with `ρ (T_N [γ]) = σ₀(γ') χ(γ)` for one spin structure `σ₀`, when the values on simple curves
tell characters apart. -/
theorem existsUnique_twistedCharacter_of_character {o : ManifoldOrientation I F} {A : ℂˣ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V] (hE : Module.finrank ℝ E = 2)
    {v₀ : NonzeroTangent I F} (σ₀ : SpinStructure v₀) {N : ℕ}
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (χ : characterVariety (FundamentalGroup F (NonzeroTangent.proj I F v₀)))
    (hχ : ∀ (γ : SimpleClosedCurve I F) (g : FundamentalGroup (NonzeroTangent I F) v₀),
      LoopRepresents γ.velocityLift g →
        ρ (Polynomial.aeval (SkeinAlgebra.mk o ℂ A γ.flatLift) (Polynomial.Chebyshev.C ℂ N)) =
          (((σ₀.sign g : ℤ) : ℂ) * χ.1 (FundamentalGroup.map (NonzeroTangent.proj I F) v₀ g)) • 1)
    (hdet : ∀ χ' : characterVariety (FundamentalGroup F (NonzeroTangent.proj I F v₀)),
      (∀ (γ : SimpleClosedCurve I F) (g : FundamentalGroup (NonzeroTangent I F) v₀),
        LoopRepresents γ.velocityLift g →
          χ'.1 (FundamentalGroup.map (NonzeroTangent.proj I F) v₀ g) =
            χ.1 (FundamentalGroup.map (NonzeroTangent.proj I F) v₀ g)) → χ' = χ) :
    ∃! r : TwistedCharacterVariety v₀, ∀ (γ : SimpleClosedCurve I F)
      (g : FundamentalGroup (NonzeroTangent I F) v₀), LoopRepresents γ.velocityLift g →
        ρ (Polynomial.aeval (SkeinAlgebra.mk o ℂ A γ.flatLift) (Polynomial.Chebyshev.C ℂ N)) =
          -r.twistedTrace g • 1 := by
  refine ⟨.mk χ σ₀, fun γ g hg => (hχ γ g hg).trans ?_, fun r hr => ?_⟩
  · congr 1
    exact (neg_neg _).symm
  obtain ⟨χ', rfl⟩ := r.exists_mk_eq hE σ₀
  refine congrArg (TwistedCharacterVariety.mk · σ₀) (hdet χ' fun γ g hg => ?_)
  have h := smul_left_injective ℂ (one_ne_zero (α := Module.End ℂ V))
    ((hr γ g hg).symm.trans (hχ γ g hg))
  simp only [TwistedCharacterVariety.twistedTrace, neg_neg] at h
  exact mul_left_cancel₀ (by simp) h

end Canon
