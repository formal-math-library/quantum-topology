import Canon.Lemmas.TensorCat.VecG.BraidedSkyscraper
import Canon.Published.TensorCategory.ForgetGradingMonoidal.Sanity
import Canon.Published.TensorCategory.GradedToSVecMonoidal

/-!
# Tests for graded vector spaces as representations of the group with two elements: tensor products

For `ω = 1` the tensorator `F X ⊗ F Y ≅ F (X ⊗ Y)` takes the tensor of two basis vectors to their
pair. For the 3-cocycle of the semion, which is not a coboundary, the functor has no monoidal
structure.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat groupCohomology Functor.LaxMonoidal

open scoped TensorProduct

namespace Published.TensorCategory.GradedToSVecMonoidalSanity

variable {ω : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ}

/-- For `ω = 1` the unit isomorphism sends `1` to the basis vector of the unit object. -/
theorem ε_one (h : ω = 1) :
    letI := gradedToSVecMonoidal h
    (ε (gradedToSVec ω)).hom.hom.hom (1 : ℂ) = (fun _ => 1 : PUnit.{1} → ℂ) := rfl

/-- For `ω = 1` the tensorator sends the tensor of two basis vectors to their pair. -/
theorem μ_single (h : ω = 1) (X Y : VecG ℂ ω) (i : X.ι) (j : Y.ι) :
    letI := gradedToSVecMonoidal h
    (μ (gradedToSVec ω) X Y).hom.hom.hom
      ((Pi.single i 1 : X.ι → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Y.ι → ℂ)) =
        (Pi.single (i, j) 1 : X.ι × Y.ι → ℂ) :=
  ForgetGradingMonoidalSanity.μ_single h X Y i j

/-- A monoidal structure on the functor gives one on the forgetful functor to vector spaces. -/
@[instance_reducible]
def forgetMonoidal (F : (gradedToSVec ω).Monoidal) : (forgetGrading ℂ ω).Monoidal :=
  let T : VecG ℂ ω ⥤ SVec.Rep := gradedToSVec ω
  letI : T.Monoidal := F
  inferInstanceAs (T ⋙ Action.forget (FGModuleCat ℂ) (Multiplicative (ZMod 2))).Monoidal

/-- The functor has a monoidal structure only if `ω` is a coboundary. -/
theorem exists_coboundary (F : (gradedToSVec ω).Monoidal) :
    ∃ ψ : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℂˣ, ∀ g h m,
      ψ g h * ψ (g * h) m * ω.1 g h m = ψ h m * ψ g (h * m) :=
  ForgetGradingMonoidalSanity.exists_coboundary (forgetMonoidal F)

/-- For the 3-cocycle of the semion the functor has no monoidal structure. -/
theorem isEmpty_monoidal_semion : IsEmpty (gradedToSVec
    (mulAbelianCocycles₃.toCocycle TwistedSkyscraper.semionCocycle)).Monoidal := by
  refine ⟨fun F => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_coboundary F
  have h1 : ψ (.ofAdd 1) 1 * ψ (.ofAdd 1) (.ofAdd 1) * TwistedSkyscraper.unitI ^ 0 =
    ψ 1 (.ofAdd 1) * ψ (.ofAdd 1) (.ofAdd 1) := hψ (.ofAdd 1) 1 (.ofAdd 1)
  have h2 : ψ (.ofAdd 1) (.ofAdd 1) * ψ 1 (.ofAdd 1) * TwistedSkyscraper.unitI ^ 2 =
    ψ (.ofAdd 1) (.ofAdd 1) * ψ (.ofAdd 1) 1 := hψ (.ofAdd 1) (.ofAdd 1) (.ofAdd 1)
  rw [pow_zero, mul_one] at h1
  rw [mul_assoc, mul_right_cancel h1] at h2
  have h3 : TwistedSkyscraper.unitI ^ 2 = 1 :=
    mul_left_cancel ((mul_left_cancel h2).trans (mul_one _).symm)
  have h4 : Complex.I ^ 2 = 1 := congrArg Units.val h3
  norm_num at h4

end Published.TensorCategory.GradedToSVecMonoidalSanity

end
