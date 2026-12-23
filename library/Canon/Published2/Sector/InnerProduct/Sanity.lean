/-
Tests for the inner product on the bimodule of an amplified endomorphism.
-/
import Canon.Published2.BimoduleForm.Frame
import Canon.Published2.Sector.InnerProduct

/-!
# Tests for the inner product on the bimodule of an amplified endomorphism

The columns of the projection `ρ(1)` are a frame. The adjoint of an intertwiner is given by the
conjugate transpose of its matrix.
-/

namespace Published2.AmplifiedEndInnerProductSanity

open CategoryTheory Matrix TensorProduct MulOpposite AmplifiedEnd

universe u

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]

/-- Property. The columns of `ρ(1)` are a frame of the bimodule of `ρ`. -/
theorem isFrame_oneColumn (ρ : AmplifiedEnd ℂ A) (hρ : ∀ a, ρ (star a) = (ρ a)ᴴ) :
    BimoduleForm.IsFrame (innerProduct ρ hρ) ρ.oneColumn := fun x =>
  (Finset.sum_congr rfl fun j _ => congrArg (fun c : A => ((1 : A) ⊗ₜ[ℂ] op c) • ρ.oneColumn j)
    (ρ.star_oneColumn_dotProduct (by rw [← hρ, star_one]) x j)).trans (ρ.sum_oneColumn x)

/-- Property. For an intertwiner `t` the map given by the conjugate transpose of `t` is the adjoint
of the map given by `t`. -/
theorem innerProduct_map {ρ σ : AmplifiedEnd ℂ A} (hρ : ∀ a, ρ (star a) = (ρ a)ᴴ)
    (hσ : ∀ a, σ (star a) = (σ a)ᴴ) (t : ρ ⟶ σ) (s : σ ⟶ ρ) (hs : s.1 = t.1ᴴ) (x : ρ.bimodule)
    (y : σ.bimodule) :
    innerProduct σ hσ (((bimoduleFunctor ℂ A).map t).hom x) y =
      innerProduct ρ hρ x (((bimoduleFunctor ℂ A).map s).hom y) := by
  show star (t.1 *ᵥ (show ρ.columns from x).1) ⬝ᵥ _ = _ ⬝ᵥ s.1 *ᵥ (show σ.columns from y).1
  rw [star_mulVec, ← hs, dotProduct_mulVec]

end Published2.AmplifiedEndInnerProductSanity
