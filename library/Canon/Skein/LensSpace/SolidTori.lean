/-
The tensor product formula for the Kauffman bracket skein module of a lens space.
-/
import Canon.Lemmas.FurtherNotions.LensSkein.TensorFormula
import Canon.Skein.LensSpace.Gluing

/-!
# Lens spaces: gluing the skein modules of two solid tori

A link in a lens space moves into the thickened torus between the cores of its two solid tori.  So
the Kauffman bracket skein module of the lens space is the tensor product of the skein modules of
the two solid tori over the skein algebra of the torus.

## Main definitions

* `FurtherNotions.LensSkeinModule R A h`: the skein module of the lens space.
* `FurtherNotions.LensSkeinModule.tensorEquiv R A h`: the tensor product formula.
* `FurtherNotions.LensSkeinModule.corePow R A h k`: the element `1 ⊗ αᵏ`.
-/

open Skein Skein.Lens Skein.QuantumTorus TensorProduct
open scoped Manifold

noncomputable section

namespace FurtherNotions

variable {a b p q : ℤ} (R : Type*) [CommRing R] (A : Rˣ) (h : a * q - b * p = -1)

/-- The Kauffman bracket skein module of the lens space. -/
abbrev LensSkeinModule : Type _ :=
  SkeinModule (GluedLensSpace.orientation h) R A

namespace LensSkeinModule

/-- The class of a framed link in the lens space. -/
abbrev mk (L : FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (GluedLensSpace h)) :
    LensSkeinModule R A h :=
  SkeinModule.mk (GluedLensSpace.orientation h) R A L

/-- The **tensor product formula**: the skein module of the lens space is the tensor product of the
skein modules of the two solid tori over the skein algebra of the torus.  The isomorphism is the
only one that sends `1 ⊗ y` to the class of `y` in the second solid torus, for links `y` that are
pushed in from the boundary torus. -/
def tensorEquiv : LensTensor R A a b p q ≃ₗ[R] SkeinModule (GluedLensSpace.orientation h) R A :=
  Classical.choose
    (p := fun e : LensTensor R A a b p q ≃ₗ[R] SkeinModule (GluedLensSpace.orientation h) R A =>
      ∀ γ : SkeinAlgebra Surface.torusOrientation R A,
        e (LensTensor.mk R A a b p q
          (SolidTorusSkein.mk R A 1 ⊗ₜ[R] SolidTorusSkein.mk R A (torusIdentification R A γ))) =
            SkeinModule.map (thickenedOrientation Surface.torusOrientation)
              (GluedLensSpace.orientation h) R A (GluedLensSpace.second h ∘ shell) γ)
    ((GluedLensSpace.isTorusGluing h).existsUnique_tensorEquiv R A (by simp)).exists

/-- The element `1 ⊗ αᵏ` of the skein module of the lens space: the empty link in the first solid
torus and `k` parallel copies of the core `α` of the second one.

See more: frohman-gelca-torus p.9
Convention: any commutative ring `R` and unit `A` stand for `ℂ` and `t`; `α` is the class of the longitude `(1, 0)_T`. -/
def corePow (k : ℕ) : SkeinModule (GluedLensSpace.orientation h) R A :=
  tensorEquiv R A h (LensTensor.mk R A a b p q
    (SolidTorusSkein.mk R A 1 ⊗ₜ[R] SolidTorusSkein.mk R A (threaded A detForm (1, 0) ^ k)))

end LensSkeinModule

end FurtherNotions
