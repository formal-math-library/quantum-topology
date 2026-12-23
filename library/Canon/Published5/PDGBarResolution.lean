/-
The bar resolution of p-DG modules.
-/
import Canon.Lemmas.CategoryTheory.Localization.LeftOrthogonalAdjoint
import Canon.Lemmas.Checks.PDG.Resolution

/-!
# The bar resolution of p-DG modules

Over a field the localization functor from the homotopy category of p-DG modules to the derived
category has a left adjoint, which takes a module to a cofibrant resolution.

## Main definitions

* `Published5.PDG.barResolution B`: this left adjoint.
-/

noncomputable section

open CategoryTheory

namespace Published5.PDG

open _root_.PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} (B : Alg k p δ)

/-- The localization functor has a left adjoint. -/
theorem isRightAdjoint_derivedQ : (derivedQ B).IsRightAdjoint :=
  MorphismProperty.isRightAdjoint_of_leftOrthogonal (W := quasiIso B) (derivedQ B) fun M => by
    obtain ⟨P, f, -, hf, hP⟩ := Checks.PDGResolution.exists_resolution M.as
    exact ⟨_, (toHomotopy B).map f, ⟨f, hf, rfl⟩, hP⟩

/-- The **bar resolution**, a functor from the derived to the homotopy category of p-DG modules: the
left adjoint of the localization functor.

See more: qi-hopfological-algebra p.25
Convention: for p-DG modules, with the homotopy category as target, which contains 𝒫; so it is left adjoint to the whole localization functor and determined up to isomorphism. -/
def barResolution : DerivedCategory B ⥤ HomotopyCategory B :=
  haveI := isRightAdjoint_derivedQ B
  (derivedQ B).leftAdjoint

/-- The adjunction. -/
def barResolutionAdjunction : barResolution B ⊣ derivedQ B :=
  haveI := isRightAdjoint_derivedQ B
  Adjunction.ofIsRightAdjoint (derivedQ B)

end Published5.PDG
