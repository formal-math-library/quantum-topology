/-
Invertible pointings between points.
-/
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Basic

/-!
# Invertible pointings between points

An invertible pointing between points is valid.

* `BraidedDualizability.RigidField.IsPoint.isValid_of_isIso`: invertible pointings are valid.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.RigidField

open Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k} {x : B}
  {q t : labelObj P C₀ (vectObj P C₀) ⟶ x}

/-- An invertible pointing out of a point is valid. -/
theorem IsPoint.isValid_of_isIso (h : IsPoint P C₀ R q)
    (hone : ∀ i : (oneLabels P).Bicat C₀, R.obj i.val.1 → IsOneIn P C₀ R (pointLabel P C₀ i))
    (σ : q ⟶ t) [IsIso σ] : IsValid P C₀ R σ := by
  simpa using (h.isValid_id hone).comp_iso (asIso σ)

end BraidedDualizability.RigidField

end
