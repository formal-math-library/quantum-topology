/-
The simple objects of the centre as colours of circles.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeFamily
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumSystem

/-!
# Simple colours of circles

One representative of each simple object of the centre, evaluated against its dual, glues circles
bijectively, so these are colours of circles, finitely many.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.CircleColours.ofSimples`: the colours.

## Main results

* `CircleColours.exists_ofSimples`: numberings of the simple objects of the centre exist.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.CircleColours

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)

/-- The colours numbered by `I` through the simple objects of the centre, paired by evaluation. -/
def ofSimples {I : Type} [Finite I] (σ₀ : I ≃ TensorCat.SimpleClass (DrinfeldCenter C)) :
    CircleColours k C where
  Colour := I
  obj i := ((σ₀ i).out : DrinfeldCenter C)
  dual i := (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C)
  pairing i := ε_ ((σ₀ i).out : DrinfeldCenter C) (HasRightDual.rightDual (σ₀ i).out)
  bijective_tubeGlue A B :=
    bijective_tubeGlue_evaluation k (by rwa [← PivotalCategoryB.categoryDim]) σ₀
      (fun _ => Iso.refl _) A B

include hdim in
/-- The simple objects of the centre are numbered by a finite type. -/
theorem exists_ofSimples :
    ∃ (n : ℕ), Nonempty (Fin n ≃ TensorCat.SimpleClass (DrinfeldCenter C)) := by
  have hZ : IsFusion k (DrinfeldCenter C) :=
    DrinfeldCenter.isFusion_of_isFusion k (inferInstance : IsFusion k C) hdim
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian k (DrinfeldCenter C)
  exact ⟨_, ⟨(Finite.equivFin _).symm⟩⟩

end ShortProofs.TuraevViroExtended.Pieces.CircleColours

end
