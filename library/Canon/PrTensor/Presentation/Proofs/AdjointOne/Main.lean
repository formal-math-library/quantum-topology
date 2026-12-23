/-
Adjoints of the 1-morphisms out of and into the vector spaces in a space of all braided tensor
categories.
-/
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Assembly
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.Label
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Loops.Adjoints
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.Label
import Canon.PrTensor.Presentation.Proofs.Assembly.Dualizable

/-!
# Adjoints at the vector spaces

In a space presented by all braided tensor categories, loops of the vector spaces have both
adjoints and paired 1-morphisms at the vector spaces have universal units and counits. So every
labelled 1-morphism out of or into the vector spaces has both adjoints, and the space is
2-dualizable.

* `BraidedDualizability.AdjointOne.exists_adjunctions_vect_out`: 1-morphisms out of `Vect`.
* `BraidedDualizability.AdjointOne.exists_adjunctions_vect_in`: 1-morphisms into `Vect`.
* `BraidedDualizability.AdjointOne.isKDualizable_two_of_presentation`: 2-dualizability.
-/

universe v u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open scoped Bicategory

namespace BraidedDualizability.AdjointOne

open HigherCat.Bridge CobordismLow.DimensionTwo.DualPart Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A)

/-- A labelled 1-morphism out of `Vect` has both adjoints. -/
theorem exists_adjunctions_vect_out {Y : (⊤ : SubBrTens k).Obj}
    (f : (⟨⟨BrTensCat.vect k, trivial⟩⟩ : (oneLabels P).Bicat (oneComparison P)) ⟶ ⟨Y⟩) :
    (∃ g, Nonempty (f ⊣ g)) ∧ ∃ g, Nonempty (g ⊣ f) :=
  exists_adjunctions_out (fun _ => trivial) (fun _ => trivial)
    (fun l => ⟨isLeftAdjoint_loop (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) l,
      isRightAdjoint_loop (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) l⟩)
    (fun h _ => exists_unit_universal (fun _ => trivial) (fun _ => trivial) h)
    (fun h _ => exists_counit_universal (fun _ => trivial) (fun _ => trivial) h) f

/-- A labelled 1-morphism into `Vect` has both adjoints. -/
theorem exists_adjunctions_vect_in {X : (⊤ : SubBrTens k).Obj}
    (f : (⟨X⟩ : (oneLabels P).Bicat (oneComparison P)) ⟶ ⟨⟨BrTensCat.vect k, trivial⟩⟩) :
    (∃ g, Nonempty (f ⊣ g)) ∧ ∃ g, Nonempty (g ⊣ f) :=
  exists_adjunctions_in (fun _ => trivial) (fun _ => trivial)
    (fun l => ⟨isLeftAdjoint_loop (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) l,
      isRightAdjoint_loop (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) l⟩)
    (fun h _ => exists_unit_universal (fun _ => trivial) (fun _ => trivial) h)
    (fun h _ => exists_counit_universal (fun _ => trivial) (fun _ => trivial) h) f

include P in
/-- A space presented by all braided tensor categories is 2-dualizable. -/
theorem isKDualizable_two_of_presentation : IsKDualizable 2 A :=
  BrTensModel.isKDualizable_two_of_vectEnds P (exists_adjunctions_vect_out P)
    (exists_adjunctions_vect_in P)

end BraidedDualizability.AdjointOne
