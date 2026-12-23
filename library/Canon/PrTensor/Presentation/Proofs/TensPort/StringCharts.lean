import Canon.PrTensor.Presentation.Proofs.TensPort.DataPoints
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.HomNerveFibres
import Canon.PrTensor.Presentation.Proofs.TensPort.StringFibration

/-!
# The chart of the space of strings

The spaces of strings have a chart in nerves of groupoids of chains.
-/

universe w

open CategoryTheory Simplicial Opposite Limits

namespace BraidedDualizability.BrTensModel.Universe

open Canon Canon.MultiSimplicialSpace MultiSimplicialSpace GroupoidNerve

/-- The nerve of chains on functors and operators. -/
theorem coreNerve_map_eq {A B : Cat.{w, w}} {a b : SimplexCategory} (F : A ⟶ B) (θ : b ⟶ a) :
    coreNerve.{w}.map (X := (A, op a)) (Y := (B, op b)) (F, θ.op) = nerveMap
        (chainsFunctor F θ).core :=
  rfl

/-- The object of a point of chains of length zero. -/
abbrev pointObj {A : Cat.{w, w}} (v : (coreNerve.{w}.obj (A, op ⦋0⦌)) _⦋0⦌) : A :=
  ((v : ComposableArrows (Core (ComposableArrows A 0)) 0).obj 0).of.obj 0

/-- Every point of chains of length zero is that of an object. -/
theorem objPoint_pointObj {A : Cat.{w, w}} (v : (coreNerve.{w}.obj (A, op ⦋0⦌)) _⦋0⦌) :
    objPoint (pointObj v) = v :=
  ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl))

namespace TensorMoritaDiagram

variable (P : TensorMoritaDiagram.{w})

/-- The chart of the space of strings in nerves of groupoids of chains. -/
def stringChart : NerveChart (P.stringSpace.level 1) where
  chains j := Cat.of
    (Core (ComposableArrows (P.obj (SegalGamma.mk 1, op (j 0), op (j 1))) (j 2).len))
  isGroupoid _ := inferInstanceAs (IsGroupoid (Core _))
  incl _ := 𝟙 _
  injective _ _ _ _ h := h
  restrict {j j'} f :=
    (chainsFunctor (P.map (X := (SegalGamma.mk 1, op (j 0), op (j 1)))
      (Y := (SegalGamma.mk 1, op (j' 0), op (j' 1))) (𝟙 _, (f 0).op, (f 1).op)) (f 2)).core
  natural f := (Category.comp_id _).trans (((P.stringSpace_level_map 1 f).trans
    (coreNerve_map_eq _ _)).trans (Category.id_comp _).symm)
  Fixed _ {_ _} _ := True
  fixed_edge _ _ := trivial
  fixed_comp _ _ _ := trivial
  fixed_inv _ _ := trivial
  exists_edge _ _ σ _ _ := ⟨σ, rfl⟩

end TensorMoritaDiagram

end BraidedDualizability.BrTensModel.Universe
