import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.IntegralForm
import Canon.Algebra.Lie.Bialgebra.QuasiPoisson
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Lie.SerreConstruction
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Topology.UnitInterval
import Canon.RepresentationTheory.QuantumGroup.LusztigForm.Core


noncomputable section
open CategoryTheory TensorProduct MonoidalCategory
universe u

namespace CategoryTheory.MonoidalCategory

abbrev tensorRightAdjoint (C : Type u) [SmallCategory C] [MonoidalCategory C] (R : Type u)
    [CommRing R] : (Cᵒᵖ ⥤ ModuleCat.{u} R) ⥤ (C × C)ᵒᵖ ⥤ ModuleCat.{u} R :=
  (Functor.whiskeringLeft _ _ _).obj (tensor C).op

end CategoryTheory.MonoidalCategory

