import Canon.Topology.Knot.Khovanov.BarNatan.Grading
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Covering.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The empty smoothing

The flat `(0, 0)`-tangle without arcs or circles.
-/

noncomputable section

open Set

namespace FlatTangle

/-- The empty smoothing `∅`: the flat `(0, 0)`-tangle with no arcs and no circles.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, §9.1, unnumbered, prose.
Catalogue: qt-def-f1-the-reduced-tautological-functor-recovering-the-original. -/
def emptySmoothing : FlatTangle 0 0 where
  carrier := ∅
  isFlatTangle := ⟨{
    nA := 0, nL := 0, arc := Fin.elim0, loop := Fin.elim0
    smooth_arc := fun i => i.elim0, smooth_loop := fun i => i.elim0
    periodic := fun i => i.elim0, immersion_arc := fun i => i.elim0
    immersion_loop := fun i => i.elim0, arc_inj := fun i => i.elim0
    loop_inj := fun i => i.elim0, arc_ne_loop := fun i => i.elim0, arc_mem := fun i => i.elim0
    loop_mem := fun i => i.elim0, vertical := fun i => i.elim0
    ends := fun _ => ⟨fun ⟨_, hk⟩ => (by rcases hk with ⟨hk, -⟩ | ⟨hk, -⟩ <;> omega),
      fun ⟨i, _⟩ => i.elim0⟩ }, by
    simp only [FlatTangleEmbedding.image, iUnion_of_empty, union_self]⟩

end FlatTangle
