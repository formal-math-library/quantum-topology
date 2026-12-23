import Canon.Topology.Knot.Polynomial.Jones
import Canon.Topology.Knot.Khovanov.BarNatan
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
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
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Covering.Basic
import Canon.CategoryTheory.Monoidal.Hochschild
import Canon.BarNatan.EulerCharacteristic
import Canon.Topology.Knot.Khovanov.TraceGroup.Trace
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.CategoryTheory.Quotient.Preadditive
import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section

open CategoryTheory

universe w v u

namespace CategoryTheory.Preadditive

variable (C : Type u) [Category.{v} C] [Preadditive C] (A : Type w) [AddCommGroup A]

open scoped Classical in
def traceRelations : AddSubgroup (DirectSum C fun X : C => X ⟶ X) :=
  AddSubgroup.closure {r | ∃ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X),
    r = DirectSum.of (fun X : C => X ⟶ X) X (f ≫ g) - DirectSum.of (fun X : C => X ⟶ X) Y (g ≫ f)}

abbrev TraceGroup : Type (max u v) := (DirectSum C fun X : C => X ⟶ X) ⧸ traceRelations C

open scoped Classical in
def universalTrace : Trace C (TraceGroup C) where
  toFun X := (QuotientAddGroup.mk' (traceRelations C)).comp (DirectSum.of (fun X : C => X ⟶ X) X)
  comp_comm {X Y} f g :=
    (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.subset_closure ⟨X, Y, f, g, rfl⟩)

variable {C A}

/-- The `τ`-dimension `dim_τ O` of a formal direct sum `O` of objects of `C`: the value on the
identity of `O` of the trace `τ`, extended to `Mat_ C` by summing over the diagonal entries
(`Trace.mat`).  An object of `C` is regarded as a formal direct sum with one summand through
`Mat_.embedding C`, and then the dimension is the value of `τ` on its identity.

See more: bar-natan-tangles-cobordisms p.45 -/
def Trace.dim (τ : Trace C A) (O : Mat_ C) : A := τ.mat.toFun O (𝟙 O)

def Trace.eulerChar (τ : Trace C A) (K : CochainComplex C ℤ) : A :=
  ∑ᶠ r : ℤ, r.negOnePow • τ.toFun (K.X r) (𝟙 (K.X r))

def Trace.lefschetz (τ : Trace C A) {K : CochainComplex C ℤ} (F : K ⟶ K) : A :=
  ∑ᶠ r : ℤ, r.negOnePow • τ.toFun (K.X r) (F.f r)

end CategoryTheory.Preadditive

namespace FlatTangle

open Cobordism

variable {m n : ℕ}

def Cobordism.eulerChar (K : Set ((ℝ × ℝ) × ℝ)) : ℤ :=
  (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
    (ModuleCat.of ℚ ℚ)).obj (TopCat.of K)).homologyEulerChar

end FlatTangle
