import Canon.Skein.Triangulation.Realization
import Canon.Skein.Chebyshev.Threading
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Bicategory.EqToHom
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Lax
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Rigid.Functor
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Sets.Compacts


noncomputable section

open Set SurfaceFramedLink

namespace CombinatorialTriangulation

/-- The standard ideal triangle: the closed triangle of barycentric coordinates without its three
vertices, oriented by the order of the vertices `0, 1, 2`. -/
def idealTriangle : Set (stdSimplex ℝ (Fin 3)) := {x | ∀ j, x.1 j ≠ 1}

/-- The edges of the ideal triangle given as a triangle with its vertices removed: edge `i` is the
open edge from the vertex `i` to the vertex `i + 1`, where the coordinate `i + 2` vanishes.

See more: abdiel-frohman-frobenius p.7
Convention: the triangle is the one of barycentric coordinates, its vertices ordered `0, 1, 2`; the ideal triangle in an arbitrary oriented disc is `Surface.IdealTriangle`. -/
def idealTriangleSide (i : Fin 3) : Set (stdSimplex ℝ (Fin 3)) :=
  {x | x ∈ idealTriangle ∧ x.1 (i + 2) = 0}

variable (Δ : CombinatorialTriangulation)

abbrev Corner : Type := Δ.Face × {s : Sym2 (Fin 3) // ¬s.IsDiag}

def cornerCoordinate (f : Δ.Edge → ℤ) (c : Δ.Corner) : ℤ :=
  Sym2.lift ⟨fun i j => (2 * (f (Δ.side c.1 i) + f (Δ.side c.1 j)) - ∑ k, f (Δ.side c.1 k)) / 2,
    fun i j => by dsimp only; rw [add_comm (f (Δ.side c.1 i))]⟩ c.2.1

def sideCorner (T : Δ.Face) (i : Fin 3) (k : Bool) : Δ.Corner :=
  (T, ⟨s(i, i + if k then 2 else 1), by revert i; cases k <;> decide⟩)

def IsAdmissibleCornerColoring (g : Δ.Corner → ℕ) : Prop :=
  ∀ T i T' j, Δ.side T i = Δ.side T' j →
    g (Δ.sideCorner T i false) + g (Δ.sideCorner T i true) =
      g (Δ.sideCorner T' j false) + g (Δ.sideCorner T' j true)

def coordinateGroup (S : Set (Δ.Edge → ℕ)) : AddSubgroup (Δ.Edge → ℤ) :=
  AddSubgroup.closure ((fun f e => (f e : ℤ)) '' S)

end CombinatorialTriangulation

namespace FiniteTypeSurface

def nonperipheralSimpleDiagrams (g : ℕ) (V : Finset (ClosedSurface g)) :
    Set (FramedLinkClass (FiniteTypeSurface g V × Ioo (-1 : ℝ) 1)) :=
  {c | ∃ L, IsSimpleDiagram L ∧ (∀ k, ¬IsPeripheralCurve (range (core L k))) ∧ Quot.mk _ L = c}

def residueNumber (g : ℕ) (V : Finset (ClosedSurface g)) (ζ : ℂˣ) : ℕ :=
  (if 4 ∣ orderOf ζ then 2 ^ (2 * g) else 1) *
    Kauffman.chebyshevFrobeniusOrder ζ ^ (6 * g + 2 * V.card - 6)

end FiniteTypeSurface

def IsIdealTriangulable (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ Δ : CombinatorialTriangulation, Nonempty (Δ.IdealRealization X)
