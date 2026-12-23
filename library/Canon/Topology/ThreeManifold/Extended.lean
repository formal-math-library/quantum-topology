import Canon.Topology.PiecewiseLinear.PolytopeDecomposition
import Mathlib.CategoryTheory.Monoidal.Center

open Set CategoryTheory

noncomputable section

universe u v w

namespace Topology

def IsPLOn {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (A : Set (Fin d → ℝ)) (f : A → E) :
    Prop :=
  ∃ T : Finset (Finset ((Fin d → ℝ) →ᵃ[ℝ] ℝ) × ((Fin d → ℝ) →ᵃ[ℝ] E)), ∀ y : A,
    (∃ p ∈ T, ∀ ψ ∈ p.1, 0 ≤ ψ y) ∧ ∀ p ∈ T, (∀ ψ ∈ p.1, 0 ≤ ψ y) → f y = p.2 y

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {F : Type u} [TopologicalSpace F]

structure FramedEmbeddedDisk (K : Geometry.SimplicialComplex ℝ E) (φ : K.space ≃ₜ F) where
  toFun : Icc (0 : Fin 2 → ℝ) 1 → F
  isEmbedding : IsEmbedding toFun
  isPL : IsPLOn (Icc (0 : Fin 2 → ℝ) 1) fun y => ((φ.symm (toFun y) : K.space) : E)

namespace FramedEmbeddedDisk

variable {K : Geometry.SimplicialComplex ℝ E} {φ : K.space ≃ₜ F} (D : FramedEmbeddedDisk K φ)

def markedPoint : F := D.toFun ⟨![0, 1], by
  simp only [mem_Icc, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply, Pi.one_apply, le_refl, zero_le_one, and_self]⟩

def support : Set F := range D.toFun

def interior : Set F := D.toFun '' {y | ∀ i, y.1 i ∈ Ioo 0 1}

end FramedEmbeddedDisk

structure SurfaceWithDisks (F : Type u) [TopologicalSpace F] extends ClosedPLManifold 2 F where
  disks : Finset (FramedEmbeddedDisk complex homeo)
  pairwiseDisjoint : (disks : Set (FramedEmbeddedDisk complex homeo)).PairwiseDisjoint
    FramedEmbeddedDisk.support

def SurfaceWithDisks.Coloring (C : Type v) [Category.{w} C] [MonoidalCategory C]
    (S : SurfaceWithDisks F) : Type (max u v w) :=
  S.disks → Center C

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

structure OpenEmbeddedTube (K : Geometry.SimplicialComplex ℝ E) (φ : K.space ≃ₜ M) where
  toFun : Icc (0 : Fin 3 → ℝ) 1 → M
  isEmbedding : IsEmbedding toFun
  isPL : IsPLOn (Icc (0 : Fin 3 → ℝ) 1) fun y => ((φ.symm (toFun y) : K.space) : E)
  range_inter_boundary : range toFun ∩ (modelWithCornersEuclideanHalfSpace 3).boundary M =
    toFun '' {y | y.1 0 = 0 ∨ y.1 0 = 1}

structure ClosedEmbeddedTube (K : Geometry.SimplicialComplex ℝ E) (φ : K.space ≃ₜ M) where
  toFun : Icc (0 : Fin 3 → ℝ) 1 → M
  continuous : Continuous toFun
  eq_iff : ∀ y z, toFun y = toFun z ↔
    y = z ∨ (y.1 0 = 0 ∨ y.1 0 = 1) ∧ (z.1 0 = 0 ∨ z.1 0 = 1) ∧ ∀ i ≠ 0, y.1 i = z.1 i
  isPL : IsPLOn (Icc (0 : Fin 3 → ℝ) 1) fun y => ((φ.symm (toFun y) : K.space) : E)
  disjoint_boundary : Disjoint (range toFun) ((modelWithCornersEuclideanHalfSpace 3).boundary M)

def tubeDisk (t : ℝ) : Set (Icc (0 : Fin 3 → ℝ) 1) := {y | y.1 0 = t}

def tubeLongitude : Set (Icc (0 : Fin 3 → ℝ) 1) := {y | y.1 1 = 0 ∧ y.1 2 = 1}

structure ManifoldWithTubes (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] extends OrientedTriangulation 3 M where
  tubes : Finset (OpenEmbeddedTube complex homeo ⊕ ClosedEmbeddedTube complex homeo)
  pairwiseDisjoint : (tubes : Set (OpenEmbeddedTube complex homeo ⊕
    ClosedEmbeddedTube complex homeo)).PairwiseDisjoint
    (Sum.elim (fun T => range T.toFun) fun T => range T.toFun)

def ManifoldWithTubes.Coloring (C : Type v) [Category.{w} C] [MonoidalCategory C]
    (X : ManifoldWithTubes M) : Type (max u v w) :=
  X.tubes → Center C

structure CombinatorialSurfaceWithDisks (F : Type u) [TopologicalSpace F]
    extends SurfaceWithDisks F where
  decomposition : CellDecomposition F
  isPolytope : decomposition.IsPolytope complex homeo
  interior_mem_cells : ∀ D ∈ disks, (2, D.interior) ∈ decomposition.cells
  markedPoint_mem_cells : ∀ D ∈ disks, (0, {D.markedPoint}) ∈ decomposition.cells

structure CombinatorialManifoldWithTubes (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] extends ManifoldWithTubes M where
  decomposition : CellDecomposition M
  isPolytope : decomposition.IsPolytope complex homeo
  tube_mem_cells : ∀ T ∈ tubes, ∀ t ∈ ({0, 1} : Set ℝ), (t = 0 ∨ T.isLeft) →
    (3, Sum.elim (·.toFun) (·.toFun) T '' {y | ∀ i, y.1 i ∈ Ioo 0 1}) ∈ decomposition.cells ∧
    (2, Sum.elim (·.toFun) (·.toFun) T '' (tubeDisk t ∩ {y | ∀ i ≠ 0, y.1 i ∈ Ioo 0 1})) ∈
      decomposition.cells ∧
    (0, Sum.elim (·.toFun) (·.toFun) T '' {y | y.1 = ![t, 0, 1]}) ∈ decomposition.cells

end Topology
