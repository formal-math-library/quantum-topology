import Canon.Other.Proofs.Manifold.Triangulation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# Smooth triangulations

A triangulation of a smooth manifold by simplices that are continuously differentiable with
injective differential, and the cell structures whose cells are the open simplices.

## Main definitions

* `SmoothTriangulation`: triangulations of class `C¹`.
* `SmoothTriangulation.IsCellStructure`: the given cell structure is that of the triangulation.
* `SmoothTriangulation.IsBarycentricCellStructure`: it is, and each cell is centred at the
  barycentre of its simplex.
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace Canon

/-- The open simplex spanned by `s`: the points of the closed simplex whose coordinates at the
vertices in `s` are positive. -/
def openSimplex {V : Type*} [Fintype V] (s : Finset V) : Set (V → ℝ) :=
  {x ∈ closedSimplex s | ∀ v ∈ s, 0 < x v}

/-- The barycentre of the simplex spanned by `s`. -/
def simplexBarycentre {V : Type*} [DecidableEq V] (s : Finset V) : V → ℝ :=
  fun v => if v ∈ s then (s.card : ℝ)⁻¹ else 0

/-- The map into the space given by a triangulation, extended from the realisation to all of the
coordinate space by an arbitrary value. -/
def Triangulation.extend {M : Type*} [TopologicalSpace M] [Nonempty M] (T : Triangulation M) :
    (Fin T.numVertices → ℝ) → M :=
  Function.extend Subtype.val T.homeo fun _ => Classical.arbitrary M

theorem Triangulation.extend_apply {M : Type*} [TopologicalSpace M] [Nonempty M]
    (T : Triangulation M) (x : geometricRealization T.complex) : T.extend x = T.homeo x :=
  Subtype.val_injective.extend_apply _ _ x

/-- The open subset of the closed simplex `T.simplex s` that corresponds to the open simplex
spanned by `s`. -/
def Triangulation.openSimplexImage {M : Type*} [TopologicalSpace M] (T : Triangulation M)
    (s : Finset (Fin T.numVertices)) : Set M :=
  T.homeo '' (Subtype.val ⁻¹' openSimplex s)

/-- The points of the space that correspond to the barycentres of the simplices. -/
def Triangulation.barycentres {M : Type*} [TopologicalSpace M] (T : Triangulation M) : Set M :=
  T.homeo '' {x | ∃ s ∈ T.complex.faces, (x : Fin T.numVertices → ℝ) = simplexBarycentre s}

/-- A smooth triangulation of a manifold: on each closed simplex the homeomorphism from the
realisation is continuously differentiable, and its differential along the simplex is injective
at every point. The two conditions are read on the extension of the homeomorphism, which needs a
point of the manifold: the empty manifold has no simplices, and the empty complex triangulates it.


-/
structure SmoothTriangulation (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M]
    extends Triangulation M where
  /-- Each closed simplex is mapped continuously differentiably. -/
  contMDiffOn : ∀ [Nonempty M], ∀ s ∈ complex.faces,
    ContMDiffOn 𝓘(ℝ, Fin numVertices → ℝ) (𝓡 n) 1 toTriangulation.extend (closedSimplex s)
  /-- The differential is injective on the vectors parallel to the simplex. -/
  injective_mfderivWithin : ∀ [Nonempty M], ∀ s ∈ complex.faces, ∀ x ∈ closedSimplex s,
    ∀ w : Fin numVertices → ℝ, ∑ v, w v = 0 → (∀ v ∉ s, w v = 0) →
      mfderivWithin 𝓘(ℝ, Fin numVertices → ℝ) (𝓡 n) toTriangulation.extend (closedSimplex s) x w
        = 0 → w = 0

namespace SmoothTriangulation

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M]

/-- The CW structure of the space is that of the triangulation: its cells correspond to the
simplices, a `k`-cell to a `k`-simplex, the open cell being the open simplex.


-/
def IsCellStructure (T : SmoothTriangulation n M) [CWComplex (univ : Set M)] : Prop :=
  ∃ cell : (Σ k, RelCWComplex.cell (univ : Set M) k) ≃ {s // s ∈ T.complex.faces},
    ∀ a, (cell a).1.card = a.1 + 1 ∧
      RelCWComplex.openCell a.1 a.2 = T.openSimplexImage (cell a).1

/-- The CW structure is that of the triangulation and the centre of each cell is a barycentre,
necessarily that of the simplex of the cell.


-/
def IsBarycentricCellStructure (T : SmoothTriangulation n M) [CWComplex (univ : Set M)] : Prop :=
  T.IsCellStructure ∧
    ∀ a : Σ k, RelCWComplex.cell (univ : Set M) k,
      RelCWComplex.map (C := (univ : Set M)) a.1 a.2 0 ∈ T.barycentres

end SmoothTriangulation

end Canon

end
