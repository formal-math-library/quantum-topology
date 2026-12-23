import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.CWComplex.Classical.Basic

open Set Metric Filter

noncomputable section

universe u

namespace Topology

variable {M : Type u} [TopologicalSpace M]

structure OrientedTriangulation (n : ℕ) (M : Type u) [TopologicalSpace M] where
  N : ℕ
  complex : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))
  finite_faces : complex.faces.Finite
  homeo : complex.space ≃ₜ M
  orientation : Finset (EuclideanSpace ℝ (Fin N)) → (Fin (n + 1) → EuclideanSpace ℝ (Fin N)) → ℤˣ
  orientation_perm : ∀ s ∈ complex.faces, ∀ f, Function.Injective f → range f = ↑s →
    ∀ π : Equiv.Perm (Fin (n + 1)), orientation s (f ∘ π) = Equiv.Perm.sign π * orientation s f
  orientation_coherent : ∀ s ∈ complex.faces, ∀ t ∈ complex.faces, ∀ f g,
    Function.Injective f → range f = ↑s → Function.Injective g → range g = ↑t → s ≠ t →
    s ∩ t ∈ complex.faces → (∀ i ≠ 0, f i = g i) → orientation s f = -orientation t g

open scoped Classical in
/-- A closed oriented piecewise linear manifold of dimension `n` on the space `M`: a triangulation
of `M` by a finite complex with coherently oriented `n`-simplices, charts of `M` in `ℝⁿ`, and,
above dimension three, the condition that the link of every vertex of the complex is a piecewise
linear `(n - 1)`-sphere (`Geometry.SimplicialComplex.IsCombinatorialManifold`).

In dimension at most three that condition is not asked, because every triangulation of a manifold
without boundary has it there: piecewise linear and topological manifolds are the same.

Convention: compactness is that the complex is finite; there is no boundary, as in the source unless it says otherwise; the piecewise linear structure is given by one triangulation, and the links are restricted only from dimension four on.

See more: standard textbooks -/
structure ClosedPLManifold (n : ℕ) (M : Type u) [TopologicalSpace M]
    extends OrientedTriangulation n M where
  /-- Every point of `M` has a neighbourhood homeomorphic to an open set of `ℝⁿ`. -/
  chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin n)) M
  /-- The dimension is at most three, or the links of the vertices are piecewise linear spheres. -/
  dim_le : n ≤ 3 ∨ complex.IsCombinatorialManifold n

abbrev CellDecomposition (M : Type u) [TopologicalSpace M] := CWComplex (univ : Set M)

def RelCWComplex.IsRegularCell {X : Type*} [TopologicalSpace X] {C D : Set X} [RelCWComplex C D]
    (n : ℕ) (i : RelCWComplex.cell C n) : Prop :=
  IsEmbedding ((closedBall (0 : Fin n → ℝ) 1).domRestrict (RelCWComplex.map n i))

namespace CellDecomposition

def cells (S : CellDecomposition M) : Set (ℕ × Set M) :=
  {p | ∃ i : @CWComplex.cell M _ univ S p.1,
    @RelCWComplex.openCell M _ univ ∅ (@CWComplex.instRelCWComplex M _ univ S) p.1 i = p.2}

def regularCells (S : CellDecomposition M) : Set (ℕ × Set M) :=
  {p | ∃ i : @CWComplex.cell M _ univ S p.1,
    @RelCWComplex.openCell M _ univ ∅ (@CWComplex.instRelCWComplex M _ univ S) p.1 i = p.2 ∧
    @RelCWComplex.IsRegularCell M _ univ ∅ (@CWComplex.instRelCWComplex M _ univ S) p.1 i}

def IsPL {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (K : Geometry.SimplicialComplex ℝ E) (φ : K.space ≃ₜ M) (S : CellDecomposition M) : Prop :=
  ∀ (d : ℕ) (i : @CWComplex.cell M _ univ S d), ∀ x ∈ closedBall (0 : Fin d → ℝ) 1,
    ∃ T : Finset (Finset ((Fin d → ℝ) →ᵃ[ℝ] ℝ) × ((Fin d → ℝ) →ᵃ[ℝ] E)),
      ∀ᶠ y in 𝓝[closedBall (0 : Fin d → ℝ) 1] x,
      (∃ p ∈ T, ∀ ψ ∈ p.1, 0 ≤ ψ y) ∧ ∀ p ∈ T, (∀ ψ ∈ p.1, 0 ≤ ψ y) →
        (φ.symm (@CWComplex.map M _ univ S d i y) : E) = p.2 y

def IsMoveM1 (S S' : CellDecomposition M) : Prop :=
  ∃ v e₁ e₂ : Set M, (0, v) ∈ S.cells ∧ e₁ ≠ e₂ ∧
    {e | (1, e) ∈ S.cells ∧ v ⊆ closure e} = {e₁, e₂} ∧
    ¬ closure e₁ \ e₁ ⊆ v ∧ ¬ closure e₂ \ e₂ ⊆ v ∧
    (∃ c, (2, c) ∈ S.cells ∧ v ⊆ closure c) ∧
    (∀ c, (2, c) ∈ S.cells → v ⊆ closure c → e₁ ⊆ closure c ∧ e₂ ⊆ closure c) ∧
    (∀ i : @CWComplex.cell M _ univ S 2,
      IsPreconnected (sphere (0 : Fin 2 → ℝ) 1 ∩ @CWComplex.map M _ univ S 2 i ⁻¹' v)) ∧
    S'.cells = insert (1, e₁ ∪ v ∪ e₂) (S.cells \ {(0, v), (1, e₁), (1, e₂)})

def IsMoveM2 (S S' : CellDecomposition M) : Prop :=
  ∃ e c₁ c₂ : Set M, (1, e) ∈ S.regularCells ∧ c₁ ≠ c₂ ∧
    {c | (2, c) ∈ S.cells ∧ e ⊆ closure c} = {c₁, c₂} ∧
    S'.cells = insert (2, c₁ ∪ e ∪ c₂) (S.cells \ {(1, e), (2, c₁), (2, c₂)})

def IsMoveM3 (S S' : CellDecomposition M) : Prop :=
  ∃ c F₁ F₂ : Set M, (2, c) ∈ S.regularCells ∧ F₁ ≠ F₂ ∧
    {F | (3, F) ∈ S.cells ∧ c ⊆ closure F} = {F₁, F₂} ∧
    S'.cells = insert (3, F₁ ∪ c ∪ F₂) (S.cells \ {(2, c), (3, F₁), (3, F₂)})

def IsSimplicial (S : CellDecomposition M) : Prop :=
  ∃ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))) (φ : K.space ≃ₜ M),
    K.faces.Finite ∧ S.cells = {p | ∃ s ∈ K.faces, s.card = p.1 + 1 ∧
      p.2 = φ '' (Subtype.val ⁻¹' intrinsicInterior ℝ (convexHull ℝ (s : Set _)))}

def IsPolytope {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (K : Geometry.SimplicialComplex ℝ E) (φ : K.space ≃ₜ M) (S : CellDecomposition M) : Prop :=
  S.IsPL K φ ∧ ∃ S₀ : CellDecomposition M, S₀.IsSimplicial ∧ S₀.IsPL K φ ∧
    Relation.ReflTransGen (fun A B => IsMoveM1 A B ∨ IsMoveM2 A B ∨ IsMoveM3 A B) S₀ S

def orientedBoundary (S : CellDecomposition M) {d : ℕ} (F : @CWComplex.cell M _ univ S (d + 1))
    (ε : ℤˣ) (C : @CWComplex.cell M _ univ S d) (ε' : ℤˣ) : ℕ :=
  let f := @CWComplex.map M _ univ S (d + 1) F
  let c := @CWComplex.map M _ univ S d C
  let o := @RelCWComplex.openCell M _ univ ∅ (@CWComplex.instRelCWComplex M _ univ S) d C
  {W : ConnectedComponents {x // x ∈ sphere (0 : Fin (d + 1) → ℝ) 1 ∧ f x ∈ o} |
    ∃ x j, ∃ (s : ℤˣ) (z : Fin d → ℝ), ConnectedComponents.mk x = W ∧
      x.1 = (Fin.insertNth j ((s : ℤ) : ℝ) z : Fin (d + 1) → ℝ) ∧ z ∈ ball 0 1 ∧
      let g := fun w : Fin d → ℝ => c.symm (f (Fin.insertNth j ((s : ℤ) : ℝ) w : Fin (d + 1) → ℝ))
      let D := LinearMap.det (fderiv ℝ g z : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ)
      DifferentiableAt ℝ g z ∧ D ≠ 0 ∧
        ε' = ε * s * (-1) ^ (j : ℕ) * (if 0 < D then 1 else -1)}.ncard

end CellDecomposition

structure CombinatorialManifold (n : ℕ) [NeZero n] (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] extends OrientedTriangulation n M where
  dim_mem : n = 2 ∨ n = 3
  decomposition : CellDecomposition M
  isPolytope : decomposition.IsPolytope complex homeo

abbrev CombinatorialSurface (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] :=
  CombinatorialManifold 2 M

def CombinatorialManifold.vertexNumber {n : ℕ} [NeZero n] [ChartedSpace (EuclideanHalfSpace n) M]
    (X : CombinatorialManifold n M) : ℚ :=
  ({i | @CWComplex.map M _ univ X.decomposition 0 i 0 ∈
      (modelWithCornersEuclideanHalfSpace n).interior M}.ncard : ℚ) +
    ({i | @CWComplex.map M _ univ X.decomposition 0 i 0 ∈
      (modelWithCornersEuclideanHalfSpace n).boundary M}.ncard : ℚ) / 2

end Topology
