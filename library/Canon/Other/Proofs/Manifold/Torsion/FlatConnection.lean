import Canon.Other.Proofs.Manifold.ChernSimons
import Canon.Other.Proofs.Manifold.Torsion.LocalSystem
import Canon.Other.Proofs.Manifold.Triangulation
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Path

/-!
# The torsion of a flat connection

A flat connection on a trivial bundle is locally a pure gauge `h⁻¹ dh`, so it has transports along
the edges of a triangulation. A representation of the structure group turns them into a local
system, and the inverse of the absolute value of the torsion of its simplicial chains is the
Reidemeister torsion of the connection, in the normalisation in which its square root enters the
semiclassical approximation of Chern–Simons theory.

## Main definitions

* `Canon.IsParallelTransport`: the parallel transport of a flat connection along a path.
* `Canon.IsFlatTorsion`: the torsion of a flat connection in a representation, through the
  transports along edges.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- `h` is a gauge of the connection `A` on the open set `U`: an invertible smooth function there
with `dh = h A`, so that `A = h⁻¹ dh`. -/
def IsLocalGauge (A : MatrixOneForm I M n) (U : Set M) (h : M → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsOpen U ∧ (∀ x ∈ U, IsUnit (h x)) ∧
    (∀ i j, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x ↦ h x i j) U) ∧
    ∀ x ∈ U, ∀ (v : TangentSpace I x) (i j : Fin n),
      mfderiv I 𝓘(ℝ, ℂ) (fun y ↦ h y i j) x v = (h x * A x v) i j

/-- `P` is the parallel transport of a flat connection `d + A` along the path `γ`, acting on column
vectors: there is a family `u t` of matrices along the path that is the identity at the start and
`P` at the end and is horizontal, that is, a solution of `du + A u = 0`: near every moment `t` it is
`(h (γ s))⁻¹` times a constant matrix, for a gauge `h` of `A` around `γ t`. Paths need only be
continuous, so only connections with a gauge around each point of the path, as flat ones have,
have transports.


-/
def IsParallelTransport (A : MatrixOneForm I M n) {a b : M} (γ : Path a b)
    (P : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ u : unitInterval → Matrix (Fin n) (Fin n) ℂ, u 0 = 1 ∧ u 1 = P ∧
    ∀ t, ∃ (U : Set M) (h : M → Matrix (Fin n) (Fin n) ℂ), IsLocalGauge A U h ∧ γ t ∈ U ∧
      ∀ᶠ s in nhds t, h (γ s) * u s = h (γ t) * u t

namespace Triangulation

variable {X : Type*} [TopologicalSpace X] (T : Triangulation X)

/-- The point of the space at a vertex of a triangulation. -/
def vertexPoint (a : Fin T.numVertices) : X :=
  T.homeo ⟨Pi.single a 1, Set.mem_biUnion (T.complex.singleton_mem a)
    ⟨single_mem_stdSimplex ℝ a, fun _ hw => Pi.single_eq_of_ne (Finset.notMem_singleton.1 hw) _⟩⟩

/-- The edge of a triangulation from `a` to `b`, run through linearly in barycentric
coordinates. -/
def edgePath {a b : Fin T.numVertices}
    (h : ({a, b} : Finset (Fin T.numVertices)) ∈ T.complex.faces) :
    Path (T.vertexPoint a) (T.vertexPoint b) where
  toFun t := T.homeo ⟨(1 - (t : ℝ)) • Pi.single a 1 + (t : ℝ) • Pi.single b 1,
    Set.mem_biUnion h ⟨(convex_stdSimplex ℝ (Fin T.numVertices)) (single_mem_stdSimplex ℝ a)
      (single_mem_stdSimplex ℝ b) (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _),
      fun v hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [hv.1, hv.2]⟩⟩
  continuous_toFun := T.homeo.continuous.comp <| Continuous.subtype_mk
    (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)) _
  source' := by simp [vertexPoint]
  target' := by simp [vertexPoint]

end Triangulation

/-- `L` is the local system of the images under `ρ`, in the basis `e`, of the transports of `A`
along the edges of the triangulation `T`, each taken from the smaller vertex to the larger. -/
def IsTransportSystem {V : Type*} [AddCommGroup V] [Module ℝ V] (A : MatrixOneForm I M n)
    (ρ : Representation ℝ (Matrix.specialUnitaryGroup (Fin n) ℂ) V) (T : Triangulation M) {r : ℕ}
    (e : Module.Basis (Fin r) ℝ V) (L : SimplicialLocalSystem T.complex ℝ r) : Prop :=
  ∀ a b, a < b → ∀ hab : ({a, b} : Finset (Fin T.numVertices)) ∈ T.complex.faces,
    ∃ P : Matrix.specialUnitaryGroup (Fin n) ℂ,
      IsParallelTransport A (T.edgePath hab) (P : Matrix (Fin n) (Fin n) ℂ) ∧
        (L.transport a b : Matrix (Fin r) (Fin r) ℝ) = LinearMap.toMatrix e e (ρ P)

/-- `τ` is the Reidemeister torsion of the flat `SU(n)`-connection `A` in the representation `ρ`:
some triangulation and basis have an acyclic complex of chains in the local system of transports,
and for all triangulations and bases with one the inverse of the absolute value of its torsion is
`τ`.


-/
def IsFlatTorsion [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
    {V : Type*} [AddCommGroup V] [Module ℝ V] (A : MatrixOneForm I M n)
    (ρ : Representation ℝ (Matrix.specialUnitaryGroup (Fin n) ℂ) V) (τ : ℝ) : Prop :=
  (IsSUConnection A ∧ IsFlatConnection A) ∧
  (∃ (r : ℕ) (e : Module.Basis (Fin r) ℝ V) (T : Triangulation M)
      (L : SimplicialLocalSystem T.complex ℝ r),
      IsTransportSystem A ρ T e L ∧ L.chainComplex.IsAcyclic) ∧
    ∀ (r : ℕ) (e : Module.Basis (Fin r) ℝ V) (T : Triangulation M)
      (L : SimplicialLocalSystem T.complex ℝ r),
      IsTransportSystem A ρ T e L → ∀ h : L.chainComplex.IsAcyclic, τ = |h.torsion|⁻¹

end Canon

end
