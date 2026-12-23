import Canon.Topology.VectorBundle.Framing
import Canon.AlgebraicTopology.SingularHomology.GromovNorm
import Mathlib.Data.Matrix.Block
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Matrix.ToLin


open Bundle CategoryTheory Opposite Simplicial Topology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace TopCat

def IsFundamentalCycle {X : TopCat.{u}} {k : ℕ} (A : Set X) (z : X.RealSingularChain (k + 1)) :
    Prop :=
  z ∈ X.relativeCycles A (k + 1) ∧
  ∀ x ∉ A, ∃ σ : (toSSet.obj X) _⦋k + 1⦌, Function.Injective (X.toSSetObjEquiv _ σ) ∧
    Set.range (X.toSSetObjEquiv _ σ) ∈ 𝓝 x ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    z - Finsupp.single σ ε ∈ X.relativeBoundaries {x}ᶜ (k + 1)

def HasLocalDegreeOne {X : TopCat.{u}} {k : ℕ} (A : Set X)
    (pos : X → (toSSet.obj X) _⦋k + 1⦌ → Prop) (z : X.RealSingularChain (k + 1)) : Prop :=
  ∀ x ∉ A, ∃ σ, pos x σ ∧ Set.range (X.toSSetObjEquiv _ σ) ∈ 𝓝 x ∧
    z - Finsupp.single σ 1 ∈ X.relativeBoundaries {x}ᶜ (k + 1)

end TopCat

def PrincipalBundle.projHom {G : Type*} [Group G] [TopologicalSpace G] {B : Type u}
    [TopologicalSpace B] (P : PrincipalBundle.{u} G B) : TopCat.of P.E ⟶ TopCat.of B :=
  TopCat.ofHom ⟨P.proj, continuous_iff_continuousAt.2 fun p ↦ by
    obtain ⟨e, hb, -⟩ := P.exists_trivialization (P.proj p)
    exact e.continuousAt_proj (e.mem_source.2 hb)⟩

namespace Manifold

section Section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

abbrev TangentFraming : Type u := Bundle.Framing ℝ E (TangentSpace I : M → Type)

variable {I M}

def TangentFraming.frame (s : TangentFraming I M) (x : M) :
    FrameBundle.Frame (Module.finrank ℝ E) (TangentSpace I : M → Type) x :=
  haveI := s.isLinear
  ((s.toTrivialization.linearEquivAt ℝ x (s.baseSet_eq_univ ▸ Set.mem_univ x)).trans
    (FrameBundle.modelEquiv E rfl)).symm

def TangentFraming.transition (s t : TangentFraming I M) (x : M) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  LinearMap.toMatrix' ((t.frame x).trans (s.frame x).symm).toLinearMap

def TangentFraming.DiagIsotopic (s t : TangentFraming I M) : Prop :=
  (∀ x, 0 < (s.transition t x).det) ∧
  ∃ K : C(unitInterval × M, Matrix (Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E))
      (Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E)) ℝ),
    (∀ p, IsUnit (K p)) ∧ (∀ x, K (0, x) = 1) ∧
    (∀ x, K (1, x) = Matrix.fromBlocks (s.transition t x) 0 0 (s.transition t x)) ∧
    ∀ τ, ∀ x ∈ I.boundary M, K (τ, x) = 1

variable (I M) in
def TangentFraming.Class : Type u := Quot (@TangentFraming.DiagIsotopic E _ _ _ H _ I M _ _ _)

end Section

abbrev frameBundle₃ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] : PrincipalBundle.{u} (GL (Fin 3) ℝ) M :=
  frameBundle (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡∂ 3) : M → Type) finrank_euclideanSpace_fin

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

abbrev stabFrameBundle (Y : Type u) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    [IsManifold (𝓡 2) ∞ Y] : PrincipalBundle.{u} (GL (Fin 3) ℝ) Y :=
  frameBundle (EuclideanSpace ℝ (Fin 2) × ℝ)
    ((TangentSpace (𝓡 2) : Y → Type) ×ᵇ Bundle.Trivial Y ℝ) (by simp)

end Manifold
