import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Quotient
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homotopy.Equiv

noncomputable section

open Set unitInterval
open scoped Manifold ContDiff

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

structure LinkPattern where
  circles : Type
  [fintypeCircles : Fintype circles]
  arcs : Type
  [fintypeArcs : Fintype arcs]
  endpoint : arcs × Bool → M
  endpoint_injective : Function.Injective endpoint
  endpoint_mem : ∀ e, endpoint e ∈ 𝓜.boundary M

attribute [instance] LinkPattern.fintypeCircles LinkPattern.fintypeArcs

namespace LinkPattern

variable {𝓜 M}

abbrev Source (P : LinkPattern 𝓜 M) : Type := (Σ _ : P.circles, Circle) ⊕ Σ _ : P.arcs, I

def boundaryPoint (P : LinkPattern 𝓜 M) (e : P.arcs × Bool) : P.Source :=
  Sum.inr ⟨e.1, if e.2 then 1 else 0⟩

def sourceBoundary (P : LinkPattern 𝓜 M) : Set P.Source := range P.boundaryPoint

structure Link (P : LinkPattern 𝓜 M) where
  toFun : C(P.Source, M)
  toFun_boundaryPoint : ∀ e, toFun (P.boundaryPoint e) = P.endpoint e
  mem_interior : ∀ x ∉ P.sourceBoundary, toFun x ∈ 𝓜.interior M
  tame : ∃ T : C(P.Source × I × I, M), Function.Injective T ∧ (∀ x, T (x, ½, ½) = toFun x) ∧
    ∀ e s u, T (P.boundaryPoint e, s, u) ∈ 𝓜.boundary M

namespace Link

variable {P : LinkPattern 𝓜 M}

def AmbientIsotopic (γ γ' : P.Link) : Prop :=
  ∃ φ : C(M, M), (ContinuousMap.id M).HomotopicWith φ
    (fun f => (∃ e : M ≃ₜ M, ⇑e = ⇑f) ∧ ∀ x ∈ 𝓜.boundary M, f x = x) ∧
    φ.comp γ.toFun = γ'.toFun

def Homotopic (γ γ' : P.Link) : Prop :=
  γ.toFun.HomotopicRel γ'.toFun P.sourceBoundary

end Link

abbrev LinkClass (P : LinkPattern 𝓜 M) : Type _ := Quot (Link.AmbientIsotopic (P := P))

def Link.isotopyClass {P : LinkPattern 𝓜 M} (γ : P.Link) : P.LinkClass := Quot.mk _ γ

end LinkPattern

abbrev BallModel : Type := (Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1

structure BallTangle where
  pattern : LinkPattern 𝓜 M
  isEmpty_circles : IsEmpty pattern.circles
  link : pattern.Link
  isBall : Nonempty (M ≃ₜ BallModel)

structure EmbeddedBand [IsManifold 𝓜 ∞ M] where
  toFun : C(I × I, M)
  contMDiff_toFun : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓜 ∞ toFun
  mfderiv_injective : ∀ p, Function.Injective (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓜 toFun p)
  isEmbedding : Topology.IsEmbedding toFun

namespace EmbeddedBand

variable {𝓜 M} [IsManifold 𝓜 ∞ M]

def IsAttached (b : EmbeddedBand 𝓜 M) (S dS : Set M) : Prop :=
  dS ⊆ S ∧ (∀ t, b.toFun (0, t) ∈ dS ∧ b.toFun (1, t) ∈ dS) ∧
    ∀ p, b.toFun p ∈ S ↔ p.1 = 0 ∨ p.1 = 1

def IsAttachedTo (b : EmbeddedBand 𝓜 M) {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] (𝓕 : ModelWithCorners ℝ E' H') {F : Type*} [TopologicalSpace F]
    [ChartedSpace H' F] (f : C(F, M)) : Prop :=
  Module.finrank ℝ E' = 2 ∧ Function.Injective f ∧ b.IsAttached (range f) (f '' 𝓕.boundary F)

end EmbeddedBand
