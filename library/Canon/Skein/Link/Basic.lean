import Canon.Skein.Surface.SimpleDiagram
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup


noncomputable section

open Set unitInterval Topology SurfaceFramedLink
open scoped MatrixGroups

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)
local notation "𝕀" => Ioo (-1 : ℝ) 1
local notation "D²" => Metric.closedBall (0 : ℂ) 1

section Link

variable {M : Type*} [TopologicalSpace M]

def IsLinkWithComponents (r : ℕ) (K : Set M) : Prop :=
  ∃ γ : Fin r × Circle → M, IsEmbedding γ ∧ range γ = K



def FramedLink.IsKnot (L : FramedLink M) : Prop := Fintype.card L.ι = 1

end Link

namespace SurfaceFramedLink

variable {F : Type*} [TopologicalSpace F]

def IsCurve (L : FramedLink (F × 𝕀)) : Prop :=
  L.IsKnot ∧ IsVertical L ∧ (∀ k θ, ((L.toFun k (θ, ½, ½)).2 : ℝ) = 0) ∧
    ∀ k, Surface.IsSimpleClosedCurve (range (core L k))

def IsTrivialKnot (L : FramedLink (F × 𝕀)) : Prop :=
  IsCurve L ∧ ∀ k, Surface.BoundsDisk (range (core L k))

end SurfaceFramedLink

def FiniteTypeSurface.IsPunctureLoop {g : ℕ} {V : Finset (ClosedSurface g)} (v : ClosedSurface g)
    (L : FramedLink (FiniteTypeSurface g V × 𝕀)) : Prop :=
  v ∈ V ∧ IsCurve L ∧ ∀ k, ∃ e : D² → ClosedSurface g, IsEmbedding e ∧
    e '' {z | ‖(z : ℂ)‖ = 1} = Subtype.val '' range (core L k) ∧ ∀ w ∈ V, w ∈ range e ↔ w = v

def UnorientedConjClasses (G : Type*) [Group G] : Type _ :=
  Quot fun w w' : G => w' = w⁻¹ ∨ IsConj w w'

def negTraceProd {π ι R : Type*} [Group π] [Fintype ι] [CommRing R] (Γ : ι → π)
    (ρ : π →* SL(2, R)) : R :=
  ∏ i, -Matrix.trace (ρ (Γ i) : Matrix (Fin 2) (Fin 2) R)

section BoundaryFramedLink

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓢 : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

def IsBoundaryFramed {ι κ : Type*} (c : ι → C(Circle × I × I, S × 𝕀))
    (a : κ → C(I × I × I, S × 𝕀)) : Prop :=
  Function.Injective (Sum.elim (fun p : ι × (Circle × I × I) => c p.1 p.2)
      fun p : κ × (I × I × I) => a p.1 p.2) ∧
    (∀ k x, (c k x).1 ∈ 𝓢.interior S) ∧
    (∀ k (t : I) x, 0 < t → t < 1 → (a k (t, x)).1 ∈ 𝓢.interior S) ∧
    ∀ k, ∀ t ∈ ({0, 1} : Set I), (∀ x, (a k (t, x)).1 ∈ 𝓢.boundary S) ∧
      (∀ s, (a k (t, FramedLink.band s, ½)).1 = (a k (t, ½, ½)).1) ∧
      (∀ s s' : I, s < s' →
        ((a k (t, FramedLink.band s, ½)).2 : ℝ) < (a k (t, FramedLink.band s', ½)).2) ∧
      ∀ k', ∀ t' ∈ ({0, 1} : Set I), (k, t) ≠ (k', t') →
        (a k (t, ½, ½)).1 ∈ connectedComponentIn (𝓢.boundary S) (a k' (t', ½, ½)).1 →
        (a k (t, ½, ½)).2 ≠ (a k' (t', ½, ½)).2

variable (S) in
structure BoundaryFramedLink where
  ι : Type
  [fintypeι : Fintype ι]
  κ : Type
  [fintypeκ : Fintype κ]
  closed : ι → C(Circle × I × I, S × 𝕀)
  arc : κ → C(I × I × I, S × 𝕀)
  isBoundaryFramed : IsBoundaryFramed 𝓢 closed arc

namespace BoundaryFramedLink

variable {𝓢}

def ribbon (L : BoundaryFramedLink 𝓢 S) : Set (S × 𝕀) :=
  {x | ∃ k θ s, L.closed k (θ, FramedLink.band s, ½) = x} ∪
    {x | ∃ k t s, L.arc k (t, FramedLink.band s, ½) = x}

def core (L : BoundaryFramedLink 𝓢 S) : Set (S × 𝕀) :=
  {x | ∃ k θ, L.closed k (θ, ½, ½) = x} ∪ {x | ∃ k t, L.arc k (t, ½, ½) = x}

def Isotopic (L L' : BoundaryFramedLink 𝓢 S) : Prop :=
  ∃ φ : C(S × 𝕀, S × 𝕀), (ContinuousMap.id _).HomotopicWith φ (fun f =>
    (∃ e : (S × 𝕀) ≃ₜ (S × 𝕀), ⇑e = ⇑f) ∧
      IsBoundaryFramed 𝓢 (fun k => f.comp (L.closed k)) fun k => f.comp (L.arc k)) ∧
    φ '' L.ribbon = L'.ribbon ∧ φ '' L.core = L'.core

end BoundaryFramedLink

end BoundaryFramedLink
