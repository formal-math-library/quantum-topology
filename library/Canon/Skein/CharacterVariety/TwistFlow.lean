import Canon.Geometry.Manifold.Teichmuller.TwistFlow
import Canon.Skein.WRT.HilbertSchmidt
import Canon.Topology.Surface.Curve.GoldmanBracket
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.SingleObj
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Constructions.Pi


open CategoryTheory MeasureTheory Topology
open scoped Manifold ContDiff TensorProduct

noncomputable section

local notation "E²" => EuclideanSpace ℝ (Fin 2)
local notation "SU₂" => Matrix.specialUnitaryGroup (Fin 2) ℂ

namespace SplitSurface

variable {S : Type*} [TopologicalSpace S] {α : Set S}

def swap (σ : SplitSurface S α) : SplitSurface S α where
  carrier := σ.carrier
  proj := σ.proj
  isQuotientMap_proj := σ.isQuotientMap_proj
  isEmbedding_interior := σ.isEmbedding_interior
  image_interior := σ.image_interior
  plus := σ.minus
  minus := σ.plus
  disjoint_plus_minus := σ.disjoint_plus_minus.symm
  plus_union_minus := by rw [Set.union_comm]; exact σ.plus_union_minus
  isEmbedding_plus := σ.isEmbedding_minus
  image_plus := σ.image_minus
  isEmbedding_minus := σ.isEmbedding_plus
  image_minus := σ.image_plus

end SplitSurface

namespace ClosedCurve

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E² S]

def reverse (α : ClosedCurve S) : ClosedCurve S :=
  ⟨fun z => α z⁻¹, α.contMDiff.comp (contMDiff_inv (𝓡 1) ∞)⟩

end ClosedCurve

namespace Skein

def twistRotation (g : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos (2 * Real.pi * t) : ℂ) • 1 +
    ((Real.sin (2 * Real.pi * t) / Real.sqrt (1 - (g.trace.re / 2) ^ 2) : ℝ) : ℂ) •
      (g - ((g.trace.re / 2 : ℝ) : ℂ) • 1)

variable {S : Type} [TopologicalSpace S] [ChartedSpace E² S]

def nonCentralLocus (C : ClosedCurve S) : Set (FlatSU2Moduli S) :=
  {x | ∀ E : FlatSU2Bundle S, ⟦E⟧ = x →
    E.holonomy (Canon.Skein.loopPath C) ∉ Subtype.val '' (Subgroup.center SU₂ : Set SU₂)}

def IsGoldmanTwist (C : ClosedCurve S) (σ : SplitSurface S (Set.range C)) (t : ℝ)
    (E F : FlatSU2Bundle S) : Prop :=
  IsEmbedding C ∧ ∃ η : FundamentalGroupoid.map σ.proj ⋙ F ≅ FundamentalGroupoid.map σ.proj ⋙ E,
    ∀ yp ∈ σ.plus, ∀ ym ∈ σ.minus, σ.proj yp = C 1 → σ.proj ym = C 1 →
      Subtype.val (η.hom.app ⟨ym⟩) =
        twistRotation (E.holonomy (Canon.Skein.loopPath C)) t * Subtype.val (η.hom.app ⟨yp⟩)

structure GoldmanTwistFlow (C : ClosedCurve S) (σ : SplitSurface S (Set.range C)) where
  isEmbedding : IsEmbedding C
  act : AddCircle (1 : ℝ) → nonCentralLocus C → nonCentralLocus C
  act_zero : ∀ x, act 0 x = x
  act_add : ∀ s t x, act (s + t) x = act s (act t x)
  isGoldmanTwist : ∀ (t : ℝ) (E F : FlatSU2Bundle S) (h : ⟦E⟧ ∈ nonCentralLocus C),
    (act t ⟨⟦E⟧, h⟩ : FlatSU2Moduli S) = ⟦F⟧ → IsGoldmanTwist C σ t E F

structure GoldmanTorusAction {ι : Type*} [DecidableEq ι] [Finite ι] {C : ι → ClosedCurve S}
    {σ : ∀ i, SplitSurface S (Set.range (C i))} (Φ : ∀ i, GoldmanTwistFlow (C i) (σ i)) where
  pairwise_disjoint : Pairwise fun i j => Disjoint (Set.range (C i)) (Set.range (C j))
  act : (ι → AddCircle (1 : ℝ)) → (⋂ i, nonCentralLocus (C i)) → ⋂ i, nonCentralLocus (C i)
  act_zero : ∀ x, act 0 x = x
  act_add : ∀ s t x, act (s + t) x = act s (act t x)
  act_single : ∀ i t x,
    (act (Pi.single i t) x : FlatSU2Moduli S) = (Φ i).act t ⟨x, Set.mem_iInter.1 x.2 i⟩

def bendingCoordinates {J : Type*} (C : J → ClosedCurve S) : FlatSU2Moduli S → J → ℝ :=
  fun x j => traceAngle (C j) x

end Skein

def AddCircle.torusIsotype {ι X : Type*} [Fintype ι] (act : (ι → AddCircle (1 : ℝ)) → X → X)
    (f : X → ℂ) (k : ι → ℤ) (x : X) : ℂ :=
  UnitAddTorus.mFourierCoeff (fun t => f (act t x)) k

def fibreSymplecticForm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (hV : Module.finrank K V = 2) (θ : ⋀[K]^2 V) (hθ : θ ≠ 0) : V [⋀^Fin 2]→ₗ[K] K :=
  exteriorPower.alternatingMapLinearEquiv.symm
    ((basisOfLinearIndependentOfCardEqFinrank (b := fun _ : Unit => θ)
      (linearIndependent_unique_iff.2 hθ) (by
        have := Module.finite_of_finrank_eq_succ hV
        rw [Fintype.card_unit, exteriorPower.finrank_eq, hV]; rfl)).coord ())

namespace PiTensorProduct

variable (R : Type*) [CommRing R] {I : Type*} [Fintype I] (V : I → Type*)
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]

def oddCommutation (σ σ' : Fin (Fintype.card I) ≃ I) :
    (⨂[R] k, V (σ k)) →ₗ[R] ⨂[R] k, V (σ' k) :=
  ((Equiv.Perm.sign (σ.trans σ'.symm) : ℤ) : R) •
    ((reindex R V σ'.symm).toLinearMap ∘ₗ (reindex R V σ.symm).symm.toLinearMap)

def oddUnordered : Submodule R (∀ σ : Fin (Fintype.card I) ≃ I, ⨂[R] k, V (σ k)) :=
  ⨅ σ, ⨅ σ', LinearMap.eqLocus (oddCommutation R V σ σ' ∘ₗ LinearMap.proj σ) (LinearMap.proj σ')

end PiTensorProduct
