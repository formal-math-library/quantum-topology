import Canon.Analysis.SpecialFunctions.Dilogarithm
import Canon.Skein.Cluster.FockGoncharov.QuantumTorus
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine


noncomputable section

open MeasureTheory TensorProduct

namespace Complex

open Real in
def quantumLog (ħ : ℝ) (z : ℂ) : ℂ :=
  let c : ℝ := min 1 ħ⁻¹ / 2; -((π : ℂ) * ħ / 2) * ∫ t : ℝ, exp (-I * (t + c * I) * z) /
    (sinh (π * (t + c * I)) * sinh (π * ħ * (t + c * I)))

structure BonahonWongConstants where
  ω : ℂˣ
  N : ℕ
  isPrimitiveRoot : IsPrimitiveRoot (ω ^ 8) N

namespace BonahonWongConstants

variable (c : BonahonWongConstants)

def q : ℂˣ := c.ω ^ 4

def A : ℂˣ := c.ω⁻¹ ^ 2

def ε : ℂˣ := c.A ^ (c.N ^ 2)

def ι : ℂˣ := c.ω ^ c.N ^ 2

end BonahonWongConstants

def triangleShape (t u v : ℂ) : ℂ := (t - v) / (u - v)

end Complex

namespace QuantumTeichmuller

@[ext] structure PentagonEdges (R : Type*) where
  A : R
  B : R
  C : R
  D : R
  E : R
  X : R
  Y : R
  deriving DecidableEq

variable {R : Type*} [Ring R]

def pentagonFlipSequence (φ : R → R) (e₀ : PentagonEdges R) (i : ℕ) : PentagonEdges R :=
  (fun e : PentagonEdges R => (⟨e.D, e.E, e.A + φ e.X, e.B - φ (-e.X), e.C + φ e.X,
    e.Y - φ (-e.X), -e.X⟩ : PentagonEdges R))^[i] e₀

variable [TopologicalSpace R] [IsTopologicalRing R]

def flipExpGenerator (φ : R → R) (e₀ : PentagonEdges R) (i : ℕ) : R :=
  NormedSpace.exp (-(pentagonFlipSequence φ e₀ i).X)

def flipExpGeneratorDual [Algebra ℝ R] (ħ : ℝ) (φ : R → R) (e₀ : PentagonEdges R) (i : ℕ) : R :=
  NormedSpace.exp (-(ħ⁻¹ • (pentagonFlipSequence φ e₀ i).X))

end QuantumTeichmuller

namespace ClusterEnsemble

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "L²(" I ")" => Lp ℂ 2 (volume : Measure (I → ℝ))

def swapL2 (i j : I) : L²(I) →ₗᵢ[ℂ] L²(I) :=
  Lp.compMeasurePreservingₗᵢ ℂ (MeasurableEquiv.arrowCongr' (Equiv.swap i j) (.refl ℝ))
    (volume_preserving_arrowCongr' _ _ (MeasurePreserving.id volume))

def Seed.casimir (s : Seed I) {KA KX : Type*} [Field KA] [Field KX] (A : I → KAˣ) (X : I → KXˣ) :
    Additive KAˣ ⊗[ℤ] Additive KXˣ :=
  ∑ i, s.d i • (Additive.ofMul (A i) ⊗ₜ Additive.ofMul (X i))

end ClusterEnsemble

namespace OnePoint

def thompsonT : Subgroup (Equiv.Perm (OnePoint ℚ)) :=
  letI act : Matrix.SpecialLinearGroup (Fin 2) ℤ → OnePoint ℚ → OnePoint ℚ := fun M x =>
    Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) M) • x
  Subgroup.closure {g | ∃ S : Finset ℚ,
    (∀ x y : ℚ, (∀ s ∈ S, s ≤ x ∨ y ≤ s) → ∃ M, ∀ w : ℚ, x ≤ w → w ≤ y → g w = act M w) ∧
    (∀ x y : ℚ, (∀ s ∈ S, x ≤ s ∧ s ≤ y) → ∃ M, g ∞ = act M ∞ ∧
      ∀ w : ℚ, w ≤ x ∨ y ≤ w → g w = act M w)}

def fareyFlip (x : OnePoint ℚ) : OnePoint ℚ :=
  x.elim ((-1 : ℚ) : OnePoint ℚ) fun t =>
    if t ≤ -1 then ((-1 - t⁻¹ : ℚ) : OnePoint ℚ) else if t ≤ 0 then ((t + 1 : ℚ) : OnePoint ℚ)
    else if t = 1 then ∞ else if t < 1 then (((1 - t)⁻¹ : ℚ) : OnePoint ℚ)
    else ((t / (1 - t) : ℚ) : OnePoint ℚ)

end OnePoint

namespace Representation

variable {k G VI VJ VK : Type*} [CommRing k] [Group G] [AddCommGroup VI] [Module k VI]
  [AddCommGroup VJ] [Module k VJ] [AddCommGroup VK] [Module k VK]

def clebschGordan (ρI : Representation k G VI) (ρJ : Representation k G VJ)
    (ρK : Representation k G VK) : Submodule k ((VI ⊗[k] VJ) ⊗[k] VK) :=
  ((ρI.tprod ρJ).tprod ρK).invariants

end Representation
