import Canon.AlgebraicGeometry.CharacterVariety.Tangent
import Canon.Topology.Surface.Curve.GoldmanBracket
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.KrullDimension.Basic


local notation "E²" => EuclideanSpace ℝ (Fin 2)

noncomputable section

universe u

namespace LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R]

def normalizedKillingForm : LinearMap.BilinForm R (sl n R) :=
  LieModule.traceForm R (sl n R) (n → R)

end LieAlgebra.SpecialLinear

namespace CharacterVariety

variable {k 𝔤 : Type*} [Field k] [AddCommGroup 𝔤] [Module k 𝔤] {π G : Type*} [Group π] [Group G]

def doubleCentralizer (φ : π →* G) : Subgroup G :=
  Subgroup.centralizer (Subgroup.centralizer (φ.range : Set G) : Set G)

def minimalCentralizerLocus (Ad : Representation k G 𝔤) : Set (π →* G) :=
  {φ | Module.finrank k (Representation.invariants (Ad.comp φ)) =
    Module.finrank k Ad.invariants}

end CharacterVariety

namespace MaximalSpectrum

variable {R : Type*} [CommRing R]

def IsSimple (x : MaximalSpectrum R) : Prop :=
  ∃ q ∈ minimalPrimes R, q ≤ x.asIdeal ∧ (∀ q' ∈ minimalPrimes R, q' ≤ x.asIdeal → q' = q) ∧
    ringKrullDim (R ⧸ q) = Module.finrank (R ⧸ x.asIdeal) x.asIdeal.Cotangent

end MaximalSpectrum

namespace Matrix.GeneralLinearGroup

section Smooth

variable {n k : Type*} [Fintype n] [DecidableEq n] [Field k] {Γ : Type*} [Group Γ]
  {G : Subgroup (GL n k)}

def IsSmoothRep (ρ : Γ →* G) : Prop :=
  MaximalSpectrum.IsSimple (R := repCoordinateRing Γ G)
    ⟨RingHom.ker ((Pi.evalAlgHom k (fun _ => k) ρ).comp (repCoordinateRing Γ G).val),
      RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap k _ c, rfl⟩⟩

end Smooth

variable {n k : Type u} [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k]
  {Γ : Type*} [Group Γ] {G : Subgroup (GL n k)}

variable (Γ G) in
def adMinimalCentralizerLocus : Set (Γ →* G) :=
  {φ | Module.finrank k (Representation.invariants ((adRepresentation G).comp φ)) =
    Module.finrank k (adRepresentation G).invariants}

variable (Γ G) in
def nonParabolicLocus : Set (Γ →* G) :=
  {φ | φ ∈ CharacterVariety.minimalCentralizerLocus (adRepresentation G) ∧
    ∀ c : Cocharacter ⁅G, G⁆, (∀ γ, ∃ p ∈ c.parabolic, ∃ z ∈ Subgroup.center G,
      ((φ γ : G) : GL n k) = (p : GL n k) * (z : GL n k)) → c.parabolic = ⊤}

end Matrix.GeneralLinearGroup

namespace ClosedCurve

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E² S]

def basedLoopAt (α : ClosedCurve S) {s : Circle} {x b : S} (hs : α s = x) (c : Path b x) :
    FundamentalGroup.Concat S b :=
  FundamentalGroup.Concat.mk ((c.trans (α.loopAt hs)).trans c.symm)

end ClosedCurve
