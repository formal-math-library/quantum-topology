import Canon.AlgebraicGeometry.CharacterVariety.Tangent
import Canon.Skein.CharacterVariety.SLn
import Mathlib.Algebra.Algebra.Subalgebra.Operations
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Spectrum.Maximal.Topology


open MvPolynomial

noncomputable section

universe u v

namespace MulAction

variable {X k : Type*} [Field k]

def IsZariskiOpenIn (A : Subalgebra k (X → k)) (U : Set X) : Prop :=
  ∃ S ⊆ (A : Set (X → k)), U = {x | ∃ f ∈ S, f x ≠ 0}

variable (G : Type*) [Group G] [MulAction G X]

def IsGITStable (A : Subalgebra k (X → k)) (x : X) : Prop :=
  ∃ f ∈ A, (∀ (g : G) (y : X), f (g • y) = f y) ∧ f x ≠ 0 ∧
    ∀ y, f y ≠ 0 → ∃ S ⊆ (A : Set (X → k)), orbit G y = {z | f z ≠ 0} ∩ {z | ∀ h ∈ S, h z = 0}

def IsProperlyGITStable (A : Subalgebra k (X → k)) (x : X) : Prop :=
  IsGITStable G A x ∧ (stabilizer G x : Set G).Finite

end MulAction

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k] [IsAlgClosed k]
  (Γ : Type u) [Group Γ] (G : Subgroup (GL n k))

@[instance_reducible]
def repConjAction : MulAction G (Γ →* G) where
  smul := repConj
  one_smul ρ := MonoidHom.ext fun γ => by
    change repConj 1 ρ γ = ρ γ
    rw [repConj_apply, inv_one, mul_one, one_mul]
  mul_smul g h ρ := MonoidHom.ext fun γ => by
    change repConj (g * h) ρ γ = repConj g (repConj h ρ) γ
    simp only [repConj_apply, _root_.mul_inv_rev, mul_assoc]

variable {Γ G}

def IsStableRep (ρ : Γ →* G) : Prop :=
  letI := repConjAction Γ G
  MulAction.IsGITStable G (repCoordinateRing Γ G) ρ

/-- The representation `ρ` is a properly stable point for conjugation by `G`: it is stable, and only
finitely many elements of `G` fix it. The centre of `G` is not divided out, so where it is infinite,
as in `GL_n`, no representation is properly stable. -/
def IsProperlyStableRep (ρ : Γ →* G) : Prop :=
  letI := repConjAction Γ G
  MulAction.IsProperlyGITStable G (repCoordinateRing Γ G) ρ

end Matrix.GeneralLinearGroup

def MaximalSpectrum.IsIsolatedReduced {A : Type*} [CommRing A] (x : MaximalSpectrum A) : Prop :=
  haveI := x.isMaximal.isPrime
  IsOpen ({x} : Set (MaximalSpectrum A)) ∧ IsReduced (Localization.AtPrime x.asIdeal)

namespace Skein

def rigidCharacters (R : Type u) [CommRing R] (n : ℕ) (G : Type v) [Group G] :
    Set (MaximalSpectrum (characterRing R n G)) :=
  {χ | χ.IsIsolatedReduced}

abbrev rigidCharactersOfSpace (M : Type v) [TopologicalSpace M] [PathConnectedSpace M] :
    Set (sl2CharacterVarietyOfSpace M) :=
  rigidCharacters ℂ 2 (PathConnectedSpace.FundamentalGroup M)

variable {k : Type*} [Field k]

def torusCoords (x : kˣ × kˣ) : Fin 2 → k := ![(x.1 : k), (x.2 : k)]

def torusTangentSpace (V : Set (kˣ × kˣ)) (χ : kˣ × kˣ) : Submodule k (Fin 2 → k) where
  carrier := {v | ∀ p ∈ vanishingIdeal k (torusCoords '' V),
    ∑ i, eval (torusCoords χ) (pderiv i p) * v i = 0}
  add_mem' {v w} hv hw p hp := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hv p hp, hw p hp, add_zero]
  zero_mem' p _ := by simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  smul_mem' c v hv p hp := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hv p hp, mul_zero]

def IsTransverseAt (V V' : Set (kˣ × kˣ)) (χ : kˣ × kˣ) : Prop :=
  χ ∈ V ∧ χ ∈ V' ∧ Module.finrank k (torusTangentSpace V χ) = 1 ∧
    Module.finrank k (torusTangentSpace V' χ) = 1 ∧
      torusTangentSpace V χ ⊔ torusTangentSpace V' χ = ⊤

end Skein

namespace MulSemiringAction

variable (k A H : Type*) [CommRing k] [CommRing A] [Algebra k A] [Group H]
  [MulSemiringAction H A] [SMulCommClass H k A]

abbrev GITQuotient : Type _ := FixedPoints.subalgebra k A H →ₐ[k] k

variable {k A H} in
def gitQuotientMap (χ : A →ₐ[k] k) : GITQuotient k A H :=
  χ.comp (Subalgebra.val _)

end MulSemiringAction
