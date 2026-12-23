import Canon.RingTheory.HopfAlgebra.Points
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Defs


universe u v

open CategoryTheory

namespace Representation

def IsRegular {k : Type*} {Γ : Type*} {V : Type*} [Field k] [Group Γ] [AddCommGroup V]
    [Module k V] (A : Subalgebra k (Γ → k)) (ρ : Representation k Γ V) : Prop :=
  ∀ (v : V) (f : Module.Dual k V), (fun g => f (ρ g v)) ∈ A

end Representation

namespace Matrix.GeneralLinearGroup

def dominantWeights (n : ℕ) : Set (Fin n → ℤ) := {μ | Antitone μ}

def longestWeylElement (n : ℕ) : Equiv.Perm (Fin n) := Fin.revPerm

def coordinateRing (k : Type*) [Field k] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subalgebra k (GL ι k → k) :=
  Algebra.adjoin k (Set.range (fun p : ι × ι => fun g : GL ι k => (g : Matrix ι ι k) p.1 p.2) ∪
    {fun g => ((g⁻¹ : GL ι k) : Matrix ι ι k).det})

variable {n : ℕ} {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

def IsHighestWeightIrreducible (ρ : Representation k (GL (Fin n) k) V) (μ : Fin n → ℤ) : Prop :=
  μ ∈ dominantWeights n ∧
  FiniteDimensional k V ∧ ρ.IsRegular (coordinateRing k (Fin n)) ∧ ρ.IsIrreducible ∧
    ∃ v : V, v ≠ 0 ∧
      (∀ t : GL (Fin n) k, (t : Matrix (Fin n) (Fin n) k).IsDiag →
        ρ t v = (∏ i, (t : Matrix (Fin n) (Fin n) k) i i ^ μ i) • v) ∧
      ∀ u : GL (Fin n) k, (u : Matrix (Fin n) (Fin n) k).IsUpperTriangular →
        (∀ i, (u : Matrix (Fin n) (Fin n) k) i i = 1) → ρ u v = v

def IsLowestWeightIrreducible (ρ : Representation k (GL (Fin n) k) V) (μ : Fin n → ℤ) : Prop :=
  FiniteDimensional k V ∧ ρ.IsRegular (coordinateRing k (Fin n)) ∧ ρ.IsIrreducible ∧
    ∃ v : V, v ≠ 0 ∧
      (∀ t : GL (Fin n) k, (t : Matrix (Fin n) (Fin n) k).IsDiag →
        ρ t v = (∏ i, (t : Matrix (Fin n) (Fin n) k) i i ^ μ i) • v) ∧
      ∀ u : GL (Fin n) k, (u : Matrix (Fin n) (Fin n) k).IsLowerTriangular →
        (∀ i, (u : Matrix (Fin n) (Fin n) k) i i = 1) → ρ u v = v

end Matrix.GeneralLinearGroup

namespace FDRep

variable (k : Type u) (Γ : Type v) [Field k] [Group Γ]

abbrev ExactGrothendieckRing : Type _ :=
  FreeAbelianGroup (Skeleton (FDRep k Γ)) ⧸ Ideal.span {x | ∃ S : ShortComplex (FDRep k Γ),
    S.ShortExact ∧ x = FreeAbelianGroup.of (toSkeleton S.X₂) -
      FreeAbelianGroup.of (toSkeleton S.X₁) - FreeAbelianGroup.of (toSkeleton S.X₃)}

variable {k Γ}

noncomputable def ExactGrothendieckRing.of (V : FDRep k Γ) : ExactGrothendieckRing k Γ :=
  Ideal.Quotient.mk _ (FreeAbelianGroup.of (toSkeleton V))

variable (k Γ)

end FDRep

namespace Representation

variable {G : Type*} [Group G]

noncomputable def quasiCharacter (q : ℝ) (deg : G →* Multiplicative ℝ) (s : ℂ) :
    Representation ℂ G ℂ where
  toFun x := Complex.exp (s * (Multiplicative.toAdd (deg x) : ℝ) * Real.log q) • 1
  map_one' := by
    simp only [map_one, toAdd_one, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      one_smul]
  map_mul' x y := by
    simp only [map_mul, toAdd_mul, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add,
      smul_mul_smul_comm, mul_one]

noncomputable def realPart (q : ℝ) (deg : G →* Multiplicative ℝ) (g : G) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (T : Representation ℂ G V) : ℝ :=
  Real.logb q ‖LinearMap.det (T g)‖ / (Module.finrank ℂ V * Multiplicative.toAdd (deg g))

end Representation
