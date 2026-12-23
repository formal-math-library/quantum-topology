import Mathlib.Algebra.Ring.Units
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

open scoped Matrix

namespace CartanMatrix

variable {ι : Type*} [Fintype ι]

def DominanceLE (A : Matrix ι ι ℤ) (μ ν : ι → ℤ) : Prop :=
  ∃ n : ι → ℕ, ν - μ = A *ᵥ fun i ↦ (n i : ℤ)

def WeightLattice (_A : Matrix ι ι ℤ) : Type _ := ι → ℤ

namespace WeightLattice

variable (A : Matrix ι ι ℤ)

instance : AddCommGroup (WeightLattice A) := inferInstanceAs (AddCommGroup (ι → ℤ))

def of : (ι → ℤ) ≃+ WeightLattice A := AddEquiv.refl _

abbrev partialOrder [DecidableEq ι] (h : A.det ≠ 0) : PartialOrder (WeightLattice A) where
  le μ ν := DominanceLE A μ ν
  le_refl (μ : ι → ℤ) := ⟨0, by rw [sub_self]; exact (Matrix.mulVec_zero A).symm⟩
  le_trans (μ ν ρ : ι → ℤ) := fun ⟨n, hn⟩ ⟨m, hm⟩ ↦ ⟨n + m, by
    rw [← sub_add_sub_cancel ρ ν μ, hm, hn, ← Matrix.mulVec_add]
    congr 1; funext i; simp only [Pi.add_apply, add_comm, Nat.cast_add]⟩
  le_antisymm (μ ν : ι → ℤ) := fun ⟨n, hn⟩ ⟨m, hm⟩ ↦ by
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero h (v := fun i ↦ ((n i + m i : ℕ) : ℤ)) (by
      rw [show (fun i ↦ ((n i + m i : ℕ) : ℤ)) = (fun i ↦ (n i : ℤ)) + fun i ↦ (m i : ℤ) by
        funext i; simp only [Nat.cast_add, Pi.add_apply], Matrix.mulVec_add, ← hn, ← hm]
      abel)
    have hn0 : (fun i ↦ (n i : ℤ)) = 0 := funext fun i ↦ by
      have := congrFun h0 i; simp only [Pi.zero_apply] at this ⊢; omega
    rw [hn0, Matrix.mulVec_zero] at hn
    exact (sub_eq_zero.1 hn).symm

end WeightLattice

end CartanMatrix

namespace Kuperberg

open CartanMatrix

abbrev A2Weight : Type := WeightLattice (CartanMatrix.A 2)

abbrev B2Weight : Type := WeightLattice (CartanMatrix.B 2)

abbrev G2Weight : Type := WeightLattice CartanMatrix.G₂

instance a2PartialOrder : PartialOrder A2Weight :=
  WeightLattice.partialOrder _ (by decide)

instance b2PartialOrder : PartialOrder B2Weight :=
  WeightLattice.partialOrder _ (by decide)

instance g2PartialOrder : PartialOrder G2Weight :=
  WeightLattice.partialOrder _ (by decide)

def a2Weight (s : List ℤˣ) : A2Weight := ![(s.count 1 : ℤ), (s.count (-1) : ℤ)]

def IsSegregated (s : List ℤˣ) : Prop :=
  ∃ n k : ℕ, s = List.replicate n 1 ++ List.replicate k (-1)

end Kuperberg
