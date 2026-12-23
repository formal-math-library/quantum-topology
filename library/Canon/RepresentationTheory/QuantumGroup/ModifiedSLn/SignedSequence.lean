import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Idempotented
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.Matrix.Dual

noncomputable section

open QuantumGroup (cartanOfGram)
open QuantumGroup.DrinfeldJimbo (E F)
open scoped Matrix

namespace QuantumGroup

variable (ι : Type*)
abbrev SignedSequence : Type _ := List (ℤˣ × ι)
abbrev DividedPowerSignedSequence : Type _ := List (ℤˣ × ι × ℕ+)

variable {ι}
namespace SignedSequence
def supportSum (s : SignedSequence ι) : ι →₀ ℤ :=
  (s.map fun p => Finsupp.single p.2 (p.1 : ℤ)).sum
def neg (s : SignedSequence ι) : SignedSequence ι := s.map fun p => (-p.1, p.2)
def IsPositive (s : SignedSequence ι) : Prop := ∀ p ∈ s, p.1 = 1
def IsNegative (s : SignedSequence ι) : Prop := ∀ p ∈ s, p.1 = -1
def seq (ν : ι →₀ ℕ) : Set (SignedSequence ι) :=
  {s | s.IsPositive ∧ ((s.map Prod.snd : List ι) : Multiset ι) = Finsupp.toMultiset ν}
end SignedSequence

namespace DividedPowerSignedSequence
def weight (s : DividedPowerSignedSequence ι) : ι →₀ ℤ :=
  (s.map fun p => Finsupp.single p.2.1 ((p.1 : ℤ) * ((p.2.2 : ℕ) : ℤ))).sum
def length (s : DividedPowerSignedSequence ι) : ℕ := (s.map fun p => (p.2.2 : ℕ)).sum
def IsPositive (s : DividedPowerSignedSequence ι) : Prop := ∀ p ∈ s, p.1 = 1
def seqd (ν : ι →₀ ℕ) : Set (DividedPowerSignedSequence ι) :=
  {s | s.IsPositive ∧ s.weight = Finsupp.mapRange (↑) Nat.cast_zero ν}
def expand (s : DividedPowerSignedSequence ι) : SignedSequence ι :=
  s.flatMap fun p => List.replicate p.2.2 (p.1, p.2.1)
end DividedPowerSignedSequence

structure IsSymmetrisableGram {ι : Type*} (A : Matrix ι ι ℤ) : Prop where
  symm : ∀ i j, A i j = A j i
  diag_pos : ∀ i, 0 < A i i
  two_dvd_diag : ∀ i, 2 ∣ A i i
  diag_dvd : ∀ i j, A i i ∣ 2 * A i j

theorem IsSymmetrisableGram.toNat_mul {ι : Type*} {A : Matrix ι ι ℤ}
    (hA : IsSymmetrisableGram A) (i j : ι) :
    ((A i i / 2).toNat : ℤ) * (2 * A i j / A i i) = A i j := by
  obtain ⟨m, hm⟩ := hA.two_dvd_diag i
  obtain ⟨c, hc⟩ := hA.diag_dvd i j
  have h0 : A i i ≠ 0 := (hA.diag_pos i).ne'
  rw [hc, Int.mul_ediv_cancel_left _ h0, hm, Int.mul_ediv_cancel_left _ two_ne_zero,
    Int.toNat_of_nonneg (by have := hA.diag_pos i; omega)]
  rw [hm] at hc
  exact mul_left_cancel₀ two_ne_zero (by rw [hc]; ring)

def gramSymmetriser {ι : Type*} {A : Matrix ι ι ℤ} (hA : IsSymmetrisableGram A) :
    (cartanOfGram A)ᵀ.Symmetriser where
  toFun := fun i => (A i i / 2).toNat
  pos := fun i => by
    obtain ⟨m, hm⟩ := hA.two_dvd_diag i
    have := hA.diag_pos i
    rw [hm, Int.mul_ediv_cancel_left _ two_ne_zero]; omega
  symm := fun i j => by
    simp only [Matrix.transpose_apply, cartanOfGram, Matrix.of_apply]
    rw [hA.symm j i, hA.toNat_mul, hA.symm i j, hA.toNat_mul, hA.symm]

theorem isSymmetrisableGram_A (n : ℕ) : IsSymmetrisableGram (CartanMatrix.A n) :=
  have hd (i : Fin n) : CartanMatrix.A n i i = 2 := congrFun (CartanMatrix.A_diag _) i
  ⟨fun i j => (CartanMatrix.A_isSymm _).apply j i, fun i => by rw [hd]; norm_num,
    fun i => by rw [hd], fun i j => by rw [hd]; exact dvd_mul_right 2 _⟩

def slRootDatum (n : ℕ) : (cartanOfGram (CartanMatrix.A (n - 1)))ᵀ.RootDatum
    (Fin (n - 1) → ℤ) (Fin (n - 1) → ℤ) :=
  have hd (i : Fin (n - 1)) : CartanMatrix.A (n - 1) i i = 2 := congrFun (CartanMatrix.A_diag _) i
  have h (i j : Fin (n - 1)) :
      (cartanOfGram (CartanMatrix.A (n - 1)))ᵀ i j = CartanMatrix.A (n - 1) i j := by
    rw [Matrix.transpose_apply, cartanOfGram, Matrix.of_apply, hd,
      Int.mul_ediv_cancel_left _ two_ne_zero]
    exact (CartanMatrix.A_isSymm _).apply i j
  { isGeneralizedCartan := ⟨fun i => by rw [h, hd], fun i j hij => by
        rw [h]; exact CartanMatrix.A_apply_le_zero_of_ne _ i j hij,
      fun i j => by rw [h, h, (CartanMatrix.A_isSymm _).apply i j]⟩
    free_X := inferInstance, finite_X := inferInstance
    free_Y := inferInstance, finite_Y := inferInstance
    pairing := (dotProductEquiv ℤ (Fin (n - 1))).toLinearMap
    isPerfPair := inferInstance
    simpleRoot := fun j i => (cartanOfGram (CartanMatrix.A (n - 1)))ᵀ i j
    simpleCoroot := fun i => Pi.single i 1
    injective_simpleRoot := fun j j' hjj' => by
      by_contra hne; have h1 := congrFun hjj' j; simp only [h, hd] at h1
      linarith [CartanMatrix.A_apply_le_zero_of_ne _ j j' hne]
    injective_simpleCoroot := fun i j hij => by
      by_contra hne
      simpa only [Pi.single_eq_same, ne_eq, hne, not_false_eq_true, Pi.single_eq_of_ne,
        one_ne_zero] using congrFun hij i
    pairing_simpleCoroot_simpleRoot := fun i j => by
      simp only [LinearEquiv.coe_coe, Matrix.transpose_apply, dotProductEquiv_apply_apply,
        single_dotProduct, one_mul] }

end QuantumGroup

namespace Matrix.RootDatum

open QuantumGroup (SignedSequence DividedPowerSignedSequence
  IsSymmetrisableGram gramSymmetriser)

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [DecidableEq X]
  {A : Matrix ι ι ℤ} (D : (cartanOfGram A)ᵀ.RootDatum X (ι → ℤ)) (k : Type*) [Field k]

def weightX {C : Matrix ι ι ℤ} {Y : Type*} [AddCommGroup Y] (D : C.RootDatum X Y)
    (s : SignedSequence ι) : X :=
  (s.map fun p => (p.1 : ℤ) • D.simpleRoot p.2).sum

def SignedSequenceAlgebra (_D : (cartanOfGram A)ᵀ.RootDatum X (ι → ℤ)) (k' : Type*)
    [Field k'] : Type _ := SignedSequence ι × X →₀ RatFunc k'

namespace SignedSequenceAlgebra
instance : AddCommGroup (D.SignedSequenceAlgebra k) :=
  inferInstanceAs (AddCommGroup (SignedSequence ι × X →₀ RatFunc k))
instance : Module (RatFunc k) (D.SignedSequenceAlgebra k) :=
  inferInstanceAs (Module (RatFunc k) (SignedSequence ι × X →₀ RatFunc k))
def basis : Module.Basis (SignedSequence ι × X) (RatFunc k) (D.SignedSequenceAlgebra k) :=
  Finsupp.basisSingleOne
instance : Mul (D.SignedSequenceAlgebra k) where
  mul f g :=
    Finsupp.sum (α := SignedSequence ι × X) (M := RatFunc k)
      (N := SignedSequence ι × X →₀ RatFunc k)
      f fun a x => Finsupp.sum (α := SignedSequence ι × X) (M := RatFunc k) g fun b y =>
        if a.2 = b.2 + D.weightX b.1 then Finsupp.single (a.1 ++ b.1, b.2) (x * y) else 0
end SignedSequenceAlgebra

end Matrix.RootDatum
