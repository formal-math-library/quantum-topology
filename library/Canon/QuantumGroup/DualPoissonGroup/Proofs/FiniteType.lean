/-
The standard structure of the dual group exists in every finite type.
-/
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.QuantumGroup.DualPoissonGroup.Proofs.BracketComparison
import Canon.QuantumGroup.DualPoissonGroup.Proofs.CoordinateEquiv
import Canon.QuantumGroup.DualPoissonGroup.Proofs.LCenterComul
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Existence of the standard structure

The bracket of the `l`-centre at a large prime `l` gives a standard Poisson structure on the dual
group of every Cartan datum of finite type, with any symmetrizers.

* `FurtherTheory.DualPoissonFiniteType.exists_standard`: the existence.
-/

noncomputable section

open CartanMatrix QuantumGroup

namespace FurtherTheory.DualPoissonFiniteType

universe u

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsFiniteType)

/-- A standard Poisson structure exists on the dual group of every finite type. -/
theorem exists_standard :
    ∃ (P : PoissonAlgebra ℂ (dualGroupFunctions C.cartan)) (c : _),
      IsStandardDualPoisson C hC c P := by
  obtain ⟨l, hle, hprime⟩ := Nat.exists_infinite_primes (∑ i, C.d i + 3)
  have hl : 1 < l := hprime.one_lt
  have hodd : Odd l := hprime.odd_of_ne_two (by omega)
  have hd : ∀ i, l.Coprime (C.d i) := fun i =>
    (Nat.coprime_of_lt_prime (C.d_pos i).ne'
      (lt_of_le_of_lt (Finset.single_le_sum (fun j _ => (C.d j).zero_le) (Finset.mem_univ i))
        (by omega)) hprime)
  have hroot := Complex.isPrimitiveRoot_exp l hprime.ne_zero
  obtain ⟨ζ, hζ'⟩ := hroot.isUnit hprime.ne_zero
  have hζ : IsPrimitiveRoot (ζ : ℂ) l := hζ' ▸ hroot
  obtain ⟨w, hw⟩ := C.exists_isLongestWord_iff.2 hC
  have h1 := Uq.contractRight_aug_lCenterComul hC hl hodd hd hζ hw
  have h2 := Uq.contractLeft_aug_lCenterComul hC hl hodd hd hζ hw
  have h3 := Uq.lCenterComul_bracket hC hl hodd hd hζ hw
  obtain ⟨θ, hθ0, hθD⟩ := Uq.exists_coordinateEquiv h1
    (Uq.lCenterComul_torus hC hl hodd hd hζ hw)
    (Uq.lCenterComul_negMonomial_mem hC hl hodd hd hζ hw)
    (Uq.lCenterComul_posMonomial_mem hC hl hodd hd hζ hw) h2 h3
    (fun i r hr => Uq.lCenterComul_simple_pos hC hl hodd hd hζ hw hr)
    (fun i r hr => Uq.lCenterComul_simple_neg hC hl hodd hd hζ hw hr)
    (Uq.lCenterComul_assoc hC hl hodd hd hζ hw)
  obtain ⟨Q, -, -, hQ, -⟩ :=
    Uq.exists_standardDualPoisson hC hl hodd hd hζ hw h1 h3 h2 θ hθ0 hθD
  exact ⟨Q, hQ⟩

end FurtherTheory.DualPoissonFiniteType

end
