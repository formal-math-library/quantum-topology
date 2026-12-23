/-
Kashina's exponent conjecture in the dimension of the square of a prime.
-/
import Canon.Lemmas.Hopf.SplitTraceForm
import Canon.RingTheory.HopfAlgebra.Kaplansky.Proofs.PrimePowerDimension
import Canon.RingTheory.HopfAlgebra.SweedlerPower.Proofs.SpecialCases

/-!
# Kashina's exponent conjecture in dimension `p ^ 2`

* `FurtherProofs.Kashina.finrank_eq_one_of_finrank_eq_sq`: a simple module of a semisimple Hopf
  algebra of dimension `p ^ 2` is one-dimensional, since its dimension is a power of `p` whose
  square is less than `p ^ 2`.
* `FurtherProofs.Kashina.mul_comm_of_finrank_eq_sq`: such a Hopf algebra is commutative.
* `FurtherProofs.Kashina.exponent_dvd_finrank_of_finrank_eq_sq`: its exponent divides `p ^ 2`.

That these algebras are commutative is due to Masuoka, *The pⁿ theorem for semisimple Hopf
algebras* (1996).
-/

open Coalgebra Module

namespace FurtherProofs.Kashina

universe u v

section Commutative

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type v} [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]

/-- The simple modules of a semisimple Hopf algebra of dimension `p ^ 2` are one-dimensional. -/
theorem finrank_eq_one_of_finrank_eq_sq {p : ℕ} (hp : p.Prime) (hH : finrank k H = p ^ 2)
    (V : Type v) [AddCommGroup V] [Module k V] [Module H V] [IsScalarTower k H V]
    [hV : IsSimpleModule H V] : finrank k V = 1 := by
  classical
  obtain ⟨N, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k H
  obtain ⟨i, hi⟩ := SplitAlgebra.exists_finrank_eq e V
  let : Module H k := Module.compHom k (Bialgebra.counitAlgHom k H).toRingHom
  have : IsScalarTower k H k := ⟨fun a x b => by
    change counit (R := k) (a • x) * b = a * (counit (R := k) x * b)
    rw [map_smul, smul_eq_mul, mul_assoc]⟩
  have : IsSimpleModule H k := by
    refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨inferInstance, fun x hx y => ?_⟩
    refine ⟨algebraMap k H (y / x), ?_⟩
    change counit (R := k) (algebraMap k H (y / x)) * x = y
    rw [Bialgebra.counit_algebraMap, div_mul_cancel₀ y hx]
  obtain ⟨j, hj⟩ := SplitAlgebra.exists_finrank_eq e k
  rw [finrank_self] at hj
  by_contra h1
  have hij : i ≠ j := fun h => h1 (by rw [hi, h, ← hj])
  have hsum : ∑ l, d l ^ 2 = p ^ 2 := by
    rw [← hH, e.toLinearEquiv.finrank_eq, finrank_pi_fintype]
    exact Finset.sum_congr rfl fun l _ => by
      rw [finrank_matrix, Fintype.card_fin, finrank_self, mul_one, sq]
  have hle : d i ^ 2 + d j ^ 2 ≤ p ^ 2 := by
    rw [← hsum, ← Finset.sum_pair (f := fun l => d l ^ 2) hij]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hdvd := ConjectureProofs.Kaplansky.isOfFrobeniusType_of_finrank_eq_prime_pow hp 2 H hH V hV
  rw [hH] at hdvd
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  rcases m with - | m
  · exact h1 (hm.trans (pow_zero p))
  have hpd : p ≤ d i := by
    rw [← hi, hm]
    exact Nat.le_self_pow m.succ_ne_zero p
  have := Nat.pow_le_pow_left hpd 2
  rw [← hj] at hle
  lia

/-- A semisimple Hopf algebra of dimension `p ^ 2` is commutative. -/
theorem mul_comm_of_finrank_eq_sq {p : ℕ} (hp : p.Prime) (hH : finrank k H = p ^ 2) (x y : H) :
    x * y = y * x := by
  have key : ∀ z : H, (x * y) • z = (y * x) • z := by
    intro z
    have hz : z ∈ sSup {S : Submodule H H | IsSimpleModule H S} := by
      rw [IsSemisimpleModule.sSup_simples_eq_top]
      trivial
    rw [sSup_eq_iSup'] at hz
    refine Submodule.iSup_induction _ (motive := fun z => (x * y) • z = (y * x) • z) hz ?_
      (by rw [smul_zero, smul_zero]) fun a b ha hb => by rw [smul_add, ha, hb, smul_add]
    rintro ⟨S, hS⟩ s hs
    have : IsSimpleModule H S := hS
    have h1 := finrank_eq_one_of_finrank_eq_sq hp hH S
    by_cases hs0 : s = 0
    · rw [hs0, smul_zero, smul_zero]
    have hs0' : (⟨s, hs⟩ : S) ≠ 0 := fun h => hs0 (congrArg Subtype.val h)
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ hs0').1 h1 (x • ⟨s, hs⟩)
    obtain ⟨b, hb⟩ := (finrank_eq_one_iff_of_nonzero' _ hs0').1 h1 (y • ⟨s, hs⟩)
    have ha' : x • s = a • s := (congrArg Subtype.val ha).symm
    have hb' : y • s = b • s := (congrArg Subtype.val hb).symm
    rw [mul_smul, mul_smul, ha', hb', smul_comm x b s, smul_comm y a s, ha', hb', smul_comm]
  simpa using key 1

end Commutative

/-- Kashina's conjecture in dimension `p ^ 2`. -/
theorem exponent_dvd_finrank_of_finrank_eq_sq
    {H : Type*} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
    {p : ℕ} (hp : p.Prime) (hH : finrank ℂ H = p ^ 2) :
    (∃ n : ℕ, 1 ≤ n ∧ ∀ x : H, Hopf.sweedlerPower ℂ H n x = counit (R := ℂ) x • (1 : H)) ∧
      Hopf.exponent ℂ H ∣ finrank ℂ H := by
  let : CommRing H := { ‹Ring H› with mul_comm := mul_comm_of_finrank_eq_sq hp hH }
  exact ConjectureProofs.Kashina.exponent_dvd_finrank_of_commRing

end FurtherProofs.Kashina
