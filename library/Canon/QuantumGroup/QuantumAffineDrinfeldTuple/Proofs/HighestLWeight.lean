/-
Finite-dimensional simple type 1 modules of quantum affine algebras are highest ℓ-weight.
-/
import Canon.QuantumGroup.QuantumAffineDrinfeldTuple.Statements
import Canon.Lemmas.QuantumGroup.QuantumAffine.HighestWeightVector

/-!
# Simple type 1 modules are highest ℓ-weight

* `QuantumGroup.QuantumAffine.simple_typeOne_isHighestLWeight_proved`: the theorem.
-/

universe u

namespace QuantumGroup.QuantumAffine

open scoped Classical in
/-- **Chari–Pressley's first theorem**: a finite-dimensional simple type 1 module is highest
ℓ-weight.

Route: the source gives no proof and refers to Section 12.2 of the book of Chari and Pressley.  By
the standard argument, which needs no further result, a maximal weight has a common eigenvector of
the commuting `φ^±_{i,n}` killed by all `x^+_{i,r}` (`exists_highest_weight_vector`); it generates
the module by simplicity. -/
theorem simple_typeOne_isHighestLWeight_proved {I : Type} [Fintype I] (C : CartanDatum I)
    (hfin : C.IsFiniteType) (_hind : C.IsIndecomposable) (_hd : Finset.univ.gcd C.d = 1)
    (q : ℂˣ) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (V : Type u) [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
    [IsScalarTower ℂ (QuantumAffine C q) V] [FiniteDimensional ℂ V]
    [IsSimpleModule (QuantumAffine C q) V] (h1 : IsTypeOne C q V) :
    IsHighestLWeight C q V := by
  have : Nontrivial V := IsSimpleModule.nontrivial (QuantumAffine C q) V
  obtain ⟨μ, v, hv, -, hx, hphi⟩ :=
    exists_highest_weight_vector hfin (fun n hn => hq n (Nat.pos_of_ne_zero hn)) V h1
  choose z hz using hphi
  exact ⟨h1, z, v, ⟨hv, h1.1 v, hx, hz⟩, IsSimpleModule.span_singleton_eq_top _ hv⟩

end QuantumGroup.QuantumAffine
