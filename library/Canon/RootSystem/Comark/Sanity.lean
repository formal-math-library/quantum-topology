/-
Tests of the comarks and of the dual Coxeter number as one more than their sum.
-/
import Canon.RootSystem.Comark
import Canon.Lemmas.RootSystem.Comark

/-!
# Tests of `Canon.RootSystem.Comark`

Weights are given by their coordinates `x i = ⟨x, α_i^∨⟩`, and `⟨x, β^∨⟩` is
`CartanDatum.corootPairing β x`.

* The comarks are the coefficients of the simple coroots in the coroot of the highest root:
  `⟨x, θ^∨⟩ = ∑ i, a_i^∨ ⟨x, α_i^∨⟩` for every weight `x`, and they are the only integers with
  this property.  In terms of the highest root `θ = ∑ i, θ_i α_i` they are given by
  `a_i^∨ (θ, θ) = θ_i (α_i, α_i)`.  For a datum with a greatest root they are positive; for a
  datum without one they are `0`, and the number is `1`.
* The number `1 + ∑ i, a_i^∨` is positive, and it is the dual Coxeter number
  `CartanDatum.dualCoxeterNumber`, defined as `⟨ρ, θ^∨⟩ + 1`, for every Cartan datum.
* Values.  In type `A_n`, the type of `SU(n + 1)`, all comarks are `1` and the number is
  `n + 1`, for every `n`; so it is `2` for `SU(2)` and `3` for `SU(3)`.  In type `B₂` the highest
  root is `2 α₁ + α₂`, the comarks are `1, 1` and the number is `3`, while the Coxeter number is
  `4`; in type `G₂` the highest root is `3 α₁ + 2 α₂`, the comarks are `1, 2` and the number is
  `4`, while the Coxeter number is `6`.
-/

namespace QuantumGroup

namespace CartanDatum

namespace ComarkSanity

section General

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The pairing of a weight with a simple coroot is its coordinate: `⟨x, α_i^∨⟩ = x i`. -/
theorem corootPairing_simple (i : I) (x : I → ℤ) : C.corootPairing (Pi.single i 1) x = x i :=
  C.corootPairing_single_left i x

/-- **The expansion of the coroot of the highest root.**  The comarks are the coefficients of
the simple coroots in `θ^∨`: for every weight `x`,
`⟨x, θ^∨⟩ = ∑ i, a_i^∨ ⟨x, α_i^∨⟩`. -/
theorem corootPairing_highestRoot_eq_sum_comark (x : I → ℤ) :
    C.corootPairing C.highestRoot x =
      ∑ i, (C.comark i : ℤ) * C.corootPairing (Pi.single i 1) x := by
  rw [CartanDatum.corootPairing_highestRoot_eq_sum_comark]
  exact Finset.sum_congr rfl fun i _ => by rw [C.corootPairing_single_left]

/-- The comarks are the only coefficients in an expansion of `θ^∨` in the simple coroots. -/
theorem eq_comark_of_forall_corootPairing {c : I → ℤ}
    (h : ∀ x : I → ℤ, C.corootPairing C.highestRoot x =
      ∑ i, c i * C.corootPairing (Pi.single i 1) x) (i : I) : c i = C.comark i := by
  refine C.eq_comark_of_forall_corootPairing (fun x => ?_) i
  rw [h x]
  exact Finset.sum_congr rfl fun i _ => by rw [C.corootPairing_single_left]

/-- The comarks in terms of the coefficients of the highest root `θ = ∑ i, θ_i α_i` on the
simple roots: `a_i^∨ (θ, θ) = θ_i (α_i, α_i)`, where `(α_i, α_i) = 2 d i`. -/
theorem comark_mul_rootNorm (i : I) :
    (C.comark i : ℤ) * C.rootNorm C.highestRoot = C.highestRoot i * (2 * C.d i) :=
  CartanDatum.comark_mul_rootNorm C i

/-- For a datum with a greatest root, every comark is positive. -/
theorem comark_pos (h : ∃ θ, IsGreatest C.roots θ) (i : I) : 0 < C.comark i :=
  CartanDatum.comark_pos C h i

/-- The number `1 + ∑ i, a_i^∨` is positive. -/
theorem dualCoxeterNumberOfComarks_pos : 0 < C.dualCoxeterNumberOfComarks :=
  CartanDatum.dualCoxeterNumberOfComarks_pos C

/-- **The dual Coxeter number.**  The number `1 + ∑ i, a_i^∨` is the dual Coxeter number
`⟨ρ, θ^∨⟩ + 1`, for every Cartan datum. -/
theorem dualCoxeterNumberOfComarks_eq_dualCoxeterNumber :
    C.dualCoxeterNumberOfComarks = C.dualCoxeterNumber :=
  CartanDatum.dualCoxeterNumberOfComarks_eq_dualCoxeterNumber C

/-- For a datum without a greatest root the comarks are `0` and the number is `1`. -/
theorem comark_of_not_exists_isGreatest (h : ¬ ∃ θ, IsGreatest C.roots θ) :
    (∀ i, C.comark i = 0) ∧ C.dualCoxeterNumberOfComarks = 1 :=
  ⟨C.comark_eq_zero_of_not_exists h, C.dualCoxeterNumberOfComarks_eq_one_of_not_exists h⟩

end General

section Examples

/-- In type `A_n` the highest root is the sum of the simple roots and all comarks are `1`. -/
theorem comark_typeA (n : ℕ) (i : Fin n) :
    (typeA n).highestRoot i = 1 ∧ (typeA n).comark i = 1 :=
  ⟨congrFun (typeA_highestRoot n) i, typeA_comark n i⟩

/-- The dual Coxeter number of type `A_n`, the type of `SU(n + 1)`, is `n + 1`. -/
theorem dualCoxeterNumberOfComarks_typeA (n : ℕ) :
    (typeA n).dualCoxeterNumberOfComarks = n + 1 :=
  typeA_dualCoxeterNumberOfComarks n

/-- The dual Coxeter number of `SU(2)`, of type `A₁`, is `2`. -/
theorem dualCoxeterNumberOfComarks_typeA_one : (typeA 1).dualCoxeterNumberOfComarks = 2 :=
  typeA_dualCoxeterNumberOfComarks 1

/-- The dual Coxeter number of `SU(3)`, of type `A₂`, is `3`. -/
theorem dualCoxeterNumberOfComarks_typeA_two : (typeA 2).dualCoxeterNumberOfComarks = 3 :=
  typeA_dualCoxeterNumberOfComarks 2

/-- In type `B₂` the highest root is `2 α₁ + α₂`, with `α₁` short, and the comarks are `1`
and `1`. -/
theorem comark_typeB2 :
    typeB2.highestRoot = ![2, 1] ∧ typeB2.comark 0 = 1 ∧ typeB2.comark 1 = 1 :=
  ⟨typeB2_highestRoot, typeB2_comark⟩

/-- The dual Coxeter number of type `B₂` is `3`; the Coxeter number is `4`. -/
theorem dualCoxeterNumberOfComarks_typeB2 :
    typeB2.dualCoxeterNumberOfComarks = 3 ∧ typeB2.coxeterNumber = 4 :=
  ⟨typeB2_dualCoxeterNumberOfComarks, typeB2_coxeterNumber⟩

/-- In type `G₂` the highest root is `3 α₁ + 2 α₂`, with `α₁` short, and the comarks are `1`
and `2`. -/
theorem comark_typeG2 :
    typeG2.highestRoot = ![3, 2] ∧ typeG2.comark 0 = 1 ∧ typeG2.comark 1 = 2 :=
  ⟨typeG2_highestRoot, typeG2_comark⟩

/-- The dual Coxeter number of type `G₂` is `4`; the Coxeter number is `6`. -/
theorem dualCoxeterNumberOfComarks_typeG2 :
    typeG2.dualCoxeterNumberOfComarks = 4 ∧ typeG2.coxeterNumber = 6 :=
  ⟨typeG2_dualCoxeterNumberOfComarks, typeG2_coxeterNumber⟩

end Examples

end ComarkSanity

end CartanDatum

end QuantumGroup
