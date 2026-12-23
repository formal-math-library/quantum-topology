import Canon.Lemmas.StatementNotions.WebsterWilliamson.ShiftUnique
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.PerversePoint

/-!
# Tests of perverse complexes of Weil sheaves

Constant sheaves on the closures of strata, and a constant sheaf at a point of a torus.
-/

namespace WebsterWilliamson.Weil.IsPerverseAlongStrata.Sanity

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k]

/-- The space of the closed braid has the dimension `n + 2` for every crossing, and `n` for the
strands where it is closed. A crossing with an upper triangular matrix lowers the dimension by
one. -/
theorem stratumDim_eq_natCast (J : Finset (Fin w.length)) :
    stratumDim k J = (w.length * (n + 2) + n - J.card : ℕ) :=
  stratumDim_eq J

variable [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]

section

variable {R : Type} [CommRing R] {K L : Plus (WeilSystem (braidStack w k) F R)}

/-- There are no maps of negative degree between perverse complexes. -/
theorem eq_zero_of_neg (hK : IsPerverseAlongStrata K) (hL : IsPerverseAlongStrata L) {a : ℤ}
    (ha : a < 0) (f : K ⟶ L⟦a⟧) : f = 0 :=
  hK.eq_zero hL ha f

/-- A complex that is not zero is perverse up to at most one shift. -/
theorem eq_of_isPerverseAlongStrata (hK : ¬ IsZero K) {a b : ℤ}
    (ha : IsPerverseAlongStrata (K⟦a⟧)) (hb : IsPerverseAlongStrata (K⟦b⟧)) : a = b :=
  eq_of_prop_shift eq_zero_of_neg hK ha hb

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E]

/-- The constant sheaf on the closure of a stratum is perverse only up to the shift by the dimension
of the stratum. -/
theorem isPerverseAlongStrata_closureComplex_iff [NeZero (ℓ : k)] {S : Finset (Fin w.length)}
    (u : (IntegerRing E)ˣ) {a : ℤ} : IsPerverseAlongStrata ((closureComplex (k := k) F
      (scalarAut (adicQuotients ℓ (IntegerRing E)) u) S)⟦a⟧) ↔
        a = w.length * (n + 2) + n - S.card := by
  have h := isPerverseAlongStrata_closureComplex (k := k) (F := F) u (stratumDim_eq S)
  rw [neg_eq_iff_eq_neg.1 (neg_eq_of_stratumDim_eq (stratumDim_eq (k := k) S)), neg_sub] at h
  refine ⟨fun ha ↦ eq_of_isPerverseAlongStrata (fun h ↦ ?_) ha h, fun ha ↦ ha ▸ h⟩
  exact not_isZero_stratumSheaf (k := k) (F := F) (S := S) u ((ofLattice _ F E).map_isZero
    (.of_full_of_faithful_of_isZero (latticeComplex _ F E).ι _ h))

/-- The space of the closure of one strand without crossings is a torus of dimension one. It is one
stratum. The constant sheaf at the point `1` is not constructible along this stratum, but it is
perverse up to the shift by the dimension of the torus. -/
theorem isPerverseAlongStrata_pointComplex_iff {a : ℤ} :
    IsPerverseAlongStrata ((pointComplex k F E)⟦a⟧) ↔ a = 1 :=
  ⟨fun ha ↦ eq_of_isPerverseAlongStrata not_isZero_pointComplex ha
    isPerverseAlongStrata_pointComplex, fun ha ↦ ha ▸ isPerverseAlongStrata_pointComplex⟩

end WebsterWilliamson.Weil.IsPerverseAlongStrata.Sanity
