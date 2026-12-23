import Canon.Lemmas.StatementNotions.WebsterWilliamson.ShiftUnique
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.PerverseMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.TorusSummands
import Canon.StatementNotions.WebsterWilliamson.PerverseSystem

/-!
# Tests of perverse complexes over Weil systems

Constant sheaves on the closures of strata, the sheaves of closed braids, and a constant sheaf at a
point of a torus.
-/

namespace WebsterWilliamson.Weil.IsPerverse.Sanity

open CategoryTheory Limits

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {K L : RationalComplex (braidStack w k) F E}

/-- There are no maps of negative degree between perverse complexes. -/
theorem eq_zero_of_neg (hK : IsPerverse K) (hL : IsPerverse L) {a : ℤ} (ha : a < 0)
    (f : K ⟶ L⟦a⟧) : f = 0 :=
  eq_zero_of_isPerverse hK hL ha f

/-- A complex that is not zero is perverse up to at most one shift. -/
theorem eq_of_isPerverse (hK : ¬ IsZero K) {a b : ℤ} (ha : IsPerverse (K⟦a⟧))
    (hb : IsPerverse (K⟦b⟧)) : a = b :=
  eq_of_prop_shift (P := IsPerverse) eq_zero_of_neg hK ha hb

/-- A direct summand of a perverse complex is perverse. -/
theorem isPerverse_of_retract (r : Retract K L) (hL : IsPerverse L) : IsPerverse K :=
  have ⟨X, hX, ⟨t⟩⟩ := hasLattice_iff.1 hL
  hasLattice_iff.2 ⟨X, hX, ⟨r.trans t⟩⟩

/-- The constant sheaf on the closure of a stratum is perverse only up to the shift by the dimension
of the stratum. -/
theorem isPerverse_stratumSheaf_iff {S : Finset (Fin w.length)} (u : (IntegerRing E)ˣ) {a : ℤ} :
    IsPerverse ((stratumSheaf k F S u)⟦a⟧) ↔ a = w.length * (n + 2) + n - S.card := by
  have h := isPerverse_stratumSheaf (F := F) u (stratumDim_eq (k := k) S)
  rw [neg_eq_iff_eq_neg.1 (neg_eq_of_stratumDim_eq (stratumDim_eq (k := k) S)), neg_sub] at h
  exact ⟨fun ha ↦ eq_of_isPerverse (not_isZero_stratumSheaf u) ha h, fun ha ↦ ha ▸ h⟩

/-- The sheaf of a closed braid is perverse up to a shift. For one crossing, it is the direct image
`j_* E` or the extension by zero `j_! E` for the inclusion `j` of the open cell, up to a twist. -/
theorem exists_isPerverse_braidSheaf (r : SquareRoot E k) :
    ∃ d : ℤ, IsPerverse ((braidSheaf w F r)⟦d⟧) :=
  ⟨_, isPerverse_shift_braidSheaf w F r⟩

/-- The space of the closure of one strand without crossings is a torus of dimension one. It is one
stratum. So the constant sheaf at the point `1` is not perverse in any degree. -/
theorem not_isPerverse_pointSheaf (a : ℤ) : ¬ IsPerverse (pointSheaf k F E a) := fun h ↦
  have ⟨L, hL, r⟩ := hasLattice_iff.1 h
  not_hasLattice_pointSheaf a (hasLattice_iff.2 ⟨L, hL.1, r⟩)

end WebsterWilliamson.Weil.IsPerverse.Sanity
