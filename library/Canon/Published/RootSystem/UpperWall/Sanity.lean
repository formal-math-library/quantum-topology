/-
Tests of the root and the level of the upper wall of the Weyl alcove.
-/
import Canon.Published.RootSystem.UpperWall
import Canon.RootSystem.Highest.Sanity
import Canon.RootSystem.Alcove
import Canon.Lemmas.FurtherProofs.LevelVacua.SmallWeights
import Canon.Lemmas.RootSystem.MarkTwoThree

/-!
# Tests of `Canon.Published.RootSystem.UpperWall`

* The dominant weights strictly below the upper wall are the weights of the Weyl alcove
  `CartanDatum.alcove`.  With the invariant form in the place of the coroot pairing, the upper wall
  has the equation `(x + ρ, θ₀) = ℓ` in both cases.
* It is the only upper wall: a dominant weight is strictly below it exactly when it is strictly
  below the first wall of every positive root.
* The root of the upper wall is a root, and its weight is dominant.
* The values in the types `A₁`, `A₂`, `B₂` and `G₂`; in the last two types both cases occur.  For
  the datum of type `A₁ × A₁`, which is not indecomposable, the root is `0`.
-/

namespace Published.RootSystem

open QuantumGroup QuantumGroup.CartanDatum

section General

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The weights of the Weyl alcove are the dominant weights strictly below the upper wall. -/
theorem mem_alcove_iff_corootPairing_upperWallRoot_lt (h1 : C.IsFiniteType)
    (h2 : C.IsIndecomposable) (ℓ : ℕ) (x : I → ℤ) :
    x ∈ C.alcove ℓ ↔
      C.IsDominant x ∧ C.corootPairing (upperWallRoot C ℓ) (x + C.rho) < upperWallLevel C ℓ := by
  by_cases h : C.lacingNumber ∣ ℓ
  · rw [alcove, upperWallRoot, upperWallLevel, if_pos h, if_pos h, if_pos h]
    exact ⟨fun hx => hx.2.2, fun hx => ⟨h1, h2, hx⟩⟩
  · rw [alcove, upperWallRoot, upperWallLevel, if_neg h, if_neg h, if_neg h]
    exact ⟨fun hx => hx.2.2, fun hx => ⟨h1, h2, hx⟩⟩

variable [DecidableEq I]

/-- The root of the upper wall is a root with dominant weight. -/
theorem upperWallRoot_mem_roots (h1 : C.IsFiniteType) (h2 : C.IsIndecomposable) (ℓ : ℕ) :
    upperWallRoot C ℓ ∈ C.roots ∧ C.IsDominant (C.toWeight (upperWallRoot C ℓ)) := by
  rw [upperWallRoot]
  split_ifs
  · exact ⟨(h1.isGreatest_highestRoot h2).1, fun i =>
      IsFiniteType.toWeight_highestRoot_nonneg C h1 h2 i⟩
  · exact ⟨(h1.isGreatest_highestShortRoot h2).1.1, fun i =>
      IsFiniteType.toWeight_highestShortRoot_nonneg C h1 h2 i⟩

/-- The square length of the root `θ₀` of the upper wall, the invariant form with `θ₀` and the
number `ℓ` are the same positive multiple of `2`, of the pairing with the coroot of `θ₀` and of
the level. -/
theorem exists_form_upperWallRoot_eq (hC : C.IsSimple) (ℓ : ℕ) :
    ∃ k : ℕ, 0 < k ∧ C.rootNorm (upperWallRoot C ℓ) = 2 * k ∧ ℓ = k * upperWallLevel C ℓ ∧
      ∀ y, C.form (upperWallRoot C ℓ) y = k * C.corootPairing (upperWallRoot C ℓ) y := by
  have hmem := (upperWallRoot_mem_roots hC.1 hC.2.1 ℓ).1
  have key (k : ℕ) (hk : C.rootNorm (upperWallRoot C ℓ) = 2 * k) (y : I → ℤ) :
      C.form (upperWallRoot C ℓ) y = k * C.corootPairing (upperWallRoot C ℓ) y := by
    have h := C.corootPairing_mul_rootNorm hmem y
    rw [hk] at h
    linarith
  by_cases h : C.lacingNumber ∣ ℓ
  · have hn : C.rootNorm (upperWallRoot C ℓ) = 2 * C.lacingNumber := by
      rw [upperWallRoot, if_pos h, hC.rootNorm_highestRoot]
    refine ⟨C.lacingNumber, hC.2.1.lacingNumber_pos, hn, ?_, key _ hn⟩
    rw [upperWallLevel, if_pos h, Nat.mul_div_cancel' h]
  · have hn : C.rootNorm (upperWallRoot C ℓ) = 2 * (1 : ℕ) := by
      rw [upperWallRoot, if_neg h, hC.rootNorm_highestShortRoot]
      norm_num
    refine ⟨1, one_pos, hn, ?_, key _ hn⟩
    rw [upperWallLevel, if_neg h, one_mul]

/-- **The equation of the upper wall with the invariant form.**  For the datum of a simple Lie
algebra, whose short roots have square length `2`, the upper wall `⟨x + ρ, θ₀^∨⟩ = m` of level
`m` has the equation `(x + ρ, θ₀) = ℓ`. -/
theorem corootPairing_upperWallRoot_eq_iff (hC : C.IsSimple) (ℓ : ℕ) (x : I → ℤ) :
    C.corootPairing (upperWallRoot C ℓ) (x + C.rho) = upperWallLevel C ℓ ↔
      C.form (upperWallRoot C ℓ) (x + C.rho) = ℓ := by
  obtain ⟨k, hk, -, hℓ, h⟩ := exists_form_upperWallRoot_eq hC ℓ
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  have hℓ' : (ℓ : ℤ) = k * upperWallLevel C ℓ := by exact_mod_cast hℓ
  rw [h, hℓ', mul_right_inj' hk']

/-- **The weights of the Weyl alcove with the invariant form.**  For the datum of a simple Lie
algebra they are the dominant weights `x` with `(x + ρ, θ₀) < ℓ`. -/
theorem mem_alcove_iff_form_upperWallRoot_lt (hC : C.IsSimple) (ℓ : ℕ) (x : I → ℤ) :
    x ∈ C.alcove ℓ ↔ C.IsDominant x ∧ C.form (upperWallRoot C ℓ) (x + C.rho) < ℓ := by
  obtain ⟨k, hk, -, hℓ, h⟩ := exists_form_upperWallRoot_eq hC ℓ
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hℓ' : (ℓ : ℤ) = k * upperWallLevel C ℓ := by exact_mod_cast hℓ
  have hlt : (k : ℤ) * C.corootPairing (upperWallRoot C ℓ) (x + C.rho) < ℓ ↔
      C.corootPairing (upperWallRoot C ℓ) (x + C.rho) < upperWallLevel C ℓ := by
    conv_lhs => rw [hℓ']
    exact mul_lt_mul_iff_right₀ hk'
  rw [mem_alcove_iff_corootPairing_upperWallRoot_lt hC.1 hC.2.1, h, hlt]

/-- **The upper wall is the only one.**  The walls of a positive root `β` at `ℓ` are the
hyperplanes on which `(x + ρ, β)` is a multiple of `ℓ` if the lacing number divides `ℓ`, and those
on which `⟨x + ρ, β^∨⟩` is a multiple of `ℓ` otherwise.  A dominant weight is strictly below the
upper wall of the alcove exactly when it is strictly below the first wall of every positive
root. -/
theorem corootPairing_upperWallRoot_lt_iff_forall (hC : C.IsSimple) (ℓ : ℕ) {x : I → ℤ}
    (hx : C.IsDominant x) :
    C.corootPairing (upperWallRoot C ℓ) (x + C.rho) < upperWallLevel C ℓ ↔
      ∀ β ∈ C.positiveRoots,
        (C.lacingNumber ∣ ℓ → C.form β (x + C.rho) < ℓ) ∧
          (¬ C.lacingNumber ∣ ℓ → C.corootPairing β (x + C.rho) < ℓ) := by
  have hy : C.IsDominant (x + C.rho) := fun i => add_nonneg (hx i) zero_le_one
  have hpos : upperWallRoot C ℓ ∈ C.positiveRoots := by
    refine ⟨(upperWallRoot_mem_roots hC.1 hC.2.1 ℓ).1, ?_⟩
    rw [upperWallRoot]
    split_ifs
    · exact C.highestRoot_nonneg
    · exact fun i => (hC.1.highestShortRoot_pos C hC.2.1 i).le
  have hform := mem_alcove_iff_form_upperWallRoot_lt hC ℓ x
  rw [mem_alcove_iff_corootPairing_upperWallRoot_lt hC.1 hC.2.1, and_congr_right_iff] at hform
  by_cases h : C.lacingNumber ∣ ℓ
  · simp only [h, true_implies, not_true, false_implies, and_true]
    rw [hform hx]
    refine ⟨fun hlt β hβ => lt_of_le_of_lt ?_ hlt, fun hall => hall _ hpos⟩
    rw [upperWallRoot, if_pos h]
    exact C.form_le_form_of_le ((hC.1.isGreatest_highestRoot hC.2.1).2 hβ.1) hy
  · have hl : upperWallLevel C ℓ = ℓ := by rw [upperWallLevel, if_neg h]
    simp only [h, false_implies, not_false_eq_true, true_implies, true_and, hl]
    refine ⟨fun hlt β hβ => lt_of_le_of_lt ?_ hlt, fun hall => hall _ hpos⟩
    rw [upperWallRoot, if_neg h]
    exact hC.corootPairing_le_highestShortRoot hy hβ.1

end General

section Values

/-- Type `A₁`: the upper wall at `ℓ` belongs to the positive root and has the level `ℓ`. -/
theorem upperWall_typeA1 (ℓ : ℕ) :
    upperWallRoot (typeA 1) ℓ = ![1] ∧ upperWallLevel (typeA 1) ℓ = ℓ := by
  rw [upperWallRoot, upperWallLevel, lacingNumber_typeA1, if_pos (one_dvd ℓ), if_pos (one_dvd ℓ)]
  exact ⟨highestRoot_typeA1, Nat.div_one ℓ⟩

/-- Type `A₂`: the upper wall at `ℓ` belongs to the sum of the simple roots and has the level
`ℓ`. -/
theorem upperWall_typeA2 (ℓ : ℕ) :
    upperWallRoot (typeA 2) ℓ = ![1, 1] ∧ upperWallLevel (typeA 2) ℓ = ℓ := by
  rw [upperWallRoot, upperWallLevel, lacingNumber_typeA2, if_pos (one_dvd ℓ), if_pos (one_dvd ℓ)]
  exact ⟨highestRoot_typeA2, Nat.div_one ℓ⟩

/-- Type `B₂`, `ℓ` even: the upper wall belongs to the long root `2 α₀ + α₁` and has the level
`ℓ / 2`. -/
theorem upperWall_typeB2_even (n : ℕ) :
    upperWallRoot typeB2 (2 * n) = ![2, 1] ∧ upperWallLevel typeB2 (2 * n) = n := by
  have h : typeB2.lacingNumber ∣ 2 * n := by
    rw [lacingNumber_typeB2]
    exact dvd_mul_right 2 n
  rw [upperWallRoot, upperWallLevel, if_pos h, if_pos h, lacingNumber_typeB2]
  exact ⟨highestRoot_typeB2, Nat.mul_div_cancel_left n two_pos⟩

/-- Type `B₂`, `ℓ` odd: the upper wall belongs to the short root `α₀ + α₁` and has the level
`ℓ`. -/
theorem upperWall_typeB2_odd (n : ℕ) :
    upperWallRoot typeB2 (2 * n + 1) = ![1, 1] ∧
      upperWallLevel typeB2 (2 * n + 1) = 2 * n + 1 := by
  have h : ¬ typeB2.lacingNumber ∣ 2 * n + 1 := by
    rw [lacingNumber_typeB2]
    omega
  rw [upperWallRoot, upperWallLevel, if_neg h, if_neg h]
  exact ⟨highestShortRoot_typeB2, rfl⟩

/-- Type `G₂`: the upper wall belongs to the long root `3 α₀ + 2 α₁`, at the level `4`, for
`ℓ = 12`, and to the short root `2 α₀ + α₁`, at the level `8`, for `ℓ = 8`. -/
theorem upperWall_typeG2 :
    upperWallRoot typeG2 12 = ![3, 2] ∧ upperWallLevel typeG2 12 = 4 ∧
      upperWallRoot typeG2 8 = ![2, 1] ∧ upperWallLevel typeG2 8 = 8 := by
  have h1 : typeG2.lacingNumber ∣ 12 := lacingNumber_typeG2 ▸ ⟨4, rfl⟩
  have h2 : ¬ typeG2.lacingNumber ∣ 8 := by
    rw [lacingNumber_typeG2]
    omega
  rw [upperWallRoot, upperWallLevel, upperWallRoot, upperWallLevel, if_pos h1, if_pos h1, if_neg h2,
    if_neg h2, lacingNumber_typeG2]
  exact ⟨highestRoot_typeG2, rfl, highestShortRoot_typeG2, rfl⟩

/-- For the datum of type `A₁ × A₁`, which has neither a highest root nor a highest short root,
the root of the upper wall is `0`. -/
theorem upperWallRoot_typeA1A1 (ℓ : ℕ) : upperWallRoot Witness.typeA1A1 ℓ = 0 := by
  rw [upperWallRoot, highestRoot_typeA1A1, highestShortRoot_typeA1A1, ite_self]

end Values

end Published.RootSystem
