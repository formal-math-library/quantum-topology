import Canon.Lemmas.Links2.Seifert.FlatLabels
import Canon.Lemmas.Links2.Seifert.PoincareSphere
import Canon.Lemmas.Links2.Seifert.QuaternionRep
import Canon.Published2.Seifert.FlatConnections

/-!
# Tests of the flat connections of the Brieskorn homology spheres

The labels classify the irreducible representations of the fundamental group in `SU(2)`: every such
representation has exactly one label, every label occurs, and representations with the same label
are conjugate. The spheres `Σ(2, 3, 5)`, `Σ(2, 3, 7)` and `Σ(3, 4, 5)` have two, two and four
irreducible flat connections, and the invariants have the values of the source.
-/

namespace Published2.Seifert.FlatConnectionsSanity

open Matrix Real

section Representations

variable {G : Type*} [Group G] {p : Fin 3 → ℕ} {q : Fin 3 → ℤ} {x : Fin 3 → G} {h : G}
  {α β : G →* specialUnitaryGroup (Fin 2) ℂ} {c : Fin 2 × (Fin 3 → ℕ)}

/-- Every irreducible representation of the fundamental group has exactly one label. -/
theorem existsUnique_hasLabel (hG : IsPresentation 0 (fun k ↦ (p k, q k)) x ![] ![] h)
    (hp : ∀ k, p k ≠ 0)
    (hα : ∀ v : Fin 2 → ℂ, (∀ g, ∃ a : ℂ, (α g).1.mulVec v = a • v) → v = 0) :
    ∃! c, HasLabel p q x h α c :=
  Seifert.existsUnique_hasLabel hG hp hα

/-- Every label is the label of a representation. -/
theorem exists_hasLabel (hG : IsPresentation 0 (fun k ↦ (p k, q k)) x ![] ![] h)
    (hc : c ∈ flatLabels p q) : ∃ α, HasLabel p q x h α c :=
  Seifert.exists_hasLabel hG hc

/-- Representations with the same label are conjugate. -/
theorem exists_conj_eq (hα : HasLabel p q x h α c) (hβ : HasLabel p q x h β c) :
    ∃ g, ∀ a, β a = g * α a * g⁻¹ :=
  hα.exists_conj_eq hβ

/-- The trivial representation is not irreducible and has no label. -/
theorem not_hasLabel_one : ¬HasLabel p q x h 1 c := fun H ↦ by
  have := congrFun (H.irreducible ![1, 0] fun _ ↦ ⟨1, by simp⟩) 0
  simp at this

/-- The fundamental group of the Poincaré sphere has two irreducible representations in `SU(2)`, up
to conjugation, and their labels are `(1, (1, 1, 2))` and `(1, (1, 1, 4))`. -/
theorem poincare : ∃ (G : Type) (_ : Group G) (x : Fin 3 → G) (h : G)
    (α β : G →* specialUnitaryGroup (Fin 2) ℂ),
      HasLabel ![2, 3, 5] ![1, -2, 1] x h α (1, ![1, 1, 2]) ∧
        HasLabel ![2, 3, 5] ![1, -2, 1] x h β (1, ![1, 1, 4]) ∧
          ∀ γ : G →* specialUnitaryGroup (Fin 2) ℂ,
            (∀ v : Fin 2 → ℂ, (∀ g, ∃ a : ℂ, (γ g).1.mulVec v = a • v) → v = 0) →
              ∃ g, (∀ a, γ a = g * α a * g⁻¹) ∨ ∀ a, γ a = g * β a * g⁻¹ := by
  obtain ⟨G, _, x, h, hG⟩ := exists_isPresentation 0 fun k ↦ (![2, 3, 5] k, ![1, -2, 1] k)
  have hl : flatLabels ![2, 3, 5] ![1, -2, 1] = {(1, ![1, 1, 2]), (1, ![1, 1, 4])} := by
    decide +kernel
  obtain ⟨α, hα⟩ := exists_hasLabel hG (c := (1, ![1, 1, 2])) (by simp [hl])
  obtain ⟨β, hβ⟩ := exists_hasLabel hG (c := (1, ![1, 1, 4])) (by simp [hl])
  refine ⟨G, _, x, h, α, β, hα, hβ, fun γ hγ ↦ ?_⟩
  obtain ⟨c, hc, -⟩ := existsUnique_hasLabel hG (by simp [Fin.forall_fin_succ]) hγ
  have hcl := hc.mem_flatLabels
  rw [hl, Finset.mem_insert, Finset.mem_singleton] at hcl
  obtain rfl | rfl := hcl
  · obtain ⟨g, hg⟩ := exists_conj_eq hα hc
    exact ⟨g, .inl hg⟩
  · obtain ⟨g, hg⟩ := exists_conj_eq hβ hc
    exact ⟨g, .inr hg⟩

end Representations

/-- For three fibres of order two the group has one irreducible representation: the quaternions
`i`, `j`, `-i j` and `-1`, of trace zero. -/
theorem flatLabels_quaternion : flatLabels ![2, 2, 2] ![1, 1, 1] = {(1, ![1, 1, 1])} := by
  decide +kernel

/-- The numbers of irreducible flat connections are minus twice the Casson invariants. -/
theorem card_flatLabels : (flatLabels ![2, 3, 5] ![1, -2, 1]).card = 2 ∧
    (flatLabels ![2, 3, 7] ![1, -1, -1]).card = 2 ∧
    (flatLabels ![3, 4, 5] ![-1, -1, 3]).card = 4 := by
  decide +kernel

/-- The labels of the Poincaré sphere. -/
theorem flatLabels_poincare :
    flatLabels ![2, 3, 5] ![1, -2, 1] = {(1, ![1, 1, 2]), (1, ![1, 1, 4])} := by
  decide +kernel

/-- The Chern–Simons invariants of the Poincaré sphere are `-1 / 120` and `-49 / 120` modulo `1`. -/
theorem chernSimonsInvariant_poincare :
    chernSimonsInvariant ![2, 3, 5] ![1, 1, 1] = -1 / 120 - 31 ∧
    chernSimonsInvariant ![2, 3, 5] ![1, 1, 2] = -49 / 120 - 37 := by
  constructor <;> norm_num [chernSimonsInvariant, Fin.prod_univ_succ, Fin.sum_univ_succ]

/-- The Chern–Simons invariants of `Σ(2, 3, 7)` are `-25 / 168` and `47 / 168` modulo `1`. -/
theorem chernSimonsInvariant_two_three_seven :
    chernSimonsInvariant ![2, 3, 7] ![1, 1, 2] = -25 / 168 - 47 ∧
    chernSimonsInvariant ![2, 3, 7] ![1, 1, 3] = 47 / 168 - 54 := by
  constructor <;> norm_num [chernSimonsInvariant, Fin.prod_univ_succ, Fin.sum_univ_succ]

/-- The Chern–Simons invariant modulo `1` does not change if two of the `ℓ k` are replaced by
`p k - ℓ k`. -/
theorem chernSimonsInvariant_symm {p q r : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) {a b c : ℕ}
    (hb : b ≤ q) (hc : c ≤ r) : ∃ n : ℤ, chernSimonsInvariant ![p, q, r] ![a, q - b, r - c] =
      chernSimonsInvariant ![p, q, r] ![a, b, c] + n := by
  refine ⟨-((q * r - b * r - c * q) * (2 * p + a)), ?_⟩
  simp [chernSimonsInvariant, Fin.prod_univ_succ, Fin.sum_univ_succ, hb, hc]
  field_simp
  ring

/-- The root of the torsion of the first flat connection of the Poincaré sphere. -/
theorem sqrtTorsion_poincare :
    sqrtTorsion ![2, 3, 5] ![1, 1, 1] = 4 / √10 * sin (π / 5) := by
  have hP : ∏ i, ((![2, 3, 5] : Fin 3 → ℕ) i : ℝ) = 30 := by norm_num [Fin.prod_univ_succ]
  have h30 : √30 = √3 * √10 := by rw [← sqrt_mul zero_le_three]; norm_num
  have := prod_abs_sin_poincare
  rw [sqrtTorsion, hP, Fin.prod_univ_three, h30]
  simp only [Matrix.cons_val, Nat.cast_ofNat, Nat.cast_one, mul_one, this]
  field_simp
  ring

/-- The root of the torsion of the second flat connection of the Poincaré sphere. -/
theorem sqrtTorsion_poincare_snd :
    sqrtTorsion ![2, 3, 5] ![1, 1, 3] = 4 / √10 * sin (2 * π / 5) := by
  have hP : ∏ i, ((![2, 3, 5] : Fin 3 → ℕ) i : ℝ) = 30 := by norm_num [Fin.prod_univ_succ]
  have h30 : √30 = √3 * √10 := by rw [← sqrt_mul zero_le_three]; norm_num
  have := prod_abs_sin_poincare_snd
  rw [sqrtTorsion, hP, Fin.prod_univ_three, h30]
  simp only [Matrix.cons_val, Nat.cast_ofNat, Nat.cast_one, mul_one, this]
  field_simp
  ring

/-- On the three-sphere, the Brieskorn sphere `Σ(1, 1, 1)`, whose flat connections are trivial, the
value is `-3` modulo `8`. -/
theorem spectralFlow_sphere (n : ℕ) :
    spectralFlow ![1, 1, 1] ![2 * n + 1, 1, 1] = -3 - 8 * n ^ 2 := by
  simp [spectralFlow, Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

/-- The spectral flow of the first flat connection of the Poincaré sphere is `4` modulo `8`. -/
theorem spectralFlow_poincare : spectralFlow ![2, 3, 5] ![1, 1, 1] = -236 := by
  have hP : ∏ i, ((![2, 3, 5] : Fin 3 → ℕ) i : ℝ) = 30 := by norm_num [Fin.prod_univ_succ]
  have he : (30 : ℝ) * ∑ j, (((![2, 3, 5] : Fin 3 → ℕ) j : ℝ) - (![1, 1, 1] : Fin 3 → ℕ) j) /
      (![2, 3, 5] : Fin 3 → ℕ) j = 59 := by norm_num [Fin.sum_univ_succ]
  have := sum_cot_poincare
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    ← add_assoc] at this
  simp only [spectralFlow, hP, he]
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val, this]
  norm_num

/-- The spectral flow of the second flat connection of the Poincaré sphere is `0` modulo `8`. -/
theorem spectralFlow_poincare_snd : spectralFlow ![2, 3, 5] ![1, 1, 3] = -152 := by
  have hP : ∏ i, ((![2, 3, 5] : Fin 3 → ℕ) i : ℝ) = 30 := by norm_num [Fin.prod_univ_succ]
  have he : (30 : ℝ) * ∑ j, (((![2, 3, 5] : Fin 3 → ℕ) j : ℝ) - (![1, 1, 3] : Fin 3 → ℕ) j) /
      (![2, 3, 5] : Fin 3 → ℕ) j = 47 := by norm_num [Fin.sum_univ_succ]
  have := sum_cot_poincare_snd
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    ← add_assoc] at this
  simp only [spectralFlow, hP, he]
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val, this]
  norm_num

/-- The approximation for the Poincaré sphere, as in the asymptotic expansion of the source. -/
theorem stationaryPhase_poincare (k : ℕ) : stationaryPhase ![2, 3, 5] ![3, -2, -4] k =
    1 / 2 * Complex.exp (-3 * π * Complex.I / 4) * (4 / √10 *
      (sin (π / 5) * Complex.exp (-(k + 2) / 60 * π * Complex.I) +
        sin (2 * π / 5) * Complex.exp (-49 * (k + 2) / 60 * π * Complex.I))) := by
  have h : flatLabels ![2, 3, 5] ![3, -2, -4] = {(1, ![1, 1, 1]), (1, ![1, 1, 3])} := by
    decide +kernel
  have h' : chernSimonsInvariant ![2, 3, 5] ![1, 1, 3] = -49 / 120 - 44 := by
    norm_num [chernSimonsInvariant, Fin.prod_univ_succ, Fin.sum_univ_succ]
  have h₁ : Complex.exp (-2 * π * Complex.I * (-236 : ℝ) / 4) *
      Complex.exp (2 * π * Complex.I * (k + 2) * (-1 / 120 - 31 : ℚ)) =
        Complex.exp (-(k + 2) / 60 * π * Complex.I) := by
    rw [← Complex.exp_add]
    refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨59 - 31 * (k + 2), ?_⟩
    push_cast
    ring
  have h₂ : Complex.exp (-2 * π * Complex.I * (-152 : ℝ) / 4) *
      Complex.exp (2 * π * Complex.I * (k + 2) * (-49 / 120 - 44 : ℚ)) =
        Complex.exp (-49 * (k + 2) / 60 * π * Complex.I) := by
    rw [← Complex.exp_add]
    refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨38 - 44 * (k + 2), ?_⟩
    push_cast
    ring
  rw [stationaryPhase, h, Finset.sum_pair (by decide), sqrtTorsion_poincare, spectralFlow_poincare,
    chernSimonsInvariant_poincare.1, sqrtTorsion_poincare_snd, spectralFlow_poincare_snd, h',
    mul_assoc (Complex.ofReal _), mul_assoc (Complex.ofReal _), h₁, h₂]
  push_cast
  ring

end Published2.Seifert.FlatConnectionsSanity
