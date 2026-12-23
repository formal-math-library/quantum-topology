import Canon.Other.Proofs.Lemmas.QuantumGroup.HighestRoot
import Canon.Other.Proofs.QuantumGroup.SimpleDatum

/-!
# The alcove of a simply laced datum

When all symmetrisers of a simple datum are one, every root has squared length two, so a dominant
positive root is both the highest root and the highest short root, and the fundamental alcove at
`ℓ` is cut out by that root alone.

## Main statements

* `Canon.CartanDatum.IsSimple.isHighestRoot_of_coroot_nonneg`
* `Canon.CartanDatum.IsSimple.mem_fundamentalAlcove_iff_of_highestRoot`
-/

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I}

omit [Fintype I] in
/-- With all symmetrisers one, a simple datum is normalised. -/
lemma IsSimple.isNormalisedSimple (h : D.IsSimple) (hd : ∀ i, D.d i = 1) :
    D.IsNormalisedSimple := by
  refine ⟨h, fun β hβ => ?_⟩
  rcases hβ.1 with hβ | hβ
  · exact form_self_eq_two hd hβ
  · simpa using form_self_eq_two hd hβ

omit [Fintype I] in
/-- With all symmetrisers one, a dominant positive root is the highest root and the highest short
root. -/
lemma IsSimple.isHighestRoot_of_coroot_nonneg (h : D.IsSimple) (hd : ∀ i, D.d i = 1)
    {θ : I →₀ ℤ} (hθ : θ ∈ D.positiveRoots) (hθd : ∀ i, 0 ≤ D.rootLattice.coroot i θ) :
    D.IsHighestRoot θ ∧ D.IsHighestShortRoot θ := by
  have hle : ∀ γ ∈ D.positiveRoots, γ ≤ θ := fun γ hγ => by
    obtain ⟨δ, hδ, hγδ, -, hδd⟩ := h.1.exists_dominant_ge hγ
    exact hγδ.trans (h.le_of_dominant hθ hθd hδ hδd
      (by rw [form_self_eq_two hd hδ, form_self_eq_two hd hθ])).1
  refine ⟨⟨hθ, hle⟩, ⟨Or.inl hθ, fun γ hγ => ?_⟩, fun γ hγ => ?_⟩
  · rw [form_self_eq_two hd hθ, form_self_eq_two hd hγ]
  · rcases hγ.1 with hγ | hγ
    · exact hle γ hγ
    · exact (neg_nonneg.1 hγ.2).trans hθ.2

/-- With all symmetrisers one, the lacing number of a simple datum is one. -/
lemma IsSimple.lacingNumber_eq_one (h : D.IsSimple) (hd : ∀ i, D.d i = 1) :
    D.lacingNumber = 1 := by
  obtain ⟨θ, hθ⟩ := h.exists_isHighestRoot
  obtain ⟨φ, hφ⟩ := h.exists_isHighestShortRoot
  obtain ⟨i⟩ := h.2.1
  have h1 := h.form_highestRoot hθ hφ
  have h2 := form_self_eq_two hd hθ.1
  have h3 := form_self_eq_two hd hφ.mem_positiveRoots
  rw [h2, h3] at h1
  omega

/-- The fundamental alcove of a simply laced simple datum at `ℓ`: the dominant weights whose sum
with the Weyl vector pairs to less than `ℓ` with the dominant root. -/
lemma IsSimple.mem_fundamentalAlcove_iff_of_highestRoot (h : D.IsSimple) (hd : ∀ i, D.d i = 1)
    {θ : I →₀ ℤ} (hθ : θ ∈ D.positiveRoots) (hθd : ∀ i, 0 ≤ D.rootLattice.coroot i θ) (ℓ : ℕ)
    (μ : I → ℤ) :
    μ ∈ D.fundamentalAlcove ℓ ↔ (∀ i, 0 ≤ μ i) ∧ ∑ i, θ i * (μ i + 1) < (ℓ : ℤ) := by
  obtain ⟨hH, hS⟩ := h.isHighestRoot_of_coroot_nonneg hd hθ hθd
  have hwall : D.IsAlcoveWallRoot ℓ θ := by
    rw [IsAlcoveWallRoot, h.lacingNumber_eq_one hd, if_pos (one_dvd ℓ)]
    exact hH
  have hpair : D.weightPairing (μ + D.weylVector) θ = ∑ i, θ i * (μ i + 1) := by
    rw [weightPairing, linearCombination_apply, Finsupp.sum_fintype _ _ fun i => by simp]
    exact Finset.sum_congr rfl fun i _ => by simp [hd i, weylVector]
  have hpos : (∀ i, 0 < (μ + D.weylVector) i) ↔ ∀ i, 0 ≤ μ i := by
    simp [weylVector]
  show (_ ∧ _) ↔ _
  rw [hpos]
  refine and_congr_right fun _ => ⟨fun hμ => ?_, fun hμ φ θ' hφ hθ' => ?_⟩
  · have := hμ θ θ hS hwall
    rw [form_self_eq_two hd hθ, hpair] at this
    omega
  · rw [IsAlcoveWallRoot, h.lacingNumber_eq_one hd, if_pos (one_dvd ℓ)] at hθ'
    obtain rfl := hS.unique hφ
    obtain rfl := hH.unique hθ'
    rw [form_self_eq_two hd hθ, hpair]
    omega

end Canon.CartanDatum
