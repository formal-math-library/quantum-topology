import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Geometry
import Canon.Other.Proofs.Lemmas.QuantumGroup.HighestRoot
import Canon.Other.Proofs.Lemmas.QuantumGroup.LinkageOrbit
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Existence
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominatorProduct

/-!
# Steps in the fundamental alcove by minuscule weights and the highest short root

Call a dominant weight `κ` a generator when `(κ, φ^∨) ≤ 1` for the highest short root `φ`, or when
it is `φ` itself. Every non-zero weight `μ` of a fundamental alcove with the long wall is a weight
`ν` of the alcove plus a Weyl conjugate of a generator in the alcove, `ν` being smaller: if `μ` is
not minuscule, a short positive root `α` of least height with `(μ, α^∨) ≥ 2` can be subtracted.

## Main statements

* `Canon.CartanDatum.IsSimple.exists_generator_step`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I}

/-- Some element of the Weyl group of the weights takes the dominant root of the same length to a
positive root. -/
lemma IsSimple.exists_weylGroup_rootHom_eq [Fintype I] (h : D.IsSimple) {γ β : I →₀ ℤ}
    (hγ : γ ∈ D.positiveRoots) (hγd : ∀ i, 0 ≤ D.rootLattice.coroot i γ)
    (hβ : β ∈ D.positiveRoots) (hlen : D.form β β = D.form γ γ) :
    ∃ w ∈ D.weightLattice.weylGroup,
      w (D.weightLattice.rootHom γ) = D.weightLattice.rootHom β := by
  obtain ⟨⟨w, hw⟩, hdom⟩ := h.1.exists_isDominant_apply (D.weightLattice.rootHom β)
  obtain ⟨g, hg, hgw, -⟩ := exists_pairing_companion hw
  rw [hgw] at hdom
  have hd : ∀ i, 0 ≤ D.rootLattice.coroot i (g β) := fun i => by
    have e : 0 ≤ D.weightLattice.rootHom (g β) i := hdom i
    rwa [weightLattice_rootHom_apply] at e
  obtain ⟨⟨f, hf, j, rfl⟩, -⟩ := hβ
  have hne : g (f (single j 1)) ≠ 0 := by simp
  have hpos : 0 ≤ g (f (single j 1)) := by
    refine (h.1.nonneg_or_nonpos (mul_mem hg hf) j).resolve_right fun hneg => ?_
    have := form_nonneg_of_dominant (neg_nonneg.2 hneg) hd
    rw [LinearEquiv.mul_apply, map_neg, LinearMap.neg_apply] at this
    linarith [h.1.2 _ hne]
  have hmem : g (f (single j 1)) ∈ D.positiveRoots := ⟨⟨g * f, mul_mem hg hf, j, rfl⟩, hpos⟩
  have hlen' : D.form (g (f (single j 1))) (g (f (single j 1))) = D.form γ γ := by
    rw [D.form_of_mem_weylGroup hg, hlen]
  have e : g (f (single j 1)) = γ :=
    le_antisymm (h.le_of_dominant hγ hγd hmem hd hlen'.le).1
      (h.le_of_dominant hmem hd hγ hγd hlen'.ge).1
  refine ⟨w⁻¹, inv_mem hw, ?_⟩
  rw [← e, ← hgw, ← LinearEquiv.mul_apply, inv_mul_cancel]
  rfl

/-- For a dominant weight `μ` and a short positive root `α` with `(μ, α^∨) ≥ 2`, some short
positive root can be subtracted from `μ` without leaving the dominant weights. -/
lemma IsFiniteType.exists_shortRoot_coroot_le (h : D.IsFiniteType) {μ : I → ℤ}
    (hμ : ∀ i, 0 ≤ μ i) {γ : I →₀ ℤ} (hγ : γ ∈ D.positiveRoots)
    (hshort : ∀ β ∈ D.positiveRoots, D.form γ γ ≤ D.form β β)
    (hle : D.form γ γ ≤ D.weightPairing μ γ) :
    ∃ β ∈ D.positiveRoots, D.form β β = D.form γ γ ∧
      ∀ j, D.rootLattice.coroot j β ≤ μ j := by
  classical
  obtain ⟨β, ⟨hβ, hβl, hβμ⟩, hmin⟩ :=
    (h.finite_positiveRoots.subset (fun β hβ => hβ.1 :
      {β | β ∈ D.positiveRoots ∧ D.form β β = D.form γ γ ∧
        D.form γ γ ≤ D.weightPairing μ β} ⊆ _)).exists_minimal ⟨γ, hγ, rfl, hle⟩
  refine ⟨β, hβ, hβl, fun j => not_lt.1 fun hc => ?_⟩
  have hd : (0 : ℤ) < D.d j := by exact_mod_cast D.d_pos j
  have hj : D.form (single j 1) (single j 1) = 2 * D.d j := by
    rw [form_single, dot_self, one_mul, one_mul]
  rcases eq_or_ne β (single j 1) with e | hne
  · rw [e, rootLattice_coroot_single, D.a_self] at hc
    rw [e, hj] at hβl
    rw [e, weightPairing_single, ← hβl] at hβμ
    nlinarith
  · have hlt := h.2 (β - single j 1) (sub_ne_zero.2 hne)
    simp only [map_sub, LinearMap.sub_apply, D.form_comm β (single j 1), form_single_one_left,
      form_single, dot_self, one_mul, hβl] at hlt
    have hs := hshort _ (D.single_one_mem_positiveRoots j)
    rw [hj] at hs
    have hμj := hμ j
    have hc1 : D.rootLattice.coroot j β = 1 := by
      refine le_antisymm (not_lt.1 fun hc2 => ?_) (by omega)
      nlinarith
    have hμ0 : μ j = 0 := by omega
    have hle' : D.simpleReflection j β ≤ β := by
      rw [simpleReflection_eq_sub_single, sub_le_self_iff, hc1]
      exact single_nonneg.2 zero_le_one
    have hmem : D.simpleReflection j β ∈ {β | β ∈ D.positiveRoots ∧
        D.form β β = D.form γ γ ∧ D.form γ γ ≤ D.weightPairing μ β} := by
      refine ⟨(h.reflection_mem_positiveRoots j hβ hne).1,
        (D.form_simpleReflection j β β).trans hβl, ?_⟩
      rwa [simpleReflection_eq_sub_single, map_sub, weightPairing_single, hμ0, mul_zero, mul_zero,
        sub_zero]
    have e := DFunLike.congr_fun (le_antisymm hle' (hmin hmem hle')) j
    rw [simpleReflection_eq_sub_single, Finsupp.sub_apply, single_eq_same] at e
    omega

variable [Fintype I] {ℓ : ℕ}

omit [Fintype I] in
/-- For the long wall a dominant weight that pairs with the highest root no more than a weight of
the alcove is in the alcove. -/
lemma mem_fundamentalAlcove_of_weightPairing_le (hℓ : D.lacingNumber ∣ ℓ) {μ ν : I → ℤ}
    (hμ : μ ∈ D.fundamentalAlcove ℓ) (hν : ∀ i, 0 ≤ ν i)
    (hle : ∀ θ, D.IsHighestRoot θ → D.weightPairing ν θ ≤ D.weightPairing μ θ) :
    ν ∈ D.fundamentalAlcove ℓ := by
  refine ⟨fun i => ?_, fun φ θ hφ hθ => ?_⟩
  · have := hν i
    show 0 < ν i + 1
    omega
  · have h2 := hμ.2 φ θ hφ hθ
    rw [IsAlcoveWallRoot, if_pos hℓ] at hθ
    have := hle θ hθ
    rw [weightPairing_add_left] at h2 ⊢
    linarith

/-- A non-zero weight of a fundamental alcove with the long wall is a Weyl conjugate of a
generator of the alcove added to a weight of the alcove of smaller pairing with `2ρ`. -/
theorem IsSimple.exists_generator_step (h : D.IsSimple) (hℓ : D.lacingNumber ∣ ℓ)
    {φ : I →₀ ℤ} (hφ : D.IsHighestShortRoot φ) {μ : I → ℤ} (hμ : μ ∈ D.fundamentalAlcove ℓ)
    (hne : μ ≠ 0) :
    ∃ ν κ : I → ℤ, ν ∈ D.fundamentalAlcove ℓ ∧ κ ∈ D.fundamentalAlcove ℓ ∧
      (2 * D.weightPairing κ φ ≤ D.form φ φ ∨ κ = D.weightLattice.rootHom φ) ∧
      D.weightPairing ν D.twoRho < D.weightPairing μ D.twoRho ∧
      ∃ w ∈ D.weightLattice.weylGroup, μ = ν + w κ := by
  classical
  have hμd : ∀ i, 0 ≤ μ i := fun i => by
    have := hμ.1 i
    change 0 < μ i + 1 at this
    omega
  obtain ⟨i, hi⟩ : ∃ i, 0 < μ i := by
    by_contra! hc
    exact hne (funext fun i => le_antisymm (hc i) (hμd i))
  have hwp0 : ∀ y, D.weightPairing (0 : I → ℤ) y = 0 := fun y => by
    have := weightPairing_add_left (D := D) (0 : I → ℤ) 0 y
    rw [add_zero] at this
    omega
  have hpos : ∀ {β}, β ∈ D.positiveRoots → 0 ≤ D.weightPairing μ β := fun hβ => by
    simpa using weightPairing_mono (D := D) hμd hβ.2
  by_cases hsmall : 2 * D.weightPairing μ φ ≤ D.form φ φ
  · refine ⟨0, μ, ?_, hμ, Or.inl hsmall, ?_, 1, one_mem _, (zero_add μ).symm⟩
    · exact mem_fundamentalAlcove_of_weightPairing_le hℓ hμ (fun _ => le_rfl) fun θ hθ => by
        rw [hwp0]; exact hpos hθ.1
    · rw [hwp0]
      have hT0 : 0 ≤ D.twoRho := finsum_mem_induction (fun x => 0 ≤ x) le_rfl
        (fun _ _ ha hb => add_nonneg ha hb) fun β hβ => hβ.2
      have hTi : 0 < D.twoRho i := by
        by_contra! hc
        have h2 := h.1.coroot_twoRho i
        have hle : D.rootLattice.coroot i D.twoRho ≤ 0 := by
          show linearCombination ℤ (D.a i) D.twoRho ≤ 0
          rw [linearCombination_apply, Finsupp.sum]
          refine Finset.sum_nonpos fun k _ => ?_
          rcases eq_or_ne k i with rfl | hk
          · have hk0 : D.twoRho k = 0 := le_antisymm (by omega) (hT0 k)
            rw [hk0, zero_smul]
          · exact mul_nonpos_of_nonneg_of_nonpos (hT0 k) (D.a_nonpos hk.symm)
        omega
      have hd : (0 : ℤ) < D.d i := by exact_mod_cast D.d_pos i
      have hT : single i (D.twoRho i) ≤ D.twoRho := fun j => by
        rcases eq_or_ne j i with rfl | hj
        · rw [single_eq_same]
        · rw [single_eq_of_ne hj]; exact hT0 j
      have := weightPairing_mono (D := D) hμd hT
      rw [weightPairing_single] at this
      exact lt_of_lt_of_le (mul_pos hTi (mul_pos hd hi)) this
  · push Not at hsmall
    obtain ⟨θ, hθ⟩ := h.exists_isHighestRoot
    have hθd := hθ.coroot_nonneg h.1
    have hle : D.form φ φ ≤ D.weightPairing μ φ := by
      obtain ⟨⟨g, hg, j, hgj⟩, -⟩ := hφ.mem_positiveRoots
      obtain ⟨t, ht⟩ : (D.d j : ℤ) ∣ D.weightPairing μ φ := hgj ▸ D.d_dvd_weightPairing hg j μ
      have hlen : D.form φ φ = 2 * D.d j := by
        rw [← hgj, D.form_of_mem_weylGroup hg, form_single, dot_self, one_mul, one_mul]
      have hd : (0 : ℤ) < D.d j := by exact_mod_cast D.d_pos j
      rw [hlen, ht] at hsmall ⊢
      have : 2 ≤ t := by nlinarith
      nlinarith
    obtain ⟨β, hβ, hβl, hβj⟩ :=
      h.1.exists_shortRoot_coroot_le hμd hφ.mem_positiveRoots hφ.1.2 hle
    obtain ⟨w, hw, hwe⟩ :=
      h.exists_weylGroup_rootHom_eq hφ.mem_positiveRoots (hφ.coroot_nonneg h.1) hβ hβl
    set x := D.weightLattice.rootHom β with hx
    have hνd : ∀ j, 0 ≤ (μ - x) j := fun j => by
      show 0 ≤ μ j - x j
      rw [hx, weightLattice_rootHom_apply]
      linarith [hβj j]
    refine ⟨μ - x, D.weightLattice.rootHom φ, ?_, ?_, Or.inr rfl, ?_, w, hw,
      by rw [hwe, sub_add_cancel]⟩
    · refine mem_fundamentalAlcove_of_weightPairing_le hℓ hμ hνd fun θ' hθ' => ?_
      have h1 := form_nonneg_of_dominant hβ.2 (hθ'.coroot_nonneg h.1)
      have h2 := weightPairing_add_left (D := D) (μ - x) x θ'
      rw [sub_add_cancel, hx, weightPairing_rootHom, D.form_comm] at h2
      linarith
    · refine mem_fundamentalAlcove_of_weightPairing_le hℓ hμ
        (fun j => by rw [weightLattice_rootHom_apply]; exact hφ.coroot_nonneg h.1 j)
        fun θ' hθ' => ?_
      rw [hθ'.unique hθ, weightPairing_rootHom]
      rcases eq_or_ne φ θ with e | hne'
      · exact e ▸ hle
      · have hhalf := (h.le_of_dominant hθ.1 hθd hφ.mem_positiveRoots (hφ.coroot_nonneg h.1)
          (hφ.1.2 θ hθ.1)).2 hne'
        have hge := weightPairing_mono (D := D) hμd (hθ.2 φ hφ.mem_positiveRoots)
        obtain ⟨⟨g, hg, j, hgj⟩, -⟩ := hθ.1
        obtain ⟨t, ht⟩ : (D.d j : ℤ) ∣ D.weightPairing μ θ := hgj ▸ D.d_dvd_weightPairing hg j μ
        have hlen : D.form θ θ = 2 * D.d j := by
          rw [← hgj, D.form_of_mem_weylGroup hg, form_single, dot_self, one_mul, one_mul]
        have hd : (0 : ℤ) < D.d j := by exact_mod_cast D.d_pos j
        have hφ0 := h.1.form_self_pos hφ.mem_positiveRoots
        rw [hlen] at hhalf
        rw [ht] at hge ⊢
        have : 1 ≤ t := by nlinarith
        nlinarith
    · have := h.1.weightPairing_twoRho_lt_add_rootHom (μ - x) hβ.2
        (ne_zero_of_mem_positiveRoots hβ)
      rwa [← hx, sub_add_cancel] at this

end Canon.CartanDatum

end
