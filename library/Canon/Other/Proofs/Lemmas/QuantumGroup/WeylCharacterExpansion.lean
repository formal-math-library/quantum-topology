import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Character
import Canon.Other.Proofs.QuantumGroup.TensorMultiplicity

/-!
# Expansions in Weyl characters

For a Cartan datum of finite type every antisymmetric element of the group ring of the weights is a
combination of alternating sums at strictly dominant weights, every dominant weight has a Weyl
character, and the multiplicities in products of characters exist and are read off as coefficients.

## Main results

* `Canon.CartanDatum.IsFiniteType.exists_isWeylCharacter`
* `Canon.CartanDatum.IsFiniteType.eq_sum_alternatingSum`
* `Canon.CartanDatum.IsFiniteType.tensorMultiplicity_spec`
* `Canon.CartanDatum.IsFiniteType.tensorMultiplicity_apply`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I}

/-- The ring endomorphism of the group ring induced by an automorphism of the weights. -/
def weightTransport (g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) :
    AddMonoidAlgebra ℤ (I → ℤ) →+* AddMonoidAlgebra ℤ (I → ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ g.toAddMonoidHom

lemma coeff_weightTransport (g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (f : AddMonoidAlgebra ℤ (I → ℤ))
    (μ : I → ℤ) : (weightTransport g f).coeff (g μ) = f.coeff μ :=
  Finsupp.mapDomain_apply g.injective f.coeff μ

/-- The Weyl group permutes the terms of an alternating sum up to its sign. -/
lemma IsFiniteType.weightTransport_alternatingSum (h : D.IsFiniteType)
    (g : D.weightLattice.weylGroup) (μ : I → ℤ) :
    weightTransport g.1 (D.alternatingSum μ) =
      (LinearEquiv.det g.1 : ℤ) • D.alternatingSum μ := by
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  rw [alternatingSum, finsum_eq_sum_of_fintype, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun w => ?_
  show AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single (w.1 μ) (LinearEquiv.det w.1 : ℤ)) =
    (LinearEquiv.det g.1 : ℤ) •
      AddMonoidAlgebra.single ((g * w).1 μ) (LinearEquiv.det (g * w).1 : ℤ)
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.smul_single, Subgroup.coe_mul, map_mul,
    Units.val_mul, smul_eq_mul, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    one_mul]
  rfl

/-- An element that is changed in sign by the simple reflections has antisymmetric coefficients. -/
lemma coeff_reflection_of_weightTransport {x : AddMonoidAlgebra ℤ (I → ℤ)}
    (hx : ∀ i, weightTransport (D.weightLattice.reflection i) x = -x) (i : I) (μ : I → ℤ) :
    x.coeff (D.weightLattice.reflection i μ) = -x.coeff μ := by
  rw [← coeff_weightTransport (D.weightLattice.reflection i) x μ, hx i, AddMonoidAlgebra.coeff_neg,
    Finsupp.neg_apply, neg_neg]

/-- An alternating sum changes sign under a simple reflection. -/
lemma IsFiniteType.weightTransport_reflection_alternatingSum (h : D.IsFiniteType) (i : I)
    (μ : I → ℤ) :
    weightTransport (D.weightLattice.reflection i) (D.alternatingSum μ) =
      -D.alternatingSum μ := by
  have := h.1
  have e := h.weightTransport_alternatingSum
    ⟨D.weightLattice.reflection i, Subgroup.subset_closure ⟨i, rfl⟩⟩ μ
  rw [e, det_weightLattice_reflection, neg_one_smul]

/-- Each orbit of the Weyl group in finite type contains a dominant weight. -/
lemma IsFiniteType.exists_apply_dominant (h : D.IsFiniteType) (ν : I → ℤ) :
    ∃ g ∈ D.weightLattice.weylGroup, ∀ i, 0 ≤ g ν i := by
  have := h.finite_weightLattice_weylGroup
  obtain ⟨m, hm, hsurj⟩ := h.exists_smul_eq_rootHom
  obtain ⟨r, hr⟩ := hsurj (m • D.weylVector)
  let φ : (I → ℤ) → ℤ := fun μ => D.weightPairing μ r
  have hφ : ∀ μ i, φ (D.weightLattice.reflection i μ) = φ μ - μ i * (D.d i * (m * m)) := by
    intro μ i
    have hroot : φ (D.weightLattice.root i) = D.d i * (m * m) := by
      have e := D.weightPairing_rootHom (single i 1) r
      rw [RootDatum.rootHom_single, one_smul, D.form_comm, ← D.weightPairing_rootHom, hr] at e
      rw [show φ (D.weightLattice.root i) = _ from e]
      simp [weylVector]
    have hlin : ∀ (c : ℤ) (a b : I → ℤ), φ (a - c • b) = φ a - c * φ b := by
      intro c a b
      show D.weightPairing (a - c • b) r = _
      simp only [φ, weightPairing, Finsupp.linearCombination_apply, Finsupp.sum, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [RootDatum.reflection_apply, hlin, hroot]
    rfl
  obtain ⟨g, hg⟩ := Finite.exists_max fun g : D.weightLattice.weylGroup => φ (g.1 ν)
  refine ⟨g.1, g.2, fun i => le_of_not_gt fun hi => ?_⟩
  have := hg (⟨_, Subgroup.subset_closure ⟨i, rfl⟩⟩ * g)
  rw [Subgroup.coe_mul, LinearEquiv.mul_apply, hφ] at this
  have hpos : (0 : ℤ) < D.d i * (m * m) :=
    mul_pos (by exact_mod_cast D.d_pos i) (mul_self_pos.2 hm)
  nlinarith [mul_neg_of_neg_of_pos hi hpos]

/-- An antisymmetric element without strictly dominant terms is zero. -/
lemma IsFiniteType.eq_zero_of_antisymmetric (h : D.IsFiniteType) {x : AddMonoidAlgebra ℤ (I → ℤ)}
    (hx : ∀ i μ, x.coeff (D.weightLattice.reflection i μ) = -x.coeff μ)
    (h0 : ∀ μ, (∀ i, 0 < μ i) → x.coeff μ = 0) : x = 0 := by
  have := h.1
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun ν => ?_)
  obtain ⟨g, hg, hdom⟩ := h.exists_apply_dominant ν
  have e := coeff_apply_of_antisymmetric hx hg ν
  have hz : x.coeff (g ν) = 0 := by
    by_cases hs : ∀ i, 0 < g ν i
    · exact h0 _ hs
    · obtain ⟨i, hi⟩ := not_forall.1 hs
      have hi0 : g ν i = 0 := le_antisymm (not_lt.1 hi) (hdom i)
      have e' := hx i (g ν)
      rw [RootDatum.reflection_apply, show D.weightLattice.coroot i (g ν) = 0 from hi0,
        zero_smul, sub_zero] at e'
      omega
  rw [hz, eq_comm, mul_eq_zero] at e
  exact e.resolve_left (Units.ne_zero _)

/-- Two strictly dominant weights in one orbit are equal, moved by the identity. -/
lemma IsFiniteType.eq_one_of_apply_pos (h : D.IsFiniteType) {g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hg : g ∈ D.weightLattice.weylGroup) {μ : I → ℤ} (hμ : ∀ i, 0 < μ i)
    (hgμ : ∀ i, 0 < g μ i) : g = 1 := by
  obtain ⟨g', hg', eg⟩ := D.weightLattice.exists_mem_weylGroup_rootHom hg
  obtain ⟨m, hm, hsurj⟩ := h.exists_smul_eq_rootHom
  obtain ⟨r, hr⟩ := hsurj μ
  have key : g' = 1 := h.eq_one_of_forall_nonneg hg' fun i => by
    refine (h.nonneg_or_nonpos hg' i).resolve_right fun hneg => ?_
    have hinv := D.form_of_mem_weylGroup hg' (single i 1) r
    rw [← weightPairing_rootHom, ← weightPairing_rootHom, ← eg, hr, map_smul,
      weightPairing_smul, weightPairing_smul] at hinv
    have hinv' := mul_left_cancel₀ hm hinv
    have hne : g' (single i 1) ≠ 0 := by simp
    have h1 := weightPairing_pos (D := D) hgμ (neg_nonneg.2 hneg) (neg_ne_zero.2 hne)
    have h2 := weightPairing_pos (D := D) hμ (single_nonneg.2 zero_le_one)
      (single_ne_zero.2 one_ne_zero) (y := single i 1)
    rw [map_neg] at h1
    omega
  exact h.weightLattice_ext fun x => by rw [eg, key]; rfl

/-- The coefficient of an alternating sum at a strictly dominant weight. -/
lemma IsFiniteType.coeff_alternatingSum [DecidableEq (I → ℤ)] (h : D.IsFiniteType) {μ ν : I → ℤ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) :
    (D.alternatingSum μ).coeff ν = if μ = ν then 1 else 0 := by
  classical
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  rw [alternatingSum, finsum_eq_sum_of_fintype, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single 1]
  · simp [Finsupp.single_apply]
  · intro w _ hw
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
    exact fun e => hw (Subtype.ext (h.eq_one_of_apply_pos w.2 hμ (e ▸ hν)))
  · simp

/-- An antisymmetric element is a combination of alternating sums at strictly dominant weights. -/
lemma IsFiniteType.eq_sum_alternatingSum (h : D.IsFiniteType)
    {g : AddMonoidAlgebra ℤ (I → ℤ)}
    (hg : ∀ i, weightTransport (D.weightLattice.reflection i) g = -g)
    [DecidablePred fun μ : I → ℤ => ∀ i, 0 < μ i] :
    g = ∑ μ ∈ g.coeff.support.filter fun μ => ∀ i, 0 < μ i,
      g.coeff μ • D.alternatingSum μ := by
  classical
  refine sub_eq_zero.1 (h.eq_zero_of_antisymmetric
    (coeff_reflection_of_weightTransport fun i => ?_) fun ν hν => ?_)
  · simp only [map_sub, map_sum, map_zsmul, hg, h.weightTransport_reflection_alternatingSum,
      smul_neg, Finset.sum_neg_distrib]
    abel
  · rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, Finset.sum_eq_single ν]
    · rw [AddMonoidAlgebra.coeff_smul_apply, h.coeff_alternatingSum hν hν]
      simp
    · intro μ hμ hne
      rw [AddMonoidAlgebra.coeff_smul_apply,
        h.coeff_alternatingSum (Finset.mem_filter.1 hμ).2 hν]
      simp [hne]
    · intro hν'
      simp only [Finset.mem_filter, hν, implies_true, and_true, mem_support_iff, not_not] at hν'
      simp [hν']

/-- Every dominant weight of a datum of finite type has a Weyl character. -/
theorem IsFiniteType.exists_isWeylCharacter (h : D.IsFiniteType) {l : I → ℤ}
    (hl : D.weightLattice.IsDominant l) : ∃ χ, D.IsWeylCharacter l χ := by
  have hq : ∀ n : ℕ, 0 < n → (Units.mk0 (2 : ℚ) two_ne_zero) ^ n ≠ 1 := fun n hn e => by
    have e' : (2 : ℚ) ^ n = 1 := by simpa [Units.ext_iff] using e
    exact (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hn.ne').ne' e'
  exact ⟨_, QuantumGroup.isWeylCharacter_dominantModule h hq hl⟩

lemma IsFiniteType.weylCharacter_spec (h : D.IsFiniteType) {l : I → ℤ}
    (hl : D.weightLattice.IsDominant l) : D.IsWeylCharacter l (D.weylCharacter l) := by
  rw [weylCharacter, dif_pos (h.exists_isWeylCharacter hl)]
  exact (h.exists_isWeylCharacter hl).choose_spec

lemma IsWeylCharacter.weylCharacter_eq {l : I → ℤ} {χ : AddMonoidAlgebra ℤ (I → ℤ)}
    (hχ : D.IsWeylCharacter l χ) : D.weylCharacter l = χ :=
  (hχ.1.weylCharacter_spec hχ.2.1).unique hχ

lemma weylCharacter_of_not_dominant {l : I → ℤ} (hl : ¬ D.weightLattice.IsDominant l) :
    D.weylCharacter l = 0 :=
  dif_neg fun ⟨_, h⟩ => hl h.2.1

lemma IsFiniteType.alternatingSum_weylVector_ne_zero (h : D.IsFiniteType) :
    D.alternatingSum D.weylVector ≠ 0 := fun e => by
  simpa [e] using h.alternatingSum_coeff_weylVector

/-- Weyl characters are invariant under the simple reflections. -/
lemma IsWeylCharacter.weightTransport_eq {l : I → ℤ} {χ : AddMonoidAlgebra ℤ (I → ℤ)}
    (hχ : D.IsWeylCharacter l χ) (i : I) :
    weightTransport (D.weightLattice.reflection i) χ = χ := by
  have := hχ.1.1
  refine mul_right_cancel₀ (neg_ne_zero.2 hχ.1.alternatingSum_weylVector_ne_zero) ?_
  conv_lhs => rw [← hχ.1.weightTransport_reflection_alternatingSum i D.weylVector]
  rw [← map_mul, hχ.2.2, hχ.1.weightTransport_reflection_alternatingSum, mul_neg, hχ.2.2]

/-- The coefficient of a combination of characters, times the Weyl denominator, at a strictly
dominant weight. -/
lemma IsFiniteType.coeff_sum_weylCharacter_mul (h : D.IsFiniteType) {c : (I → ℤ) →₀ ℤ}
    (hc : ∀ κ ∈ c.support, D.weightLattice.IsDominant κ) {ν : I → ℤ}
    (hν : D.weightLattice.IsDominant ν) :
    ((c.sum fun κ n => n • D.weylCharacter κ) * D.alternatingSum D.weylVector).coeff
      (ν + D.weylVector) = c ν := by
  classical
  have hpos : ∀ {κ : I → ℤ}, D.weightLattice.IsDominant κ → ∀ i, 0 < (κ + D.weylVector) i :=
    fun hκ i => by
      have : (0 : ℤ) ≤ _ := hκ i
      simp [weightLattice] at this
      simp [weylVector]
      omega
  rw [Finsupp.sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single ν]
  · rw [smul_mul_assoc, (h.weylCharacter_spec hν).2.2, AddMonoidAlgebra.coeff_smul_apply,
      h.coeff_alternatingSum (hpos hν) (hpos hν)]
    simp
  · intro κ hκ hne
    rw [smul_mul_assoc, (h.weylCharacter_spec (hc κ hκ)).2.2, AddMonoidAlgebra.coeff_smul_apply,
      h.coeff_alternatingSum (hpos (hc κ hκ)) (hpos hν)]
    simp [hne]
  · intro hν'
    simp [Finsupp.notMem_support_iff.1 hν']

/-- A combination of Weyl characters determines its coefficients. -/
lemma IsFiniteType.eq_of_sum_weylCharacter_eq (h : D.IsFiniteType) {c c' : (I → ℤ) →₀ ℤ}
    (hc : ∀ κ ∈ c.support, D.weightLattice.IsDominant κ)
    (hc' : ∀ κ ∈ c'.support, D.weightLattice.IsDominant κ)
    (e : (c.sum fun κ n => n • D.weylCharacter κ) = c'.sum fun κ n => n • D.weylCharacter κ) :
    c = c' := by
  refine Finsupp.ext fun ν => ?_
  by_cases hν : D.weightLattice.IsDominant ν
  · rw [← h.coeff_sum_weylCharacter_mul hc hν, e, h.coeff_sum_weylCharacter_mul hc' hν]
  · rw [Finsupp.notMem_support_iff.1 fun hm => hν (hc ν hm),
      Finsupp.notMem_support_iff.1 fun hm => hν (hc' ν hm)]

/-- An invariant element is a combination of Weyl characters. -/
lemma IsFiniteType.exists_eq_sum_weylCharacter (h : D.IsFiniteType)
    {f : AddMonoidAlgebra ℤ (I → ℤ)}
    (hf : ∀ i, weightTransport (D.weightLattice.reflection i) f = f) :
    ∃ c : (I → ℤ) →₀ ℤ, (∀ κ ∈ c.support, D.weightLattice.IsDominant κ) ∧
      f = c.sum fun κ n => n • D.weylCharacter κ := by
  classical
  have := h.1
  set A := D.alternatingSum D.weylVector
  have hg : ∀ i, weightTransport (D.weightLattice.reflection i) (f * A) = -(f * A) := fun i => by
    rw [map_mul, hf, h.weightTransport_reflection_alternatingSum, mul_neg]
  set S := (f * A).coeff.support.filter fun μ => ∀ i, 0 < μ i with hS
  let T := S.image fun μ => μ - D.weylVector
  let c : (I → ℤ) →₀ ℤ := ∑ κ ∈ T, single κ ((f * A).coeff (κ + D.weylVector))
  have hdom : ∀ μ ∈ S, D.weightLattice.IsDominant (μ - D.weylVector) := fun μ hμ i => by
    have := (Finset.mem_filter.1 hμ).2 i
    show 0 ≤ (μ - D.weylVector) i
    simp [weylVector]
    omega
  have hc : ∀ κ ∈ c.support, D.weightLattice.IsDominant κ := fun κ hκ => by
    obtain ⟨μ, hμ, hκ'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hκ)
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hμ
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hκ')]
    exact hdom ν hν
  refine ⟨c, hc, mul_right_cancel₀ h.alternatingSum_weylVector_ne_zero ?_⟩
  rw [← Finsupp.sum_finsetSum_index (h := fun κ n => n • D.weylCharacter κ) (by simp)
    (fun κ a b => add_smul a b _)]
  conv_lhs => rw [h.eq_sum_alternatingSum hg, ← hS]
  rw [Finset.sum_mul, Finset.sum_image sub_left_injective.injOn]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [sub_add_cancel, Finsupp.sum_single_index (h := fun κ n => n • D.weylCharacter κ)
    (zero_smul _ _), smul_mul_assoc,
    (h.weylCharacter_spec (hdom μ hμ)).2.2, sub_add_cancel]

/-- The tensor multiplicities are supported on dominant weights and expand the product of the two
characters. -/
theorem IsFiniteType.tensorMultiplicity_spec (h : D.IsFiniteType) (l m : I → ℤ) :
    (∀ κ ∈ (D.tensorMultiplicity l m).support, D.weightLattice.IsDominant κ) ∧
      D.weylCharacter l * D.weylCharacter m =
        (D.tensorMultiplicity l m).sum fun κ n => n • D.weylCharacter κ := by
  have hinv : ∀ (l : I → ℤ) i,
      weightTransport (D.weightLattice.reflection i) (D.weylCharacter l) = D.weylCharacter l := by
    intro l i
    by_cases hl : D.weightLattice.IsDominant l
    · exact (h.weylCharacter_spec hl).weightTransport_eq i
    · rw [weylCharacter_of_not_dominant hl, map_zero]
  obtain ⟨c, hc, e⟩ := h.exists_eq_sum_weylCharacter
    (f := D.weylCharacter l * D.weylCharacter m) fun i => by rw [map_mul, hinv, hinv]
  rw [tensorMultiplicity, dif_pos ⟨c, h, hc, e⟩]
  generalize_proofs hex
  exact hex.choose_spec.2

/-- The tensor multiplicities are the only such coefficients. -/
theorem IsFiniteType.tensorMultiplicity_eq (h : D.IsFiniteType) {l m : I → ℤ}
    {c : (I → ℤ) →₀ ℤ} (hc : ∀ κ ∈ c.support, D.weightLattice.IsDominant κ)
    (e : D.weylCharacter l * D.weylCharacter m = c.sum fun κ n => n • D.weylCharacter κ) :
    D.tensorMultiplicity l m = c :=
  h.eq_of_sum_weylCharacter_eq (h.tensorMultiplicity_spec l m).1 hc
    ((h.tensorMultiplicity_spec l m).2.symm.trans e)

/-- The multiplicity of `ν` is the coefficient of `e^(ν + ρ)` in `χ(l) χ(m)` times the Weyl
denominator. -/
theorem IsFiniteType.tensorMultiplicity_apply (h : D.IsFiniteType) (l m : I → ℤ) {ν : I → ℤ}
    (hν : D.weightLattice.IsDominant ν) :
    D.tensorMultiplicity l m ν = (D.weylCharacter l * D.weylCharacter m *
      D.alternatingSum D.weylVector).coeff (ν + D.weylVector) := by
  rw [(h.tensorMultiplicity_spec l m).2,
    h.coeff_sum_weylCharacter_mul (h.tensorMultiplicity_spec l m).1 hν]

end Canon.CartanDatum

end
