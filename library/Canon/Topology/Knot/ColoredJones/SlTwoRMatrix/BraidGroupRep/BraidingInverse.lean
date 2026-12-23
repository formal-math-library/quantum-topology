import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.QVandermonde

noncomputable section

namespace BraidingInverse

open scoped TensorProduct

open QuantumSlTwo

def LeftInverseEntryIdentity : Prop :=
  ∀ n₁ n₂ a b e f : ℕ, a < n₁ → b < n₂ → e < n₁ → f < n₂ → a + b = e + f →
    ∑ c ∈ Finset.range n₂, (if c ≤ a + b ∧ a + b - c < n₁ then
      (RatFunc.X ^ (((n₂ : ℤ) - 1 - 2 * c - 2 * ((a + b - c : ℤ) - e)) *
            ((n₁ : ℤ) - 1 - 2 * (a + b - c : ℤ) + 2 * ((a + b - c : ℤ) - e)) +
          ((a + b - c : ℤ) - e) * ((a + b - c : ℤ) - e - 1)) *
        qBinom (c + ((a + b - c : ℤ) - e)) ((a + b - c : ℤ) - e) *
        qFalling ((n₁ : ℤ) - 1 + ((a + b - c : ℤ) - e) - (a + b - c : ℤ))
          ((a + b - c : ℤ) - e)) *
      ((-1) ^ ((c : ℤ) - b) *
        RatFunc.X ^ (-(((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b) +
          ((c : ℤ) - b) * ((c : ℤ) - b - 1))) *
        qBinom (b + ((c : ℤ) - b)) ((c : ℤ) - b) *
        qFalling ((n₁ : ℤ) - 1 + ((c : ℤ) - b) - a) ((c : ℤ) - b))
    else 0) = if a = e ∧ b = f then 1 else 0

theorem sum_braidingCoeff_inner (n₁ n₂ a b c e f : ℕ) :
    ∑ d ∈ Finset.range n₁,
        braidingCoeff false n₂ n₁ c d e f * braidingCoeff true n₁ n₂ a b c d =
      if c ≤ a + b ∧ a + b - c < n₁ then
        braidingCoeff false n₂ n₁ c (a + b - c) e f *
          braidingCoeff true n₁ n₂ a b c (a + b - c)
      else 0 := by
  have hT : ∀ d, a + b ≠ c + d → braidingCoeff true n₁ n₂ a b c d = 0 :=
    fun d hd => by rw [braidingCoeff, if_neg hd]
  by_cases h : c ≤ a + b ∧ a + b - c < n₁
  · rw [if_pos h, Finset.sum_eq_single_of_mem (a + b - c) (Finset.mem_range.2 h.2)]
    intro d _ hd
    rw [hT d (by omega), mul_zero]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun d hd => ?_
    have := Finset.mem_range.1 hd
    rw [hT d (by omega), mul_zero]

theorem braiding_comp_toMatrix_apply (n₁ n₂ : ℕ) (a e : Fin n₁) (b f : Fin n₂) :
    LinearMap.toMatrix ((weightBasis (RatFunc ℚ) n₁).tensorProduct (weightBasis _ n₂))
        ((weightBasis (RatFunc ℚ) n₁).tensorProduct (weightBasis _ n₂))
        (braiding false n₂ n₁ ∘ₗ braiding true n₁ n₂) (e, f) (a, b) =
      ∑ c ∈ Finset.range n₂, (if c ≤ (a : ℕ) + b ∧ (a : ℕ) + b - c < n₁ then
        braidingCoeff false n₂ n₁ c (a + b - c) e f *
          braidingCoeff true n₁ n₂ a b c (a + b - c)
      else 0) := by
  rw [LinearMap.toMatrix_comp _ ((weightBasis (RatFunc ℚ) n₂).tensorProduct (weightBasis _ n₁)),
    braiding, braiding, LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin, Matrix.mul_apply,
    Fintype.sum_prod_type]
  simp only [Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun c => ∑ d : Fin n₁,
      braidingCoeff false n₂ n₁ c d e f * braidingCoeff true n₁ n₂ a b c d)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun d =>
    braidingCoeff false n₂ n₁ c d e f * braidingCoeff true n₁ n₂ a b c d),
    sum_braidingCoeff_inner]

def leftInverseEntrySum (n₁ n₂ a b e : ℕ) : RatFunc ℚ :=
  ∑ c ∈ Finset.range n₂, (if c ≤ a + b ∧ a + b - c < n₁ then
      (RatFunc.X ^ (((n₂ : ℤ) - 1 - 2 * c - 2 * ((a + b - c : ℤ) - e)) *
            ((n₁ : ℤ) - 1 - 2 * (a + b - c : ℤ) + 2 * ((a + b - c : ℤ) - e)) +
          ((a + b - c : ℤ) - e) * ((a + b - c : ℤ) - e - 1)) *
        qBinom (c + ((a + b - c : ℤ) - e)) ((a + b - c : ℤ) - e) *
        qFalling ((n₁ : ℤ) - 1 + ((a + b - c : ℤ) - e) - (a + b - c : ℤ))
          ((a + b - c : ℤ) - e)) *
      ((-1) ^ ((c : ℤ) - b) *
        RatFunc.X ^ (-(((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b) +
          ((c : ℤ) - b) * ((c : ℤ) - b - 1))) *
        qBinom (b + ((c : ℤ) - b)) ((c : ℤ) - b) *
        qFalling ((n₁ : ℤ) - 1 + ((c : ℤ) - b) - a) ((c : ℤ) - b))
    else 0)

theorem leftInverseEntryIdentity_iff : LeftInverseEntryIdentity ↔
    ∀ n₁ n₂ a b e f : ℕ, a < n₁ → b < n₂ → e < n₁ → f < n₂ → a + b = e + f →
      leftInverseEntrySum n₁ n₂ a b e = if a = e ∧ b = f then 1 else 0 :=
  Iff.rfl

theorem braidingLeftInverse_at (n₁ n₂ : ℕ)
    (H : ∀ a b e f : ℕ, a < n₁ → b < n₂ → e < n₁ → f < n₂ → a + b = e + f →
      leftInverseEntrySum n₁ n₂ a b e = if a = e ∧ b = f then 1 else 0) :
    braiding false n₂ n₁ ∘ₗ braiding true n₁ n₂ = LinearMap.id := by
  apply (LinearMap.toMatrix ((weightBasis (RatFunc ℚ) n₁).tensorProduct (weightBasis _ n₂))
    ((weightBasis (RatFunc ℚ) n₁).tensorProduct (weightBasis _ n₂))).injective
  rw [LinearMap.toMatrix_id]
  ext ⟨e, f⟩ ⟨a, b⟩
  rw [braiding_comp_toMatrix_apply, Matrix.one_apply]
  by_cases hs : (a : ℕ) + b = e + f
  · have hiff : ((e, f) = (a, b)) ↔ ((a : ℕ) = e ∧ (b : ℕ) = f) := by
      rw [Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff]
      omega
    rw [if_congr hiff rfl rfl, ← H a b e f a.isLt b.isLt e.isLt f.isLt hs, leftInverseEntrySum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : c ≤ (a : ℕ) + b ∧ (a : ℕ) + b - c < n₁
    · have h₁ : c + ((a : ℕ) + b - c) = e + f := by omega
      have h₂ : (a : ℕ) + b = c + ((a : ℕ) + b - c) := by omega
      rw [if_pos h, if_pos h, braidingCoeff, braidingCoeff, if_pos h₁, if_pos h₂,
        if_neg Bool.false_ne_true, if_pos rfl, fMinus, fPlus, Nat.cast_sub h.1, Nat.cast_add]
    · rw [if_neg h, if_neg h]
  · have hne : ¬ ((e, f) = (a, b)) := by
      rw [Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff]
      omega
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h : c ≤ (a : ℕ) + b ∧ (a : ℕ) + b - c < n₁
    · have h₁ : ¬ c + ((a : ℕ) + b - c) = e + f := by omega
      rw [if_pos h, braidingCoeff, if_neg h₁, zero_mul]
    · rw [if_neg h]

theorem braidingLeftInverse_of_entryIdentity (H : LeftInverseEntryIdentity) :
    ∀ n₁ n₂ : ℕ, braiding false n₂ n₁ ∘ₗ braiding true n₁ n₂ = LinearMap.id :=
  fun n₁ n₂ => braidingLeftInverse_at n₁ n₂ (H n₁ n₂)

end BraidingInverse


namespace BraidingInverse

open QuantumSlTwo

def LeftInverseEntryIdentityReduced : Prop :=
  ∀ n₁ n₂ a b e f : ℕ, a < n₁ → b < n₂ → e < n₁ → f < n₂ → a + b = e + f →
    ∑ c ∈ Finset.Icc b f, (-1 : RatFunc ℚ) ^ ((c : ℤ) - b) *
        RatFunc.X ^ (((n₂ : ℤ) - 1 - 2 * f) * ((n₁ : ℤ) - 1 - 2 * e) +
            ((f : ℤ) - c) * ((f : ℤ) - c - 1) +
          -(((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b) + ((c : ℤ) - b) * ((c : ℤ) - b - 1))) *
        qBinom f ((f : ℤ) - c) * qFalling ((n₁ : ℤ) - 1 - e) ((f : ℤ) - c) *
        qBinom c ((c : ℤ) - b) * qFalling ((n₁ : ℤ) - 1 - a + c - b) ((c : ℤ) - b) =
      if a = e ∧ b = f then 1 else 0

theorem qBinom_of_neg (n k : ℤ) (hk : k < 0) : qBinom n k = 0 := by
  rw [qBinom, qFalling, if_neg (by omega), zero_div]

theorem leftInverseEntrySum_eq_reduced (n₁ n₂ a b e f : ℕ) (_ha : a < n₁) (_hb : b < n₂)
    (_he : e < n₁) (hf : f < n₂) (hs : a + b = e + f) :
    leftInverseEntrySum n₁ n₂ a b e =
      ∑ c ∈ Finset.Icc b f, (-1 : RatFunc ℚ) ^ ((c : ℤ) - b) *
        RatFunc.X ^ (((n₂ : ℤ) - 1 - 2 * f) * ((n₁ : ℤ) - 1 - 2 * e) +
            ((f : ℤ) - c) * ((f : ℤ) - c - 1) +
          -(((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b) + ((c : ℤ) - b) * ((c : ℤ) - b - 1))) *
        qBinom f ((f : ℤ) - c) * qFalling ((n₁ : ℤ) - 1 - e) ((f : ℤ) - c) *
        qBinom c ((c : ℤ) - b) * qFalling ((n₁ : ℤ) - 1 - a + c - b) ((c : ℤ) - b) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hsZ : (a : ℤ) + b = e + f := by exact_mod_cast hs
  rw [leftInverseEntrySum]
  symm
  rw [← Finset.sum_subset (s₁ := Finset.Icc b f) (s₂ := Finset.range n₂)]
  · refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨hbc, hcf⟩ := Finset.mem_Icc.1 hc
    have hg : c ≤ a + b ∧ a + b - c < n₁ := by omega
    have h1 : (a + b - c : ℤ) - e = f - c := by omega
    have h2 : (c : ℤ) + ((f : ℤ) - c) = f := by omega
    have h3 : (n₁ : ℤ) - 1 + ((f : ℤ) - c) - (a + b - c : ℤ) = n₁ - 1 - e := by omega
    have h4 : (b : ℤ) + ((c : ℤ) - b) = c := by omega
    have h5 : (n₁ : ℤ) - 1 + ((c : ℤ) - b) - a = n₁ - 1 - a + c - b := by omega
    have hE : ((n₂ : ℤ) - 1 - 2 * c - 2 * ((f : ℤ) - c)) *
          ((n₁ : ℤ) - 1 - 2 * (a + b - c : ℤ) + 2 * ((f : ℤ) - c)) +
          ((f : ℤ) - c) * ((f : ℤ) - c - 1) =
        ((n₂ : ℤ) - 1 - 2 * f) * ((n₁ : ℤ) - 1 - 2 * e) + ((f : ℤ) - c) * ((f : ℤ) - c - 1) := by
      linear_combination (-2 * ((n₂ : ℤ) - 1 - 2 * f)) * hsZ
    rw [if_pos hg, h1, h2, h3, h4, h5, hE, zpow_add₀ hX]
    ring
  · intro c hc
    rw [Finset.mem_range]
    have := Finset.mem_Icc.1 hc
    omega
  · intro c _ hc
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hc
    split_ifs with hg
    · rcases hc with hcb | hfc
      · rw [qBinom_of_neg _ ((c : ℤ) - b) (by omega)]
        ring
      · rw [qBinom_of_neg _ ((a + b - c : ℤ) - e) (by omega)]
        ring
    · rfl

theorem leftInverseEntryIdentity_of_reduced (H : LeftInverseEntryIdentityReduced) :
    LeftInverseEntryIdentity :=
  fun n₁ n₂ a b e f ha hb he hf hs =>
    (leftInverseEntrySum_eq_reduced n₁ n₂ a b e f ha hb he hf hs).trans
      (H n₁ n₂ a b e f ha hb he hf hs)

theorem reduced_of_leftInverseEntryIdentity (H : LeftInverseEntryIdentity) :
    LeftInverseEntryIdentityReduced :=
  fun n₁ n₂ a b e f ha hb he hf hs =>
    (leftInverseEntrySum_eq_reduced n₁ n₂ a b e f ha hb he hf hs).symm.trans
      (H n₁ n₂ a b e f ha hb he hf hs)

theorem leftInverseEntryIdentity_iff_reduced :
    LeftInverseEntryIdentity ↔ LeftInverseEntryIdentityReduced :=
  ⟨reduced_of_leftInverseEntryIdentity, leftInverseEntryIdentity_of_reduced⟩

theorem braidingLeftInverse_of_reduced (H : LeftInverseEntryIdentityReduced) :
    ∀ n₁ n₂ : ℕ, braiding false n₂ n₁ ∘ₗ braiding true n₁ n₂ = LinearMap.id :=
  braidingLeftInverse_of_entryIdentity (leftInverseEntryIdentity_of_reduced H)

end BraidingInverse


namespace BraidingInverse

open scoped TensorProduct

open QuantumSlTwo

theorem comp_eq_id_of_comp_eq_id {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    (hr : Module.finrank K V = Module.finrank K W) (f : V →ₗ[K] W) (g : W →ₗ[K] V)
    (hgf : g ∘ₗ f = LinearMap.id) : f ∘ₗ g = LinearMap.id := by
  have hinj : Function.Injective f := by
    intro x y hxy
    have := congrArg g hxy
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, hgf] at this
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).1 hinj
  ext1 y
  obtain ⟨x, rfl⟩ := hsurj y
  rw [LinearMap.comp_apply, ← LinearMap.comp_apply g f, hgf, LinearMap.id_apply,
    LinearMap.id_apply]

theorem finrank_weightRep_tensor_comm (n₁ n₂ : ℕ) :
    Module.finrank (RatFunc ℚ) (WeightRep (RatFunc ℚ) n₂ ⊗[RatFunc ℚ] WeightRep (RatFunc ℚ) n₁) =
      Module.finrank (RatFunc ℚ)
        (WeightRep (RatFunc ℚ) n₁ ⊗[RatFunc ℚ] WeightRep (RatFunc ℚ) n₂) := by
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, Module.finrank_fin_fun,
    Module.finrank_fin_fun, Nat.mul_comm]

theorem braidingRightInverse_of_left
    (h : ∀ n₁ n₂ : ℕ, braiding false n₂ n₁ ∘ₗ braiding true n₁ n₂ = LinearMap.id) :
    ∀ n₁ n₂ : ℕ, braiding true n₂ n₁ ∘ₗ braiding false n₁ n₂ = LinearMap.id := by
  intro n₁ n₂
  exact comp_eq_id_of_comp_eq_id (finrank_weightRep_tensor_comm n₁ n₂) _ _ (h n₂ n₁)

end BraidingInverse


noncomputable section

namespace BraidingInverse

open QuantumSlTwo

theorem reduced_term_eq (n₁ n₂ a b e m k : ℕ) (hs : a + b = e + (b + m)) :
    (-1 : RatFunc ℚ) ^ (((b + k : ℕ) : ℤ) - b) *
        RatFunc.X ^ (((n₂ : ℤ) - 1 - 2 * ((b + m : ℕ) : ℤ)) * ((n₁ : ℤ) - 1 - 2 * e) +
            (((b + m : ℕ) : ℤ) - ((b + k : ℕ) : ℤ)) *
              (((b + m : ℕ) : ℤ) - ((b + k : ℕ) : ℤ) - 1) +
          -(((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b) +
            (((b + k : ℕ) : ℤ) - b) * (((b + k : ℕ) : ℤ) - b - 1))) *
        qBinom ((b + m : ℕ) : ℤ) (((b + m : ℕ) : ℤ) - ((b + k : ℕ) : ℤ)) *
        qFalling ((n₁ : ℤ) - 1 - e) (((b + m : ℕ) : ℤ) - ((b + k : ℕ) : ℤ)) *
        qBinom ((b + k : ℕ) : ℤ) (((b + k : ℕ) : ℤ) - b) *
        qFalling ((n₁ : ℤ) - 1 - a + ((b + k : ℕ) : ℤ) - b) (((b + k : ℕ) : ℤ) - b) =
      RatFunc.X ^ (((n₂ : ℤ) - 1 - 2 * ((b : ℤ) + m)) * ((n₁ : ℤ) - 1 - 2 * e) -
          ((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b)) *
        ((-1) ^ k *
          RatFunc.X ^ (((m : ℤ) - k) * ((m : ℤ) - k - 1) - (k : ℤ) * ((k : ℤ) - 1)) *
          qBinom ((b : ℤ) + k) k * qBinom ((b : ℤ) + m) ((m : ℤ) - k) *
          qFalling (((n₁ : ℤ) - 1 - e) - m + k) k *
          qFalling ((n₁ : ℤ) - 1 - e) ((m : ℤ) - k)) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hsZ : (a : ℤ) + b = e + (b + m) := by exact_mod_cast hs
  push_cast
  have e1 : (b : ℤ) + k - b = k := by ring
  have e2 : (b : ℤ) + m - (b + k) = (m : ℤ) - k := by ring
  have e3 : (n₁ : ℤ) - 1 - a + (b + k) - b = ((n₁ : ℤ) - 1 - e) - m + k := by
    linear_combination -1 * hsZ
  rw [e1, e2, e3, zpow_natCast]
  have hE : ((n₂ : ℤ) - 1 - 2 * ((b : ℤ) + m)) * ((n₁ : ℤ) - 1 - 2 * e) +
        ((m : ℤ) - k) * ((m : ℤ) - k - 1) +
        -(((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b) + (k : ℤ) * ((k : ℤ) - 1)) =
      ((n₂ : ℤ) - 1 - 2 * ((b : ℤ) + m)) * ((n₁ : ℤ) - 1 - 2 * e) -
          ((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b) +
        (((m : ℤ) - k) * ((m : ℤ) - k - 1) - (k : ℤ) * ((k : ℤ) - 1)) := by ring
  rw [hE, zpow_add₀ hX]
  ring

theorem leftInverseEntryIdentityReduced : LeftInverseEntryIdentityReduced := by
  intro n₁ n₂ a b e f _ha _hb _he _hf hs
  rcases lt_or_ge f b with hfb | hbf
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, if_neg (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m, f = b + m := ⟨f - b, by omega⟩
  have hIcc : Finset.Icc b (b + m) = (Finset.range (m + 1)).map (addLeftEmbedding b) := by
    ext c
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
    constructor
    · intro h
      exact ⟨c - b, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hIcc, Finset.sum_map]
  simp only [addLeftEmbedding_apply]
  rw [Finset.sum_congr rfl fun k _ => reduced_term_eq n₁ n₂ a b e m k hs, ← Finset.mul_sum,
    QBinomial.entrySum_minus_plus (Int.natCast_nonneg b)]
  by_cases hm : m = 0
  · subst hm
    have hae : a = e := by omega
    subst hae
    rw [if_pos rfl, if_pos ⟨rfl, rfl⟩, mul_one]
    push_cast
    rw [show ((n₂ : ℤ) - 1 - 2 * ((b : ℤ) + 0)) * ((n₁ : ℤ) - 1 - 2 * a) -
      ((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b) = 0 by ring, zpow_zero]
  · rw [if_neg hm, if_neg (by omega), mul_zero]

end BraidingInverse

namespace QuantumSlTwo

theorem braiding_false_comp_braiding_true (n₁ n₂ : ℕ) :
    braiding false n₂ n₁ ∘ₗ braiding true n₁ n₂ = LinearMap.id :=
  BraidingInverse.braidingLeftInverse_of_reduced BraidingInverse.leftInverseEntryIdentityReduced
    n₁ n₂

theorem braiding_true_comp_braiding_false (n₁ n₂ : ℕ) :
    braiding true n₂ n₁ ∘ₗ braiding false n₁ n₂ = LinearMap.id :=
  BraidingInverse.braidingRightInverse_of_left braiding_false_comp_braiding_true n₁ n₂

end QuantumSlTwo
