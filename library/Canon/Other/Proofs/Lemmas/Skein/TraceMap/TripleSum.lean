import Canon.Other.Proofs.Lemmas.Skein.TraceMap.TwoArcLink

/-!
# Links that differ by the three pairings of four points

If three links agree outside a region and join four points inside it by two arcs in the three
possible ways, their traces sum to zero: with `P` and `Q` the transports round the two loops of
the pairing that matches the outer arcs, this is `tr P * tr Q = tr (Q * P) + tr (Q⁻¹ * P)`.
-/

noncomputable section

open Set
open scoped MatrixGroups Manifold ContDiff

namespace Canon.Skein.IsTwoArcLink

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [PathConnectedSpace M] [T2Space M] {x₀ : M} {R : Type*} [CommRing R]
  {ρ : FundamentalGroup M x₀ →* SL(2, R)} {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
  {φ : C(X, M)} {U P : Set M} {L₁ L₂ L₃ : FramedLink I M} {a b c d : X}
  {α₁ β₁ α₂ β₂ α₃ β₃ : C(ℝ, X)}

omit [PathConnectedSpace M] [T2Space M] [SimplyConnectedSpace X] in
lemma subset_image (h : IsTwoArcLink φ U P L₁ a b c d α₁ β₁) : P ⊆ L₁.image := fun _ hx =>
  h.image_eq ▸ .inl hx

/-- If the outer arcs of the first link join the ends of each of its arcs, with loops `Q` and
`Q'` round the two components, then the second link goes round `Q'⁻¹ * Q` and the third round
`Q' * Q`. -/
theorem linkValue_of_outer {G V : Type*} [Group G] [CommMonoid V]
    {σ : FundamentalGroup M x₀ →* G} {τ : G → V} (hτ : IsLoopInvariant τ)
    (h₁ : IsTwoArcLink φ U P L₁ a b c d α₁ β₁) (h₂ : IsTwoArcLink φ U P L₂ a d c b α₂ β₂)
    (h₃ : IsTwoArcLink φ U P L₃ a c b d α₃ β₃) {Y Z : C(ℝ, M)}
    (hY : IsOuterArc P (φ '' {a, b, c, d}) (φ a) (φ b) Y)
    (hZ : IsOuterArc P (φ '' {a, b, c, d}) (φ c) (φ d) Z) :
    let Q := transport σ φ a b * (transport σ Y 0 1)⁻¹
    let Q' := transport σ φ a c * transport σ Z 0 1 * transport σ φ d a
    linkValue σ τ L₁ = partValue σ τ P L₁ * (τ Q * τ Q') ∧
      linkValue σ τ L₂ = partValue σ τ P L₁ * τ (Q'⁻¹ * Q) ∧
      linkValue σ τ L₃ = partValue σ τ P L₁ * τ (Q' * Q) := by
  set S := φ '' {a, b, c, d}
  have hset₂ : φ '' {a, d, c, b} = S :=
    congrArg (φ '' ·) (by ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto)
  have hset₃ : φ '' {a, c, b, d} = S :=
    congrArg (φ '' ·) (by ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto)
  have haS : φ a ∈ S := mem_image_of_mem φ (by simp)
  have hcS : φ c ∈ S := mem_image_of_mem φ (by simp)
  have hdS : φ d ∈ S := mem_image_of_mem φ (by simp)
  have hac : φ a ≠ φ c := fun e => h₁.disjoint.notMem_of_mem_left
    ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, by
      simpa [h₁.source_left, h₁.source_right] using e.symm⟩
  have had : φ a ≠ φ d := fun e => h₁.disjoint.notMem_of_mem_left
    ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, by
      simpa [h₁.source_left, h₁.target_right] using e.symm⟩
  have hbc : φ b ≠ φ c := fun e => h₁.disjoint.notMem_of_mem_left
    ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, by
      simpa [h₁.target_left, h₁.source_right] using e.symm⟩
  have hbd : φ b ≠ φ d := fun e => h₁.disjoint.notMem_of_mem_left
    ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, by
      simpa [h₁.target_left, h₁.target_right] using e.symm⟩
  set T := fun p q => transport σ φ p q with hT
  set A := transport σ Y 0 1
  set B := transport σ Z 0 1
  set r := partValue σ τ P L₁
  have e₁ : linkValue σ τ L₁ = r * (τ (T a b * A⁻¹) * τ (T a c * B * T d a)) := by
    rcases h₁.cases_value (ρ := σ) hτ with
      ⟨Y', Z', hY', hZ', e⟩ | ⟨Y', -, hY', -, -⟩ | ⟨Y', -, hY', -, -⟩
    · rw [e, hY.transport_unique hY', hZ.transport_unique hZ']
      congr 2
      · rw [← hτ.inv, mul_inv_rev, transport_inv φ, hτ.mul_comm]
      · rw [hτ.mul_comm (T a c * B), ← mul_assoc, transport_mul]
    · exact absurd (hY.reverse.target_eq_of_mem hY' hcS) hac.symm
    · exact absurd (hY.reverse.target_eq_of_mem hY' hdS) had.symm
  have e₂ : linkValue σ τ L₂ = r * τ (T a d * B⁻¹ * T c b * A⁻¹) := by
    have h₂' := h₂.cases_value (ρ := σ) hτ
    rw [hset₂] at h₂'
    rcases h₂' with ⟨Y', -, hY', -, -⟩ | ⟨Y', Z', hY', hZ', e⟩ | ⟨Y', -, hY', -, -⟩
    · exact absurd (hY.target_eq_of_mem hY' hdS) hbd.symm
    · rw [e, partValue_eq hτ h₂.subset_image h₁.subset_image,
        hZ.reverse.transport_unique hY', hY.reverse.transport_unique hZ',
        IsOuterArc.transport_reverse, IsOuterArc.transport_reverse]
    · exact absurd (hZ.reverse.target_eq_of_mem hY' (mem_image_of_mem φ (by simp))) hbc
  have e₃ : linkValue σ τ L₃ = r * τ (T a c * B * T d b * A⁻¹) := by
    have h₃' := h₃.cases_value (ρ := σ) hτ
    rw [hset₃] at h₃'
    rcases h₃' with ⟨Y', -, hY', -, -⟩ | ⟨Y', -, hY', -, -⟩ | ⟨Y', Z', hY', hZ', e⟩
    · exact absurd (hY.target_eq_of_mem hY' hcS) hbc.symm
    · exact absurd (hZ.target_eq_of_mem hY' (mem_image_of_mem φ (by simp))) hbd
    · rw [e, partValue_eq hτ h₃.subset_image h₁.subset_image,
        hZ.transport_unique hY', hY.reverse.transport_unique hZ',
        IsOuterArc.transport_reverse]
  have hd : T a d * B⁻¹ * T c b * A⁻¹ = (T a c * B * T d a)⁻¹ * (T a b * A⁻¹) := by
    simp only [hT, mul_inv_rev, transport_inv, mul_assoc]
    rw [← mul_assoc (transport σ φ c a), transport_mul]
  have hs : T a c * B * T d b * A⁻¹ = T a c * B * T d a * (T a b * A⁻¹) := by
    simp only [hT, mul_assoc]
    rw [← mul_assoc (transport σ φ d a), transport_mul]
  exact ⟨e₁, hd ▸ e₂, hs ▸ e₃⟩

/-- The sum vanishes if the outer arcs of the first link join the ends of each of its arcs. -/
lemma linkTrace_sum_of_outer (h₁ : IsTwoArcLink φ U P L₁ a b c d α₁ β₁)
    (h₂ : IsTwoArcLink φ U P L₂ a d c b α₂ β₂) (h₃ : IsTwoArcLink φ U P L₃ a c b d α₃ β₃)
    {Y Z : C(ℝ, M)} (hY : IsOuterArc P (φ '' {a, b, c, d}) (φ a) (φ b) Y)
    (hZ : IsOuterArc P (φ '' {a, b, c, d}) (φ c) (φ d) Z) :
    linkTrace ρ L₁ + linkTrace ρ L₂ + linkTrace ρ L₃ = 0 := by
  obtain ⟨e₁, e₂, e₃⟩ :=
    linkValue_of_outer (σ := ρ) isLoopInvariant_neg_slTrace h₁ h₂ h₃ hY hZ
  simp only [linkValue_neg_slTrace, neg_mul_neg] at e₁ e₂ e₃
  rw [e₁, e₂, e₃, slTrace_mul_slTrace]
  ring

omit [PathConnectedSpace M] [T2Space M] [SimplyConnectedSpace X] in
/-- The second arc may be run backwards. -/
lemma reverse_right (h : IsTwoArcLink φ U P L₁ a b c d α₁ β₁) :
    IsTwoArcLink φ U P L₁ a b d c α₁ (β₁.comp ⟨fun u => 1 - u, by fun_prop⟩) where
  source_left := h.source_left
  target_left := h.target_left
  source_right := by simpa using h.target_right
  target_right := by simpa using h.source_right
  image_eq := by
    rw [h.image_eq, ← ContinuousMap.comp_assoc, ContinuousMap.coe_comp (φ.comp β₁), image_comp]
    simp
  injOn_left := h.injOn_left
  injOn_right u hu v hv e := by
    have := h.injOn_right ⟨by linarith [hu.2], by linarith [hu.1]⟩
      ⟨by linarith [hv.2], by linarith [hv.1]⟩ (show φ.comp β₁ (1 - u) = φ.comp β₁ (1 - v) from e)
    linarith
  disjoint := by
    rw [← ContinuousMap.comp_assoc, ContinuousMap.coe_comp (φ.comp β₁), image_comp]
    simpa using h.disjoint
  mapsTo_left := h.mapsTo_left
  mapsTo_right u hu := h.mapsTo_right (x := 1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  ends_notMem := fun _ ⟨x, hx, e⟩ => h.ends_notMem ⟨x, by
    simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto, e⟩
  disjoint_outside := h.disjoint_outside
  isClosed := h.isClosed

/-- Three links that join four points in a region in the three possible ways and agree outside it
have traces that sum to zero. -/
theorem linkTrace_sum_eq_zero (h₁ : IsTwoArcLink φ U P L₁ a b c d α₁ β₁)
    (h₂ : IsTwoArcLink φ U P L₂ a d c b α₂ β₂) (h₃ : IsTwoArcLink φ U P L₃ a c b d α₃ β₃) :
    linkTrace ρ L₁ + linkTrace ρ L₂ + linkTrace ρ L₃ = 0 := by
  have hset : ∀ T : Set X, T = {a, b, c, d} → φ '' {a, b, c, d} = φ '' T :=
    fun T e => e ▸ rfl
  rcases h₁.cases (ρ := ρ) with ⟨Y, Z, hY, hZ, -⟩ | ⟨Y, Z, hY, hZ, -⟩ | ⟨Y, Z, hY, hZ, -⟩
  · exact linkTrace_sum_of_outer h₁ h₂ h₃ hY hZ
  · rw [hset {a, d, c, b} (by ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto)] at hY hZ
    rw [← linkTrace_sum_of_outer (ρ := ρ) h₂ h₁ h₃.reverse_right hZ.reverse hY.reverse]
    ring
  · rw [hset {a, c, b, d} (by ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto)] at hY hZ
    rw [← linkTrace_sum_of_outer (ρ := ρ) h₃ h₂.reverse_right h₁ hZ.reverse hY]
    ring

end Canon.Skein.IsTwoArcLink
