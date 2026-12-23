import Canon.Other.Proofs.Lemmas.Subfactor.Corner
import Canon.Other.Proofs.Lemmas.Subfactor.MinimalProjection

/-!
# Central projections and packing in a finite dimensional ⋆-algebra

In a finite dimensional complex ⋆-algebra with a faithful trace every class of minimal
projections has a central projection, the sum of the members of the class in a partition of the
unit. A family of projections of total trace at most one can be packed orthogonally up to an error
that is small when their central traces are close to scalars.

## Main results

* `Canon.Subfactor.exists_centralPartition`
* `Canon.Subfactor.exists_centralTrace_packing`
-/

noncomputable section

open scoped ComplexOrder

namespace Canon.Subfactor

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- The trace of a projection is a non-negative real number. -/
theorem trace_projection_eq_re {τ : A →ₗ[ℂ] ℂ} (hτ : ∀ x, x ≠ 0 → 0 < τ (star x * x)) {p : A}
    (hp : IsStarProjection p) : τ p = ((τ p).re : ℂ) ∧ 0 ≤ (τ p).re ∧ (p ≠ 0 → 0 < (τ p).re) := by
  by_cases h0 : p = 0
  · simp [h0]
  · have h := hτ p h0
    rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at h
    obtain ⟨hre, him⟩ := Complex.pos_iff.1 h
    exact ⟨Complex.ext (by simp) (by simp [← him]), hre.le, fun _ => hre⟩

omit [Algebra ℂ A] in
/-- The sum of a subfamily of mutually orthogonal projections is a projection, absorbed by the
whole sum. -/
theorem isStarProjection_sum_of_orthogonal {ι : Type*} [Fintype ι] {q : ι → A}
    (hq : ∀ i, IsStarProjection (q i)) (hort : ∀ i j, i ≠ j → q i * q j = 0) (F : Finset ι) :
    IsStarProjection (∑ i ∈ F, q i) ∧ (∑ i, q i) * ∑ i ∈ F, q i = ∑ i ∈ F, q i := by
  have hfix : ∀ (G : Finset ι) i, i ∈ G → (∑ j ∈ G, q j) * q i = q i := fun G i hi => by
    rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ hj => hort j i hj)
      (fun h => absurd hi h), (hq i).isIdempotentElem.eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show (∑ i ∈ F, q i) * (∑ i ∈ F, q i) = ∑ i ∈ F, q i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => hfix F i hi
  · show star (∑ i ∈ F, q i) = ∑ i ∈ F, q i
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => (hq i).isSelfAdjoint.star_eq
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hfix Finset.univ i (Finset.mem_univ i)

variable [FiniteDimensional ℂ A] [StarModule ℂ A] {τ : A →ₗ[ℂ] ℂ}
  (hτ : ∀ x, x ≠ 0 → 0 < τ (star x * x)) (htr : ∀ x y, τ (x * y) = τ (y * x))

include hτ

open scoped Classical in
/-- Central projections belonging to the classes of minimal projections. -/
theorem exists_centralPartition :
    ∃ (S : Finset A) (c : A → A), (∀ s ∈ S, IsMinimalProjection s) ∧
      (∀ q, IsMinimalProjection q → ∃! s, s ∈ S ∧ ∃ v, star v * v = q ∧ v * star v = s) ∧
      (∀ s ∈ S, IsStarProjection (c s) ∧ c s ≠ 0 ∧ ∀ y, c s * y = y * c s) ∧
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → c s * c t = 0) ∧ ∑ s ∈ S, c s = 1 ∧
      ∀ q, IsMinimalProjection q → ∀ s ∈ S,
        c s * q = if ∃ v, star v * v = q ∧ v * star v = s then q else 0 := by
  obtain ⟨S, hS, hS'⟩ := exists_minimalProjection_representatives hτ
  obtain ⟨n, f, hf, hort, hsum⟩ := exists_isMinimalProjection_sum_eq (IsStarProjection.one A)
  let F : A → Finset (Fin n) := fun s =>
    Finset.univ.filter fun i => ∃ v, star v * v = f i ∧ v * star v = s
  let c : A → A := fun s => ∑ i ∈ F s, f i
  have hmin : ∀ q, IsMinimalProjection q → ∀ s ∈ S,
      c s * q = if ∃ v, star v * v = q ∧ v * star v = s then q else 0 := by
    intro q hq s hs
    have hne : ∀ i, f i * q ≠ 0 → ∃ v, star v * v = q ∧ v * star v = f i := fun i hi =>
      hq.exists_partialIsometry_of_ne_zero hτ (hf i) (x := 1)
        (by rw [mul_one]; exact hi)
    split_ifs with h
    · have hall : ∀ i ∉ F s, f i * q = 0 := fun i hi => by
        by_contra hne'
        exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, exists_partialIsometry_trans (hf i).1
          (hS s hs).1 (exists_partialIsometry_symm (hne i hne')) h⟩)
      calc c s * q = ∑ i ∈ F s, f i * q := Finset.sum_mul _ _ _
        _ = ∑ i, f i * q :=
          Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hall i hi
        _ = q := by rw [← Finset.sum_mul, hsum, one_mul]
    · rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun i hi => by_contra fun hne' => h ?_
      exact exists_partialIsometry_trans hq.1 (hS s hs).1 (hne i hne')
        (Finset.mem_filter.1 hi).2
  have hcproj : ∀ s, IsStarProjection (c s) := fun s =>
    (isStarProjection_sum_of_orthogonal (fun i => (hf i).1) hort (F s)).1
  have hcross : ∀ s ∈ S, ∀ y i j, i ∈ F s → j ∉ F s → f i * y * f j = 0 ∧ f j * y * f i = 0 := by
    intro s hs y i j hi hj
    refine ⟨by_contra fun hne => hj ?_, by_contra fun hne => hj ?_⟩
    · obtain ⟨v, hv, hv'⟩ := (hf j).exists_partialIsometry_of_ne_zero hτ (hf i) hne
      exact Finset.mem_filter.2 ⟨Finset.mem_univ j, exists_partialIsometry_trans (hf j).1
        (hS s hs).1 ⟨v, hv, hv'⟩ (Finset.mem_filter.1 hi).2⟩
    · obtain ⟨v, hv, hv'⟩ := (hf i).exists_partialIsometry_of_ne_zero hτ (hf j) hne
      exact Finset.mem_filter.2 ⟨Finset.mem_univ j, exists_partialIsometry_trans (hf j).1
        (hS s hs).1 (exists_partialIsometry_symm ⟨v, hv, hv'⟩)
        (Finset.mem_filter.1 hi).2⟩
  refine ⟨S, c, hS, hS', fun s hs => ⟨hcproj s, fun h => (hS s hs).2.1 ?_, fun y => ?_⟩,
    fun s hs t ht hst => ?_, ?_, hmin⟩
  · have := hmin s (hS s hs) s hs
    rwa [h, zero_mul, if_pos (exists_partialIsometry_refl (hS s hs).1), eq_comm] at this
  · have h1 : c s * y = c s * y * c s := by
      conv_lhs => rw [← mul_one (c s * y), ← hsum, Finset.mul_sum]
      rw [Finset.mul_sum (F s)]
      refine (Finset.sum_subset (Finset.subset_univ (F s)) fun j _ hj => ?_).symm
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_eq_zero fun i hi => (hcross s hs y i j hi hj).1
    have h2 : y * c s = c s * y * c s := by
      conv_lhs => rw [← one_mul (y * c s), ← hsum, Finset.sum_mul]
      rw [mul_assoc (c s), Finset.sum_mul (F s)]
      refine (Finset.sum_subset (Finset.subset_univ (F s)) fun j _ hj => ?_).symm
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_eq_zero fun i hi => by
        rw [← mul_assoc]; exact (hcross s hs y i j hi hj).2
    rw [h1, h2]
  · show c s * ∑ i ∈ F t, f i = 0
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hmin (f i) (hf i) s hs, if_neg fun h => hst ?_]
    exact (hS' (f i) (hf i)).unique ⟨hs, h⟩ ⟨ht, (Finset.mem_filter.1 hi).2⟩
  · refine Eq.trans ?_ hsum
    simp only [c, F, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨s, ⟨hs, hv⟩, huniq⟩ := hS' (f i) (hf i)
    rw [Finset.sum_eq_single s (fun t ht hts => if_neg fun h => hts (huniq t ⟨ht, h⟩))
      (fun h => absurd hs h), if_pos hv]

include htr

open scoped Classical in
/-- A family of projections of total trace at most one has central traces `z` and, for each
`ε > 0`, partial isometries from subprojections of its members with mutually orthogonal ranges,
the loss being bounded by the distance of the `z` from scalars. -/
theorem exists_centralTrace_packing (hone : τ 1 = 1) {r : ℕ} (P : Fin r → A)
    (hP : ∀ k, IsStarProjection (P k)) (hsum : ∑ k, (τ (P k)).re ≤ 1) :
    ∃ z : Fin r → A, (∀ k y, z k * y = y * z k) ∧ (∀ k, star (z k) = z k) ∧
      (∀ k y, 0 ≤ τ (z k * (star y * y)) ∧ τ (z k * (star y * y)) ≤ τ (star y * y)) ∧
      (∀ k, τ (z k) = τ (P k)) ∧ (∀ k, τ (z k * P k) = τ (z k * z k)) ∧
      ∀ ε > (0 : ℝ), ∃ w : Fin r → A,
        (∀ k, IsStarProjection (star (w k) * w k) ∧
          P k * (star (w k) * w k) = star (w k) * w k ∧
          (τ (P k)).re - (τ (star (w k) * w k)).re ≤
            ∑ j, (ε / 2 + ((τ (z j * z j)).re - (τ (P j)).re ^ 2) / (2 * ε))) ∧
        ∀ k k', k ≠ k' → star (w k) * w k' = 0 := by
  obtain ⟨S, c, hS, hS', hc, hcc, hc1, hcq⟩ := exists_centralPartition hτ
  have hcP : ∀ k, ∀ s ∈ S, IsStarProjection (c s * P k) := fun k s hs =>
    (hc s hs).1.mul (hP k) ((hc s hs).2.2 _)
  have hd : ∀ s ∈ S, τ (c s) = ((τ (c s)).re : ℂ) ∧ 0 < (τ (c s)).re := fun s hs =>
    ⟨(trace_projection_eq_re hτ (hc s hs).1).1,
      (trace_projection_eq_re hτ (hc s hs).1).2.2 (hc s hs).2.1⟩
  let g : Fin r → A → ℝ := fun k s => (τ (c s * P k)).re / (τ (c s)).re
  have hgd : ∀ k, ∀ s ∈ S, g k s * (τ (c s)).re = (τ (c s * P k)).re := fun k s hs =>
    div_mul_cancel₀ _ (hd s hs).2.ne'
  have hgcast : ∀ k, ∀ s ∈ S, (g k s : ℂ) * τ (c s) = τ (c s * P k) := fun k s hs => by
    rw [(hd s hs).1, ← Complex.ofReal_mul, hgd k s hs,
      ← (trace_projection_eq_re hτ (hcP k s hs)).1]
  have hg0 : ∀ k, ∀ s ∈ S, 0 ≤ g k s := fun k s hs =>
    div_nonneg (trace_projection_eq_re hτ (hcP k s hs)).2.1 (hd s hs).2.le
  have hg1 : ∀ k, ∀ s ∈ S, g k s ≤ 1 := fun k s hs => by
    have h := (trace_projection_eq_re hτ
      ((hc s hs).1.mul (hP k).one_sub ((hc s hs).2.2 _))).2.1
    rw [mul_sub, mul_one, map_sub, Complex.sub_re, sub_nonneg] at h
    exact (div_le_one (hd s hs).2).2 h
  have hpos : ∀ s ∈ S, ∀ y, 0 ≤ τ (c s * (star y * y)) := fun s hs y => by
    rw [show τ (c s * (star y * y)) = τ (star (y * c s) * (y * c s)) by
      rw [star_mul, (hc s hs).1.isSelfAdjoint.star_eq,
        show c s * star y * (y * c s) = c s * (star y * y) * c s by noncomm_ring, htr (_ * _) (c s),
        ← mul_assoc (c s) (c s), (hc s hs).1.isIdempotentElem.eq]]
    rcases eq_or_ne (y * c s) 0 with h | h
    · simp [h]
    · exact (hτ _ h).le
  have hresolve : ∀ x, τ x = ∑ s ∈ S, τ (c s * x) := fun x => by
    rw [← map_sum, ← Finset.sum_mul, hc1, one_mul]
  let z : Fin r → A := fun k => ∑ s ∈ S, (g k s : ℂ) • c s
  have hzτ : ∀ k x, τ (z k * x) = ∑ s ∈ S, (g k s : ℂ) * τ (c s * x) := fun k x => by
    simp only [z, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul]
  have hcz : ∀ k, ∀ s ∈ S, c s * z k = (g k s : ℂ) • c s := fun k s hs => by
    simp only [z, Finset.mul_sum, mul_smul_comm]
    rw [Finset.sum_eq_single s (fun t ht hts => by rw [hcc s hs t ht hts.symm, smul_zero])
      (fun h => absurd hs h), (hc s hs).1.isIdempotentElem.eq]
  have hzz : ∀ k, τ (z k * z k) = ((∑ s ∈ S, g k s ^ 2 * (τ (c s)).re : ℝ) : ℂ) := fun k => by
    rw [hzτ, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hcz k s hs, map_smul, smul_eq_mul]
    conv_lhs => rw [(hd s hs).1]
    push_cast
    ring
  refine ⟨z, fun k y => ?_, fun k => ?_, fun k y => ⟨?_, ?_⟩, fun k => ?_, fun k => ?_,
    fun ε hε => ?_⟩
  · simp only [z, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s hs => by
      rw [smul_mul_assoc, mul_smul_comm, (hc s hs).2.2]
  · simp only [z, star_sum, star_smul, Complex.star_def, Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun s hs => by rw [(hc s hs).1.isSelfAdjoint.star_eq]
  · rw [hzτ]
    exact Finset.sum_nonneg fun s hs =>
      mul_nonneg (Complex.zero_le_real.2 (hg0 k s hs)) (hpos s hs y)
  · rw [hzτ, hresolve (star y * y)]
    refine Finset.sum_le_sum fun s hs => ?_
    exact mul_le_of_le_one_left (hpos s hs y)
      (by exact_mod_cast hg1 k s hs)
  · rw [← mul_one (z k), hzτ, hresolve (P k)]
    exact Finset.sum_congr rfl fun s hs => by rw [mul_one, hgcast k s hs]
  · rw [hzτ, hzτ]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hcz k s hs, map_smul, smul_eq_mul, hgcast k s hs]
  -- packing
  choose n q hq hqort hqsum using fun k => exists_isMinimalProjection_sum_eq (hP k)
  obtain ⟨m, f, hf, hfort, hfsum⟩ := exists_isMinimalProjection_sum_eq (IsStarProjection.one A)
  let cls : A → A → Prop := fun x s => ∃ v, star v * v = x ∧ v * star v = s
  let src : A → Finset (Σ k, Fin (n k)) := fun s =>
    Finset.univ.filter fun i => cls (q i.1 i.2) s
  let tgt : A → Finset (Fin m) := fun s => Finset.univ.filter fun j => cls (f j) s
  have hex : ∀ s, ∃ K ⊆ src s, K.card = min (src s).card (tgt s).card ∧
      ∃ π : (Σ k, Fin (n k)) → Option (Fin m),
        ∀ i ∈ K, ∃ j ∈ tgt s, π i = some j ∧ ∀ i' ∈ K, π i' = some j → i' = i := by
    intro s
    obtain ⟨K, hK, hKc⟩ := Finset.exists_subset_card_eq (min_le_left (src s).card (tgt s).card)
    obtain ⟨J, hJ, hJc⟩ := Finset.exists_subset_card_eq (min_le_right (src s).card (tgt s).card)
    let e := Finset.equivOfCardEq (hKc.trans hJc.symm)
    refine ⟨K, hK, hKc, fun i => if h : i ∈ K then some (e ⟨i, h⟩ : Fin m) else none,
      fun i hi => ⟨e ⟨i, hi⟩, hJ (e ⟨i, hi⟩).2, by simp [hi], fun i' hi' h => ?_⟩⟩
    simp only [hi', dite_true, Option.some.injEq] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h) : (⟨i', hi'⟩ : K) = ⟨i, hi⟩)
  choose K hKsub hKcard π hπ using hex
  have hcl : ∀ i : Σ k, Fin (n k), ∃ s, s ∈ S ∧ cls (q i.1 i.2) s := fun i =>
    (hS' _ (hq i.1 i.2)).exists
  choose σ hσ hσcls using hcl
  have hσuniq : ∀ i, ∀ s ∈ S, cls (q i.1 i.2) s → σ i = s := fun i s hs h =>
    (hS' _ (hq i.1 i.2)).unique ⟨hσ i, hσcls i⟩ ⟨hs, h⟩
  let kept : Finset (Σ k, Fin (n k)) := Finset.univ.filter fun i => i ∈ K (σ i)
  have htarget : ∀ i ∈ kept, ∃ v, star v * v = q i.1 i.2 ∧ ∃ j, π (σ i) i = some j ∧
      f j * v = v ∧ ∀ i' ∈ kept, π (σ i') i' = some j → i' = i := by
    intro i hi
    have hi' := (Finset.mem_filter.1 hi).2
    obtain ⟨j, hj, hπj, huniq⟩ := hπ (σ i) i hi'
    have hj' : cls (f j) (σ i) := (Finset.mem_filter.1 hj).2
    obtain ⟨v, hv, hv'⟩ := exists_partialIsometry_trans (hq i.1 i.2).1 (hf j).1
      (hσcls i) (exists_partialIsometry_symm hj')
    obtain ⟨v, hv, -, -, hjv⟩ := exists_supported_partialIsometry (hq i.1 i.2).1 (hf j).1 hv hv'
    refine ⟨v, hv, j, hπj, hjv, fun i₂ hi₂ h₂ => ?_⟩
    have hi₂' := (Finset.mem_filter.1 hi₂).2
    obtain ⟨j₂, hj₂, hπ₂, -⟩ := hπ (σ i₂) i₂ hi₂'
    rw [h₂, Option.some.injEq] at hπ₂
    subst hπ₂
    have hs : σ i₂ = σ i := (hS' _ (hf j)).unique
      ⟨hσ i₂, (Finset.mem_filter.1 hj₂).2⟩ ⟨hσ i, hj'⟩
    exact huniq i₂ (hs ▸ hi₂') (hs ▸ h₂)
  choose! v hv hjv using htarget
  have hvv : ∀ i ∈ kept, ∀ i' ∈ kept,
      star (v i) * v i' = if i = i' then q i.1 i.2 else 0 := by
    intro i hi i' hi'
    split_ifs with h
    · rw [← h, hv i hi]
    · obtain ⟨a, -, ha, huniq⟩ := hjv i hi
      obtain ⟨b, hb, hb', -⟩ := hjv i' hi'
      have hne : a ≠ b := fun he => h (huniq i' hi' (he ▸ hb)).symm
      rw [← ha, ← hb', star_mul, (hf a).1.isSelfAdjoint.star_eq, mul_assoc,
        ← mul_assoc (f a), hfort _ _ hne, zero_mul, mul_zero]
  let keptAt : ∀ k, Finset (Fin (n k)) := fun k =>
    Finset.univ.filter fun a => (⟨k, a⟩ : Σ k, Fin (n k)) ∈ kept
  let w : Fin r → A := fun k => ∑ a ∈ keptAt k, v ⟨k, a⟩
  have hww : ∀ k, star (w k) * w k = ∑ a ∈ keptAt k, q k a := fun k => by
    simp only [w, star_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_eq_single a (fun b hb hba => ?_) (fun h => absurd ha h),
      hvv _ (Finset.mem_filter.1 ha).2 _ (Finset.mem_filter.1 ha).2, if_pos rfl]
    rw [hvv _ (Finset.mem_filter.1 hb).2 _ (Finset.mem_filter.1 ha).2,
      if_neg fun h : (⟨k, b⟩ : Σ k, Fin (n k)) = ⟨k, a⟩ =>
        hba (eq_of_heq (Sigma.mk.inj_iff.1 h).2)]
  refine ⟨w, fun k => ?_, fun k k' hkk => ?_⟩
  swap
  · simp only [w, star_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    rw [hvv _ (Finset.mem_filter.1 hb).2 _ (Finset.mem_filter.1 ha).2,
      if_neg fun h => hkk (Sigma.mk.inj_iff.1 h).1]
  obtain ⟨hproj, hle⟩ := isStarProjection_sum_of_orthogonal (fun a => (hq k a).1) (hqort k)
    (keptAt k)
  rw [hqsum k] at hle
  refine ⟨hww k ▸ hproj, hww k ▸ hle, ?_⟩
  let u : (Σ k, Fin (n k)) → ℝ := fun i => (τ (q i.1 i.2)).re
  have hu0 : ∀ i, 0 ≤ u i := fun i => (trace_projection_eq_re hτ (hq i.1 i.2).1).2.1
  have hu : ∀ i, ∀ s ∈ S, cls (q i.1 i.2) s → u i = (τ s).re := fun i s _ ⟨x, hx, hx'⟩ => by
    rw [← hx', htr, hx]
  -- the loss is the trace of the minimal projections left over
  have hloss : (τ (P k)).re - (τ (star (w k) * w k)).re ≤ ∑ i ∈ keptᶜ, u i := by
    rw [hww, ← hqsum k, map_sum, map_sum, Complex.re_sum, Complex.re_sum,
      ← Finset.sum_compl_add_sum (keptAt k), add_sub_cancel_right]
    refine le_trans
      (Finset.sum_map (keptAt k)ᶜ (Function.Embedding.sigmaMk (β := fun k => Fin (n k)) k) u).ge
      (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => hu0 i)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
    exact Finset.mem_compl.2 fun h => Finset.mem_compl.1 ha
      (Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩)
  refine hloss.trans ?_
  have hcount : ∀ s ∈ S, (∑ k, (τ (c s * P k)).re = (src s).card * (τ s).re) ∧
      (τ (c s)).re = (tgt s).card * (τ s).re := by
    intro s hs
    constructor
    · calc ∑ k, (τ (c s * P k)).re = ∑ k, ∑ a, if cls (q k a) s then (τ s).re else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← hqsum k, Finset.mul_sum, map_sum, Complex.re_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hcq _ (hq k a) s hs]
            split_ifs with h
            · exact hu ⟨k, a⟩ s hs h
            · simp
        _ = ∑ i : Σ k, Fin (n k), if cls (q i.1 i.2) s then (τ s).re else 0 :=
            (Fintype.sum_sigma fun i : Σ k, Fin (n k) =>
              if cls (q i.1 i.2) s then (τ s).re else 0).symm
        _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    · calc (τ (c s)).re = ∑ a, if cls (f a) s then (τ s).re else 0 := by
            rw [← mul_one (c s), ← hfsum, Finset.mul_sum, map_sum, Complex.re_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hcq _ (hf a) s hs]
            split_ifs with h
            · obtain ⟨x, hx, hx'⟩ := h
              rw [← hx', htr, hx]
            · simp
        _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hbound : ∀ s ∈ S, ∀ l, (τ (c s * P l)).re - (τ (P l)).re * (τ (c s)).re ≤
      (τ (c s)).re * (ε / 2 + (g l s - (τ (P l)).re) ^ 2 / (2 * ε)) := fun s hs l => by
    rw [← hgd l s hs, ← sub_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hd s hs).2.le
    have h2 : (ε / 2 + (g l s - (τ (P l)).re) ^ 2 / (2 * ε)) - (g l s - (τ (P l)).re) =
        (g l s - (τ (P l)).re - ε) ^ 2 / (2 * ε) := by
      field_simp
      ring
    linarith [div_nonneg (sq_nonneg (g l s - (τ (P l)).re - ε)) (by linarith : 0 ≤ 2 * ε)]
  calc ∑ i ∈ keptᶜ, u i
      = ∑ s ∈ S, ∑ i ∈ keptᶜ.filter (σ · = s), u i :=
        (Finset.sum_fiberwise_of_maps_to (fun i _ => hσ i) u).symm
    _ ≤ ∑ s ∈ S, ∑ l, (τ (c s)).re * (ε / 2 + (g l s - (τ (P l)).re) ^ 2 / (2 * ε)) := ?_
    _ = _ := ?_
  · refine Finset.sum_le_sum fun s hs => ?_
    have hset : keptᶜ.filter (σ · = s) = src s \ K s := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ,
        true_and, kept, src]
      exact ⟨fun ⟨h, he⟩ => ⟨he ▸ hσcls i, he ▸ h⟩,
        fun ⟨h, hn⟩ => ⟨(hσuniq i s hs h).symm ▸ hn, hσuniq i s hs h⟩⟩
    rw [hset, Finset.sum_congr rfl fun i hi =>
      hu i s hs (Finset.mem_filter.1 (Finset.mem_sdiff.1 hi).1).2, Finset.sum_const,
      nsmul_eq_mul, Finset.card_sdiff_of_subset (hKsub s), hKcard]
    have hY : 0 ≤ ∑ l, (τ (c s)).re * (ε / 2 + (g l s - (τ (P l)).re) ^ 2 / (2 * ε)) :=
      Finset.sum_nonneg fun l _ => mul_nonneg (hd s hs).2.le (by positivity)
    rcases le_total (src s).card (tgt s).card with h | h
    · rw [min_eq_left h, Nat.sub_self, Nat.cast_zero, zero_mul]
      exact hY
    · rw [min_eq_right h, Nat.cast_sub h, sub_mul, ← (hcount s hs).1, ← (hcount s hs).2]
      have h1 : (∑ l, (τ (P l)).re) * (τ (c s)).re ≤ (τ (c s)).re :=
        mul_le_of_le_one_left (hd s hs).2.le hsum
      rw [Finset.sum_mul] at h1
      have h2 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hbound s hs l
      rw [Finset.sum_sub_distrib] at h2
      linarith
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hd1 : ∑ s ∈ S, (τ (c s)).re = 1 := by
      rw [← Complex.re_sum, ← map_sum, hc1, hone, Complex.one_re]
    have hd2 : ∑ s ∈ S, g l s * (τ (c s)).re = (τ (P l)).re := by
      rw [hresolve (P l), Complex.re_sum]
      exact Finset.sum_congr rfl fun s hs => hgd l s hs
    set t := (τ (P l)).re
    rw [hzz l, Complex.ofReal_re]
    calc ∑ s ∈ S, (τ (c s)).re * (ε / 2 + (g l s - t) ^ 2 / (2 * ε))
        = ε / 2 * ∑ s ∈ S, (τ (c s)).re + (∑ s ∈ S, g l s ^ 2 * (τ (c s)).re -
            2 * t * ∑ s ∈ S, g l s * (τ (c s)).re +
            t ^ 2 * ∑ s ∈ S, (τ (c s)).re) / (2 * ε) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
            Finset.sum_div]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ = _ := by rw [hd1, hd2]; ring

end Canon.Subfactor

end
