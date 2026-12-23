/-
Tests for `Canon.Published3.TotalPositivity`.
-/
import Canon.Published3.TotalPositivity
import Canon.FockGoncharov.HigherTeichmuller.PrincipalHom.Sanity
import Canon.Lemmas.Links3.TotalPositivity.Factor

namespace Published3.TotalPositivity.Sanity

open Matrix FockGoncharov Filter Topology

variable {m : ℕ}

/-! ### Totally positive elements -/

/-- The totally positive elements are closed under multiplication. -/
theorem isTotallyPositive_mul (g h : RealPGL m) (hg : IsTotallyPositive g)
    (hh : IsTotallyPositive h) : IsTotallyPositive (g * h) := by
  obtain ⟨A, rfl, hA⟩ := hg
  obtain ⟨B, rfl, hB⟩ := hh
  exact ⟨A * B, rfl, isTotallyPositive_matrix_mul hA hB⟩

/-- The class of a two by two matrix is totally positive exactly when the determinant is positive
and the four entries have one sign. -/
theorem isTotallyPositive_two_iff (A : GL (Fin 2) ℝ) :
    IsTotallyPositive (A : RealPGL 2) ↔
      0 < (A : Matrix (Fin 2) (Fin 2) ℝ).det ∧ 0 < A 0 0 * A 0 1 ∧ 0 < A 0 0 * A 1 0 ∧
        0 < A 0 0 * A 1 1 := by
  constructor
  · rintro ⟨B, hB, hpos⟩
    rw [isTotallyPositive_fin_two] at hpos
    rw [QuotientGroup.eq, GeneralLinearGroup.center_eq_range_scalar] at hB
    obtain ⟨u, hu⟩ := hB
    have hA : ∀ i j, A i j = B i j * u := fun i j => by
      have h := congrArg (fun g : GL (Fin 2) ℝ => (B * g) i j) hu
      simpa using h.symm
    have hu2 : (0 : ℝ) < u * u := mul_self_pos.2 u.ne_zero
    have hdet : (A : Matrix (Fin 2) (Fin 2) ℝ).det =
        (B : Matrix (Fin 2) (Fin 2) ℝ).det * (u * u) := by
      rw [det_fin_two, det_fin_two, hA, hA, hA, hA]
      ring
    refine ⟨hdet ▸ mul_pos hpos.2 hu2, ?_, ?_, ?_⟩ <;> rw [hA, hA, mul_mul_mul_comm] <;>
      exact mul_pos (mul_pos (hpos.1 _ _) (hpos.1 _ _)) hu2
  · rintro ⟨hdet, h1, h2, h3⟩
    rcases lt_trichotomy (A 0 0) 0 with h0 | h0 | h0
    · have hneg : ((A * GeneralLinearGroup.scalar (Fin 2) (-1) : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) = -A := by
        ext i j
        simp
      refine ⟨A * GeneralLinearGroup.scalar (Fin 2) (-1), QuotientGroup.mk_mul_of_mem _ ?_,
        isTotallyPositive_fin_two.2 ?_⟩
      · rw [GeneralLinearGroup.center_eq_range_scalar]
        exact ⟨-1, rfl⟩
      · rw [hneg, det_neg, Fintype.card_fin]
        refine ⟨fun i j => ?_, by simpa using hdet⟩
        rw [Matrix.neg_apply, neg_pos]
        fin_cases i <;> fin_cases j
        · exact h0
        · exact neg_of_mul_pos_right h1 h0.le
        · exact neg_of_mul_pos_right h2 h0.le
        · exact neg_of_mul_pos_right h3 h0.le
    · rw [h0, zero_mul] at h1
      exact absurd h1 (lt_irrefl _)
    · refine ⟨A, rfl, isTotallyPositive_fin_two.2 ⟨fun i j => ?_, hdet⟩⟩
      fin_cases i <;> fin_cases j
      · exact h0
      · exact pos_of_mul_pos_right h1 h0.le
      · exact pos_of_mul_pos_right h2 h0.le
      · exact pos_of_mul_pos_right h3 h0.le

/-- The neutral element is not totally positive: some minors vanish. -/
theorem not_isTotallyPositive_one : ¬ IsTotallyPositive (1 : RealPGL 2) := fun h => by
  have h1 := ((isTotallyPositive_two_iff 1).1 h).2.1
  simp at h1

/-- The totally positive elements are the classes of the products `uᵀ d v` with `u` and `v` totally
positive unitriangular and `d` diagonal with positive entries. -/
theorem isTotallyPositive_iff_factors (g : RealPGL m) :
    IsTotallyPositive g ↔ ∃ (A u v : GL (Fin m) ℝ) (d : Fin m → ℝ), (A : RealPGL m) = g ∧
      IsTotallyPositiveUnipotent u ∧ IsTotallyPositiveUnipotent v ∧ (∀ i, 0 < d i) ∧
      (A : Matrix (Fin m) (Fin m) ℝ) = (u : Matrix (Fin m) (Fin m) ℝ)ᵀ * diagonal d * v := by
  have hone : ∀ {u : Matrix (Fin m) (Fin m) ℝ}, (∀ i, u i i = 1) →
      u.IsTotallyPositiveUpperTriangular → u.det ≠ 0 := fun h hu => by
    rw [det_of_isUpperTriangular hu.1, Finset.prod_eq_one fun i _ => h i]
    exact one_ne_zero
  constructor
  · rintro ⟨A, rfl, hA⟩
    obtain ⟨u, v, d, hu₁, hu, hv₁, hv, hd, h⟩ := isTotallyPositive_iff_exists_factors.1 hA
    exact ⟨A, GeneralLinearGroup.mkOfDetNeZero u (hone hu₁ hu),
      GeneralLinearGroup.mkOfDetNeZero v (hone hv₁ hv), d, rfl, ⟨hu₁, hu⟩, ⟨hv₁, hv⟩, hd, h⟩
  · rintro ⟨A, u, v, d, rfl, hu, hv, hd, h⟩
    exact ⟨A, rfl, isTotallyPositive_iff_exists_factors.2 ⟨u, v, d, hu.1, hu.2, hv.1, hv.2, hd, h⟩⟩

/-- The principal homomorphism respects total positivity. -/
theorem isTotallyPositive_principalPGL (g : RealPGL 2) (hg : IsTotallyPositive g) :
    IsTotallyPositive (principalPGL m g : RealPGL m) := by
  obtain ⟨A, rfl, hA⟩ := hg
  rw [isTotallyPositive_fin_two] at hA
  exact ⟨principalHom m A, (PrincipalHomSanity.principalPGL_mk m A).symm,
    isTotallyPositive_iff_exists_factors.2 (PrincipalHomSanity.principalHom_positive m A hA.1 hA.2)⟩

/-- There are totally positive elements arbitrarily close to the neutral element. -/
theorem one_mem_closure_isTotallyPositive :
    (1 : RealPGL m) ∈ closure {g : RealPGL m | IsTotallyPositive g} := by
  refine mem_closure_of_tendsto
    ((QuotientGroup.continuous_mk.tendsto (1 : GL (Fin m) ℝ)).comp (tendsto_gaussGL m))
    ((eventually_gt_atTop 0).mono fun s hs => ⟨gaussGL m s, rfl, ?_⟩)
  rw [coe_gaussGL hs]
  exact isTotallyPositive_gauss hs

/-! ### Totally nonnegative flags -/

/-- It does not matter which frame is taken: a flag is totally nonnegative exactly when, for every
`k`, the minors of a given frame on its first `k` columns have one common sign. -/
theorem isTotallyNonnegative_mk_iff (A : GL (Fin m) ℝ) :
    IsTotallyNonnegative (A : RealFlag m) ↔ ∀ (k : ℕ) (hk : k ≤ m),
      (∀ r : Fin k → Fin m, StrictMono r →
        0 ≤ ((A : Matrix (Fin m) (Fin m) ℝ).submatrix r (Fin.castLE hk)).det) ∨
      ∀ r : Fin k → Fin m, StrictMono r →
        ((A : Matrix (Fin m) (Fin m) ℝ).submatrix r (Fin.castLE hk)).det ≤ 0 := by
  classical
  constructor
  · rintro ⟨B, hB, hpos⟩ k hk
    obtain ⟨t, -, h⟩ := exists_frameMinor_eq_mul hB hk
    rcases le_total 0 t with ht | ht
    · exact Or.inl fun r hr => (h r).ge.trans' (mul_nonneg (hpos k hk r hr) ht)
    · exact Or.inr fun r hr => (h r).le.trans (mul_nonpos_of_nonneg_of_nonpos (hpos k hk r hr) ht)
  · intro h
    obtain ⟨B, hB, hBs⟩ := exists_frame_sign A (fun k => if ∀ (hk : k ≤ m) (r : Fin k → Fin m),
      StrictMono r → 0 ≤ frameMinor (A : Matrix (Fin m) (Fin m) ℝ) hk r then 1 else -1)
      (fun k => by split_ifs <;> norm_num) (if_pos fun hk r _ => by simp [frameMinor])
    refine ⟨B, hB, fun k hk r hr => (hBs k hk r).ge.trans' ?_⟩
    split_ifs with hs
    · rw [mul_one]
      exact hs hk r hr
    · rw [mul_neg_one]
      exact neg_nonneg.2 (((h k hk).resolve_left fun h' => hs fun _ => h') r hr)

/-- The totally nonnegative part of the flag variety is the closure of its totally positive part,
the flags `u E⁻` with `u` totally positive unitriangular. -/
theorem setOf_isTotallyNonnegative_eq_closure :
    {F : RealFlag m | IsTotallyNonnegative F} =
      closure {F | ∃ u : GL (Fin m) ℝ, IsTotallyPositiveUnipotent u ∧ F = u • minusFlag m} := by
  refine Set.Subset.antisymm ?_ (closure_minimal ?_ ?_)
  · rintro _ ⟨A, rfl, hA⟩
    have h1 : Tendsto (fun s => ((gaussGL m s * A : GL (Fin m) ℝ) : RealFlag m)) atTop
        (𝓝 ((1 * A : GL (Fin m) ℝ) : RealFlag m)) :=
      (QuotientGroup.continuous_mk.tendsto _).comp ((tendsto_gaussGL m).mul_const A)
    rw [one_mul] at h1
    refine mem_closure_of_tendsto h1 ((eventually_gt_atTop 0).mono fun s hs =>
      (exists_frame_pos_iff _).1 ⟨_, rfl, fun k hk r hr => frameMinor_mul_pos ?_ hk (hA k hk) hr⟩)
    rw [coe_gaussGL hs]
    exact isTotallyPositive_gauss hs
  · intro F hF
    obtain ⟨A, hA, hpos⟩ := (exists_frame_pos_iff F).2 hF
    exact ⟨A, hA, fun k hk r hr => (hpos k hk r hr).le⟩
  · rw [← (QuotientGroup.isQuotientMap_mk _).isClosed_preimage]
    have h : QuotientGroup.mk ⁻¹' {F : RealFlag m | IsTotallyNonnegative F} =
        ⋂ (k : ℕ) (hk : k ≤ m), {A : GL (Fin m) ℝ | ∀ r : Fin k → Fin m, StrictMono r →
          0 ≤ ((A : Matrix (Fin m) (Fin m) ℝ).submatrix r (Fin.castLE hk)).det} ∪
        {A | ∀ r : Fin k → Fin m, StrictMono r →
          ((A : Matrix (Fin m) (Fin m) ℝ).submatrix r (Fin.castLE hk)).det ≤ 0} := by
      ext A
      simp only [Set.mem_iInter]
      exact isTotallyNonnegative_mk_iff A
    rw [h]
    have hc : ∀ {k : ℕ} (hk : k ≤ m) (r : Fin k → Fin m), Continuous fun A : GL (Fin m) ℝ =>
        ((A : Matrix (Fin m) (Fin m) ℝ).submatrix r (Fin.castLE hk)).det := fun hk r =>
      (Units.continuous_val.matrix_submatrix _ _).matrix_det
    refine isClosed_iInter fun k => isClosed_iInter fun hk => IsClosed.union ?_ ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun r => isClosed_iInter fun _ => isClosed_le continuous_const (hc hk r)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun r => isClosed_iInter fun _ => isClosed_le (hc hk r) continuous_const

/-- Totally positive matrices act on the totally nonnegative flags. -/
theorem isTotallyNonnegative_smul (A : GL (Fin m) ℝ)
    (hA : (A : Matrix (Fin m) (Fin m) ℝ).IsTotallyPositive) (F : RealFlag m)
    (hF : IsTotallyNonnegative F) : IsTotallyNonnegative (A • F) := by
  obtain ⟨x, rfl, hx⟩ := hF
  exact ⟨A * x, rfl, fun k hk r hr => (frameMinor_mul_pos hA hk (hx k hk) hr).le⟩

/-- The standard flag and the opposite flag are totally nonnegative. -/
theorem isTotallyNonnegative_plusFlag :
    IsTotallyNonnegative (plusFlag m) ∧ IsTotallyNonnegative (minusFlag m) := by
  refine ⟨⟨1, rfl, fun k hk r hr => minor_one_nonneg hr (Fin.strictMono_castLE hk)⟩, ?_⟩
  rw [GarsideBaxter.HigherTeichmuller.minusFlag_eq, isTotallyNonnegative_mk_iff]
  intro k hk
  obtain ⟨t, ht⟩ : ∃ t, t + k = m := ⟨m - k, by omega⟩
  have h := fun r => windowMinor_eq_frameMinor (1 : GL (Fin m) ℝ) ht r
  have hw : ∀ r : Fin k → Fin m, StrictMono r → 0 ≤ GarsideBaxter.HigherTeichmuller.windowMinor
      ((1 : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r t ht.le := fun r hr =>
    minor_one_nonneg hr (GarsideBaxter.HigherTeichmuller.strictMono_window _)
  rw [one_mul] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k))) with hs | hs
  · refine Or.inl fun r hr => (hw r hr).trans_eq ?_
    rw [h, hs, Units.val_one, Int.cast_one, one_mul]
    rfl
  · refine Or.inr fun r hr => neg_nonneg.1 ((hw r hr).trans_eq ?_)
    rw [h, hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    rfl

/-- In the plane a flag is a line, and it is totally nonnegative when it does not pass through the
interior of the second and the fourth quadrant. -/
theorem isTotallyNonnegative_two_iff (A : GL (Fin 2) ℝ) :
    IsTotallyNonnegative (A : RealFlag 2) ↔ 0 ≤ A 0 0 * A 1 0 := by
  rw [isTotallyNonnegative_mk_iff]
  constructor
  · intro h
    have h1 := h 1 (by norm_num)
    simp only [det_fin_one, submatrix_apply] at h1
    rcases h1 with h1 | h1
    · exact mul_nonneg (h1 (fun _ => 0) (Subsingleton.strictMono _))
        (h1 (fun _ => 1) (Subsingleton.strictMono _))
    · exact mul_nonneg_of_nonpos_of_nonpos (h1 (fun _ => 0) (Subsingleton.strictMono _))
        (h1 (fun _ => 1) (Subsingleton.strictMono _))
  · intro h k hk
    interval_cases k
    · exact Or.inl fun r _ => by simp
    · simp only [det_fin_one, submatrix_apply]
      have hr : ∀ r : Fin 1 → Fin 2, A (r 0) 0 = A 0 0 ∨ A (r 0) 0 = A 1 0 := fun r =>
        (Fin.exists_fin_two.1 ⟨r 0, rfl⟩).imp (fun e => by rw [e]) fun e => by rw [e]
      rcases mul_nonneg_iff.1 h with h1 | h1
      · exact Or.inl fun r _ => (hr r).elim (fun e => h1.1.trans_eq e.symm) fun e =>
          h1.2.trans_eq e.symm
      · exact Or.inr fun r _ => (hr r).elim (fun e => e.trans_le h1.1) fun e => e.trans_le h1.2
    · have hid : ∀ r : Fin 2 → Fin 2, StrictMono r → r = id := fun r hr => by
        have h3 : r 0 < r 1 := hr (by decide)
        funext i
        fin_cases i
        · change r 0 = 0
          omega
        · change r 1 = 1
          omega
      rcases le_total 0 ((A : Matrix (Fin 2) (Fin 2) ℝ).submatrix id (Fin.castLE hk)).det with
        h1 | h1
      · exact Or.inl fun r hr => hid r hr ▸ h1
      · exact Or.inr fun r hr => hid r hr ▸ h1

end Published3.TotalPositivity.Sanity
