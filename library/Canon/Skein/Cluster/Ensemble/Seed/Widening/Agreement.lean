import Canon.Skein.Cluster.Ensemble.Seed


namespace ClusterAlgebra.Feed.SeedAgreement

open ClusterAlgebra

theorem mutateACluster_eq_printed {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (i : Feed I) (k : I) (x : I → K) :
    i.mutateACluster k x = fun a => if a = k then
      (x k)⁻¹ * (∏ b ∈ Finset.univ.filter (fun b => 0 < i.ε k b), x b ^ i.ε k b +
        ∏ b ∈ Finset.univ.filter (fun b => i.ε k b < 0), x b ^ (-i.ε k b))
      else x a := by
  have key : ∀ (y : K) (e : ℤ), y ^ e.toNat = if 0 < e then y ^ e else 1 := fun y e => by
    split_ifs with he
    · rw [← zpow_natCast, Int.toNat_of_nonneg he.le]
    · rw [Int.toNat_of_nonpos (not_lt.1 he), pow_zero]
  funext a
  by_cases ha : a = k
  · subst ha
    rw [Feed.mutateACluster, Function.update_self, if_pos rfl, Finset.prod_filter,
      Finset.prod_filter]
    congr 2
    · exact Finset.prod_congr rfl fun b _ => key _ _
    · exact Finset.prod_congr rfl fun b _ => (key _ _).trans (by simp only [Left.neg_pos_iff])
  · rw [Feed.mutateACluster, Function.update_of_ne ha, if_neg ha]

theorem mul_mutateACluster_self {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (i : Feed I) (k : I) (x : I → K) (hx : x k ≠ 0) :
    x k * i.mutateACluster k x k =
      ∏ b ∈ Finset.univ.filter (fun b => 0 < i.ε k b), x b ^ i.ε k b +
        ∏ b ∈ Finset.univ.filter (fun b => i.ε k b < 0), x b ^ (-i.ε k b) := by
  rw [ClusterAlgebra.Feed.SeedAgreement.mutateACluster_eq_printed]
  dsimp only
  rw [if_pos rfl, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]

theorem mutate_ε_eq_printed {I : Type*} [Fintype I] [DecidableEq I] (i : Feed I) (k a b : I)
    (ha : a ≠ k) (hb : b ≠ k) :
    (i.mutate k).ε a b =
      if i.ε a k * i.ε k b ≤ 0 then i.ε a b else i.ε a b + |i.ε a k| * i.ε k b := by
  have hab : ¬(a = k ∨ b = k) := fun h => h.elim ha hb
  simp only [Feed.mutate, Matrix.of_apply, if_neg hab]
  rcases le_total 0 (i.ε a k) with h1 | h1 <;> rcases le_total 0 (i.ε k b) with h2 | h2
  · rw [max_eq_left h1, max_eq_left h2, max_eq_right (neg_nonpos.2 h1),
      max_eq_right (neg_nonpos.2 h2), abs_of_nonneg h1]
    split_ifs with h
    · have : i.ε a k * i.ε k b = 0 := le_antisymm h (mul_nonneg h1 h2)
      linear_combination this
    · ring
  · rw [max_eq_left h1, max_eq_right h2, max_eq_right (neg_nonpos.2 h1),
      max_eq_left (neg_nonneg.2 h2), if_pos (mul_nonpos_of_nonneg_of_nonpos h1 h2)]
    ring
  · rw [max_eq_right h1, max_eq_left h2, max_eq_left (neg_nonneg.2 h1),
      max_eq_right (neg_nonpos.2 h2), if_pos (mul_nonpos_of_nonpos_of_nonneg h1 h2)]
    ring
  · rw [max_eq_right h1, max_eq_right h2, max_eq_left (neg_nonneg.2 h1),
      max_eq_left (neg_nonneg.2 h2), abs_of_nonpos h1]
    split_ifs with h
    · have : i.ε a k * i.ε k b = 0 := le_antisymm h (mul_nonneg_of_nonpos_of_nonpos h1 h2)
      linear_combination -this
    · ring

theorem isPrintedMutation_iff {I : Type*} [Fintype I] [DecidableEq I] {I' : Type*} [Fintype I']
    (i : Feed I) (i' : Feed I') (k : I) (μ : I ≃ I') :
    ((∀ a, i'.d (μ a) = i.d a) ∧ ∀ a b, i'.ε (μ a) (μ b) =
        if a = k ∨ b = k then -i.ε a b
        else if i.ε a k * i.ε k b ≤ 0 then i.ε a b else i.ε a b + |i.ε a k| * i.ε k b) ↔
      i.mutate k = ⟨i'.ε.submatrix μ μ, i'.d ∘ μ, fun a => i'.d_pos (μ a),
        fun a b => i'.skew (μ a) (μ b)⟩ := by
  have hε : ∀ a b, (i.mutate k).ε a b =
      if a = k ∨ b = k then -i.ε a b
      else if i.ε a k * i.ε k b ≤ 0 then i.ε a b else i.ε a b + |i.ε a k| * i.ε k b := by
    intro a b
    by_cases hab : a = k ∨ b = k
    · rw [if_pos hab]
      simp only [Feed.mutate, Matrix.of_apply, if_pos hab]
    · rw [if_neg hab]
      exact ClusterAlgebra.Feed.SeedAgreement.mutate_ε_eq_printed i k a b
        (fun h => hab (Or.inl h)) (fun h => hab (Or.inr h))
  constructor
  · rintro ⟨hd, hε'⟩
    refine Feed.ext ?_ ?_
    · ext a b
      rw [hε]
      exact (hε' a b).symm
    · funext a
      exact (hd a).symm
  · intro h
    refine ⟨fun a => ?_, fun a b => ?_⟩
    · have := congrFun (congrArg Feed.d h) a
      exact this.symm
    · exact (congrFun (congrFun (congrArg Feed.ε h) a) b).symm.trans (hε a b)

theorem mutate_mutate_and_mutateXCluster_mutateXCluster {I : Type*} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] (i : Feed I) (k : I) (x : I → K) (h₁ : 1 + x k ≠ 0)
    (h₂ : 1 + (x k)⁻¹ ≠ 0) :
    (i.mutate k).mutate k = i ∧
      (i.mutate k).mutateXCluster k (i.mutateXCluster k x) = x := by
  refine ⟨Feed.ext ?_ rfl, ?_⟩
  · ext a b
    by_cases hc : a = k ∨ b = k
    · simp only [Feed.mutate, Matrix.of_apply, if_pos hc, neg_neg]
    · have ha : a ≠ k := fun h => hc (Or.inl h)
      have hb : b ≠ k := fun h => hc (Or.inr h)
      simp only [Feed.mutate, Matrix.of_apply, ha, hb, or_self, if_false, true_or, or_true,
        if_true, neg_neg]
      ring
  · funext a
    by_cases ha : a = k
    · subst ha
      simp only [Feed.mutateXCluster, if_true, inv_inv]
    · have hε : (i.mutate k).ε a k = -i.ε a k := by
        simp only [Feed.mutate, Matrix.of_apply, or_true, if_true]
      by_cases h0 : i.ε a k = 0
      · simp only [Feed.mutateXCluster, if_neg ha, hε, h0, neg_zero, zpow_zero, mul_one]
      · have hf : 1 + x k ^ (-(i.ε a k).sign) ≠ 0 := by
          rcases lt_or_gt_of_ne h0 with h | h
          · rw [Int.sign_eq_neg_one_of_neg h, neg_neg, zpow_one]
            exact h₁
          · rw [Int.sign_eq_one_of_pos h, zpow_neg, zpow_one]
            exact h₂
        simp only [Feed.mutateXCluster, if_neg ha, if_true, hε, Int.sign_neg, neg_neg,
          inv_zpow', mul_assoc, ← zpow_add₀ hf, neg_add_cancel, zpow_zero, mul_one]

theorem relabel_eq_self_iff {I : Type*} [Fintype I] [DecidableEq I] (i : Feed I)
    (σ : Equiv.Perm I) :
    i.relabel σ = i ↔ (∀ a b, i.ε (σ a) (σ b) = i.ε a b) ∧ ∀ a, i.d (σ a) = i.d a := by
  constructor
  · intro h
    refine ⟨fun a b => ?_, fun a => ?_⟩
    · have := congrFun (congrFun (congrArg Feed.ε h) (σ a)) (σ b)
      simpa [Feed.relabel] using this.symm
    · have := congrFun (congrArg Feed.d h) (σ a)
      simpa [Feed.relabel] using this.symm
  · rintro ⟨hε, hd⟩
    refine Feed.ext (Matrix.ext fun a b => ?_) (funext fun a => ?_)
    · simpa [Feed.relabel] using (hε (σ.symm a) (σ.symm b)).symm
    · simpa [Feed.relabel] using (hd (σ.symm a)).symm

theorem prod_pow_toNat_eq_prod_filter {I : Type*} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] (i : Feed I) (k : I) (x : I → K) :
    ∏ b, x b ^ (i.ε k b).toNat =
        ∏ b ∈ Finset.univ.filter (fun b => 0 < i.ε k b), x b ^ i.ε k b ∧
      ∏ b, x b ^ (-i.ε k b).toNat =
        ∏ b ∈ Finset.univ.filter (fun b => i.ε k b < 0), x b ^ (-i.ε k b) := by
  have key : ∀ (y : K) (e : ℤ), y ^ e.toNat = if 0 < e then y ^ e else 1 := fun y e => by
    split_ifs with he
    · rw [← zpow_natCast, Int.toNat_of_nonneg he.le]
    · rw [Int.toNat_of_nonpos (not_lt.1 he), pow_zero]
  rw [Finset.prod_filter, Finset.prod_filter]
  exact ⟨Finset.prod_congr rfl fun b _ => key _ _,
    Finset.prod_congr rfl fun b _ => (key _ _).trans (by simp only [Left.neg_pos_iff])⟩

theorem mutateACluster_of_ne {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (i : Feed I) (k : I) (x : I → K) (a : I) (ha : a ≠ k) :
    i.mutateACluster k x a = x a :=
  Function.update_of_ne ha _ _

theorem max_form_eq_printed (e f g : ℤ) :
    e + max f 0 * max g 0 - max (-f) 0 * max (-g) 0 =
      if f * g ≤ 0 then e else e + |f| * g := by
  rcases le_total 0 f with h1 | h1 <;> rcases le_total 0 g with h2 | h2
  · rw [max_eq_left h1, max_eq_left h2, max_eq_right (neg_nonpos.2 h1),
      max_eq_right (neg_nonpos.2 h2), abs_of_nonneg h1]
    split_ifs with h
    · have : f * g = 0 := le_antisymm h (mul_nonneg h1 h2)
      linear_combination this
    · ring
  · rw [max_eq_left h1, max_eq_right h2, max_eq_right (neg_nonpos.2 h1),
      max_eq_left (neg_nonneg.2 h2), if_pos (mul_nonpos_of_nonneg_of_nonpos h1 h2)]
    ring
  · rw [max_eq_right h1, max_eq_left h2, max_eq_left (neg_nonneg.2 h1),
      max_eq_right (neg_nonpos.2 h2), if_pos (mul_nonpos_of_nonpos_of_nonneg h1 h2)]
    ring
  · rw [max_eq_right h1, max_eq_right h2, max_eq_left (neg_nonneg.2 h1),
      max_eq_left (neg_nonneg.2 h2), abs_of_nonpos h1]
    split_ifs with h
    · have : f * g = 0 := le_antisymm h (mul_nonneg_of_nonpos_of_nonpos h1 h2)
      linear_combination -this
    · ring

theorem max_form_eq_half_form (e f g : ℤ) :
    e + max f 0 * max g 0 - max (-f) 0 * max (-g) 0 = e + (|f| * g + f * |g|) / 2 := by
  have h : |f| * g + f * |g| = 2 * (max f 0 * max g 0 - max (-f) 0 * max (-g) 0) := by
    rcases le_total 0 f with h1 | h1 <;> rcases le_total 0 g with h2 | h2
    · rw [max_eq_left h1, max_eq_left h2, max_eq_right (neg_nonpos.2 h1),
        max_eq_right (neg_nonpos.2 h2), abs_of_nonneg h1, abs_of_nonneg h2]
      ring
    · rw [max_eq_left h1, max_eq_right h2, max_eq_right (neg_nonpos.2 h1),
        max_eq_left (neg_nonneg.2 h2), abs_of_nonneg h1, abs_of_nonpos h2]
      ring
    · rw [max_eq_right h1, max_eq_left h2, max_eq_left (neg_nonneg.2 h1),
        max_eq_right (neg_nonpos.2 h2), abs_of_nonpos h1, abs_of_nonneg h2]
      ring
    · rw [max_eq_right h1, max_eq_right h2, max_eq_left (neg_nonneg.2 h1),
        max_eq_left (neg_nonneg.2 h2), abs_of_nonpos h1, abs_of_nonpos h2]
      ring
  rw [h, Int.mul_ediv_cancel_left _ two_ne_zero]
  ring

theorem isPrintedMutation_iff_eq_relabel_mutate {I : Type*} [Fintype I] [DecidableEq I]
    (i i' : Feed I) (k : I) (μ : Equiv.Perm I) :
    ((∀ a, i'.d (μ a) = i.d a) ∧ ∀ a b, i'.ε (μ a) (μ b) =
        if a = k ∨ b = k then -i.ε a b
        else if i.ε a k * i.ε k b ≤ 0 then i.ε a b else i.ε a b + |i.ε a k| * i.ε k b) ↔
      i' = (i.mutate k).relabel μ := by
  rw [ClusterAlgebra.Feed.SeedAgreement.isPrintedMutation_iff i i' k μ]
  constructor
  · intro h
    refine Feed.ext (Matrix.ext fun a b => ?_) (funext fun a => ?_)
    · have := congrFun (congrFun (congrArg Feed.ε h) (μ.symm a)) (μ.symm b)
      simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
      simp only [Feed.relabel, Matrix.submatrix_apply]
      exact this.symm
    · have := congrFun (congrArg Feed.d h) (μ.symm a)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
      simp only [Feed.relabel, Function.comp_apply]
      exact this.symm
  · rintro rfl
    refine Feed.ext (Matrix.ext fun a b => ?_) (funext fun a => ?_)
    · simp only [Feed.relabel, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    · simp only [Feed.relabel, Function.comp_apply, Equiv.symm_apply_apply]

theorem mutate_mutate {I : Type*} [Fintype I] [DecidableEq I] (i : Feed I) (k : I) :
    (i.mutate k).mutate k = i := by
  refine Feed.ext ?_ rfl
  ext a b
  by_cases hc : a = k ∨ b = k
  · simp only [Feed.mutate, Matrix.of_apply, if_pos hc, neg_neg]
  · have ha : a ≠ k := fun h => hc (Or.inl h)
    have hb : b ≠ k := fun h => hc (Or.inr h)
    simp only [Feed.mutate, Matrix.of_apply, ha, hb, or_self, if_false, true_or, or_true,
      if_true, neg_neg]
    ring

end ClusterAlgebra.Feed.SeedAgreement
