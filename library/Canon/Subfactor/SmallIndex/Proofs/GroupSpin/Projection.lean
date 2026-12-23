import Canon.Subfactor.SmallIndex.Proofs.GroupSpin.Orbits

/-!
# A projection that tells a subfactor of five points from its dual

For every action on five points there is a fixed projection on the sites `0, 1` of trace `1/5`
orthogonal to the first two Jones projections: the projection onto the symmetric matrices with
zero diagonal and zero row sums. For a triply transitive action the algebra one step up has no
projection of trace `1/5` orthogonal to the shifted Jones projections, since there the blocks of
such a projection have rank `0` or `3` over the diagonal pairs and equal ranks over the others.

## Main results

* `Subfactor.GroupSpin.exists_fixedSpin_four_projection`: the projection.
* `Subfactor.GroupSpin.tr_ne_of_mem_fixedSpinOne_five`: there is none one step up.
-/

namespace Subfactor

namespace GroupSpin

open TensorTower

universe v

variable {G : Type v} [Group G] {n : ℕ}

/-- Two values as a configuration on the sites `0, 1`. -/
def pairEquiv (n : ℕ) : Fin n × Fin n ≃ Config n (Finset.range 2) where
  toFun a m := if m.1 = 0 then a.1 else a.2
  invFun p := (p ⟨0, by simp⟩, p ⟨1, by simp⟩)
  left_inv a := rfl
  right_inv p := funext fun m => by
    obtain ⟨m, hm⟩ := m
    obtain rfl | rfl : m = 0 ∨ m = 1 := by rw [Finset.mem_range] at hm; omega
    all_goals rfl

/-- Three values as a configuration on the sites `0, 1, 2`. -/
def tripleEquiv (n : ℕ) : Fin n × Fin n × Fin n ≃ Config n (Finset.range 3) where
  toFun a m := if m.1 = 0 then a.1 else if m.1 = 1 then a.2.1 else a.2.2
  invFun p := (p ⟨0, by simp⟩, p ⟨1, by simp⟩, p ⟨2, by simp⟩)
  left_inv a := rfl
  right_inv p := funext fun m => by
    obtain ⟨m, hm⟩ := m
    obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by rw [Finset.mem_range] at hm; omega
    all_goals rfl

/-- Twelve times the entries of the projection onto the symmetric matrices with zero diagonal
and zero row sums on five points. -/
def symWeight (a b c d : Fin 5) : ℤ :=
  if a = b ∨ c = d then 0
  else if (a = c ∧ b = d) ∨ (a = d ∧ b = c) then 3
  else if a = c ∨ a = d ∨ b = c ∨ b = d then -1 else 1

/-- The weights are invariant under all permutations. -/
theorem symWeight_perm (σ : Equiv.Perm (Fin 5)) (a b c d : Fin 5) :
    symWeight (σ a) (σ b) (σ c) (σ d) = symWeight a b c d := by
  simp [symWeight, EmbeddingLike.apply_eq_iff_eq]

/-- **A fixed projection of trace `1/5` orthogonal to the first two Jones projections.** -/
theorem exists_fixedSpin_four_projection (ρ : G →* Equiv.Perm (Fin 5)) :
    ∃ p ∈ fixedSpin ρ 4, p * p = p ∧ p * spinJones 5 1 = 0 ∧ p * spinJones 5 2 = 0 ∧
      tr p = (5 : ℂ)⁻¹ := by
  classical
  have hsq : ∀ a b c d, ∑ e, ∑ f, symWeight a b e f * symWeight e f c d =
      12 * symWeight a b c d := by decide +kernel
  have hrow : ∀ a b d, ∑ c, symWeight a b c d = 0 := by decide +kernel
  have hdiag : ∀ a b c, symWeight a b c c = 0 := by decide +kernel
  have htr : ∑ a, ∑ b, symWeight a b a b = 60 := by decide +kernel
  let v : Config 5 (Finset.range 2) → Fin 5 × Fin 5 := (pairEquiv 5).symm
  let x : Loc 5 (Finset.range 2) := Matrix.of fun p q =>
    (symWeight (v p).1 (v p).2 (v q).1 (v q).2 : ℂ) / 12
  have hx : ∀ p (c d : Fin 5), x p (pairEquiv 5 (c, d)) =
      (symWeight (v p).1 (v p).2 c d : ℂ) / 12 := fun p c d => by
    simp [x, v]
  refine ⟨of (Finset.range 2) x,
    (mem_fixedSpin_even_iff (m := 2)).2 ⟨x, fun g p q => ?_, rfl⟩, ?_, ?_, ?_, ?_⟩
  · show (symWeight (ρ g (v p).1) (ρ g (v p).2) (ρ g (v q).1) (ρ g (v q).2) : ℂ) / 12 = _
    rw [symWeight_perm]
    rfl
  · rw [← map_mul]
    congr 1
    funext p q
    rw [Matrix.mul_apply, ← (pairEquiv 5).sum_comp, Fintype.sum_prod_type]
    show ∑ e, ∑ f, (symWeight (v p).1 (v p).2 e f : ℂ) / 12 *
      ((symWeight e f (v q).1 (v q).2 : ℂ) / 12) =
        (symWeight (v p).1 (v p).2 (v q).1 (v q).2 : ℂ) / 12
    have h := congrArg (Int.cast (R := ℂ)) (hsq (v p).1 (v p).2 (v q).1 (v q).2)
    push_cast at h
    simp only [div_mul_div_comm, ← Finset.sum_div]
    rw [h]
    ring
  · rw [show spinJones 5 1 = avgProj 0 from spinJones_even 0,
      avgProj_eq_of (T := Finset.range 2) (a := 0) (by simp), ← map_mul]
    refine (congrArg (of _) ?_).trans (map_zero _)
    funext p q
    obtain ⟨⟨c', d'⟩, rfl⟩ := (pairEquiv 5).surjective q
    rw [Matrix.mul_apply, ← (pairEquiv 5).sum_comp, Fintype.sum_prod_type]
    have hag : ∀ c d : Fin 5, AgreeOff ({0} : Finset ℕ) (pairEquiv 5 (c, d))
        (pairEquiv 5 (c', d')) ↔ d = d' := fun c d => by
      refine ⟨fun h => h ⟨1, by simp⟩ (by simp), fun h m hm => ?_⟩
      simp only [Finset.mem_singleton] at hm
      simp [pairEquiv, hm, h]
    simp only [hx, Matrix.of_apply, hag, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, ← Finset.sum_mul, ← Finset.sum_div, Matrix.zero_apply]
    have h := congrArg (Int.cast (R := ℂ)) (hrow (v p).1 (v p).2 d')
    push_cast at h
    rw [h, zero_div, zero_mul]
  · rw [show spinJones 5 2 = matchProj 0 from spinJones_odd 0,
      matchProj_eq_of (T := Finset.range 2) (a := 0) (by simp) (by simp), ← map_mul]
    refine (congrArg (of _) ?_).trans (map_zero _)
    funext p q
    obtain ⟨⟨c, d⟩, rfl⟩ := (pairEquiv 5).surjective q
    rw [Matrix.mul_diagonal, hx, Matrix.zero_apply]
    show (symWeight (v p).1 (v p).2 c d : ℂ) / 12 * (if c = d then 1 else 0) = 0
    split_ifs with h
    · subst h
      simp [hdiag]
    · rw [mul_zero]
  · rw [tr_of, locTr, Matrix.trace, ← (pairEquiv 5).sum_comp, Fintype.sum_prod_type]
    show (∑ a, ∑ b, (symWeight a b a b : ℂ) / 12) / _ = _
    have h := congrArg (Int.cast (R := ℂ)) htr
    push_cast at h
    simp only [← Finset.sum_div, h, Fintype.card_congr (pairEquiv 5).symm, Fintype.card_prod,
      Fintype.card_fin]
    norm_num

/-- An entry of a matrix that commutes with the diagonal units of a site vanishes unless the
configurations agree at the site. -/
theorem apply_eq_zero_of_commute_siteUnit [NeZero n] {T : Finset ℕ} {a : ℕ} (ha : a ∈ T)
    {x : Loc n T} (h : ∀ k, siteUnit a k k * of T x = of T x * siteUnit a k k)
    {p q : Config n T} (hpq : p ⟨a, ha⟩ ≠ q ⟨a, ha⟩) : x p q = 0 := by
  have h' := h (p ⟨a, ha⟩)
  rw [siteUnit_diag_eq_of ha, ← map_mul, ← map_mul] at h'
  have h'' := congrFun (congrFun (of_injective T h') p) q
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, if_pos rfl, if_neg (Ne.symm hpq)] at h''
  simpa using h''

/-- The trace of an idempotent complex matrix is a natural number. -/
theorem exists_trace_eq_natCast {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (h : M * M = M) : ∃ r : ℕ, M.trace = r := by
  have h' : IsIdempotentElem (Matrix.toLin' M) := by
    show Matrix.toLin' M ∘ₗ Matrix.toLin' M = Matrix.toLin' M
    rw [← Matrix.toLin'_mul, h]
  exact ⟨_, (Matrix.trace_toLin'_eq M).symm.trans
    (LinearMap.IsIdempotentElem.isProj_range _ h').trace⟩

/-- **No fixed projection of trace `1/5` one step up**, for a triply transitive action. -/
theorem tr_ne_of_mem_fixedSpinOne_five (ρ : G →* Equiv.Perm (Fin 5))
    (h3 : ∀ a b c a' b' c' : Fin 5, a ≠ b → a ≠ c → b ≠ c → a' ≠ b' → a' ≠ c' → b' ≠ c' →
      ∃ g, ρ g a = a' ∧ ρ g b = b' ∧ ρ g c = c')
    {t : TensorTower 5} (ht : t ∈ fixedSpinOne ρ 5) (hsq : t * t = t)
    (h2 : t * spinJones 5 2 = 0) (h3' : t * spinJones 5 3 = 0) : tr t ≠ (5 : ℂ)⁻¹ := by
  classical
  intro htr
  obtain ⟨hfix, h0⟩ := mem_fixedSpinOne.1 ht
  unfold fixedSpin at hfix
  obtain ⟨hl, hinv⟩ := FixedTower.mem_level.1 hfix
  obtain ⟨hl', hc⟩ := (mem_spinLevel_odd (m := 2)).1 hl
  obtain ⟨x, rfl⟩ := mem_loc.1 hl'
  let e := tripleEquiv 5
  let Q : Fin 5 → Fin 5 → Matrix (Fin 5) (Fin 5) ℂ := fun a b =>
    Matrix.of fun c d => x (e (a, c, b)) (e (a, d, b))
  have hQinv : ∀ g a b c d, Q (ρ g a) (ρ g b) (ρ g c) (ρ g d) = Q a b c d := fun g a b c d => by
    have h := (permute_of_eq_self_iff (ρ g) x).1 (hinv g) (e (a, c, b)) (e (a, d, b))
    have he : ∀ u v w, permuteConfig (ρ g) _ (e (u, v, w)) = e (ρ g u, ρ g v, ρ g w) :=
      fun u v w => funext fun m => by
        simp only [permuteConfig_apply, e, tripleEquiv, Equiv.coe_fn_mk]
        split_ifs <;> rfl
    rw [he, he] at h
    exact h
  have hzero : ∀ a b c a' b' c', a ≠ a' ∨ b ≠ b' → x (e (a, c, b)) (e (a', c', b')) = 0 := by
    rintro a b c a' b' c' (h | h)
    · exact apply_eq_zero_of_commute_siteUnit (a := 0) (by simp) h0 h
    · exact apply_eq_zero_of_commute_siteUnit (a := 2) (by simp) hc h
  have hcol : ∀ a b c, Q a b c a = 0 := fun a b c => by
    rw [show spinJones 5 2 = matchProj 0 from spinJones_odd 0,
      matchProj_eq_of (T := Finset.range 3) (a := 0) (by simp) (by simp), ← map_mul,
      ← map_zero (of (n := 5) (Finset.range 3))] at h2
    have h := congrFun (congrFun (of_injective _ h2) (e (a, c, b))) (e (a, a, b))
    rw [Matrix.mul_diagonal] at h
    change Q a b c a * (if a = a then (1 : ℂ) else 0) = 0 at h
    simpa using h
  have hrow : ∀ a b c, ∑ d, Q a b c d = 0 := fun a b c => by
    rw [show spinJones 5 3 = avgProj 1 from spinJones_even 1,
      avgProj_eq_of (T := Finset.range 3) (a := 1) (by simp), ← map_mul,
      ← map_zero (of (n := 5) (Finset.range 3))] at h3'
    have h := congrFun (congrFun (of_injective _ h3') (e (a, c, b))) (e (a, c, b))
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type] at h
    have hag : ∀ u v w, AgreeOff ({1} : Finset ℕ) (e (u, v, w)) (e (a, c, b)) ↔
        u = a ∧ w = b := fun u v w => by
      refine ⟨fun h => ⟨h ⟨0, by simp⟩ (by simp), h ⟨2, by simp⟩ (by simp)⟩, ?_⟩
      rintro ⟨rfl, rfl⟩ m hm
      simp only [Finset.mem_singleton] at hm
      simp [e, tripleEquiv, hm]
    simp only [Fintype.sum_prod_type, Matrix.of_apply, hag, mul_ite, mul_zero, ite_and,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ← Finset.sum_mul, Matrix.zero_apply] at h
    exact (mul_eq_zero.1 h).resolve_right (by norm_num)
  have hmul : ∀ a b, Q a b * Q a b = Q a b := fun a b => by
    rw [← map_mul] at hsq
    funext c d
    have h := congrFun (congrFun (of_injective _ hsq) (e (a, c, b))) (e (a, d, b))
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single a,
      Fintype.sum_prod_type] at h
    · rw [Matrix.mul_apply]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h
      rw [Finset.sum_eq_single b]
      · rfl
      · exact fun j _ hj => by rw [hzero a b c a j i (Or.inr hj.symm), zero_mul]
      · simp
    · exact fun i _ hi => Finset.sum_eq_zero fun j _ => by
        rw [hzero a b c i j.2 j.1 (Or.inl hi.symm), zero_mul]
    · simp
  have hsum : ∑ a, ∑ b, (Q a b).trace = 25 := by
    rw [tr_of, locTr, Matrix.trace, ← e.sum_comp, Fintype.sum_prod_type,
      Fintype.card_congr e.symm, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at htr
    simp only [Fintype.sum_prod_type] at htr
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm] at htr
    change (∑ a, ∑ b, (Q a b).trace) / _ = _ at htr
    rw [div_eq_iff (by norm_num)] at htr
    rw [htr]
    norm_num
  have htrans : ∀ a b a' b' : Fin 5, a ≠ b → a' ≠ b' → ∃ g, ρ g a = a' ∧ ρ g b = b' := by
    intro a b a' b' hab hab'
    have hex : ∀ a b : Fin 5, ∃ c, a ≠ c ∧ b ≠ c := by decide
    obtain ⟨c, hac, hbc⟩ := hex a b
    obtain ⟨c', hac', hbc'⟩ := hex a' b'
    obtain ⟨g, h₁, h₂, -⟩ := h3 a b c a' b' c' hab hac hbc hab' hac' hbc'
    exact ⟨g, h₁, h₂⟩
  have htrQ : ∀ g a b, (Q (ρ g a) (ρ g b)).trace = (Q a b).trace := fun g a b => by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [← Equiv.sum_comp (ρ g)]
    exact Finset.sum_congr rfl fun c _ => hQinv g a b c c
  have hT : ∀ a b, (Q a b).trace = if a = b then (Q 0 0).trace else (Q 0 1).trace := by
    intro a b
    split_ifs with hab
    · subst hab
      have hex : ∀ a : Fin 5, ∃ b, a ≠ b := by decide
      obtain ⟨b, hb⟩ := hex a
      obtain ⟨g, hg, -⟩ := htrans 0 1 a b (by decide) hb
      rw [← htrQ g 0 0, hg]
    · obtain ⟨g, hg, hg'⟩ := htrans 0 1 a b (by decide) hab
      rw [← htrQ g 0 1, hg, hg']
  have hγ : ∀ c, c ≠ 0 → Q 0 0 c c = Q 0 0 1 1 := fun c hc => by
    obtain ⟨g, hg, hg'⟩ := htrans 0 1 0 c (by decide) hc.symm
    have h := hQinv g 0 0 1 1
    rwa [hg, hg'] at h
  have hδ : ∀ c d, c ≠ 0 → d ≠ 0 → c ≠ d → Q 0 0 c d = Q 0 0 1 2 := fun c d hc hd hcd => by
    obtain ⟨g, hg, hg', hg''⟩ :=
      h3 0 1 2 0 c d (by decide) (by decide) (by decide) hc.symm hd.symm hcd
    have h := hQinv g 0 0 1 2
    rwa [hg, hg', hg''] at h
  have hs := hrow 0 0 1
  rw [Fin.sum_univ_five, hcol 0 0 1, hδ 1 3 (by decide) (by decide) (by decide),
    hδ 1 4 (by decide) (by decide) (by decide)] at hs
  have hq := congrFun (congrFun (hmul 0 0) 1) 1
  rw [Matrix.mul_apply, Fin.sum_univ_five, hcol 0 0 1, hδ 1 3 (by decide) (by decide) (by decide),
    hδ 1 4 (by decide) (by decide) (by decide), hδ 2 1 (by decide) (by decide) (by decide),
    hδ 3 1 (by decide) (by decide) (by decide),
    hδ 4 1 (by decide) (by decide) (by decide)] at hq
  have hd : (Q 0 0).trace = 4 * Q 0 0 1 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_five, hcol 0 0 0,
      hγ 2 (by decide), hγ 3 (by decide), hγ 4 (by decide)]
    ring
  obtain ⟨r, hr⟩ := exists_trace_eq_natCast (hmul 0 1)
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hT a b] at hsum
  simp only [Fin.sum_univ_five, hd, hr] at hsum
  norm_num [Fin.ext_iff] at hsum
  have hcases : Q 0 0 1 1 * (4 * Q 0 0 1 1 - 3) = 0 := by
    linear_combination 3 * hq - (3 * Q 0 0 1 2 - Q 0 0 1 1) * hs
  rcases mul_eq_zero.1 hcases with h | h
  · rw [h] at hsum
    have hnat : 20 * r = 25 := by exact_mod_cast (by linear_combination hsum : (20 : ℂ) * r = 25)
    omega
  · rw [show Q 0 0 1 1 = 3 / 4 by linear_combination h / 4] at hsum
    have hnat : 20 * r = 10 := by exact_mod_cast (by linear_combination hsum : (20 : ℂ) * r = 10)
    omega

end GroupSpin

end Subfactor
