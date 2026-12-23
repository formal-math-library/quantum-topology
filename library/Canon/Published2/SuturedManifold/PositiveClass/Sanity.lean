import Canon.Lemmas.Links2.SuturedManifold.Carrier
import Canon.Published2.SuturedManifold.PositiveClass
import Canon.Sutured.DecomposingSurface.Sanity

/-!
# Tests for surfaces in the class of `R₊`

In the ball with one suture every horizontal disc that meets the annulus represents the class of
`R₊`. Two such discs together do not, and neither does the empty surface.
-/

namespace Published2.SuturedManifold.Test

open scoped Manifold ContDiff Topology
open Set Filter Manifold Sutured.Test

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o}

/-- A surface in the class of `R₊` meets every connected set that joins `R₊` to `R₋`. -/
theorem IsHomologousToRPlus.inter_nonempty {S : Set M} (h : IsHomologousToRPlus γ S) {K : Set M}
    (hK : IsPreconnected K) (hp : (K ∩ γ.rPlus).Nonempty) (hm : (K ∩ γ.rMinus).Nonempty) :
    (K ∩ S).Nonempty := by
  obtain ⟨-, -, n, hn, h1, h0, -⟩ := h
  by_contra hcon
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hcon
  obtain ⟨x, hx, hx'⟩ := hp
  obtain ⟨y, hy, hy'⟩ := hm
  have hc : ContinuousOn n K := fun z hz =>
    (continuousAt_const.congr ((hn z (disjoint_left.1 hcon hz)).mono fun _ h => h.symm)
      ).continuousWithinAt
  have := hK.constant hc hx hy
  rw [h1 x hx', h0 y hy'] at this
  norm_num at this

/-- A slab of the ball is connected. -/
theorem isPreconnected_slab (J : Set ℝ) (hJ : J.OrdConnected) :
    IsPreconnected {q : ClosedBall 3 | q.val 2 ∈ J} := by
  have hemb : Topology.IsInducing (ClosedBall.val : ClosedBall 3 → _) := ⟨rfl⟩
  rw [← hemb.isPreconnected_image]
  have himg : ClosedBall.val '' {q : ClosedBall 3 | q.val 2 ∈ J} =
      Metric.closedBall 0 1 ∩ {v | v 2 ∈ J} := by
    ext v
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨mem_closedBall_zero_iff.2 q.norm_val_le, hq⟩
    · rintro ⟨hv, hv'⟩
      exact ⟨ClosedBall.mk v (mem_closedBall_zero_iff.1 hv), hv', rfl⟩
  rw [himg]
  refine ((convex_closedBall _ _).inter ?_).isPreconnected
  exact hJ.convex.linear_preimage
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap

/-- The horizontal disc of the ball at the height `bandHeight c`. -/
def level (c : ℝ) : Set (ClosedBall 3) := {q | q.val 2 = bandHeight c}

theorem isProperSubmanifold_level (c : ℝ) : TopManifold.IsProperSubmanifold 3 2 (level c) := by
  have h := isProperSubmanifold_image_tube (isOpenEmbedding_sliceMap one_ne_zero c)
  have himg : sliceMap 1 c '' {p | p.2 = 0} = level c := by
    ext q
    constructor
    · rintro ⟨⟨x, t⟩, (rfl : t = 0), rfl⟩
      simp [sliceMap, level, val_slice_height]
    · intro h
      obtain ⟨x, rfl⟩ := exists_slice_eq_of_height h
      exact ⟨(x, 0), rfl, by simp [sliceMap]⟩
  rwa [himg] at h

theorem disjoint_level {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) :
    Disjoint (level c) ballSutured.surfaceR := by
  refine disjoint_left.2 fun q (hq : q.val 2 = bandHeight c) h => ?_
  have h1 : bandHeight 1 = (Real.sqrt 2)⁻¹ := by
    rw [bandHeight, one_pow, one_add_one_eq_two, one_div]
  have h2 := bandHeight_lt_iff.2 hc.2
  have h3 := bandHeight_lt_iff.2 hc.1
  rw [bandHeight_neg, h1] at h3
  rw [h1] at h2
  rcases h with h | h
  · have : (Real.sqrt 2)⁻¹ ≤ 1 * q.val 2 := h.2
    linarith
  · have : (Real.sqrt 2)⁻¹ ≤ -1 * q.val 2 := h.2
    linarith

/-- Near a point of the ball between the poles there are points of greater and of smaller height. -/
theorem frequently_height {q : ClosedBall 3} (hq : q.val 2 ^ 2 < 1) {S : Set (ClosedBall 3)}
    (hS : ∀ᶠ t in 𝓝[≠] q.val 2, ∀ y : ClosedBall 3, y.val 2 = t → y ∉ S) :
    (∃ᶠ y in 𝓝[Sᶜ] q, q.val 2 < y.val 2) ∧ ∃ᶠ y in 𝓝[Sᶜ] q, y.val 2 < q.val 2 := by
  have key : ∀ σ : ℝ, σ ^ 2 = 1 → ∃ f : ℝ → ClosedBall 3, Tendsto f (𝓝[>] 0) (𝓝[Sᶜ] q) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), (f t).val 2 = q.val 2 + t * (σ - q.val 2) := by
    intro σ hσ
    let v : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, σ]
    have hv : ‖v‖ = 1 := norm_eq_one_of_sum_sq (by simpa [v] using hσ)
    let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
      (1 - (projIcc 0 1 zero_le_one t : ℝ)) • q.val + (projIcc 0 1 zero_le_one t : ℝ) • v
    have hg : ∀ t, ‖g t‖ ≤ 1 := fun t => by
      have h0 := (projIcc (0 : ℝ) 1 zero_le_one t).2
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, hv, Real.norm_of_nonneg h0.1,
        Real.norm_of_nonneg (sub_nonneg.2 h0.2)]
      nlinarith [q.norm_val_le, h0.1, h0.2]
    let f : ℝ → ClosedBall 3 := fun t => ClosedBall.mk (g t) (hg t)
    have hf : Continuous f := Continuous.subtype_mk (by fun_prop) _
    have hf0 : f 0 = q := ClosedBall.ext (by
      show g 0 = q.val
      simp [g])
    have hval : ∀ᶠ t in 𝓝[>] (0 : ℝ), (f t).val 2 = q.val 2 + t * (σ - q.val 2) := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      show g t 2 = _
      simp only [g, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
      simp [v]
      ring
    have hσq : σ - q.val 2 ≠ 0 := fun h => by
      rw [← sub_eq_zero.1 h, hσ] at hq
      exact lt_irrefl _ hq
    refine ⟨f, tendsto_nhdsWithin_iff.2 ⟨hf0 ▸ hf.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩, hval⟩
    have ht : Tendsto (fun t : ℝ => q.val 2 + t * (σ - q.val 2)) (𝓝[>] 0) (𝓝[≠] q.val 2) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun t : ℝ => q.val 2 + t * (σ - q.val 2) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ⟨(show (0 : ℝ) < t from ht).ne', hσq⟩
    filter_upwards [ht.eventually hS, hval] with t h1 h2
    exact h1 _ h2
  have hlt : -1 < q.val 2 ∧ q.val 2 < 1 := abs_lt.1 (by
    rwa [← sq_lt_one_iff_abs_lt_one])
  constructor
  · obtain ⟨f, hf, h⟩ := key 1 (by norm_num)
    refine hf.frequently (Eventually.frequently ?_)
    filter_upwards [h, self_mem_nhdsWithin] with t h1 (ht : 0 < t)
    rw [h1]
    nlinarith
  · obtain ⟨f, hf, h⟩ := key (-1) (by norm_num)
    refine hf.frequently (Eventually.frequently ?_)
    filter_upwards [h, self_mem_nhdsWithin] with t h1 (ht : 0 < t)
    rw [h1]
    nlinarith

theorem bandHeight_one_eq : bandHeight 1 = (Real.sqrt 2)⁻¹ := by
  rw [bandHeight, one_pow, one_add_one_eq_two, one_div]

theorem level_lt_of_mem_rPlus {c : ℝ} (hc : c < 1) {q : ClosedBall 3} (h : q ∈ ballSutured.rPlus) :
    bandHeight c < q.val 2 := by
  have h1 : (Real.sqrt 2)⁻¹ ≤ 1 * q.val 2 := h.2
  have h2 := bandHeight_lt_iff.2 hc
  rw [bandHeight_one_eq] at h2
  linarith

theorem lt_level_of_mem_rMinus {c : ℝ} (hc : -1 < c) {q : ClosedBall 3}
    (h : q ∈ ballSutured.rMinus) : q.val 2 < bandHeight c := by
  have h1 : (Real.sqrt 2)⁻¹ ≤ -1 * q.val 2 := h.2
  have h2 := bandHeight_lt_iff.2 hc
  rw [bandHeight_neg, bandHeight_one_eq] at h2
  linarith

theorem sq_level_lt_one {c : ℝ} {q : ClosedBall 3} (hq : q ∈ level c) : q.val 2 ^ 2 < 1 := by
  rw [show q.val 2 = bandHeight c from hq, sq_lt_one_iff_abs_lt_one]
  exact abs_bandHeight_lt_one c

/-- A horizontal disc with boundary in the annulus represents the class of `R₊`. -/
theorem isHomologousToRPlus_level {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) :
    IsHomologousToRPlus ballSutured (level c) := by
  classical
  refine ⟨isProperSubmanifold_level c, disjoint_level hc,
    fun q => if bandHeight c < q.val 2 then 1 else 0, fun q hq => ?_, fun q hq => ?_,
    fun q hq => ?_, fun q hq => ⟨0, ?_, ?_, ?_⟩⟩
  · rcases lt_or_gt_of_ne (show q.val 2 ≠ bandHeight c from hq) with h | h
    · filter_upwards [continuous_height.continuousAt.eventually (gt_mem_nhds h)] with y hy
      rw [if_neg (not_lt.2 (show y.val 2 < bandHeight c from hy).le), if_neg (not_lt.2 h.le)]
    · filter_upwards [continuous_height.continuousAt.eventually (lt_mem_nhds h)] with y hy
      rw [if_pos (show bandHeight c < y.val 2 from hy), if_pos h]
  · exact if_pos (level_lt_of_mem_rPlus hc.2 hq)
  · exact if_neg (not_lt.2 (lt_level_of_mem_rMinus hc.1 hq).le)
  · refine Eventually.of_forall fun y => ?_
    by_cases h : bandHeight c < y.val 2
    exacts [.inr (if_pos h), .inl (if_neg h)]
  all_goals
    have hfr := frequently_height (sq_level_lt_one hq) (S := level c) (by
      filter_upwards [self_mem_nhdsWithin] with t ht y hy hy'
      exact ht (hy.symm.trans ((show y.val 2 = bandHeight c from hy').trans
        (show q.val 2 = bandHeight c from hq).symm)))
    rw [show q.val 2 = bandHeight c from hq] at hfr
  · exact hfr.2.mono fun y hy => if_neg (not_lt.2 hy.le)
  · exact hfr.1.mono fun y hy => if_pos hy

/-- The empty surface does not represent the class of `R₊` of the ball with one suture. -/
theorem not_isHomologousToRPlus_empty : ¬ IsHomologousToRPlus ballSutured ∅ := fun h => by
  have hK := isPreconnected_slab univ ordConnected_univ
  have hp : ballSutured.rPlus.Nonempty := ⟨band (1, 1), (band_mem_cap_one _).2 le_rfl⟩
  have hm : ballSutured.rMinus.Nonempty := ⟨band (1, -1), (band_mem_cap_neg _).2 le_rfl⟩
  obtain ⟨x, -, hx⟩ := IsHomologousToRPlus.inter_nonempty h hK
    (hp.imp fun q hq => ⟨mem_univ _, hq⟩) (hm.imp fun q hq => ⟨mem_univ _, hq⟩)
  exact hx

/-- Two parallel discs do not represent the class of `R₊`, however they are oriented. -/
theorem not_isHomologousToRPlus_two_levels {a b : ℝ} (ha : -1 < a) (hab : a < b) (hb : b < 1) :
    ¬ IsHomologousToRPlus ballSutured (level a ∪ level b) := by
  rintro ⟨-, -, n, hn, h1, h0, hS⟩
  have hlt := bandHeight_lt_iff.2 hab
  have hconst : ∀ J : Set ℝ, J.OrdConnected → bandHeight a ∉ J → bandHeight b ∉ J →
      ∀ x y : ClosedBall 3, x.val 2 ∈ J → y.val 2 ∈ J → n x = n y := by
    intro J hJ hJa hJb x y hx hy
    refine (isPreconnected_slab J hJ).constant (f := n) (fun z hz => ?_) hx hy
    refine (continuousAt_const.congr ((hn z ?_).mono fun _ h => h.symm)).continuousWithinAt
    rintro (h | h)
    · exact hJa ((show z.val 2 = bandHeight a from h) ▸ hz)
    · exact hJb ((show z.val 2 = bandHeight b from h) ▸ hz)
  obtain ⟨m, hm⟩ : ∃ m : ClosedBall 3, m.val 2 ∈ Ioo (bandHeight a) (bandHeight b) := by
    have h2 : bandHeight ((a + b) / 2) ∈ Ioo (bandHeight a) (bandHeight b) :=
      ⟨bandHeight_lt_iff.2 (by linarith), bandHeight_lt_iff.2 (by linarith)⟩
    exact ⟨band (1, (a + b) / 2), by rwa [val_band_two]⟩
  have htop : ∀ x : ClosedBall 3, bandHeight b < x.val 2 → n x = 1 := fun x hx => by
    have hp : band (1, 1) ∈ ballSutured.rPlus := (band_mem_cap_one _).2 le_rfl
    rw [← h1 _ hp]
    exact hconst (Ioi (bandHeight b)) ordConnected_Ioi (not_lt.2 hlt.le)
      (fun h => lt_irrefl _ (mem_Ioi.1 h)) _ _ hx
      (level_lt_of_mem_rPlus hb hp)
  have hbot : ∀ x : ClosedBall 3, x.val 2 < bandHeight a → n x = 0 := fun x hx => by
    have hp : band (1, -1) ∈ ballSutured.rMinus := (band_mem_cap_neg _).2 le_rfl
    rw [← h0 _ hp]
    exact hconst (Iio (bandHeight a)) ordConnected_Iio (fun h => lt_irrefl _ (mem_Iio.1 h))
      (not_lt.2 hlt.le) _ _ hx
      (lt_level_of_mem_rMinus ha hp)
  have hmid : ∀ x : ClosedBall 3, x.val 2 ∈ Ioo (bandHeight a) (bandHeight b) → n x = n m :=
    fun x hx => hconst _ ordConnected_Ioo (fun h => lt_irrefl _ h.1) (fun h => lt_irrefl _ h.2)
      _ _ hx hm
  have key : ∀ c : ℝ, c = a ∨ c = b → ∃ k, (∃ᶠ y in 𝓝[(level a ∪ level b)ᶜ] band (1, c),
      n y = k) ∧ (∃ᶠ y in 𝓝[(level a ∪ level b)ᶜ] band (1, c), n y = k + 1) := by
    intro c hc
    have hmem : band (1, c) ∈ level a ∪ level b := by
      rcases hc with rfl | rfl
      exacts [.inl (val_band_two _), .inr (val_band_two _)]
    obtain ⟨k, -, h⟩ := hS _ hmem
    exact ⟨k, h⟩
  have hca : ∀ᶠ y in 𝓝[(level a ∪ level b)ᶜ] band (1, a), n y = 0 ∨ n y = n m := by
    have h : (band (1, a)).val 2 < bandHeight b := by rwa [val_band_two]
    filter_upwards [nhdsWithin_le_nhds (continuous_height.continuousAt.eventually (gt_mem_nhds h)),
      self_mem_nhdsWithin] with y (hy : y.val 2 < bandHeight b) hy'
    rcases lt_trichotomy (y.val 2) (bandHeight a) with h | h | h
    exacts [.inl (hbot y h), (hy' (.inl h)).elim, .inr (hmid y ⟨h, hy⟩)]
  have hcb : ∀ᶠ y in 𝓝[(level a ∪ level b)ᶜ] band (1, b), n y = 1 ∨ n y = n m := by
    have h : bandHeight a < (band (1, b)).val 2 := by rwa [val_band_two]
    filter_upwards [nhdsWithin_le_nhds (continuous_height.continuousAt.eventually (lt_mem_nhds h)),
      self_mem_nhdsWithin] with y (hy : bandHeight a < y.val 2) hy'
    rcases lt_trichotomy (y.val 2) (bandHeight b) with h | h | h
    exacts [.inr (hmid y ⟨hy, h⟩), (hy' (.inr h)).elim, .inl (htop y h)]
  obtain ⟨k, hk, hk'⟩ := key a (.inl rfl)
  obtain ⟨l, hl, hl'⟩ := key b (.inr rfl)
  obtain ⟨y1, e1, e1'⟩ := (hk.and_eventually hca).exists
  obtain ⟨y2, e2, e2'⟩ := (hk'.and_eventually hca).exists
  obtain ⟨y3, e3, e3'⟩ := (hl.and_eventually hcb).exists
  obtain ⟨y4, e4, e4'⟩ := (hl'.and_eventually hcb).exists
  omega

/-- Some sutured manifold has a surface in the class of `R₊`. -/
theorem exists_isHomologousToRPlus :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : Sutured.SuturedManifold o) (S : Set X),
      S.Nonempty ∧ IsHomologousToRPlus γ S := by
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, ballSutured, level 0,
    ⟨band (1, 0), val_band_two _⟩, isHomologousToRPlus_level (by norm_num)⟩

/-- In some sutured manifold the class of `R₊` is not zero. -/
theorem exists_not_isHomologousToRPlus_empty :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : Sutured.SuturedManifold o),
      ¬ IsHomologousToRPlus γ ∅ :=
  ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, ballSutured,
    not_isHomologousToRPlus_empty⟩

/-- A surface that represents the class of `R₊` need not do so together with another surface. -/
theorem exists_not_isHomologousToRPlus_union :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : Sutured.SuturedManifold o) (S T : Set X),
      IsHomologousToRPlus γ S ∧ TopManifold.IsProperSubmanifold 3 2 T ∧
        Disjoint T (S ∪ γ.surfaceR) ∧ ¬ IsHomologousToRPlus γ (S ∪ T) := by
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, ballSutured, level 0,
    level (1 / 2), isHomologousToRPlus_level (by norm_num), isProperSubmanifold_level _,
    disjoint_union_right.2 ⟨disjoint_left.2 fun q hq hq' => ?_, disjoint_level (by norm_num)⟩,
    not_isHomologousToRPlus_two_levels (by norm_num) (by norm_num) (by norm_num)⟩
  have h := bandHeight_lt_iff.2 (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [← show q.val 2 = bandHeight (1 / 2) from hq, ← show q.val 2 = bandHeight 0 from hq'] at h
  exact lt_irrefl _ h

end Published2.SuturedManifold.Test
