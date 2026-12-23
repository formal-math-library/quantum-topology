/-
Tests for saddle connections and leaves.
-/
import Canon.Lemmas.Links2.HalfTranslation.DescentLeaves
import Canon.Lemmas.Links2.HalfTranslation.LinearTorus
import Canon.Published2.HalfTranslation.Trajectory.Sanity
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Tests for saddle connections and leaves

The segment between two punctures of the plane is a saddle connection, in every direction, and there
is none from a puncture to itself. The horizontal lines of the plane are not closed, those of the
square torus are, and the lines of slope `√2` give the torus a minimal foliation.
-/

namespace Published2.HalfTranslation.LeafSanity

open Filter Set Complex
open Links.HalfTranslation
open TrajectorySanity
open scoped Topology

/-- A horizontal segment of the plane is `s ↦ ± s + c`. -/
theorem exists_eq_of_isHorizontal {J : Set ℝ} (hJ : IsPreconnected J) (hJ' : Preperfect J)
    {γ : ℝ → ℂ} (hγ : plane.IsHorizontal J γ) :
    ∃ (σ : ℤˣ) (c : ℂ), ∀ s ∈ J, γ s = ((σ : ℤ) : ℂ) * s + c := by
  simpa using exists_eq_of_isStraight hJ hJ' (isHorizontal_iff_isStraight.1 hγ)

/-- A vertical segment of the plane is `s ↦ ± s i + c`. -/
theorem exists_eq_of_isVertical {J : Set ℝ} (hJ : IsPreconnected J) (hJ' : Preperfect J)
    {γ : ℝ → ℂ} (hγ : plane.IsVertical J γ) :
    ∃ (σ : ℤˣ) (c : ℂ), ∀ s ∈ J, γ s = ((σ : ℤ) : ℂ) * (s * I) + c := by
  have h : (Circle.exp (Real.pi / 2) : ℂ) = I := by simp [Complex.exp_pi_div_two_mul_I]
  simpa only [h] using exists_eq_of_isStraight hJ hJ' ((isVertical_iff_isStraight h).1 hγ)

/-- The puncture of the plane without the origin is the only special point. -/
theorem specialPoints_punctured :
    specialPoints (Subtype.val : {z : ℂ // z ≠ 0} → ℂ) ∅ = {0} := by
  ext z
  simp [specialPoints]

/-- The special points of a transverse pair of measured foliations are those that have prongs. -/
theorem exists_prongs_of_mem_specialPoints {S Sbar : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] {ι : S → Sbar} (F : Surface.TransverseMeasuredFoliations ι) {q : Sbar}
    (hq : q ∈ specialPoints ι F.singular) : ∃ p, 1 ≤ p ∧ HasProngs F.charts ι q p := by
  obtain ⟨p, h, hp, -, hq⟩ := F.prongs q hq
  exact ⟨p, hp, h, hq⟩

/-- The plane without the points of `s`, with the inclusion as natural chart. -/
def outside (s : Set ℂ) (hs : IsClosed s) : FlatStructure {z : ℂ // z ∉ s} where
  t2Space := inferInstance
  singular := ∅
  charts := {e | ∀ w, e w = w}
  eventually_notMem_singular x := Eventually.of_forall fun _ => notMem_empty _
  exists_chart x _ := by
    have : Nonempty ↥sᶜ := ⟨x⟩
    exact ⟨hs.isOpen_compl.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, fun _ => rfl,
      mem_univ x⟩
  compatible e he e' he' x _ := ⟨1, 0, Eventually.of_forall fun w => by simp [he w, he' w]⟩
  prongs q hq := absurd hq (notMem_empty q)

/-- The segment between two punctures of the plane is a saddle connection, in every direction. -/
theorem exists_isSaddleConnection_plane (u : Circle) :
    ∃ γ, (∀ t ∈ Ioo (0 : ℝ) 1, (γ t : ℂ) = t * u) ∧
    (outside {0, (u : ℂ)} (toFinite _).isClosed).IsSaddleConnection Subtype.val 0 1 γ := by
  classical
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, (t * u : ℂ) ∉ ({0, (u : ℂ)} : Set ℂ) := fun t ht h => by
    rcases h with h | h
    · exact ht.1.ne' (by simpa [u.coe_ne_zero] using h)
    · exact ht.2.ne (by simpa [u.coe_ne_zero] using h)
  let γ : ℝ → {z : ℂ // z ∉ ({0, (u : ℂ)} : Set ℂ)} := fun t =>
    if ht : (t * u : ℂ) ∉ ({0, (u : ℂ)} : Set ℂ) then ⟨t * u, ht⟩ else
      ⟨2⁻¹ * u, by simp⟩
  have hγ : ∀ t ∈ Ioo (0 : ℝ) 1, (γ t : ℂ) = t * u := fun t ht => by
    simp only [γ, dif_pos (hmem t ht)]
  have hc : Continuous fun s : ℝ => (s * u : ℂ) := continuous_ofReal.mul continuous_const
  refine ⟨γ, hγ, one_pos, ⟨u, fun t ht => ?_⟩, ⟨0, by simp [specialPoints], ?_⟩, u,
    by simp [specialPoints], ?_⟩
  · obtain ⟨e, he, hx⟩ :=
      (outside {0, (u : ℂ)} (toFinite _).isClosed).exists_chart (γ t) (notMem_empty _)
    have ht' : Tendsto γ (𝓝[Ioo 0 1] t) (𝓝 (γ t)) := by
      rw [tendsto_subtype_rng, hγ t ht]
      exact ((hc.tendsto t).mono_left nhdsWithin_le_nhds).congr'
        (eventually_mem_nhdsWithin.mono fun s hs => (hγ s hs).symm)
    refine ⟨e, he, 1, 0, ?_⟩
    filter_upwards [ht'.eventually (e.open_source.mem_nhds hx), eventually_mem_nhdsWithin]
      with s h hs
    exact ⟨h, by simp [he (γ s), hγ s hs]⟩
  · refine ((hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using (hγ t ht).symm
  · refine ((hc.tendsto' 1 u (by simp)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using (hγ t ht).symm

/-- No straight segment of the plane returns to its starting point. -/
theorem not_isSaddleConnection_plane (a b : ℝ) (γ : ℝ → {z : ℂ // z ∉ ({0} : Set ℂ)}) :
    ¬ (outside {0} isClosed_singleton).IsSaddleConnection Subtype.val a b γ := by
  rintro ⟨hab, ⟨u, hγ⟩, ⟨p, hp, ha⟩, q, hq, hb⟩
  obtain rfl : p = 0 := by simpa [specialPoints, outside] using hp
  obtain rfl : q = 0 := by simpa [specialPoints, outside] using hq
  obtain ⟨σ, c, h⟩ := exists_eq_of_isStraight (γ := fun s => γ s) isPreconnected_Ioo
    isOpen_Ioo.preperfect fun t ht => by
      obtain ⟨e, he, σ, c, hev⟩ := hγ t ht
      exact ⟨_, rfl, σ, c, hev.mono fun s hs => ⟨mem_univ _, (he _).symm.trans hs.2⟩⟩
  have hc : Continuous fun s : ℝ => ((σ : ℤ) : ℂ) * (s * u) + c := by fun_prop
  have ha' : ((σ : ℤ) : ℂ) * (a * u) + c = 0 :=
    tendsto_nhds_unique ((hc.tendsto a).mono_left nhdsWithin_le_nhds) (ha.congr' <| by
      filter_upwards [Ioo_mem_nhdsGT hab] with s hs using h s hs)
  have hb' : ((σ : ℤ) : ℂ) * (b * u) + c = 0 :=
    tendsto_nhds_unique ((hc.tendsto b).mono_left nhdsWithin_le_nhds) (hb.congr' <| by
      filter_upwards [Ioo_mem_nhdsLT hab] with s hs using h s hs)
  have : ((σ : ℤ) : ℂ) * ((a - b) * u) = 0 := by linear_combination ha' - hb'
  rw [mul_eq_zero, mul_eq_zero, or_iff_left u.coe_ne_zero] at this
  rcases this with h0 | h0
  · rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h0
  · exact hab.ne (ofReal_injective (sub_eq_zero.1 h0))

/-- No leaf of the plane is closed. -/
theorem not_isClosedLeaf_plane (γ : ℝ → ℂ) : ¬ plane.IsClosedLeaf γ := by
  rintro ⟨hγ, T, hT, hper⟩
  obtain ⟨σ, c, h⟩ := exists_eq_of_isHorizontal isPreconnected_univ isOpen_univ.preperfect hγ
  have h0 := hper 0
  rw [h _ (mem_univ _), h _ (mem_univ _), zero_add, ofReal_zero] at h0
  have : ((σ : ℤ) : ℂ) * T = 0 := by linear_combination h0
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h1
  · exact hT.ne' (ofReal_eq_zero.1 h1)

/-- The square torus has a closed leaf. -/
theorem exists_isClosedLeaf_torus : ∃ γ, (torus 0).IsClosedLeaf γ :=
  ((descends_torusCover 0).exists_isClosedLeaf_iff (isCoveringMap_torusCover 0)).2
    ⟨fun s => s, fun _ _ => ⟨_, rfl, 1, 0, Eventually.of_forall fun _ => ⟨mem_univ _, by simp⟩⟩, 1,
      one_pos, fun s => by simp [torusCover_apply]⟩

/-! ### Minimality -/

/-- The regular points of a flat surface are dense. -/
theorem dense_compl_singular {X : Type*} [TopologicalSpace X] (F : FlatStructure X) :
    Dense F.singularᶜ := by
  intro q
  by_cases hq : q ∈ F.singular
  · obtain ⟨p, -, h, hs, -⟩ := F.prongs q hq
    have hne : (𝓝[≠] q).NeBot := by
      refine neBot_iff.2 fun h0 => ?_
      have ho := (isOpen_singleton_iff_punctured_nhds q).2 h0
      have := h.isOpen_image_of_subset_source ho (by simpa using hs)
      rw [image_singleton] at this
      exact not_isOpen_singleton _ this
    exact mem_closure_iff_frequently.2
      ((F.eventually_notMem_singular q).frequently.filter_mono nhdsWithin_le_nhds)
  · exact subset_closure hq

/-- If all long horizontal segments cross every vertical segment of a given length, then every
half-infinite horizontal leaf is dense. -/
theorem isMinimal_of_isUniformlyMinimal {X : Type*} [TopologicalSpace X] (F : FlatStructure X)
    (h : F.IsUniformlyMinimal) : F.IsMinimal := by
  intro γ hγ
  refine dense_iff_inter_open.2 fun U hU hU' => ?_
  obtain ⟨y, hyU, hy⟩ := (dense_compl_singular F).inter_open_nonempty _ hU hU'
  obtain ⟨e, he, hye⟩ := F.exists_chart y hy
  have hc : Tendsto (fun t : ℝ => e y + t * I) (𝓝 0) (𝓝 (e y)) :=
    (continuous_const.add (continuous_ofReal.mul continuous_const)).tendsto' _ _ (by simp)
  have hev : ∀ᶠ t : ℝ in 𝓝 0, e y + t * I ∈ e.target ∧ e.symm (e y + t * I) ∈ U := by
    refine (hc.eventually (e.open_target.mem_nhds (e.map_source hye))).and
      (hc.eventually ((e.continuousAt_symm (e.map_source hye)).eventually ?_))
    rw [e.left_inv hye]
    exact hU.mem_nhds hyU
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hball' : ∀ t ∈ Icc 0 (ε / 2), _ := fun t ht => hball (y := t) (by
    rw [dist_zero_right, Real.norm_of_nonneg ht.1]
    linarith [ht.2])
  obtain ⟨L, hL⟩ := h (ε / 2) (by linarith)
  obtain ⟨s, hs, t, ht, hst⟩ := hL γ (fun t => e.symm (e y + t * I))
    (fun s hs => by
      obtain ⟨e, he, σ, c, hev⟩ := hγ s hs.1
      exact ⟨e, he, σ, c, hev.filter_mono (nhdsWithin_mono _ Icc_subset_Ici_self)⟩)
    (fun t _ => ⟨e, he, 1, e y, eventually_mem_nhdsWithin.mono fun t ht =>
      ⟨e.map_target (hball' t ht).1, by rw [e.right_inv (hball' t ht).1]; simp; ring⟩⟩)
  exact ⟨γ s, hst ▸ (hball' t ht).2, mem_image_of_mem _ hs.1⟩

/-- The real half-line is not dense in the plane, which has no minimal foliation by lines. -/
theorem not_isMinimal_plane : ¬ plane.IsMinimal := fun h => by
  have := h (fun s : ℝ => (s : ℂ)) fun t _ =>
    ⟨_, rfl, 1, 0, Eventually.of_forall fun s => ⟨mem_univ _, by simp⟩⟩
  obtain ⟨z, hz, s, -, rfl⟩ := this.inter_open_nonempty {z : ℂ | 0 < z.im}
    (isOpen_lt continuous_const continuous_im) ⟨I, by simp⟩
  simp at hz

/-- No length suffices for the horizontal segments of the plane. -/
theorem not_isUniformlyMinimal_plane : ¬ plane.IsUniformlyMinimal := fun h =>
  not_isMinimal_plane (isMinimal_of_isUniformlyMinimal plane h)

/-- The horizontal lines give the square torus a foliation that is not uniformly minimal. -/
theorem not_isUniformlyMinimal_torus : ¬ (torus 0).IsUniformlyMinimal := fun h => by
  obtain ⟨L, hL⟩ := ((descends_torusCover 0).isUniformlyMinimal_iff
    (isCoveringMap_torusCover 0)).1 h (1 / 2) (by norm_num)
  obtain ⟨s, -, t, ht, hst⟩ := hL (fun s => s) (fun t => t * I + (1 / 4 : ℝ) * I)
    (fun t _ => ⟨_, rfl, 1, 0, Eventually.of_forall fun s => ⟨mem_univ _, by simp⟩⟩)
    fun t _ => ⟨_, rfl, 1, (1 / 4 : ℝ) * I, Eventually.of_forall fun s => ⟨mem_univ _, by simp⟩⟩
  have h1 : ((t + 1 / 4 : ℝ) : UnitAddCircle) = 0 := by
    simpa [torusCover_apply] using (congrArg Prod.snd hst).symm
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 h1
  rw [zsmul_one] at hn
  have h2 : (0 : ℝ) < n := by linarith [ht.1]
  have h3 : (n : ℝ) < 1 := by linarith [ht.2]
  exact absurd (Int.cast_pos.1 h2) (not_lt.2 (Int.lt_add_one_iff.1 (by exact_mod_cast h3)))

/-- Finitely many multiples of `√2` suffice to move every point of the circle into a given arc. -/
theorem exists_forall_add_nsmul {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ w : UnitAddCircle,
    ∃ n ≤ N, ∃ t ∈ Ioo 0 ε, w + n • ((Real.sqrt 2 : ℝ) : UnitAddCircle) = (t : ℝ) := by
  have hd : DenseRange fun n : ℕ => n • ((Real.sqrt 2 : ℝ) : UnitAddCircle) :=
    denseRange_zsmul_iff_nsmul.1
      (AddCircle.denseRange_zsmul_coe_iff.2 (by simpa using irrational_sqrt_two))
  have hW : IsOpen ((fun t : ℝ => (t : UnitAddCircle)) '' Ioo 0 ε) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun n : ℕ => {w : UnitAddCircle | w + n • ((Real.sqrt 2 : ℝ) : UnitAddCircle) ∈
      (fun t : ℝ => (t : UnitAddCircle)) '' Ioo 0 ε})
    (fun n => hW.preimage (continuous_add_const _)) fun w _ => by
      obtain ⟨_, ⟨s, hs, hsw⟩, n, rfl⟩ := hd.inter_open_nonempty
        ((fun v => w + v) ⁻¹' ((fun t : ℝ => (t : UnitAddCircle)) '' Ioo 0 ε))
        (hW.preimage (continuous_const_add _)) ⟨((ε / 2 : ℝ) : UnitAddCircle) - w,
          ε / 2, ⟨by linarith, by linarith⟩, by simp⟩
      exact mem_iUnion.2 ⟨n, s, hs, hsw⟩
  refine ⟨t.sup id, fun w => ?_⟩
  obtain ⟨n, hn, s, hs, hsw⟩ := mem_iUnion₂.1 (ht (mem_univ w))
  exact ⟨n, Finset.le_sup (f := id) hn, s, hs, hsw.symm⟩

/-- The lines of slope `√2` make long segments in the torus that cross every vertical segment of a
given length. -/
theorem isUniformlyMinimal_torus : (torus (Real.sqrt 2)).IsUniformlyMinimal := by
  refine ((descends_torusCover _).isUniformlyMinimal_iff (isCoveringMap_torusCover _)).2
    fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_forall_add_nsmul hε
  have hN' : ∀ (σ τ : ℤˣ) (w : UnitAddCircle), ∃ n ≤ N, ∃ t ∈ Icc 0 ε,
      w + (σ : ℤ) • n • ((Real.sqrt 2 : ℝ) : UnitAddCircle) =
        (τ : ℤ) • ((t : ℝ) : UnitAddCircle) := by
    intro σ τ w
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl
    · obtain ⟨n, hn, t, ht, h⟩ := hN w
      exact ⟨n, hn, t, Ioo_subset_Icc_self ht, by simpa using h⟩
    · obtain ⟨n, hn, t, ht, h⟩ := hN (w + (ε : ℝ))
      refine ⟨n, hn, ε - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      simp only [Units.val_one, one_smul, Units.val_neg, neg_smul, AddCircle.coe_sub]
      rw [← h]
      abel
    · obtain ⟨n, hn, t, ht, h⟩ := hN (-w + (ε : ℝ))
      refine ⟨n, hn, ε - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      simp only [Units.val_one, one_smul, Units.val_neg, neg_smul, AddCircle.coe_sub]
      rw [← h]
      abel
    · obtain ⟨n, hn, t, ht, h⟩ := hN (-w)
      refine ⟨n, hn, t, Ioo_subset_Icc_self ht, ?_⟩
      simp only [Units.val_one, one_smul, Units.val_neg, neg_smul]
      rw [← h]
      abel
  refine ⟨N + 1, fun γ δ hγ hδ => ?_⟩
  have hIcc : ∀ {b : ℝ}, 0 < b → Preperfect (Icc 0 b) := fun hb =>
    isPreconnected_Icc.preperfect_of_nontrivial
      ⟨0, left_mem_Icc.2 hb.le, _, right_mem_Icc.2 hb.le, hb.ne⟩
  obtain ⟨σ, c, hγ⟩ := exists_eq_of_isHorizontal isPreconnected_Icc (hIcc (by positivity)) hγ
  obtain ⟨τ, d, hδ⟩ := exists_eq_of_isVertical isPreconnected_Icc (hIcc hε) hδ
  have hsq : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  set x : ℝ := ((σ : ℤ) : ℝ) * (d.re - c.re) with hx
  obtain ⟨n, hn, t, ht, h⟩ := hN' σ τ
    ((Real.sqrt 2 * (((σ : ℤ) : ℝ) * Int.fract x + c.re) + c.im - (Real.sqrt 2 * d.re + d.im) : ℝ))
  have hs : Int.fract x + n ∈ Icc (0 : ℝ) (N + 1) :=
    ⟨by have := Int.fract_nonneg x; positivity,
      by linarith [Int.fract_lt_one x, (Nat.cast_le.2 hn : (n : ℝ) ≤ N)]⟩
  refine ⟨Int.fract x + n, hs, t, ht, ?_⟩
  have h1 : ∀ r : ℝ, (((σ : ℤ) : ℂ) * r + c).re = ((σ : ℤ) : ℝ) * r + c.re ∧
      (((σ : ℤ) : ℂ) * r + c).im = c.im := fun r => by simp
  have h2 : (((τ : ℤ) : ℂ) * (t * I) + d).re = d.re ∧
      (((τ : ℤ) : ℂ) * (t * I) + d).im = ((τ : ℤ) : ℝ) * t + d.im := by simp
  rw [hγ _ hs, hδ _ ht, torusCover_apply, torusCover_apply]
  simp only [h1, h2]
  refine Prod.ext ?_ ?_
  · rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨σ * (n - ⌊x⌋), ?_⟩
    rw [← Int.self_sub_floor, zsmul_one, hx]
    push_cast
    linear_combination -(d.re - c.re) * hsq
  · rw [← sub_eq_zero, ← AddCircle.coe_sub]
    have h' := sub_eq_zero.2 h
    rw [← h']
    simp only [← AddCircle.coe_zsmul, ← AddCircle.coe_nsmul, ← AddCircle.coe_add,
      ← AddCircle.coe_sub]
    congr 1
    simp only [zsmul_eq_mul, nsmul_eq_mul]
    ring

/-- The foliation of the torus by the lines of slope `√2` is minimal. -/
theorem isMinimal_torus : (torus (Real.sqrt 2)).IsMinimal :=
  isMinimal_of_isUniformlyMinimal _ isUniformlyMinimal_torus

end Published2.HalfTranslation.LeafSanity
