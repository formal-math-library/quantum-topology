import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscTangle

/-!
# A link cut at the rim of a disc

The parameters at which a link crosses the rim of a disc transversally cut each component into
finitely many closed intervals, with no crossing of the rim inside them. Each interval runs over
the open disc or outside the closed one, according to the sign of the velocity of the distance
from the axis at its start.
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon

/-- Finitely many intervals between consecutive points of a periodic set tile the line. -/
theorem exists_periodic_cut {R : Set ℝ} (hper : ∀ (t : ℝ) (k : ℤ), t ∈ R → t + k ∈ R)
    (hfin : ∀ c d, (R ∩ Icc c d).Finite) :
    ∃ S : Finset (ℝ × ℝ),
      (∀ e ∈ S, e.1 < e.2 ∧ e.2 ≤ e.1 + 1 ∧ Disjoint (Ioo e.1 e.2) R ∧
        (e.1 ∈ R ∧ e.2 ∈ R ∨ R = ∅ ∧ e.1 = 0 ∧ e.2 = 1)) ∧
      (∀ u : ℝ, ∃ e ∈ S, ∃ k : ℤ, u + k ∈ Icc e.1 e.2) ∧
      (∀ e ∈ S, ∀ e' ∈ S, ∀ u ∈ Ioo e.1 e.2, ∀ k : ℤ, u + k ∈ Icc e'.1 e'.2 → e = e' ∧ k = 0) ∧
      (∀ t ∈ R, ∃ e ∈ S, ∃ k : ℤ, e.1 = t + k) ∧ ∀ t ∈ R, ∃ e ∈ S, ∃ k : ℤ, e.2 = t + k := by
  classical
  rcases eq_empty_or_nonempty R with rfl | ⟨t₀, ht₀⟩
  · refine ⟨{(0, 1)}, ?_, fun u => ⟨(0, 1), Finset.mem_singleton_self _, -⌊u⌋, ?_⟩, ?_,
      fun t ht => ht.elim, fun t ht => ht.elim⟩
    · simp
    · push_cast
      exact ⟨by linarith [Int.floor_le u], by linarith [Int.lt_floor_add_one u]⟩
    · simp only [Finset.mem_singleton]
      rintro e rfl e' rfl u hu k hk
      refine ⟨rfl, ?_⟩
      have h1 : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hu.2, hk.1], by linarith [hu.1, hk.2]⟩
      have : |k| < 1 := by exact_mod_cast h1
      simpa [Int.abs_lt_one_iff] using this
  have hnext : ∀ a, ∃ b ∈ R, a < b ∧ b ≤ a + 1 ∧ Disjoint (Ioo a b) R := by
    intro a
    have hne : (R ∩ Ioc a (a + 1)).Nonempty := by
      refine ⟨t₀ + (⌊a - t₀⌋ + 1 : ℤ), hper t₀ _ ht₀, ?_, ?_⟩ <;> push_cast <;>
        linarith [Int.floor_le (a - t₀), Int.lt_floor_add_one (a - t₀)]
    obtain ⟨b, ⟨hbR, hb⟩, hmin⟩ := ((hfin a (a + 1)).subset
      (inter_subset_inter_right _ Ioc_subset_Icc_self)).exists_minimalFor id _ hne
    refine ⟨b, hbR, hb.1, hb.2, disjoint_left.2 fun c hc hcR => hc.2.not_ge ?_⟩
    exact hmin ⟨hcR, hc.1, hc.2.le.trans hb.2⟩ hc.2.le
  choose next hnR hlt hle hdisj using hnext
  have hfin' : (R ∩ Ico 0 1).Finite :=
    (hfin 0 1).subset (inter_subset_inter_right _ Ico_subset_Icc_self)
  have hfloor : ∀ t ∈ R, t + (-⌊t⌋ : ℤ) ∈ R ∩ Ico 0 1 := fun t ht => by
    refine ⟨hper t _ ht, ?_⟩
    push_cast
    exact ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
  -- the last point of the set up to a given one
  have hprev : ∀ u, ∃ c ∈ R, c ≤ u ∧ ∀ d ∈ R, d ≤ u → d ≤ c := by
    intro u
    have hne : (R ∩ Icc (u - 1) u).Nonempty := by
      refine ⟨t₀ + (⌊u - t₀⌋ : ℤ), hper t₀ _ ht₀, ?_, ?_⟩ <;>
        linarith [Int.floor_le (u - t₀), Int.lt_floor_add_one (u - t₀)]
    obtain ⟨c, ⟨hcR, hc⟩, hmax⟩ := (hfin (u - 1) u).exists_maximalFor id _ hne
    refine ⟨c, hcR, hc.2, fun d hd hdu => le_of_not_gt fun hlt => hlt.not_ge ?_⟩
    exact hmax ⟨hd, by linarith [hc.1], hdu⟩ hlt.le
  have hnext_add : ∀ a (k : ℤ), next (a + k) = next a + k := by
    intro a k
    apply le_antisymm <;> by_contra! h
    · exact disjoint_left.1 (hdisj (a + k)) ⟨by linarith [hlt a], h⟩ (hper _ k (hnR a))
    · have hR : next (a + k) + (-k : ℤ) ∈ R := hper _ _ (hnR _)
      refine disjoint_left.1 (hdisj a) ⟨?_, ?_⟩ hR <;> push_cast <;> linarith [hlt (a + k)]
  refine ⟨hfin'.toFinset.image fun a => (a, next a), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.mem_image, Finite.mem_toFinset]
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨hlt a, hle a, hdisj a, .inl ⟨ha.1, hnR a⟩⟩
  · intro u
    obtain ⟨c, hc, hcu, hmax⟩ := hprev u
    refine ⟨_, Finset.mem_image_of_mem _ (hfin'.mem_toFinset.2 (hfloor c hc)), -⌊c⌋, ?_, ?_⟩
    · dsimp only
      linarith
    · dsimp only
      rw [hnext_add]
      by_contra! h
      linarith [hmax _ (hnR c) (by linarith), hlt c]
  · simp only [Finset.mem_image, Finite.mem_toFinset]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ u hu k hk
    have hgap : ∀ c ∈ R, c ≤ u → c ≤ a := fun c hc hcu => le_of_not_gt fun h =>
      disjoint_left.1 (hdisj a) ⟨h, hcu.trans_lt hu.2⟩ hc
    have hle' : a' + (-k : ℤ) ≤ u := by push_cast; linarith [hk.1]
    have h1 : a' + (-k : ℤ) ≤ a := hgap _ (hper a' _ ha'.1) hle'
    have h2 : a ≤ a' + (-k : ℤ) := le_of_not_gt fun h => by
      refine disjoint_left.1 (hdisj (a' + (-k : ℤ))) ⟨h, ?_⟩ ha.1
      rw [hnext_add]
      push_cast
      linarith [hu.1, hk.2]
    have he : a = a' + (-k : ℤ) := le_antisymm h2 h1
    have hk1 : |(k : ℝ)| < 1 := by
      push_cast at he
      exact abs_lt.2 ⟨by linarith [ha.2.1, ha.2.2, ha'.2.1, ha'.2.2],
        by linarith [ha.2.1, ha.2.2, ha'.2.1, ha'.2.2]⟩
    obtain rfl : k = 0 := by
      have : |k| < 1 := by exact_mod_cast hk1
      simpa [Int.abs_lt_one_iff] using this
    simp at he
    exact ⟨by rw [he], rfl⟩
  · intro t ht
    exact ⟨_, Finset.mem_image_of_mem _ (hfin'.mem_toFinset.2 (hfloor t ht)), -⌊t⌋, rfl⟩
  · intro t ht
    obtain ⟨c, hc, hct, hmax⟩ : ∃ c ∈ R, c < t ∧ ∀ d ∈ R, d < t → d ≤ c := by
      have hne : (R ∩ Ico (t - 1) t).Nonempty :=
        ⟨t + (-1 : ℤ), hper t _ ht, by push_cast; linarith, by push_cast; linarith⟩
      obtain ⟨c, ⟨hcR, hc⟩, hmax⟩ := ((hfin (t - 1) t).subset
        (inter_subset_inter_right _ Ico_subset_Icc_self)).exists_maximalFor id _ hne
      exact ⟨c, hcR, hc.2, fun d hd hdt => le_of_not_gt fun h =>
        h.not_ge (hmax ⟨hd, by linarith [hc.1], hdt⟩ h.le)⟩
    have hnc : next c = t := le_antisymm
      (le_of_not_gt fun h => disjoint_left.1 (hdisj c) ⟨hct, h⟩ ht)
      (le_of_not_gt fun h => (hlt c).not_ge (hmax _ (hnR c) h))
    refine ⟨_, Finset.mem_image_of_mem _ (hfin'.mem_toFinset.2 (hfloor c hc)), -⌊c⌋, ?_⟩
    dsimp only
    rw [hnext_add, hnc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

namespace FibreWindow

/-- An interval of parameters of a component between crossings of the rim, or a period of a
component that does not meet the rim. -/
structure RimInterval (W : FibreWindow I o p) (L : FramedLink J M) where
  /-- The component. -/
  comp : Fin L.numComponents
  /-- The first parameter. -/
  start : ℝ
  /-- The last parameter. -/
  stop : ℝ
  lt : start < stop
  le_add_one : stop ≤ start + 1
  avoid : ∀ u ∈ Ioo start stop, L.curve comp u ∉ W.rim L
  ends : L.curve comp start ∈ W.rim L ∧ L.curve comp stop ∈ W.rim L ∨
    (∀ u, L.curve comp u ∉ W.rim L) ∧ start = 0 ∧ stop = 1

namespace RimInterval

variable {W : FibreWindow I o p} {L : FramedLink J M} (e : RimInterval W L)

/-- The interval runs over the open disc. -/
def Inside : Prop := L.curve e.comp '' Ioo e.start e.stop ⊆ W.openTube 1

variable {e}

/-- An interval that does not run over the open disc runs outside the closed one. -/
lemma disjoint_of_not_inside (hp : Continuous p) (h : ¬e.Inside) :
    ∀ u ∈ Ioo e.start e.stop, L.curve e.comp u ∉ W.tube 1 := by
  intro u hu hut
  refine h ?_
  have hcov : ∀ v ∈ Ioo e.start e.stop, L.curve e.comp v ∈ W.openTube 1 ∨
      L.curve e.comp v ∈ (W.tube 1)ᶜ := fun v hv => by
    by_cases hv' : L.curve e.comp v ∈ W.openTube 1
    · exact .inl hv'
    · exact .inr fun ht => e.avoid v hv ((W.rim_eq L).symm.subset
        ⟨⟨L.proj_band_mem_image e.comp v, ht⟩, hv'⟩)
  rintro _ ⟨v, hv, rfl⟩
  refine (hcov v hv).resolve_right fun hv' => ?_
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_Ioo.image (L.curve e.comp)
    (L.continuous_curve e.comp).continuousOn _ _ (W.isOpen_openTube 1)
    (W.isClosed_tube hp 1).isOpen_compl (by rintro _ ⟨w, hw, rfl⟩; exact hcov w hw)
    ⟨_, mem_image_of_mem _ hu, (hcov u hu).resolve_right fun hc => hc hut⟩
    ⟨_, mem_image_of_mem _ hv, hv'⟩
  exact hx' (W.openTube_subset_tube 1 hx)

end RimInterval

variable (W : FibreWindow I o p) {L : FramedLink J M}

/-- A transversal link meets the rim at finitely many parameters of each bounded interval. -/
theorem finite_rim_times (hp : Continuous p) (hL : W.IsTransverseToRim L)
    (i : Fin L.numComponents) (c d : ℝ) :
    ({t | L.curve i t ∈ W.rim L} ∩ Icc c d).Finite := by
  have hcl : IsClosed {t | L.curve i t ∈ W.rim L} := by
    have hset : {t | L.curve i t ∈ W.rim L} =
        L.curve i ⁻¹' W.tube 1 \ L.curve i ⁻¹' W.openTube 1 := by
      ext t
      rw [W.rim_eq L]
      simp [L.proj_band_mem_image i t, FramedLink.curve]
    rw [hset]
    exact ((W.isClosed_tube hp 1).preimage (L.continuous_curve i)).sdiff
      ((W.isOpen_openTube 1).preimage (L.continuous_curve i))
  rw [inter_comm]
  refine IsCompact.finite (isCompact_Icc.inter_right hcl)
    (isDiscrete_iff_nhdsNE.2 fun t ht => ?_)
  rw [← empty_mem_iff_bot, mem_inf_principal]
  have hd := ((contDiff_axisDistSq.contDiffAt.comp t (W.contDiffAt_coord L
    (W.proj_mem_range_of_mem_tube ((W.rim_eq L).subset ht.2).1.2))).differentiableAt
      (by simp)).hasDerivAt
  filter_upwards [hd.eventually_ne (hL i t ht.2) (c := 1)] with u hu hu'
  refine hu ?_
  obtain ⟨-, q, hq, e⟩ := hu'.2
  rwa [comp_apply, show W.coord L i u = q by
    simp only [coord]; rw [show L.curve i u = W.space q from e.symm,
      leftInverse_invFun W.isPositiveEmbedding.1.injective q]]

/-- A link cut at the rim: finitely many intervals that cover it once, one starting and one
stopping at each point of the rim. -/
structure IsRimCut {κ : Type} (e : κ → RimInterval W L) : Prop where
  cover : L.support = ⋃ k, L.band (e k).comp '' Icc (e k).start (e k).stop
  inner : ∀ k k', ∀ u ∈ Ioo (e k).start (e k).stop, ∀ v ∈ Icc (e k').start (e k').stop,
    L.curve (e k).comp u = L.curve (e k').comp v → k = k' ∧ u = v
  starts : ∀ y ∈ W.rim L, ∃ k, L.curve (e k).comp (e k).start = y
  stops : ∀ y ∈ W.rim L, ∃ k, L.curve (e k).comp (e k).stop = y

/-- A transversal link is cut at the rim into finitely many intervals. -/
theorem exists_isRimCut (hp : Continuous p) (hL : W.IsTransverseToRim L) :
    ∃ (κ : Type) (_ : Fintype κ) (e : κ → RimInterval W L), W.IsRimCut e := by
  have hper : ∀ i t (k : ℤ), L.curve i (t + k) = L.curve i t := fun i t k => by
    simpa using (L.periodic_curve i).int_mul k t
  choose S hS hcov hinn hstart hstop using fun i => exists_periodic_cut
    (R := {t | L.curve i t ∈ W.rim L})
    (fun t k ht => show L.curve i (t + k) ∈ W.rim L by rw [hper]; exact ht)
    (W.finite_rim_times hp hL i)
  let e : (Σ i, {x // x ∈ S i}) → RimInterval W L := fun k =>
    { comp := k.1
      start := k.2.1.1
      stop := k.2.1.2
      lt := (hS k.1 _ k.2.2).1
      le_add_one := (hS k.1 _ k.2.2).2.1
      avoid := fun u hu h => disjoint_left.1 (hS k.1 _ k.2.2).2.2.1 hu h
      ends := (hS k.1 _ k.2.2).2.2.2.imp_right fun ⟨h0, h1, h2⟩ =>
        ⟨fun u hu => (h0.subset hu).elim, h1, h2⟩ }
  refine ⟨_, inferInstance, e, ⟨?_, ?_, ?_, ?_⟩⟩
  · refine Subset.antisymm ?_ (iUnion_subset fun k =>
      (image_subset_range _ _).trans (subset_iUnion (fun i => range (L.band i)) _))
    rintro z hz
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨x, hx, k, hk⟩ := hcov i u
    exact mem_iUnion.2 ⟨⟨i, x, hx⟩, u + k, hk, by
      simpa using (L.isFramedLinkBand.periodic i).int_mul k u⟩
  · rintro ⟨i, x, hx⟩ ⟨i', x', hx'⟩ u hu v hv huv
    obtain ⟨rfl, n, hn⟩ := L.isFramedLinkBand.injective i i' u v huv
    obtain ⟨h, rfl⟩ := hinn i x hx x' hx' u hu n (hn ▸ hv)
    obtain rfl := h
    exact ⟨rfl, by simp [hn]⟩
  · intro y hy
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image_iff.1 hy.1
    obtain ⟨x, hx, k, hk⟩ := hstart i t hy
    exact ⟨⟨i, x, hx⟩, by simp [e, hk, hper]⟩
  · intro y hy
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image_iff.1 hy.1
    obtain ⟨x, hx, k, hk⟩ := hstop i t hy
    exact ⟨⟨i, x, hx⟩, by simp [e, hk, hper]⟩

namespace RimInterval

variable {W} {e : RimInterval W L}

/-- An interval over the open disc stays in the closed cylinder up to its ends. -/
lemma Inside.mem_tube (hp : Continuous p) (h : e.Inside) :
    ∀ u ∈ Icc e.start e.stop, L.curve e.comp u ∈ W.tube 1 := fun u hu => by
  refine ((W.isClosed_tube hp 1).preimage (L.continuous_curve e.comp)).closure_subset_iff.2
    (fun x hx => W.openTube_subset_tube 1 (h (mem_image_of_mem _ hx))) ?_
  rw [closure_Ioo e.lt.ne]
  exact hu

/-- An interval starts at the rim into the open disc exactly if the distance from the axis
decreases there, and stops there from inside exactly if it increases. -/
theorem inside_iff (hp : Continuous p) (hL : W.IsTransverseToRim L)
    (hs : L.curve e.comp e.start ∈ W.rim L) (hs' : L.curve e.comp e.stop ∈ W.rim L) :
    (e.Inside ↔ deriv (fun u => axisDistSq (W.coord L e.comp u)) e.start < 0) ∧
      (e.Inside ↔ 0 < deriv (fun u => axisDistSq (W.coord L e.comp u)) e.stop) := by
  set g := fun u => axisDistSq (W.coord L e.comp u)
  have hinv := leftInverse_invFun W.isPositiveEmbedding.1.injective
  have hone : ∀ u, L.curve e.comp u ∈ W.rim L → g u = 1 := fun u hu => by
    obtain ⟨-, q, hq, hqu⟩ := hu
    show axisDistSq (invFun W.space (L.curve e.comp u)) = 1
    rw [← hqu, hinv]
    exact hq
  have hdiff : ∀ u, L.curve e.comp u ∈ W.rim L → HasDerivAt g (deriv g u) u := fun u hu =>
    ((contDiff_axisDistSq.contDiffAt.comp u (W.contDiffAt_coord L
      (W.proj_mem_range_of_mem_tube ((W.rim_eq L).subset hu).1.2))).differentiableAt
      (by simp)).hasDerivAt
  have hin : e.Inside → ∀ u ∈ Ioo e.start e.stop, g u < 1 := fun he u hu => by
    obtain ⟨q, hq, hqu⟩ := he (mem_image_of_mem _ hu)
    show axisDistSq (invFun W.space (L.curve e.comp u)) < 1
    rw [← hqu, hinv]
    simpa using hq
  -- outside, and over the window
  have hout : ¬e.Inside → ∀ u ∈ Ioo e.start e.stop,
      p (L.curve e.comp u) ∈ range W.base → 1 < g u := fun he u hu hb => by
    refine lt_of_not_ge fun hle => disjoint_of_not_inside hp he u hu ?_
    exact ⟨_, by simpa using hle, W.space_coord L hb⟩
  have hev : ∀ u, L.curve e.comp u ∈ W.rim L →
      ∀ᶠ v in 𝓝 u, p (L.curve e.comp v) ∈ range W.base := fun u hu =>
    ((L.continuous_curve e.comp).continuousAt.eventually_mem
      (W.isPositiveEmbedding.1.isOpen_range.mem_nhds (image_subset_range _ _ hu.2))).mono
      fun v hv => W.range_space.subset hv
  have hright := (hdiff _ hs).tendsto_slope.mono_left
    (nhdsWithin_mono _ fun u (hu : u ∈ Ioi e.start) => ne_of_gt hu)
  have hleft := (hdiff _ hs').tendsto_slope.mono_left
    (nhdsWithin_mono _ fun u (hu : u ∈ Iio e.stop) => ne_of_lt hu)
  constructor
  · refine ⟨fun he => lt_of_le_of_ne ?_ (hL _ _ hs), fun hneg => by_contra fun he => ?_⟩
    · refine le_of_tendsto hright ?_
      filter_upwards [Ioo_mem_nhdsGT e.lt] with u hu
      rw [slope_def_field, hone _ hs]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hin he u hu]) (by linarith [hu.1])
    · refine hneg.not_ge (ge_of_tendsto hright ?_)
      filter_upwards [Ioo_mem_nhdsGT e.lt, nhdsWithin_le_nhds (hev _ hs)] with u hu hb
      rw [slope_def_field, hone _ hs]
      exact div_nonneg (by linarith [hout he u hu hb]) (by linarith [hu.1])
  · refine ⟨fun he => lt_of_le_of_ne ?_ (hL _ _ hs').symm, fun hpos => by_contra fun he => ?_⟩
    · refine ge_of_tendsto hleft ?_
      filter_upwards [Ioo_mem_nhdsLT e.lt] with u hu
      rw [slope_def_field, hone _ hs']
      exact div_nonneg_of_nonpos (by linarith [hin he u hu]) (by linarith [hu.2])
    · refine hpos.not_ge (le_of_tendsto hleft ?_)
      filter_upwards [Ioo_mem_nhdsLT e.lt, nhdsWithin_le_nhds (hev _ hs')] with u hu hb
      rw [slope_def_field, hone _ hs']
      exact div_nonpos_of_nonneg_of_nonpos (by linarith [hout he u hu hb]) (by linarith [hu.2])

end RimInterval

namespace IsRimCut

variable {W} {κ : Type} {e : κ → RimInterval W L} (he : W.IsRimCut e)
include he

omit [T2Space F] in
/-- Only one interval starts at a point. -/
lemma start_inj {k k' : κ}
    (h : L.curve (e k).comp (e k).start = L.curve (e k').comp (e k').start) : k = k' := by
  obtain ⟨hc, n, hn⟩ := L.isFramedLinkBand.injective _ _ _ _ h
  set d := min ((e k).stop - (e k).start) ((e k').stop - (e k').start) / 2
  have hd : 0 < d := half_pos (lt_min (sub_pos.2 (e k).lt) (sub_pos.2 (e k').lt))
  have h1 : d < (e k).stop - (e k).start :=
    (half_lt_self (lt_min (sub_pos.2 (e k).lt) (sub_pos.2 (e k').lt))).trans_le (min_le_left _ _)
  have h2 : d < (e k').stop - (e k').start :=
    (half_lt_self (lt_min (sub_pos.2 (e k).lt) (sub_pos.2 (e k').lt))).trans_le (min_le_right _ _)
  refine (he.inner k k' _ ⟨lt_add_of_pos_right _ hd, by linarith⟩ ((e k').start + d)
    ⟨by linarith, by linarith⟩ ?_).1
  rw [hc, show (e k').start + d = (e k).start + d + n by linarith]
  simpa using ((L.periodic_curve _).int_mul n _).symm

omit [T2Space F] in
/-- Only one interval stops at a point. -/
lemma stop_inj {k k' : κ}
    (h : L.curve (e k).comp (e k).stop = L.curve (e k').comp (e k').stop) : k = k' := by
  obtain ⟨hc, n, hn⟩ := L.isFramedLinkBand.injective _ _ _ _ h
  set d := min ((e k).stop - (e k).start) ((e k').stop - (e k').start) / 2
  have hd : 0 < d := half_pos (lt_min (sub_pos.2 (e k).lt) (sub_pos.2 (e k').lt))
  have h1 : d < (e k).stop - (e k).start :=
    (half_lt_self (lt_min (sub_pos.2 (e k).lt) (sub_pos.2 (e k').lt))).trans_le (min_le_left _ _)
  have h2 : d < (e k').stop - (e k').start :=
    (half_lt_self (lt_min (sub_pos.2 (e k).lt) (sub_pos.2 (e k').lt))).trans_le (min_le_right _ _)
  refine (he.inner k k' _ ⟨by linarith, sub_lt_self _ hd⟩ ((e k').stop - d)
    ⟨by linarith, by linarith⟩ ?_).1
  rw [hc, show (e k').stop - d = (e k).stop - d + n by linarith]
  simpa using ((L.periodic_curve _).int_mul n _).symm

/-- At each point of the rim one interval over the open disc starts or stops, and not both. -/
theorem exists_inside_at (hp : Continuous p) (hL : W.IsTransverseToRim L) {y : M}
    (hy : y ∈ W.rim L) :
    (∃ k, (e k).Inside ∧
      (L.curve (e k).comp (e k).start = y ∨ L.curve (e k).comp (e k).stop = y)) ∧
      ∀ k k', (e k).Inside → (e k').Inside → L.curve (e k).comp (e k).start = y →
        L.curve (e k').comp (e k').stop ≠ y := by
  have hper : ∀ i t (n : ℤ), deriv (fun u => axisDistSq (W.coord L i u)) (t + n) =
      deriv (fun u => axisDistSq (W.coord L i u)) t := fun i t n => by
    rw [← deriv_comp_add_const]
    congr 1
    funext u
    exact congrArg axisDistSq (by simpa using (W.periodic_coord L i).int_mul n u)
  have key : ∀ k k', L.curve (e k).comp (e k).start = y → L.curve (e k').comp (e k').stop = y →
      deriv (fun u => axisDistSq (W.coord L (e k).comp u)) (e k).start =
        deriv (fun u => axisDistSq (W.coord L (e k').comp u)) (e k').stop := fun k k' h h' => by
    obtain ⟨hc, n, hn⟩ := L.isFramedLinkBand.injective _ _ _ _ (h.trans h'.symm)
    rw [hn, ← hc, hper]
  have hends : ∀ k, L.curve (e k).comp (e k).start ∈ W.rim L ∨
      L.curve (e k).comp (e k).stop ∈ W.rim L →
      L.curve (e k).comp (e k).start ∈ W.rim L ∧ L.curve (e k).comp (e k).stop ∈ W.rim L :=
    fun k h => (e k).ends.resolve_right fun hn => h.elim (hn.1 _) (hn.1 _)
  refine ⟨?_, fun k k' hk hk' h h' => ?_⟩
  · obtain ⟨k, h⟩ := he.starts y hy
    obtain ⟨k', h'⟩ := he.stops y hy
    obtain ⟨hks, hkt⟩ := hends k (.inl (h ▸ hy))
    obtain ⟨hks', hkt'⟩ := hends k' (.inr (h' ▸ hy))
    by_cases hk : (e k).Inside
    · exact ⟨k, hk, .inl h⟩
    · refine ⟨k', ?_, .inr h'⟩
      rw [(RimInterval.inside_iff hp hL hks' hkt').2, ← key k k' h h']
      exact lt_of_le_of_ne (not_lt.1 ((RimInterval.inside_iff hp hL hks hkt).1.not.1 hk))
        (hL _ _ hks).symm
  · obtain ⟨hks, hkt⟩ := hends k (.inl (h ▸ hy))
    obtain ⟨hks', hkt'⟩ := hends k' (.inr (h' ▸ hy))
    have h1 := (RimInterval.inside_iff hp hL hks hkt).1.1 hk
    have h2 := (RimInterval.inside_iff hp hL hks' hkt').2.1 hk'
    rw [key k k' h h'] at h1
    exact lt_asymm h1 h2

/-- The framed points over the closed disc lie on the intervals over the open disc. -/
theorem exists_mem_inside (hp : Continuous p) (hL : W.IsTransverseToRim L)
    {z : TangentBundle J M} (hz : z ∈ L.support) (hzt : z.proj ∈ W.tube 1) :
    ∃ k, (e k).Inside ∧ z ∈ L.band (e k).comp '' Icc (e k).start (e k).stop := by
  obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 (he.cover.subset hz)
  by_cases hin : (e k).Inside
  · exact ⟨k, hin, mem_image_of_mem _ hu⟩
  change L.curve (e k).comp u ∈ W.tube 1 at hzt
  have hrim : L.curve (e k).comp u ∈ W.rim L := by
    rcases (e k).ends with ⟨hs, ht⟩ | ⟨hn, h0, h1⟩
    · rcases eq_or_lt_of_le hu.1 with rfl | h1
      · exact hs
      rcases eq_or_lt_of_le hu.2 with rfl | h2
      · exact ht
      exact absurd hzt (RimInterval.disjoint_of_not_inside hp hin u ⟨h1, h2⟩)
    · have ho : L.curve (e k).comp u ∈ W.openTube 1 := by_contra fun ho =>
        hn u ((W.rim_eq L).symm.subset ⟨⟨L.proj_band_mem_image _ _, hzt⟩, ho⟩)
      have hcl : u ∈ closure (Ioo (e k).start (e k).stop) := by rwa [closure_Ioo (e k).lt.ne]
      obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 hcl _
        ((W.isOpen_openTube 1).preimage (L.continuous_curve (e k).comp)) ho
      exact absurd (W.openTube_subset_tube 1 hv) (RimInterval.disjoint_of_not_inside hp hin v hv')
  obtain ⟨k', hk', h | h⟩ := (he.exists_inside_at hp hL hrim).1
  · exact ⟨k', hk', _, left_mem_Icc.2 (e k').lt.le,
      (L.eq_band_of_mem_support hz h.symm).symm⟩
  · exact ⟨k', hk', _, right_mem_Icc.2 (e k').lt.le,
      (L.eq_band_of_mem_support hz h.symm).symm⟩

end IsRimCut

end FibreWindow

end Canon

end
