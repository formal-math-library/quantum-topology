import Canon.TangleGeneral.Higher.Proofs.Cap.Window.Local

/-!
# Small windows above the lowest points

In a family of bowls with positive Hessians at the centres the parts below the levels a small
fraction of the way to the top of the boxes are small bowls.  The fractions for which this holds
form an open interval from zero at each parameter and an open set in all, and pull back, so they are
margins which can be chosen smoothly; the squeeze by chosen fractions gives small bowls.

## Main definitions

* `TangleGeneral.Higher.HasPositiveHessians σ c`: positive Hessians at the centres.
* `TangleGeneral.Higher.IsSmallWindow σ c s R`: the fraction gives a small bowl over the parameter.

## Main results

* `TangleGeneral.Higher.IsBowlFamily.isOpen_isSmallWindow`, `exists_isSmallWindow`: margins.
* `TangleGeneral.Higher.IsBowlFamily.isSmallWindow_spatial_iff`: they pull back.
* `TangleGeneral.Higher.isSmallBowl_squeeze`: the squeeze gives small bowls.
-/

open Set Filter Metric HigherBord
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {n d l m : ℕ} {K : Fin (d + 1) → ℕ} {σ : PBordSimplex 0 n (d + 1) K l}
  {c : ExtSimplex l → Fin (d + 1) → ℝ}

/-- At every centre the Hessian of the last coordinate in some chart is positive. -/
def HasPositiveHessians (σ : PBordSimplex 0 n (d + 1) K l)
    (c : ExtSimplex l → Fin (d + 1) → ℝ) : Prop :=
  ∀ s, ∃ (q : (Fin 0 → ℝ) × (Fin (d + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)) (δ ε : ℝ)
    (g : EuclideanSpace ℝ (Fin n) × (Fin (l + 1) → ℝ) → (Fin 0 → ℝ) × (Fin (d + 1) → ℝ)),
    IsSheetChart σ.M ((0 : Fin 0 → ℝ), c s, s) q g δ ε ∧
      ∀ w, w ≠ 0 → 0 < fderiv ℝ (chartSlope g (Fin.last d)) (q (0, c s), s.1) (w, 0) w

/-- The foot of the point lies in its gaps. -/
def IsInSameGap (σ : PBordSimplex 0 n (d + 1) K l) (c : ExtSimplex l → Fin (d + 1) → ℝ)
    (x : Total 0 (d + 1) l) : Prop :=
  ∀ i, i ≠ Fin.last d → ∀ j,
    (x.2.1 i < (σ.I i).a j x.2.2 → centreFoot σ c x i < (σ.I i).a j x.2.2) ∧
      ((σ.I i).b j x.2.2 < x.2.1 i → (σ.I i).b j x.2.2 < centreFoot σ c x i)

/-- The level a fraction of the way from the centre to the top of the box. -/
def windowLevel (σ : PBordSimplex 0 n (d + 1) K l) (c : ExtSimplex l → Fin (d + 1) → ℝ)
    (s : ExtSimplex l) (R : ℝ) : ℝ :=
  c s (Fin.last d) +
    R * ((σ.I (Fin.last d)).b (Fin.last (K (Fin.last d))) s - c s (Fin.last d))

/-- Over the parameter the fraction is proper and the part of the member below its level is a
small bowl. -/
structure IsSmallWindow (σ : PBordSimplex 0 n (d + 1) K l)
    (c : ExtSimplex l → Fin (d + 1) → ℝ) (s : ExtSimplex l) (R : ℝ) : Prop where
  /-- The fraction is proper. -/
  mem_Ioo : R ∈ Ioo (0 : ℝ) 1
  /-- Each low point is transverse, rises along its ray and keeps the gaps of its foot. -/
  good : ∀ x ∈ σ.M, x.2.2 = s → x.2.1 (Fin.last d) ≤ windowLevel σ c s R →
    IsTransverseAt σ c x ∧ IsRadialAt σ c x ∧ IsInSameGap σ c x
  /-- Low points with equal feet are equal. -/
  injective : ∀ x ∈ σ.M, x.2.2 = s → x.2.1 (Fin.last d) ≤ windowLevel σ c s R →
    ∀ y ∈ σ.M, y.2.2 = s → y.2.1 (Fin.last d) ≤ windowLevel σ c s R →
      centreFoot σ c x = centreFoot σ c y → x = y

namespace IsBowlFamily

variable (h : IsBowlFamily σ c)
include h

/-- The levels increase with the fraction. -/
theorem windowLevel_mono (s : ExtSimplex l) : Monotone (windowLevel σ c s) := fun _ _ hle ↦
  add_le_add_right (mul_le_mul_of_nonneg_right hle
    (sub_nonneg.2 (h.mem_box s (Fin.last d)).2.le)) _

/-- The feet move continuously. -/
theorem continuous_centreFoot : Continuous (centreFoot σ c) := by
  have hs : Continuous fun x : Total 0 (d + 1) l ↦ x.2.2 := continuous_snd.comp continuous_snd
  exact (h.continuous_centre.comp hs).add ((h.continuous_centreProj.comp hs).clm_apply
    ((continuous_fst.comp continuous_snd).sub (h.continuous_centre.comp hs)))

/-- Smaller fractions stay proper. -/
theorem isSmallWindow_of_le {s : ExtSimplex l} {R R' : ℝ} (hR : IsSmallWindow σ c s R)
    (h0 : 0 < R') (hle : R' ≤ R) : IsSmallWindow σ c s R' :=
  have hl := h.windowLevel_mono s hle
  { mem_Ioo := ⟨h0, hle.trans_lt hR.mem_Ioo.2⟩
    good := fun x hx hs hxl ↦ hR.good x hx hs (hxl.trans hl)
    injective := fun x hx hs hxl y hy hs' hyl ↦
      hR.injective x hx hs (hxl.trans hl) y hy hs' (hyl.trans hl) }

/-- A condition on pairs of points which holds near the pairs of low points over a parameter holds
for the low pairs over the nearby parameters and fractions. -/
theorem eventually_forall_low {Q : Total 0 (d + 1) l → Total 0 (d + 1) l → Prop}
    {s₀ : ExtSimplex l} {R₀ : ℝ} (h1 : R₀ < 1)
    (hQ : ∀ x ∈ σ.M, x.2.2 = s₀ → x.2.1 (Fin.last d) ≤ windowLevel σ c s₀ R₀ →
      ∀ y ∈ σ.M, y.2.2 = s₀ → y.2.1 (Fin.last d) ≤ windowLevel σ c s₀ R₀ →
      ∀ᶠ p : Total 0 (d + 1) l × Total 0 (d + 1) l in 𝓝 (x, y),
        p.1 ∈ σ.M → p.2 ∈ σ.M → p.1.2.2 = p.2.2.2 → Q p.1 p.2) :
    ∀ᶠ p : ExtSimplex l × ℝ in 𝓝 (s₀, R₀),
      ∀ x ∈ σ.M, x.2.2 = p.1 → x.2.1 (Fin.last d) ≤ windowLevel σ c p.1 p.2 →
        ∀ y ∈ σ.M, y.2.2 = p.1 → y.2.1 (Fin.last d) ≤ windowLevel σ c p.1 p.2 → Q x y := by
  have hlast : Continuous fun s ↦ c s (Fin.last d) :=
    (continuous_apply _).comp h.continuous_centre
  have hspan : Continuous fun s ↦
      (σ.I (Fin.last d)).b (Fin.last (K (Fin.last d))) s - c s (Fin.last d) :=
    (ExtSimplex.IsSmooth.continuous ((σ.I _).smooth_b _)).sub hlast
  have hlev : Continuous fun p : ExtSimplex l × ℝ ↦ windowLevel σ c p.1 p.2 :=
    (hlast.comp continuous_fst).add (continuous_snd.mul (hspan.comp continuous_fst))
  have := ExtSimplex.isLocallyCompactSpace l
  obtain ⟨S, hS, hS₀⟩ := exists_compact_mem_nhds s₀
  obtain ⟨R₁, hR₀₁, hR₁⟩ := exists_between h1
  have hC := h.isCompact_sublevel hS (u := fun s ↦ windowLevel σ c s R₁)
    (hlev.comp (Continuous.prodMk_left R₁)) fun s _ ↦ by
      have := (h.mem_box s (Fin.last d)).2
      simp only [windowLevel]
      nlinarith
  refine (((hC.prod hC).eventually_forall_of_forall_eventually
    (P := fun (p : ExtSimplex l × ℝ) (z : Total 0 (d + 1) l × Total 0 (d + 1) l) ↦
      z.1.2.2 = p.1 → z.1.2.1 (Fin.last d) ≤ windowLevel σ c p.1 p.2 →
      z.2.2.2 = p.1 → z.2.2.1 (Fin.last d) ≤ windowLevel σ c p.1 p.2 →
      z.1 ∈ σ.M → z.2 ∈ σ.M → Q z.1 z.2) fun z hz ↦ ?_).and
    (((continuous_fst.tendsto (s₀, R₀)).eventually hS₀).and
      ((continuous_snd.tendsto (s₀, R₀)).eventually (Iio_mem_nhds hR₀₁)))).mono ?_
  · obtain ⟨x, y⟩ := z
    obtain ⟨⟨hx, -⟩, hy, -⟩ := hz
    have hpt : ∀ w : Total 0 (d + 1) l, ∀ π : (ExtSimplex l × ℝ) ×
        (Total 0 (d + 1) l × Total 0 (d + 1) l) → Total 0 (d + 1) l, Continuous π →
        π ((s₀, R₀), (x, y)) = w → ¬ (w.2.2 = s₀ ∧ w.2.1 (Fin.last d) ≤ windowLevel σ c s₀ R₀) →
        ∀ᶠ t in 𝓝 ((s₀, R₀), (x, y)), ¬ ((π t).2.2 = t.1.1 ∧
          (π t).2.1 (Fin.last d) ≤ windowLevel σ c t.1.1 t.1.2) := by
      intro w π hπ hw hnot
      rw [not_and_or, not_le] at hnot
      rcases hnot with hne | hgt
      · filter_upwards [((continuous_snd.comp continuous_snd).comp hπ).continuousAt.prodMk
          (continuous_fst.comp continuous_fst).continuousAt |>.eventually
            ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
              (show (π ((s₀, R₀), (x, y))).2.2 ≠ s₀ by rwa [hw]))] with t ht
        exact fun e ↦ ht e.1
      · filter_upwards [(((continuous_apply _).comp ((continuous_fst.comp continuous_snd).comp hπ)
          ).sub (hlev.comp continuous_fst)).continuousAt.eventually (lt_mem_nhds
            (show 0 < (π ((s₀, R₀), (x, y))).2.1 (Fin.last d) - windowLevel σ c s₀ R₀ by
              rw [hw]; linarith))] with t ht
        exact fun e ↦ (sub_pos.1 ht).not_ge e.2
    by_cases hxl : x.2.2 = s₀ ∧ x.2.1 (Fin.last d) ≤ windowLevel σ c s₀ R₀
    · by_cases hyl : y.2.2 = s₀ ∧ y.2.1 (Fin.last d) ≤ windowLevel σ c s₀ R₀
      · filter_upwards [continuous_snd.continuousAt.eventually
          (hQ x hx hxl.1 hxl.2 y hy hyl.1 hyl.2)] with t ht e₁ _ e₂ _ m₁ m₂
        exact ht m₁ m₂ (e₁.trans e₂.symm)
      · filter_upwards [hpt y _ (continuous_snd.comp continuous_snd) rfl hyl]
          with t ht _ _ e₂ l₂ _ _
        exact absurd ⟨e₂, l₂⟩ ht
    · filter_upwards [hpt x _ (continuous_fst.comp continuous_snd) rfl hxl]
        with t ht e₁ l₁ _ _ _ _
      exact absurd ⟨e₁, l₁⟩ ht
  · rintro ⟨s, R⟩ ⟨hp, hsS, hR⟩ x hx hxs hxl y hy hys hyl
    have hin : ∀ w ∈ σ.M, w.2.2 = s → w.2.1 (Fin.last d) ≤ windowLevel σ c s R →
        w ∈ σ.M ∩ {x | x.2.2 ∈ S ∧ x.2.1 (Fin.last d) ≤ windowLevel σ c x.2.2 R₁} :=
      fun w hw hws hwl ↦ ⟨hw, hws ▸ hsS, hws ▸ hwl.trans (h.windowLevel_mono s hR.le)⟩
    exact hp (x, y) ⟨hin x hx hxs hxl, hin y hy hys hyl⟩ hxs hxl hys hyl hx hy

/-- The conditions hold near the centres. -/
theorem eventually_good_centre (hH : HasPositiveHessians σ c) (s : ExtSimplex l) :
    (∀ᶠ x in 𝓝 ((0 : Fin 0 → ℝ), c s, s), x ∈ σ.M → IsRadialAt σ c x) ∧
      IsTransverseAt σ c ((0 : Fin 0 → ℝ), c s, s) := by
  obtain ⟨q, δ, ε, g, hg, hpos⟩ := hH s
  exact ⟨eventually_radial_centre hg h finrank_euclideanSpace_fin rfl hpos,
    fun v hv hv0 ↦ Prod.ext (Subsingleton.elim _ _) ((centreProj_of_mem hv).symm.trans hv0)⟩

/-- The conditions on single points and on pairs near a point which meets those on single
points. -/
theorem eventually_good_pair (hH : HasPositiveHessians σ c) {x : Total 0 (d + 1) l}
    (hx : x ∈ σ.M) (ht : IsTransverseAt σ c x) (hr : IsRadialAt σ c x) :
    (∀ᶠ p : Total 0 (d + 1) l × Total 0 (d + 1) l in 𝓝 (x, x),
      p.1 ∈ σ.M → p.2 ∈ σ.M → p.1.2.2 = p.2.2.2 →
        IsTransverseAt σ c p.1 ∧ (centreFoot σ c p.1 = centreFoot σ c p.2 → p.1 = p.2)) ∧
    ∀ᶠ y in 𝓝 x, y ∈ σ.M → IsRadialAt σ c y := by
  obtain ⟨q, δ, ε, g, hg⟩ := exists_euclideanChart σ hx
  let b₀ : EuclideanSpace ℝ (Fin n) × (Fin (l + 1) → ℝ) := (q (x.1, x.2.1), x.2.2.1)
  have hb₀ : b₀ ∈ ball b₀ ε := mem_ball_self hg.pos
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin (d + 1) → ℝ) :=
    (centreProj σ c x.2.2).comp
      ((ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin (d + 1) → ℝ)).comp (chartVelocity g b₀))
  have hm : ∀ w, chartVelocity g b₀ w ∈ verticalSpace σ.M x := fun w ↦ by
    have := hg.velocity_mem (s := x.2.2) hb₀ w
    rwa [hg.apply_centre] at this
  have hT : Function.Injective T := (injective_iff_map_eq_zero _).2 fun w hw ↦ by
    rw [← hg.proj_velocity hb₀ w, ht _ (hm w) hw, map_zero]
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective T.toLinearMap
    (LinearMap.ker_eq_bot.2 hT)
  have h₁ : readDeriv σ c L.toContinuousLinearMap g (q (x.1, x.2.1), x.2.2) = 1 :=
    ContinuousLinearMap.ext fun w ↦ DFunLike.congr_fun hL w
  refine ⟨eventually_transverse_injective hg h finrank_euclideanSpace_fin _ h₁, ?_⟩
  rcases eq_or_ne x.2.1 (c x.2.2) with hxc | hne
  · rw [show x = ((0 : Fin 0 → ℝ), c x.2.2, x.2.2) from
      Prod.ext (Subsingleton.elim _ _) (Prod.ext hxc rfl)]
    exact (h.eventually_good_centre hH x.2.2).1
  · refine eventually_radial hg h finrank_euclideanSpace_fin _ h₁ hne (fun u ↦ ?_) hr
    have hle : T.range ≤ (centreProj σ c x.2.2).range := by
      rintro _ ⟨w, rfl⟩
      exact ⟨_, rfl⟩
    have hfin : Module.finrank ℝ (centreProj σ c x.2.2).range ≤ Module.finrank ℝ T.range := by
      refine ((Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le
        (LinearMap.snd ℝ (Fin 0 → ℝ) (Fin (d + 1) → ℝ)) _)).trans_eq
          ((σ.finrank_verticalSpace (h.mem x.2.2)).trans
            ((LinearMap.finrank_range_of_inj hT).trans finrank_euclideanSpace_fin).symm)
      rintro _ ⟨v, rfl⟩
      exact ⟨_, centreProj_mem _ v, rfl⟩
    exact (Submodule.eq_of_le_of_finrank_le hle hfin).ge ⟨u, rfl⟩

/-- Keeping the gaps of the feet is open along the members. -/
theorem eventually_isInSameGap {x : Total 0 (d + 1) l} (hx : x ∈ σ.M) (hg : IsInSameGap σ c x) :
    ∀ᶠ y in 𝓝 x, IsInSameGap σ c y := by
  refine eventually_all.2 fun i ↦ ?_
  rcases eq_or_ne i (Fin.last d) with rfl | hi
  · exact Eventually.of_forall fun _ h ↦ absurd rfl h
  refine (eventually_all.2 fun j ↦ ?_).mono fun y hy _ ↦ hy
  have hs : Continuous fun y : Total 0 (d + 1) l ↦ y.2.2 := continuous_snd.comp continuous_snd
  have hy : Continuous fun y : Total 0 (d + 1) l ↦ y.2.1 i :=
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have hf : Continuous fun y ↦ centreFoot σ c y i :=
    (continuous_apply i).comp h.continuous_centreFoot
  have ha := (ExtSimplex.IsSmooth.continuous ((σ.I i).smooth_a j)).comp hs
  have hb := (ExtSimplex.IsSmooth.continuous ((σ.I i).smooth_b j)).comp hs
  have hlt : (σ.I i).a j x.2.2 < (σ.I i).b j x.2.2 := (σ.I i).lt j x.2.2
  rcases not_and_or.1 (h.notMem_interval hx i (Or.inl hi) j) with h' | h'
  · filter_upwards [(isOpen_lt hy hb).mem_nhds (show x.2.1 i < _ by
        exact (not_le.1 h').trans hlt),
      (isOpen_lt hf ha).mem_nhds ((hg i hi j).1 (not_le.1 h'))] with y hy₁ hy₂
    exact ⟨fun _ ↦ hy₂, fun e ↦ absurd hy₁ e.not_gt⟩
  · filter_upwards [(isOpen_lt ha hy).mem_nhds (show _ < x.2.1 i by
        exact hlt.trans (not_le.1 h')),
      (isOpen_lt hb hf).mem_nhds ((hg i hi j).2 (not_le.1 h'))] with y hy₁ hy₂
    exact ⟨fun e ↦ absurd hy₁ e.not_gt, fun _ ↦ hy₂⟩

/-- **The proper fractions with small bowls form an open set.** -/
theorem isOpen_isSmallWindow (hH : HasPositiveHessians σ c) :
    IsOpen ({p | IsSmallWindow σ c p.1 p.2} : Set (ExtSimplex l × ℝ)) := by
  refine isOpen_iff_mem_nhds.2 fun ⟨s₀, R₀⟩ hR ↦ ?_
  have hgood := h.eventually_forall_low hR.mem_Ioo.2
    (Q := fun x _ ↦ IsTransverseAt σ c x ∧ IsRadialAt σ c x ∧ IsInSameGap σ c x)
    (s₀ := s₀) fun x hx hxs hxl y _ _ _ ↦ by
      obtain ⟨ht, hr, hgap⟩ := hR.good x hx hxs hxl
      obtain ⟨hpair, hrad⟩ := h.eventually_good_pair hH hx ht hr
      have hdiag : ∀ᶠ z in 𝓝 x, z ∈ σ.M → IsTransverseAt σ c z :=
        ((continuous_id.prodMk continuous_id).continuousAt.eventually hpair).mono
          fun z hz hzM ↦ (hz hzM hzM rfl).1
      filter_upwards [continuous_fst.continuousAt.eventually
        (hdiag.and (hrad.and (h.eventually_isInSameGap hx hgap)))] with p hp h₁ _ _
      exact ⟨hp.1 h₁, hp.2.1 h₁, hp.2.2⟩
  have hinj := h.eventually_forall_low hR.mem_Ioo.2
    (Q := fun x y ↦ centreFoot σ c x = centreFoot σ c y → x = y)
    (s₀ := s₀) fun x hx hxs hxl y hy hys hyl ↦ by
      rcases eq_or_ne x y with rfl | hne
      · obtain ⟨ht, hr, -⟩ := hR.good x hx hxs hxl
        exact (h.eventually_good_pair hH hx ht hr).1.mono fun p hp a b e ↦ (hp a b e).2
      · filter_upwards [(isOpen_ne_fun (h.continuous_centreFoot.comp continuous_fst)
          (h.continuous_centreFoot.comp continuous_snd)).mem_nhds
            (show centreFoot σ c x ≠ centreFoot σ c y from
              fun e ↦ hne (hR.injective x hx hxs hxl y hy hys hyl e))] with p hp _ _ _ e
        exact absurd e hp
  filter_upwards [hgood, hinj,
    continuous_snd.continuousAt.eventually (Ioo_mem_nhds hR.mem_Ioo.1 hR.mem_Ioo.2)]
    with p hg hi hp
  exact ⟨hp, fun x hx hs hl ↦ hg x hx hs hl x hx hs hl, hi⟩

/-- **Some fraction gives a small bowl.** -/
theorem exists_isSmallWindow (hH : HasPositiveHessians σ c) (s : ExtSimplex l) :
    ∃ R, IsSmallWindow σ c s R := by
  set x₀ : Total 0 (d + 1) l := ((0 : Fin 0 → ℝ), c s, s) with hx₀
  have hgap : IsInSameGap σ c x₀ := fun i _ j ↦ by
    simp only [hx₀, centreFoot_centre]
    exact ⟨id, id⟩
  obtain ⟨hrad, ht⟩ := h.eventually_good_centre hH s
  obtain ⟨hpair, -⟩ := h.eventually_good_pair hH (h.mem s) ht fun e ↦ absurd rfl e
  have hsingle : ∀ᶠ x in 𝓝 x₀, x ∈ σ.M →
      IsTransverseAt σ c x ∧ IsRadialAt σ c x ∧ IsInSameGap σ c x := by
    filter_upwards [(continuous_id.prodMk continuous_id).continuousAt.eventually hpair, hrad,
      h.eventually_isInSameGap (h.mem s) hgap] with x h₁ h₂ h₃ hx
    exact ⟨(h₁ hx hx rfl).1, h₂ hx, h₃⟩
  rw [nhds_prod_eq] at hpair
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 hpair
  obtain ⟨U, hUsub, hUo, hUx⟩ := _root_.mem_nhds_iff.1 (inter_mem hsingle (inter_mem hA hB))
  obtain ⟨δ, hδ, hev⟩ := h.eventually_mem hUo s hUx
  let D := (σ.I (Fin.last d)).b (Fin.last (K (Fin.last d))) s - c s (Fin.last d)
  have hD : 0 < D := sub_pos.2 (h.mem_box s (Fin.last d)).2
  let R := min (1 / 2) (δ / D)
  have hlow : ∀ x ∈ σ.M, x.2.2 = s → x.2.1 (Fin.last d) ≤ windowLevel σ c s R → x ∈ U :=
    fun x hx hs hl ↦ hev.self_of_nhds x hx hs <| hl.trans <| by
      have : R * D ≤ δ := (le_div_iff₀ hD).1 (min_le_right _ _)
      simp only [windowLevel]
      linarith
  refine ⟨R, ⟨lt_min (by norm_num) (div_pos hδ hD), (min_le_left _ _).trans_lt (by norm_num)⟩,
    fun x hx hs hl ↦ (hUsub (hlow x hx hs hl)).1 hx, fun x hx hs hl y hy hs' hl' ↦ ?_⟩
  have hp : (x, y) ∈ A ×ˢ B := ⟨(hUsub (hlow x hx hs hl)).2.1, (hUsub (hlow y hy hs' hl')).2.2⟩
  exact (hAB hp hx hy (hs.trans hs'.symm)).2

/-- **Small windows pull back.** -/
theorem isSmallWindow_spatial_iff (f : Fin (m + 1) → Fin (l + 1)) (s : ExtSimplex m) (R : ℝ) :
    IsSmallWindow (σ.spatial f) (fun t ↦ c (ExtSimplex.map f t)) s R ↔
      IsSmallWindow σ c (ExtSimplex.map f s) R := by
  have hfoot : ∀ x : Total 0 (d + 1) m,
      centreFoot (σ.spatial f) (fun t ↦ c (ExtSimplex.map f t)) x =
        centreFoot σ c (Total.map f x) := fun x ↦ by
    simp only [centreFoot, centreProj_spatial h f]
    rfl
  have hgood : ∀ x ∈ (σ.spatial f).M,
      (IsTransverseAt (σ.spatial f) (fun t ↦ c (ExtSimplex.map f t)) x ∧
        IsRadialAt (σ.spatial f) (fun t ↦ c (ExtSimplex.map f t)) x ∧
        IsInSameGap (σ.spatial f) (fun t ↦ c (ExtSimplex.map f t)) x) ↔
      (IsTransverseAt σ c (Total.map f x) ∧ IsRadialAt σ c (Total.map f x) ∧
        IsInSameGap σ c (Total.map f x)) := fun x hx ↦ by
    have hv : verticalSpace (σ.spatial f).M x = verticalSpace σ.M (Total.map f x) :=
      σ.verticalSpace_spatial f x hx
    simp only [IsTransverseAt, IsRadialAt, IsInSameGap, hfoot, centreProj_spatial h f, hv]
    rfl
  have hlev : windowLevel (σ.spatial f) (fun t ↦ c (ExtSimplex.map f t)) s R =
      windowLevel σ c (ExtSimplex.map f s) R := rfl
  have hlift : ∀ x : Total 0 (d + 1) l, x.2.2 = ExtSimplex.map f s →
      Total.map f (x.1, x.2.1, s) = x := fun x hx ↦ Prod.ext rfl (Prod.ext rfl hx.symm)
  constructor
  · rintro ⟨hR, hg, hi⟩
    refine ⟨hR, fun x hx hxs hxl ↦ ?_, fun x hx hxs hxl y hy hys hyl e ↦ ?_⟩
    · have hx' : (x.1, x.2.1, s) ∈ (σ.spatial f).M := by
        show Total.map f (x.1, x.2.1, s) ∈ σ.M
        rwa [hlift x hxs]
      have := (hgood _ hx').1 (hg _ hx' rfl (hlev ▸ hxl))
      rwa [hlift x hxs] at this
    · have := hi (x.1, x.2.1, s) (show Total.map f _ ∈ σ.M by rwa [hlift x hxs]) rfl (hlev ▸ hxl)
        (y.1, y.2.1, s) (show Total.map f _ ∈ σ.M by rwa [hlift y hys]) rfl (hlev ▸ hyl)
        (by rwa [hfoot, hfoot, hlift x hxs, hlift y hys])
      rw [← hlift x hxs, ← hlift y hys, this]
  · rintro ⟨hR, hg, hi⟩
    refine ⟨hR, fun x hx hxs hxl ↦ (hgood x hx).2 (hg _ hx ?_ (hlev ▸ hxl)),
      fun x hx hxs hxl y hy hys hyl e ↦ ?_⟩
    · exact congrArg (ExtSimplex.map f) hxs
    · have := hi _ hx (congrArg (ExtSimplex.map f) hxs) (hlev ▸ hxl) _ hy
        (congrArg (ExtSimplex.map f) hys) (hlev ▸ hyl) (by rwa [hfoot, hfoot] at e)
      exact Prod.ext (congrArg Prod.fst this :)
        (Prod.ext (congrArg (fun z ↦ z.2.1) this :) (hxs.trans hys.symm))

end IsBowlFamily

section Squeeze

variable {k n : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))}
  {K : Fin (k + (n + 1)) → ℕ}
  (σ : Labels.LabelledSimplex (r := 0) (e := k) (n := n + 1) a K l)
  {c : ExtSimplex l → Fin (k + (n + 1)) → ℝ}
  (h : IsBowlFamily (d := k + n) σ.toPBordSimplex c)
  (R : ExtSimplex l → ℝ) (hR : ExtSimplex.IsSmooth R) (hR' : ∀ s, R s ∈ Ioc (0 : ℝ) 1)

/-- **The squeeze by small windows gives small bowls.** -/
theorem isSmallBowl_squeeze
    (hsmall : ∀ s, IsSmallWindow (d := k + n) σ.toPBordSimplex c s (R s)) :
    IsSmallBowl (d := k + n) (squeeze σ h R hR hR').toPBordSimplex c := by
  have hlow : ∀ x ∈ (squeeze σ h R hR hR').M,
      x.2.1 (Fin.last (k + n)) ≤ windowLevel (d := k + n) σ.toPBordSimplex c x.2.2 (R x.2.2) :=
    fun x hx ↦ by
      have := (hx.2 (Fin.last (k + n))).2
      simp only [squeezedIntervals, shrinkLast, Function.update_self, shrinkTimes] at this
      exact this.le
  have hI : ∀ i, i ≠ Fin.last (k + n) → (squeeze σ h R hR hR').I i = σ.I i := fun i hi ↦
    Function.update_of_ne hi _ _
  refine { isBowlFamily_squeeze σ h R hR hR' with
    transverse := fun x hx v hv hv0 ↦ ?_
    injective := fun x hx y hy hxy e ↦ ?_
    radial := fun x hx hne v hv e ↦ ?_
    same_gap := fun x hx i hi j ↦ ?_ }
  · rw [centreProj_squeeze σ h R hR hR'] at hv0
    exact ((hsmall x.2.2).good x hx.1 rfl (hlow x hx)).1 v
      ((verticalSpace_squeeze σ h R hR hR' hx).le hv) hv0
  · simp only [centreFoot, centreProj_squeeze σ h R hR hR'] at e
    exact (hsmall x.2.2).injective x hx.1 rfl (hlow x hx) y hy.1 hxy.symm
      (hxy ▸ hlow y hy) e
  · rw [centreProj_squeeze σ h R hR hR'] at e
    exact ((hsmall x.2.2).good x hx.1 rfl (hlow x hx)).2.1 hne v
      ((verticalSpace_squeeze σ h R hR hR' hx).le hv) e
  · have := ((hsmall x.2.2).good x hx.1 rfl (hlow x hx)).2.2 i hi
    simp only [centreFoot, centreProj_squeeze σ h R hR hR'] at this ⊢
    rw! [hI i hi]
    exact this j

end Squeeze

end TangleGeneral.Higher
