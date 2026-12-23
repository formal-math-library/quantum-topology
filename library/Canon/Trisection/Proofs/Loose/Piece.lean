/-
A short piece of a curve near a point in a chart that straightens the lines of other colours.
-/
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Trisection.Proofs.Loose.Box
import Canon.Trisection.Proofs.Loose.Lift

/-!
# Pieces

A short enough piece of a curve close to the core of a band may be changed freely among such
curves, the markings staying related, when a chart at its place has the curves of the other
colours as axes and the core is not vertical in it.

## Main definitions and results

* `HandleCalculus.IsFlexible`: such a place of the band.
* `HandleCalculus.exists_isFlexible_of_chart`.
-/

open Set Function Filter Canon Canon.CodeValue
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus

variable {I : Type*} {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- Among the curves within `δ` of the core of `f` that take the place of the curve `i` in loose
systems with the curves `base` of the other colours, a change within `δ` of the angle `τ` keeps
the markings related. -/
def IsFlexible (o : ManifoldOrientation (𝓡 2) F) (col : I → Fin 3)
    (base : I → SimpleClosedCurve (𝓡 2) F) (i : I) (f : ℝ × ℝ → F) (τ δ : ℝ) : Prop :=
  ∀ l r, τ - δ < l → l < r → r < τ + δ → ∀ γ γ' : I → SimpleClosedCurve (𝓡 2) F,
    IsLooseSystem col γ → IsLooseSystem col γ' → (∀ j, j ≠ i → γ' j = γ j) →
    (∀ j, col j ≠ col i → γ j = base j) →
    (∀ j, j ≠ i → col j = col i → Disjoint (Set.range f) (γ j).range) →
    IsNearCore f δ (γ i) → IsNearCore f δ (γ' i) →
    (∀ t ∈ Icc r (l + 1), (γ' i).toFun =ᶠ[𝓝 t] (γ i).toFun) →
    ∀ {X Y : Type} (M : Marking col X) (N : Marking col Y) (pt : X → F) (pt' : Y → F),
      IsMarkingOf o γ M pt → IsMarkingOf o γ' N pt' → M.Related N

variable [T2Space F] [Finite I] {o : ManifoldOrientation (𝓡 2) F} {col : I → Fin 3}
  {base : I → SimpleClosedCurve (𝓡 2) F} {i : I} {f : ℝ × ℝ → F} {τ : ℝ}

/-- A place of the band is flexible if a chart there has the other curves as axes and the core is
not vertical. -/
theorem exists_isFlexible_of_chart (hf : IsAnnularBand (𝓡 2) f) {colour : Fin 3 ≃ Fin 3}
    {line : Fin 3 → I} {corner : Bool} (h0 : line 0 = i)
    (hcol : ∀ k, (k = 2 → corner = true) → col (line k) = colour k) {κ : ℝ × ℝ → F} {ρ b b' : ℝ}
    (hρ : 0 < ρ) (hinj : InjOn κ (Metric.ball 0 ρ))
    (hsm : ∀ q ∈ Metric.ball (0 : ℝ × ℝ) ρ, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ κ q)
    (hbij : ∀ q ∈ Metric.ball (0 : ℝ × ℝ) ρ, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ q))
    (hz : κ 0 = f (τ, 0))
    (hU : ∀ v : ℝ × ℝ, differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ 0 v =
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (τ, 0) (1, 0) → v.1 ≠ 0)
    (haxis : ∀ u, |u| < ρ → κ (u, 0) = base (line 1) (b + u))
    (hvert : corner = true → ∀ v, |v| < ρ → κ (0, v) = base (line 2) (b' + v))
    (hone : ∀ q ∈ Metric.ball (0 : ℝ × ℝ) ρ, ∀ j, col j = colour 1 → κ q ∈ (base j).range →
      j = line 1 ∧ q.2 = 0)
    (htwo : ∀ q ∈ Metric.ball (0 : ℝ × ℝ) ρ, ∀ j, col j = colour 2 → κ q ∈ (base j).range →
      corner = true ∧ j = line 2 ∧ q.1 = 0) :
    ∃ δ > 0, δ ≤ 1 / 8 ∧ IsFlexible o col base i f τ δ := by
  classical
  set D := Metric.ball (0 : ℝ × ℝ) ρ with hD
  have hDo : IsOpen D := Metric.isOpen_ball
  have h0D : (0 : ℝ × ℝ) ∈ D := Metric.mem_ball_self hρ
  have hinv := fun q (hq : q ∈ D) => map_nhds_and_contMDiffAt_invFunOn (I := 𝓘(ℝ, ℝ × ℝ))
    (J := 𝓡 2) hDo (fun y hy => (hsm y hy).contMDiffWithinAt) hinj hq (hbij q hq)
  set K := κ '' D with hK
  have hKo : IsOpen K := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨q, hq, rfl⟩
    rw [← (hinv q hq).1]
    exact image_mem_map (hDo.mem_nhds hq))
  set G : ℝ × ℝ → ℝ × ℝ := fun p => invFunOn κ D (f p) with hG
  have hGsm : ∀ p, f p ∈ K → ContDiffAt ℝ ∞ G p := by
    rintro p ⟨q, hq, he⟩
    exact contMDiffAt_iff_contDiffAt.1 ((he ▸ (hinv q hq).2).comp p (hf.contMDiff p))
  have hG0 : G (τ, 0) = 0 := by
    show invFunOn κ D (f (τ, 0)) = 0
    rw [← hz]
    exact hinj.leftInvOn_invFunOn h0D
  have hfK : f (τ, 0) ∈ K := ⟨0, h0D, hz⟩
  have hfev : ∀ᶠ p in 𝓝 ((τ, 0) : ℝ × ℝ), f p ∈ K :=
    hf.contMDiff.continuous.continuousAt.eventually (hKo.mem_nhds hfK)
  set c := (fderiv ℝ G (τ, 0) (1, 0)).1 with hc
  have hc0 : c ≠ 0 := by
    refine hU _ ?_
    have he : f =ᶠ[𝓝 ((τ, 0) : ℝ × ℝ)] κ ∘ G := hfev.mono fun p hp => (invFunOn_eq hp).symm
    have hd := he.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 2)
    rw [mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) (τ, 0)
      ((hG0.symm ▸ hsm 0 h0D).mdifferentiableAt (by simp))
      ((hGsm _ hfK).contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at hd
    rw [differential, differential, hd, hG0]
    rfl
  -- the scale on which the core is not vertical
  set Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun w =>
    c * (fderiv ℝ G w.1 (1 + w.2.1, w.2.2)).1 with hΦ
  have hΦc : ContinuousAt Φ ((τ, 0), (0, 0)) :=
    continuousAt_const.mul (continuous_fst.continuousAt.comp
      (((((hGsm _ hfK).fderiv_right (m := ∞) (by simp)).continuousAt).comp
        (x := ((τ, 0), ((0 : ℝ), (0 : ℝ)))) continuous_fst.continuousAt).clm_apply
          (by fun_prop)))
  have hΦ0 : 0 < Φ ((τ, 0), (0, 0)) := by
    simp only [hΦ, add_zero]
    exact mul_self_pos.2 hc0
  have hev : ∀ᶠ w in 𝓝 (((τ, 0), (0, 0)) : (ℝ × ℝ) × ℝ × ℝ), f w.1 ∈ K ∧ 0 < Φ w :=
    ((continuous_fst.tendsto (((τ, 0), (0, 0)) : (ℝ × ℝ) × ℝ × ℝ)).eventually hfev).and
      (hΦc.eventually (lt_mem_nhds hΦ0))
  obtain ⟨e, he, hsmall⟩ := Metric.eventually_nhds_iff.1 hev
  set η := e / 8 with hη
  have hη0 : 0 < η := by positivity
  have hnear : ∀ p a : ℝ × ℝ, dist p (τ, 0) < 4 * η → dist a (0, 0) < η →
      f p ∈ K ∧ 0 < Φ (p, a) := fun p a hp ha => @hsmall (p, a) (by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simp only [hη] at hp; linarith, by simp only [hη] at ha; linarith⟩)
  -- the scale of the box
  set K₁ := f '' (Ioo (τ - η) (τ + η) ×ˢ Ioo (-η) η) with hK₁
  have hK₁o : IsOpen K₁ :=
    (hf.isBandOn hη0).isOpen_image (isOpen_Ioo.prod isOpen_Ioo) fun q hq => abs_lt.2 hq.2
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff.1 ((hsm 0 h0D).continuousAt.eventually
    (hK₁o.mem_nhds (hz ▸ ⟨(τ, 0), ⟨⟨by linarith, by linarith⟩, by linarith, hη0⟩, rfl⟩)))
  set ρ₁ := min (min ρ₀ ρ) (1 / 2) with hρ₁
  have hρ₁0 : 0 < ρ₁ := lt_min (lt_min hρ₀ hρ) one_half_pos
  obtain ⟨δ₀, hδ₀, hGball⟩ := Metric.continuousAt_iff.1 (hGsm _ hfK).continuousAt ρ₁ hρ₁0
  rw [hG0] at hGball
  set δ := min (min η (δ₀ / 3)) (1 / 8) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hη0 (by linarith)) (by norm_num)
  have hδη : δ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ δ₀ / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ8 : δ ≤ 1 / 8 := min_le_right _ _
  refine ⟨δ, hδ0, hδ8, ?_⟩
  intro l r hl hlr hr γ γ' hls hls' heq hbase hdisj hnc hnc' hagree X Y M N pt pt' hM hN
  -- ends off the other colours
  set S := {t | t ∈ Icc (τ - δ) (τ + δ) ∧ γ i t ∈ crossingSet col γ} with hS
  have hSfin : S.Finite := by
    refine Set.Finite.of_finite_image (f := fun t => γ i t) ?_ fun a ha a' ha' he => ?_
    · exact (hls.finite_crossingSet o).subset (by rintro _ ⟨t, ⟨-, ht⟩, rfl⟩; exact ht)
    · exact Box.eq_of_mem_Ico (a := τ - δ) ⟨ha.1.1, by linarith [ha.1.2]⟩
        ⟨ha'.1.1, by linarith [ha'.1.2]⟩ he
  obtain ⟨l', hl', hlS⟩ := (Ioo_infinite hl).exists_notMem_finite hSfin
  obtain ⟨r', hr', hrS⟩ := (Ioo_infinite hr).exists_notMem_finite hSfin
  have hgl : ∀ t, l' ≤ t ∧ t ≤ l ∨ r ≤ t ∧ t ≤ l' + 1 →
      (γ' i).toFun =ᶠ[𝓝 t] (γ i).toFun := by
    rintro t (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h := hagree (t + 1) ⟨by linarith [hl'.1], by linarith⟩
      have hc' : Tendsto (fun u : ℝ => u + 1) (𝓝 t) (𝓝 (t + 1)) :=
        (continuous_add_const (1 : ℝ)).tendsto t
      filter_upwards [hc'.eventually h] with u hu
      rw [← (γ' i).periodic u, ← (γ i).periodic u]
      exact hu
    · exact hagree t ⟨h1, by linarith [hl'.2]⟩
  -- coordinates along curves near the core
  set H : SimpleClosedCurve (𝓡 2) F → ℝ → ℝ × ℝ := fun g t => invFunOn κ D (g t) with hH
  have hwindow : ∀ t ∈ Icc l' r', t ∈ Ioo (τ - δ) (τ + δ) := fun t ht =>
    ⟨hl'.1.trans_le ht.1, ht.2.trans_lt hr'.2⟩
  have hlift : ∀ g, IsNearCore f δ g →
      (∀ t ∈ Ioo (τ - 2 * η) (τ + 2 * η), g t ∈ K ∧ DifferentiableAt ℝ (H g) t ∧
        0 < c * deriv (fun u => (H g u).1) t) ∧
      (∀ t ∈ Ioo (τ - δ) (τ + δ), dist (H g t) 0 < ρ₁) ∧
      ∀ t, g t ∈ K₁ → ∃ n : ℤ, t + n ∈ Ioo (τ - 2 * η) (τ + 2 * η) := by
    rintro g ⟨ξ, ζ, hs, hg⟩
    have hξ : ∀ t, |ξ t| < δ ∧ |ζ t| < δ := fun t => ⟨(hs.abs_lt t).1, (hs.abs_lt t).2.1⟩
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨a1, a2, a3, a4⟩ := hs.abs_lt t
      have hp : dist ((t + ξ t, ζ t) : ℝ × ℝ) (τ, 0) < 4 * η := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_lt, abs_lt]
        rw [abs_lt] at a1 a2
        exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith, by linarith⟩
      have ha : dist ((deriv ξ t, deriv ζ t) : ℝ × ℝ) (0, 0) < η := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
        exact ⟨a3.trans_le hδη, a4.trans_le hδη⟩
      obtain ⟨hpK, hpos⟩ := hnear _ _ hp ha
      have hfun : H g = fun u => G (u + ξ u, ζ u) := funext fun u => by
        simp only [hH, hG, hg]
      have hd : HasDerivAt (fun u => G (u + ξ u, ζ u))
          (fderiv ℝ G (t + ξ t, ζ t) (1 + deriv ξ t, deriv ζ t)) t :=
        ((hGsm _ hpK).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
          (f := fun u => (u + ξ u, ζ u))
          (((hasDerivAt_id' t).fun_add
            (hs.contDiff_shift.differentiable (by simp) t).hasDerivAt).prodMk
            (hs.contDiff_height.differentiable (by simp) t).hasDerivAt)
      have hd1 : HasDerivAt (fun u => (G (u + ξ u, ζ u)).1)
          (fderiv ℝ G (t + ξ t, ζ t) (1 + deriv ξ t, deriv ζ t)).1 t :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
      refine ⟨by rw [hg]; exact hpK, hfun ▸ hd.differentiableAt, ?_⟩
      rw [hfun, hd1.deriv]
      exact hpos
    · obtain ⟨a1, a2⟩ := hξ t
      have := hGball (x := (t + ξ t, ζ t)) (by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_lt, abs_lt]
        rw [abs_lt] at a1 a2
        exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith, by linarith⟩)
      simpa only [hH, hG, hg] using this
    · obtain ⟨p, hp, hpe⟩ := ht
      rw [hg] at hpe
      obtain ⟨-, n, hn⟩ := hf.injective_mod _ _ hpe
      refine ⟨-n, ?_⟩
      have h1 := hp.1
      have a1 := abs_lt.1 (hξ t).1
      have hn' : t + ξ t = p.1 + n := hn
      push_cast
      exact ⟨by linarith [h1.1, a1.2], by linarith [h1.2, a1.1]⟩
  have hright : ∀ {g : SimpleClosedCurve (𝓡 2) F} {t}, g t ∈ K → κ (H g t) = g t :=
    fun h => invFunOn_eq h
  have hends : ∀ t, t = l' ∨ t = r' → t ∈ Icc l' r' ∧ t ∉ S ∧ H (γ' i) t = H (γ i) t := by
    rintro t (rfl | rfl)
    · exact ⟨left_mem_Icc.2 (by linarith [hl'.2, hr'.1]), hlS,
        congrArg (invFunOn κ D) (hgl _ (.inl ⟨le_rfl, hl'.2.le⟩)).self_of_nhds⟩
    · exact ⟨right_mem_Icc.2 (by linarith [hl'.2, hr'.1]), hrS,
        congrArg (invFunOn κ D) (hgl _ (.inr ⟨hr'.1.le, by linarith [hl'.1, hr'.2]⟩)).self_of_nhds⟩
  have hwin2 : ∀ t ∈ Icc l' r', t ∈ Ioo (τ - 2 * η) (τ + 2 * η) := fun t ht =>
    ⟨by linarith [(hwindow t ht).1], by linarith [(hwindow t ht).2]⟩
  have hρsub : ∀ q : ℝ × ℝ, dist q 0 < ρ₁ → q ∈ D ∧ κ q ∈ K₁ := fun q hq =>
    ⟨Metric.mem_ball.2 (hq.trans_le ((min_le_left _ _).trans (min_le_right _ _))),
      hball (hq.trans_le ((min_le_left _ _).trans (min_le_left _ _)))⟩
  set first := (H (γ i) l').1 with hfirst
  set last := (H (γ i) r').1 with hlast
  set low := (H (γ i) l').2 with hlow
  set high := (H (γ i) r').2 with hhigh
  have hmono : ∀ g, IsNearCore f δ g →
      StrictMonoOn (fun t => c * (H g t).1) (Ioo (τ - 2 * η) (τ + 2 * η)) := fun g hg =>
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht => (((hlift g hg).1 t ht).2.1.continuousAt.fst.const_mul c).continuousWithinAt)
      fun t ht => by
        have ht' := interior_subset ht
        rw [deriv_const_mul _ ((hlift g hg).1 t ht').2.1.fst]
        exact ((hlift g hg).1 t ht').2.2
  have hfl : c * first < c * last :=
    hmono _ hnc (hwin2 _ (hends _ (.inl rfl)).1) (hwin2 _ (hends _ (.inr rfl)).1)
      (by linarith [hl'.2, hr'.1])
  have hne : first ≠ last := fun h => by rw [h] at hfl; exact lt_irrefl _ hfl
  have hcoord : ∀ g, IsNearCore f δ g → ∀ t ∈ Icc l' r',
      |(H g t).1| < ρ₁ ∧ |(H g t).2| < ρ₁ := fun g hg t ht => by
    have := (hlift g hg).2.1 t (hwindow t ht)
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at this
    simpa using this
  have hρρ : ρ₁ ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  have hoff : ∀ t, t = l' ∨ t = r' → (H (γ i) t).2 ≠ 0 := fun t ht h2 => by
    obtain ⟨htI, htS, -⟩ := hends t ht
    refine htS ⟨Ioo_subset_Icc_self (hwindow t htI), i, line 1, ?_, ⟨t, rfl⟩, ?_⟩
    · rw [← h0, hcol 0 (by simp), hcol 1 (by simp)]
      exact colour.injective.ne (by decide)
    · have hax := haxis (H (γ i) t).1 ((hcoord _ hnc t htI).1.trans_le hρρ)
      have he : (H (γ i) t) = ((H (γ i) t).1, 0) := Prod.ext rfl h2
      rw [← he, hright ((hlift _ hnc).1 t (hwin2 t htI)).1] at hax
      rw [hbase (line 1) (by
        rw [← h0, hcol 0 (by simp), hcol 1 (by simp)]
        exact colour.injective.ne (by decide))]
      exact ⟨_, hax.symm⟩
  let B : Box F col :=
    { colour := colour
      line := line
      corner := corner && decide ((0 : ℝ) ∈ Ioo (min first last) (max first last))
      chart := κ
      left := l'
      right := r'
      first := first
      last := last
      base := b
      base' := b'
      height := ρ₁
      low := low
      high := high
      col_line := fun k hk => hcol k fun h2 => (Bool.and_eq_true_iff.1 (hk h2)).1
      left_lt_right := by linarith [hl'.2, hr'.1]
      right_lt := by linarith [hl'.1, hr'.2]
      first_ne_last := hne
      width_le := by
        have h1 := abs_lt.1 (hcoord _ hnc _ (hends _ (.inl rfl)).1).1
        have h2 := abs_lt.1 (hcoord _ hnc _ (hends _ (.inr rfl)).1).1
        have h3 : ρ₁ ≤ 1 / 2 := min_le_right _ _
        rcases le_total first last with h | h
        · rw [max_eq_right h, min_eq_left h]; linarith
        · rw [max_eq_left h, min_eq_right h]; linarith
      height_pos := hρ₁0
      height_le := min_le_right _ _
      corner_mem := fun h => of_decide_eq_true (Bool.and_eq_true_iff.1 h).2
      low_ne := hoff l' (.inl rfl)
      high_ne := hoff r' (.inr rfl) }
  have hdom : ∀ q ∈ B.domain, dist q 0 < ρ₁ := fun q hq => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hq
    have h4 := abs_lt.1 (hcoord _ hnc _ (hends _ (.inl rfl)).1).1
    have h5 := abs_lt.1 (hcoord _ hnc _ (hends _ (.inr rfl)).1).1
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, abs_lt]
    exact ⟨⟨(lt_min h4.1 h5.1).trans h1, h2.trans (max_lt h4.2 h5.2)⟩, h3⟩
  have hrange1 : ∀ u ∈ Ioo (min first last) (max first last), |u| < ρ := fun u hu => by
    have := hdom (u, 0) ⟨hu, neg_lt_zero.2 hρ₁0, hρ₁0⟩
    rw [Prod.dist_eq, max_lt_iff] at this
    simp only [Real.dist_eq, Prod.fst_zero, sub_zero] at this
    exact this.1.trans_le hρρ
  have hbc : ∀ k, (k = 2 → corner = true) → k ≠ 0 → γ (line k) = base (line k) := fun k hk hk0 =>
    hbase _ (by rw [← h0, hcol 0 (by simp), hcol k hk]; exact colour.injective.ne hk0)
  have hbj : ∀ j k, col j = colour k → k ≠ 0 → γ j = base j := fun j k hj hk0 =>
    hbase _ (by rw [← h0, hcol 0 (by simp), hj]; exact colour.injective.ne hk0)
  have hclear : B.IsClear γ := by
    refine ⟨fun u hu => ?_, fun hcor v hv => ?_, fun q hq j hj hm => ?_, fun q hq j hj hm => ?_,
      fun q hq j hj hm => ?_⟩
    · show κ (u, 0) = γ (line 1) (b + u)
      rw [hbc 1 (by simp) (by decide)]
      exact haxis u (hrange1 u hu)
    · have hcor' : corner = true := (Bool.and_eq_true_iff.1 hcor).1
      show κ (0, v) = γ (line 2) (b' + v)
      rw [hbc 2 (fun _ => hcor') (by decide)]
      exact hvert hcor' v ((abs_lt.2 hv).trans_le hρρ)
    · show j = line 0
      rw [h0]
      by_contra hji
      have hjc : col j = col i := by rw [hj, ← h0, hcol 0 (by simp)]
      refine disjoint_left.1 (hdisj j hji hjc) ?_ hm
      exact image_subset_range f _ (hρsub q (hdom q hq)).2
    · exact hone q (hρsub q (hdom q hq)).1 j hj (hbj j 1 hj (by decide) ▸ hm)
    · obtain ⟨h1, h2, h3⟩ := htwo q (hρsub q (hdom q hq)).1 j hj (hbj j 2 hj (by decide) ▸ hm)
      refine ⟨Bool.and_eq_true_iff.2 ⟨h1, decide_eq_true ?_⟩, h2, h3⟩
      exact h3 ▸ hq.1
  have hchart : B.IsChart :=
    ⟨hinj.mono fun q hq => (hρsub q (hdom q hq)).1, fun q hq => hsm q (hρsub q (hdom q hq)).1,
      fun q hq => hbij q (hρsub q (hdom q hq)).1⟩
  have hpass : ∀ g, IsNearCore f δ g → H g l' = H (γ i) l' → H g r' = H (γ i) r' →
      B.IsPass g := by
    intro g hg hgl' hgr'
    obtain ⟨hL1, hL2, hL3⟩ := hlift g hg
    have hlr' : l' ≤ r' := by linarith [hl'.2, hr'.1]
    refine ⟨fun t ht => ?_, fun t => (H g t).1, fun t => (H g t).2,
      fun t ht => (hL1 t (hwin2 t ht)).2.1.continuousAt.fst.continuousWithinAt,
      fun t ht => (hL1 t (hwin2 t ht)).2.1.continuousAt.snd.continuousWithinAt,
      congrArg Prod.fst hgl', congrArg Prod.fst hgr', congrArg Prod.snd hgl',
      congrArg Prod.snd hgr', fun t ht => ?_⟩
    · rintro ⟨q, hq, hqe⟩
      obtain ⟨hqD, hqK⟩ := hρsub q (hdom q hq)
      obtain ⟨n, hn⟩ := hL3 t (hqe ▸ hqK)
      have hqH : H g (t + n) = q := by
        show invFunOn κ D (g (t + n)) = q
        rw [apply_add_int, ← hqe]
        exact hinj.leftInvOn_invFunOn hqD
      obtain ⟨h1, h2⟩ : min first last < q.1 ∧ q.1 < max first last := hq.1
      have hmg := hmono g hg
      have hlo : c * first < c * q.1 ∧ c * q.1 < c * last := by
        rcases lt_or_gt_of_ne hc0 with hc' | hc'
        · have hlt : last < first := (mul_lt_mul_left_of_neg hc').1 hfl
          rw [min_eq_right hlt.le] at h1
          rw [max_eq_left hlt.le] at h2
          exact ⟨mul_lt_mul_of_neg_left h2 hc', mul_lt_mul_of_neg_left h1 hc'⟩
        · have hlt : first < last := lt_of_mul_lt_mul_left hfl hc'.le
          rw [min_eq_left hlt.le] at h1
          rw [max_eq_right hlt.le] at h2
          exact ⟨mul_lt_mul_of_pos_left h1 hc', mul_lt_mul_of_pos_left h2 hc'⟩
      have hin : l' < t + n ∧ t + n < r' := by
        constructor
        · refine (hmg.lt_iff_lt (hwin2 _ (left_mem_Icc.2 hlr')) hn).1 ?_
          rw [hqH, congrArg Prod.fst hgl']
          exact hlo.1
        · refine (hmg.lt_iff_lt hn (hwin2 _ (right_mem_Icc.2 hlr'))).1 ?_
          rw [hqH, congrArg Prod.fst hgr']
          exact hlo.2
      have ht1 : r' ≤ t ∧ t ≤ l' + 1 := ht
      have n1 : (n : ℝ) < (0 : ℤ) := by push_cast; linarith
      have n2 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith
      rw [Int.cast_lt] at n1 n2
      omega
    · obtain ⟨hK', hdiff, hpos⟩ := hL1 t (hwin2 t (Ioo_subset_Icc_self ht))
      refine ⟨(hright hK').symm, abs_lt.1 (hcoord g hg t (Ioo_subset_Icc_self ht)).2,
        hdiff.fst, hdiff.snd, ?_⟩
      show 0 < (last - first) * deriv (fun u => (H g u).1) t
      have h1 : 0 < c * (last - first) := by linarith
      nlinarith [mul_pos h1 hpos, mul_self_pos.2 hc0]
  refine Box.related hchart hls hls' (fun j hj => heq j (h0 ▸ hj)) hclear ?_ ?_ ?_ hM hN
  · show B.IsPass (γ (line 0))
    rw [h0]
    exact hpass _ hnc rfl rfl
  · show B.IsPass (γ' (line 0))
    rw [h0]
    exact hpass _ hnc' (hends _ (.inl rfl)).2.2 (hends _ (.inr rfl)).2.2
  · show ∀ t ∈ Icc r' (l' + 1), (γ' (line 0)).toFun =ᶠ[𝓝 t] (γ (line 0)).toFun
    rw [h0]
    exact fun t ht => hgl t (.inr ⟨hr'.1.le.trans ht.1, ht.2⟩)

end HandleCalculus

end
