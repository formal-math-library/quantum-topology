/-
The figure of a handle cobordism under the homeomorphism of two handle spaces.
-/
import Canon.DGGPR.Proofs.Local.ImageFamily
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Quotient

/-!
# Figures of handle cobordisms are natural

The map of a handle space is regular along all vertical ribbons and in the column of the arc.  So
the homeomorphism of two handle spaces over compatible homeomorphisms is a local diffeomorphism
along the figure, and carries the figure of one to that of the other.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.isLocalDiffeomorphAt_of_mem_figure`.
* `BordismPresentation.ModularFunctor.IsHandleMap.map_handleFigure`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Function

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- Turning over the arc: the reflection of the plane and the height `u` to `2 - u`. -/
def arcTurn : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) where
  toFun p := (seamReflection p.1, 2 - p.2)
  invFun p := (seamReflection p.1, 2 - p.2)
  left_inv p := by simp [seamReflection]
  right_inv p := by simp [seamReflection]
  contMDiff_toFun := by
    rw [contMDiff_iff_contDiff]
    exact (Complex.conjCLE.contDiff.neg.comp contDiff_fst).prodMk (contDiff_const.sub contDiff_snd)
  contMDiff_invFun := by
    rw [contMDiff_iff_contDiff]
    exact (Complex.conjCLE.contDiff.neg.comp contDiff_fst).prodMk (contDiff_const.sub contDiff_snd)

/-- The reflection does not change the absolute value. -/
theorem norm_seamReflection (z : ℂ) : ‖seamReflection z‖ = ‖z‖ := by
  simp [seamReflection]

/-- The places in the column of the arc lie near its axis and between its feet. -/
theorem arcPlace_mem {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ × ℝ} (hp : p ∈ column) :
    arcPlace r p ∈ ball (0 : ℂ) r ×ˢ Ioo (0 : ℝ) 2 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  refine ⟨mem_ball_zero_iff.2 ?_, ⟨?_, ?_⟩⟩
  · show ‖((r / 4 : ℝ) : ℂ) * (-Complex.I) *
      ((p.1 - 1 / 2 : ℝ) + (p.2.1 - 1 / 2 : ℝ) * Complex.I)‖ < r
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hle : ‖((p.1 - 1 / 2 : ℝ) : ℂ) + ((p.2.1 - 1 / 2 : ℝ) : ℂ) * Complex.I‖
        ≤ 1 / 2 + 1 / 2 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    nlinarith [norm_nonneg (((p.1 - 1 / 2 : ℝ) : ℂ) + ((p.2.1 - 1 / 2 : ℝ) : ℂ) * Complex.I)]
  · show 0 < 1 + (p.2.2 - 1 / 2) / 2
    linarith [h3.1]
  · show 1 + (p.2.2 - 1 / 2) / 2 < 2
    linarith [h3.2]

/-- The places in the column are smooth in the point. -/
theorem contDiff_arcPlace (r : ℝ) : ContDiff ℝ ∞ (arcPlace r) :=
  (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.sub contDiff_const)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.fst.sub contDiff_const)).mul
      contDiff_const))).prodMk
    (contDiff_const.add ((contDiff_snd.snd.sub contDiff_const).div_const _))

variable {S S' T T' : ParametrizedSurface} {a b : S.index} {a' b' : S'.index}
  {G : Gluing S a b T} {G' : Gluing S' a' b' T'} {X : SmoothModel S} {X' : SmoothModel S'}
  {Y : SmoothModel T} {Y' : SmoothModel T'} {B : BordismB X.surface Y.surface}
  {B' : BordismB X'.surface Y'.surface} {q : X.surface.carrier × ℝ → B.carrier}
  {q' : X'.surface.carrier × ℝ → B'.carrier} {r : ℝ}

/-- The map of a handle space is regular along every vertical. -/
theorem IsHandleMap.regular_disc (hq : IsHandleMap G X Y B q r) (i : S.index) {p : ℂ × ℝ}
    (hp : p ∈ ball (0 : ℂ) r ×ˢ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞
      (fun p : ℂ × ℝ => q (X.disc i p.1, p.2)) p := by
  by_cases hi : i ∈ range G.keep
  · obtain ⟨j, rfl⟩ := hi
    exact hq.regular_keep j p hp
  have hab : i = a ∨ i = b := by
    have := G.range_keep ▸ hi
    simpa only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_not] using this
  rcases hab with rfl | rfl
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (hq.regular_arc p ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩) ?_
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hp.2.2] with w hw
    exact if_pos (le_of_lt hw)
  · have h2 : arcTurn p ∈ ball (0 : ℂ) r ×ˢ Ioo (0 : ℝ) 2 := by
      refine ⟨mem_ball_zero_iff.2 ?_, ?_, ?_⟩
      · show ‖seamReflection p.1‖ < r
        rw [norm_seamReflection]
        exact mem_ball_zero_iff.1 hp.1
      · show 0 < 2 - p.2
        linarith [hp.2.2]
      · show 2 - p.2 < 2
        linarith [hp.2.1]
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) B.carrier (arcTurn.isLocalDiffeomorph p)
        (hq.regular_arc _ h2)) ?_
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hp.2.2] with w hw
    show arcMap X a i q (seamReflection w.1, 2 - w.2) = _
    rw [arcMap, if_neg (by simp only at *; linarith)]
    simp [seamReflection]

variable {σ : S.index ≃ S'.index} {h : DiscHomeo σ} {F : B.carrier → B'.carrier}
  (hF : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, F (q (x, t)) = q' (readHomeo X X' h x, t))

include hF

/-- Along a vertical the homeomorphism is the identity of the coordinates. -/
theorem eventually_apply_vertical (i : S.index) {p : ℂ × ℝ}
    (hp : p ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    (fun w : ℂ × ℝ => F (q (X.disc i w.1, w.2))) =ᶠ[𝓝 p]
      fun w => q' (X'.disc (σ i) w.1, w.2) := by
  filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds hp] with w hw
  rw [hF _ _ (Ioo_subset_Icc_self hw.2), readHomeo_disc h i (ball_subset_closedBall hw.1)]

/-- In the coordinates about the arc the homeomorphism is the identity. -/
theorem eventually_apply_arc (ha : σ a = a') (hb : σ b = b') {p : ℂ × ℝ}
    (hp : p ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 2) :
    F ∘ arcMap X a b q =ᶠ[𝓝 p] arcMap X' a' b' q' := by
  filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds hp] with w hw
  rw [Function.comp_apply, arcMap, arcMap]
  have hr : seamReflection w.1 ∈ closedBall (0 : ℂ) 1 := by
    simpa [norm_seamReflection] using (mem_ball_zero_iff.1 hw.1).le
  split_ifs with h1
  · rw [hF _ _ ⟨hw.2.1.le, h1⟩, readHomeo_disc h a (ball_subset_closedBall hw.1), ha]
  · rw [hF _ _ ⟨by linarith [hw.2.2], by linarith⟩, readHomeo_disc h b hr, hb]

/-- The homeomorphism is regular along the verticals. -/
theorem IsHandleMap.isLocalDiffeomorphAt_vertical (hq : IsHandleMap G X Y B q r)
    (hq' : IsHandleMap G' X' Y' B' q' r) (i : S.index) {p : ℂ × ℝ}
    (hp : p ∈ ball (0 : ℂ) r ×ˢ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F (q (X.disc i p.1, p.2)) :=
  Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    (j := fun p : ℂ × ℝ => q (X.disc i p.1, p.2))
    (j' := fun p : ℂ × ℝ => q' (X'.disc (σ i) p.1, p.2)) (w := p) (hq.regular_disc i hp)
    (hq'.regular_disc (σ i) hp) (eventually_apply_vertical hF i
      ⟨ball_subset_ball (by linarith [hq.radius_le]) hp.1, hp.2⟩)

/-- The homeomorphism is regular in the column of the arc. -/
theorem IsHandleMap.isLocalDiffeomorphAt_arcChart (hq : IsHandleMap G X Y B q r)
    (hq' : IsHandleMap G' X' Y' B' q' r) (ha : σ a = a') (hb : σ b = b') {p : ℝ × ℝ × ℝ}
    (hp : p ∈ column) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F (arcChart X a b q r p) := by
  have hm := arcPlace_mem hq.radius_pos hp
  exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := arcMap X a b q)
    (j' := arcMap X' a' b' q') (w := arcPlace r p) (hq.regular_arc _ hm)
    (hq'.regular_arc _ hm) (eventually_apply_arc hF ha hb
      ⟨ball_subset_ball (by linarith [hq.radius_le]) hm.1, hm.2⟩)

variable {C : Type u} [Category.{v} C]

/-- The image of vertical ribbons. -/
theorem IsHandleMap.map_verticalPart (hq : IsHandleMap G X Y B q r)
    (hq' : IsHandleMap G' X' Y' B' q' r) (K : Set S.index) {l : S.index → C} {l' : S'.index → C}
    (hl : ∀ i ∈ K, l i = l' (σ i)) {H : Set ℝ} (hH : H ⊆ Ioo 0 1) :
    BordismFigure.map F (verticalPart ((fun i => X.mark i (l i)) '' K) H fun t x => q (x, t)) =
      verticalPart ((fun j => X'.mark j (l' j)) '' (σ '' K)) H fun t x => q' (x, t) := by
  have key : ∀ i ∈ K, ∀ t ∈ H, ∀ (c d e : ℝ),
      (fun z : Σ x : B.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C =>
        (⟨F z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F z.1 z.2.1,
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F z.1 z.2.2.1, z.2.2.2⟩ :
          Σ x : B'.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C))
        ⟨q (X.disc i 0, t),
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => q (X.disc i 0, s)) t 1,
          d • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => q (x, t)) (X.disc i 0) (X.framing i) +
            e • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => q (X.disc i 0, s)) t 1, l i⟩ =
      ⟨q' (X'.disc (σ i) 0, t),
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => q' (X'.disc (σ i) 0, s)) t 1,
          d • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => q' (x, t)) (X'.disc (σ i) 0)
              (X'.framing (σ i)) +
            e • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => q' (X'.disc (σ i) 0, s)) t 1,
          l' (σ i)⟩ := by
    intro i hi t ht c d e
    have hp : ((0 : ℂ), t) ∈ ball (0 : ℂ) r ×ˢ Ioo (0 : ℝ) 1 :=
      ⟨mem_ball_self hq.radius_pos, hH ht⟩
    have hev := eventually_apply_vertical hF i (p := ((0 : ℂ), t))
      ⟨mem_ball_self one_pos, hH ht⟩
    set φ : ℂ × ℝ → B.carrier := fun w => q (X.disc i w.1, w.2) with hφ
    set φ' : ℂ × ℝ → B'.carrier := fun w => q' (X'.disc (σ i) w.1, w.2) with hφ'
    have hFd : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F (φ (0, t)) :=
      (hq.isLocalDiffeomorphAt_vertical hF hq' i hp).mdifferentiableAt (by simp)
    have hd := (hq.regular_disc i hp).mdifferentiableAt (n := ∞) (by simp)
    -- the velocity
    have hcurve : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => q (X.disc i 0, s)) t :=
      hd.comp t ((differentiableAt_const (0 : ℂ)).prodMk differentiableAt_id).mdifferentiableAt
    have h1 : mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F (φ (0, t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => q (X.disc i 0, s)) t 1) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => q' (X'.disc (σ i) 0, s)) t 1 := by
      have he : F ∘ (fun s => q (X.disc i 0, s)) =ᶠ[𝓝 t] fun s => q' (X'.disc (σ i) 0, s) :=
        ((continuous_const.prodMk continuous_id).tendsto t).eventually hev
      rw [← he.mfderiv_eq, mfderiv_comp t hFd hcurve]
      rfl
    -- the framing
    have hframe : ∀ {S₀ T₀ : ParametrizedSurface} {a₀ b₀ : S₀.index} {G₀ : Gluing S₀ a₀ b₀ T₀}
        {X₀ : SmoothModel S₀} {Y₀ : SmoothModel T₀} {B₀ : BordismB X₀.surface Y₀.surface}
        {q₀ : X₀.surface.carrier × ℝ → B₀.carrier}, IsHandleMap G₀ X₀ Y₀ B₀ q₀ r →
        ∀ j : S₀.index, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ (2 + 1))
            (fun z => q₀ (X₀.disc j z, t)) 0 ∧
          mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => q₀ (x, t)) (X₀.disc j 0) (X₀.framing j) =
            mfderiv 𝓘(ℝ, ℂ) (𝓡∂ (2 + 1)) (fun z => q₀ (X₀.disc j z, t)) 0 (-Complex.I : ℂ) := by
      intro S₀ T₀ a₀ b₀ G₀ X₀ Y₀ B₀ q₀ h₀ j
      have hz : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ (2 + 1)) (fun z => q₀ (X₀.disc j z, t)) 0 :=
        MDifferentiableAt.comp (f := fun z : ℂ => (z, t))
          (g := fun w : ℂ × ℝ => q₀ (X₀.disc j w.1, w.2)) (0 : ℂ)
          ((h₀.regular_disc j hp).mdifferentiableAt (n := ∞) (by simp))
          (differentiableAt_id.prodMk (differentiableAt_const t)).mdifferentiableAt
      have hdisc := X₀.smooth j 0 (mem_ball_self (by norm_num))
      have hdm : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) (X₀.disc j) 0 :=
        hdisc.mdifferentiableAt (n := ∞) (by simp)
      have hx : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun x => q₀ (x, t)) (X₀.disc j 0) := by
        have hinv : hdisc.localInverse (X₀.disc j 0) = 0 :=
          hdisc.localInverse_left_inv hdisc.localInverse_mem_target
        refine MDifferentiableAt.congr_of_eventuallyEq (f := (fun z => q₀ (X₀.disc j z, t)) ∘
          hdisc.localInverse) ?_ ?_
        · refine MDifferentiableAt.comp (X₀.disc j 0) ?_
            (hdisc.localInverse_isLocalDiffeomorphAt.mdifferentiableAt (n := ∞) (by simp))
          rw [hinv]
          exact hz
        · filter_upwards [hdisc.localInverse_eventuallyEq_right] with y hy
          exact congrArg (fun x => q₀ (x, t)) hy.symm
      refine ⟨hz, ?_⟩
      rw [show (fun z => q₀ (X₀.disc j z, t)) = (fun x => q₀ (x, t)) ∘ X₀.disc j from rfl,
        mfderiv_comp (0 : ℂ) hx hdm]
      rfl
    obtain ⟨hz, hfr⟩ := hframe hq i
    obtain ⟨-, hfr'⟩ := hframe hq' (σ i)
    have h2 : mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F (φ (0, t))
        (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => q (x, t)) (X.disc i 0) (X.framing i)) =
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => q' (x, t)) (X'.disc (σ i) 0)
          (X'.framing (σ i)) := by
      have he : F ∘ (fun z => q (X.disc i z, t)) =ᶠ[𝓝 (0 : ℂ)]
          fun z => q' (X'.disc (σ i) z, t) :=
        ((continuous_id.prodMk continuous_const).tendsto (0 : ℂ)).eventually hev
      rw [hfr, hfr', ← he.mfderiv_eq, mfderiv_comp (0 : ℂ) hFd hz]
      rfl
    rw [← hl i hi]
    refine figurePoint_ext ?_ ?_ ?_ _
    · exact hev.self_of_nhds
    · simp only [map_smul]
      exact congrArg (c • ·) h1
    · simp only [map_add, map_smul]
      exact congrArg₂ (· + ·) (congrArg (d • ·) h2) (congrArg (e • ·) h1)
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (image_empty _)
  · rintro ⟨_, ⟨_, ⟨i, hi, rfl⟩, t, ht, c, hc, d, hd, e, rfl⟩, rfl⟩
    exact ⟨_, ⟨σ i, ⟨i, hi, rfl⟩, rfl⟩, t, ht, c, hc, d, hd, e, key i hi t ht _ d e⟩
  · rintro ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, t, ht, c, hc, d, hd, e, rfl⟩
    exact ⟨_, ⟨_, ⟨i, hi, rfl⟩, t, ht, c, hc, d, hd, e, rfl⟩, key i hi t ht _ d e⟩

variable [MonoidalCategory C] [RightRigidCategory C]

omit hF in
/-- The coupons of an expression lie in the column. -/
theorem mem_column_of_mem_coupon {V V' : C}
    {E : RibbonDiagramB C (.of (V, true)) (.of (V', false))}
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ (columnFigure E).2) (s : unitSquare) :
    w.1 s ∈ column := by
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn E
  have hw' : w ∈ E.figure.2 := hw
  rw [← hD] at hw'
  obtain ⟨c, rfl⟩ := hw'
  have h := D.plaque_mem_openCube c s s.2
  refine ⟨⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2⟩, ?_, ?_⟩
  · show -1 ≤ (D.plaque c s).2.2
    linarith [h.2.1]
  · show (D.plaque c s).2.2 ≤ 2
    linarith [h.2.2]

/-- **The homeomorphism is regular along the figure.** -/
theorem IsHandleMap.isLocalDiffeomorphAt_of_mem_figure (hq : IsHandleMap G X Y B q r)
    (hq' : IsHandleMap G' X' Y' B' q' r) (ha : σ a = a') (hb : σ b = b') (K : Set S.index)
    (l : S.index → C) {V V' : C} (E : RibbonDiagramB C (.of (V, true)) (.of (V', false)))
    {x : B.carrier}
    (hx : x ∈ Sigma.fst '' (handleFigure X a b q K l r E).1 ∪
      ⋃ w ∈ (handleFigure X a b q K l r E).2, range w.1) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F x := by
  have hv : ∀ i : S.index, ∀ t ∈ Ioo (0 : ℝ) 1,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F (q (X.disc i 0, t)) := fun i t ht =>
    hq.isLocalDiffeomorphAt_vertical hF hq' i (p := ((0 : ℂ), t))
      ⟨mem_ball_self hq.radius_pos, ht⟩
  rcases hx with ⟨z, (hz | hz) | hz, rfl⟩ | hx
  · obtain ⟨_, ⟨i, -, rfl⟩, t, ht, _, -, _, -, _, rfl⟩ := hz
    exact hv i t ht
  · obtain ⟨p, hp, t, ht, _, -, _, -, _, rfl⟩ := hz
    rcases hp with rfl | rfl <;> exact hv _ t ⟨ht.1, by linarith [ht.2]⟩
  · obtain ⟨z, hz, rfl⟩ := hz
    exact hq.isLocalDiffeomorphAt_arcChart hF hq' ha hb (columnSlab_subset_column hz.2)
  · obtain ⟨w, hw, s, rfl⟩ := mem_iUnion₂.1 hx
    rcases hw with (hw | hw) | hw
    · exact absurd hw (notMem_empty w)
    · exact absurd hw (notMem_empty w)
    · obtain ⟨w₀, hw₀, -, hs⟩ := hw
      obtain ⟨s', hs'⟩ : w.1 s ∈ range (arcChart X a b q r ∘ w₀.1) :=
        hs.range_eq ▸ mem_range_self s
      rw [← hs']
      exact hq.isLocalDiffeomorphAt_arcChart hF hq' ha hb (mem_column_of_mem_coupon hw₀ s')

/-- **The figures of handle cobordisms are natural.** -/
theorem IsHandleMap.map_handleFigure (hq : IsHandleMap G X Y B q r)
    (hq' : IsHandleMap G' X' Y' B' q' r) (ha : σ a = a') (hb : σ b = b') {K : Set S.index}
    {K' : Set S'.index} (hK : σ '' K = K') {l : S.index → C} {l' : S'.index → C}
    (hl : ∀ i, l i = l' (σ i)) {V V' : C} (hV : l a = V) (hV' : l b = V')
    (E : RibbonDiagramB C (.of (V, true)) (.of (V', false))) :
    BordismFigure.map F (handleFigure X a b q K l r E) = handleFigure X' a' b' q' K' l' r E := by
  have hfeet : ({X.mark a V, X.mark b V'} : Set _) = (fun i => X.mark i (l i)) '' {a, b} := by
    rw [image_pair, hV, hV']
  have hfeet' : ({X'.mark a' V, X'.mark b' V'} : Set _) =
      (fun j => X'.mark j (l' j)) '' (σ '' {a, b}) := by
    rw [image_pair, image_pair, ← hl, ← hl, hV, hV', ha, hb]
  have hmap : ∀ A A' : BordismFigure C B.carrier,
      BordismFigure.map F (A ⊔ A') = BordismFigure.map F A ⊔ BordismFigure.map F A' :=
    fun A A' => Prod.ext (image_union _ _ _) (image_union _ _ _)
  have hcomp : ∀ p ∈ column, F ∘ arcChart X a b q r =ᶠ[𝓝 p] arcChart X' a' b' q' r :=
    fun p hp => ((contDiff_arcPlace r).continuous.tendsto p).eventually
      (eventually_apply_arc hF ha hb
        ⟨ball_subset_ball (by linarith [hq.radius_le]) (arcPlace_mem hq.radius_pos hp).1,
          (arcPlace_mem hq.radius_pos hp).2⟩)
  have hchart : ∀ p ∈ column,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (arcChart X a b q r) p := fun p hp =>
    ((hq.regular_arc _ (arcPlace_mem hq.radius_pos hp)).mdifferentiableAt (n := ∞)
      (by simp)).comp p
      ((contDiff_arcPlace r).differentiable (by simp) p).mdifferentiableAt
  unfold handleFigure
  rw [hmap, hmap, hfeet, hfeet', hq.map_verticalPart hF hq' K (fun i _ => hl i) Subset.rfl,
    hq.map_verticalPart hF hq' {a, b} (fun i _ => hl i)
      (fun t ht => ⟨ht.1, by linarith [ht.2]⟩), hK,
    map_figureImage (arcChart X a b q r) F (columnFigure E)
      (fun z hz => hchart _ (columnSlab_subset_column hz.2))
      (fun z hz => (hq.isLocalDiffeomorphAt_arcChart hF hq' ha hb
        (columnSlab_subset_column hz.2)).mdifferentiableAt (n := ∞) (by simp))]
  congr 1
  refine Prod.ext (image_congr fun z hz => ?_) (Set.ext fun w => ?_)
  · have e := hcomp _ (columnSlab_subset_column hz.2)
    refine figurePoint_ext e.self_of_nhds ?_ ?_ _ <;> (rw [e.mfderiv_eq]; rfl)
  · refine exists_congr fun w₀ => and_congr_right fun hw₀ => and_congr_right fun _ => ?_
    rw [show (F ∘ arcChart X a b q r) ∘ w₀.1 = arcChart X' a' b' q' r ∘ w₀.1 from
      funext fun s => (hcomp _ (mem_column_of_mem_coupon hw₀ s)).self_of_nhds]

end BordismPresentation.ModularFunctor

end
