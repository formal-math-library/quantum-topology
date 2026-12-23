import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.CubePush
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.DrawingCrossings
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.FlowSet

/-!
# The flow off a cube

Graphs that are one picture outside a cube and drawings inside it have the same points of the flow
off the open cube: those on the boundary of the cube are on its top or bottom, where the ribbons
pass straight through.

## Main statements

* `Canon.Skein.RibbonLinking.outerSet_eq`.
-/

noncomputable section

open Set Filter Function CategoryTheory
open scoped Manifold Topology ContDiff

namespace Canon.Skein.RibbonLinking

open ChainLinking RibbonTangle

universe u v

/-- On the top and on the bottom of a drawing different points have different shadows. -/
lemma eq_of_level {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    {P : SpacePicture κ Coupon} {s t : List (TangleEnd κ)} {d : SlicedTangle κ Coupon s t}
    (hd : IsDrawing P d) {p q : V} (hp : p ∈ P.points) (hq : q ∈ P.points) (hlev : |p 1| = 1)
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  obtain ⟨L, hL, -, hall, -⟩ := exists_crossings (fun _ => 0) hd.2.1
  have hne : ∀ k ∈ L, |k.under.framed.proj 1| ≠ 1 := fun k hk =>
    (abs_lt.2 (hL k hk).height).ne
  rcases lt_trichotomy (p 2) (q 2) with h | h | h
  · obtain ⟨k, hk, rfl, -⟩ := hall p hp q hq (abs_le.1 hlev.le) h0 h1 h
    exact absurd hlev (hne k hk)
  · ext i
    fin_cases i
    exacts [h0, h1, h]
  · obtain ⟨k, hk, rfl, -⟩ := hall q hq p hp (abs_le.1 (h1 ▸ hlev).le) h0.symm h1.symm h
    exact absurd (h1 ▸ hlev) (hne k hk)

variable {W : Type u} [Category.{v} W] [MonoidalCategory W] [RightRigidCategory W]
  {φ : V → V} {K : RibbonPicture W (CouponColour W) (𝓡 3) V}
  {P P' : SpacePicture W (CouponColour W)} {s t : List (TangleEnd W)}
  {d : SlicedTangle W (CouponColour W) s t}
  {T S : ClosedEmbeddedRibbonGraph W (CouponColour W) (𝓡 3) V}

/-- The parameters of the segments in a coupon lie in the square. -/
lemma exists_mem_flowSet (T : Tangle W (CouponColour W)) {y : V} (hy : y ∈ flowSet T) :
    (∃ e, ∃ u ∈ Icc (0 : ℝ) 1, T.curve e u = y) ∨
      ∃ c p, ∃ u ∈ Icc (0 : ℝ) 1, T.coupon c (spoke ((T.label c).portPoint p) u) = y := by
  obtain ⟨i | ⟨c, p⟩, u, hu, e⟩ := mem_iUnion.1 hy
  exacts [.inl ⟨i, u, hu, e⟩, .inr ⟨c, p, u, hu, e⟩]

/-- Over the cube the points of the flow are points of the drawing. -/
lemma exists_point_of_mem_flowSet (hT : GraphAgreesWith φ K P T) (hinj : Injective φ) {y : V}
    (hy : y ∈ flowSet T.1) (hC : y ∈ φ '' closedBox) : ∃ p ∈ P.points, φ p = y := by
  rcases exists_mem_flowSet T.1 hy with ⟨e, u, hu, rfl⟩ | ⟨c, p, u, hu, rfl⟩
  · obtain ⟨x, hx, hc, -⟩ :=
      exists_drawn hT hinj (by rcases e with i | i; exacts [trivial, hu]) hC
    exact ⟨_, .inl ⟨x, hx, rfl⟩, hc.symm⟩
  · have hq := spoke_mem _ (portPoint_mem (T.1.label c) p) hu
    rcases coupon_cases hT c with ⟨x, hx, -, hxe⟩ | ⟨-, hK⟩
    · exact ⟨_, .inr (mem_iUnion₂.2 ⟨x, hx, mem_range_self _⟩), (hxe _ hq).symm⟩
    · exact absurd hC (hK _ hq)

/-- Off the open cube the flow meets the closed one only in its top and bottom. -/
lemma level_of_mem_outerSet (hd : IsDrawing P d) (hT : GraphAgreesWith φ K P T)
    (hinj : Injective φ) {y : V} (hy : y ∈ outerSet φ T.1) (hC : y ∈ φ '' closedBox) :
    ∃ p ∈ P.points, |p 1| = 1 ∧ φ p = y := by
  obtain ⟨p, hp, rfl⟩ := exists_point_of_mem_flowSet hT hinj hy.1 hC
  obtain ⟨h0, h1, h2⟩ := hd.1 p hp
  refine ⟨p, hp, h1.antisymm (not_lt.1 fun h => hy.2 ⟨p, fun i => ?_, rfl⟩), rfl⟩
  fin_cases i
  exacts [h0, h, h2]

/-- The points of the flow off the open cube are limits of those off the closed one. -/
lemma outerSet_subset_closure (hφ : IsPositiveEmbedding (standardOrientation 3) φ)
    (hd : IsDrawing P d) (hT : GraphAgreesWith φ K P T) :
    outerSet φ T.1 ⊆ closure (flowSet T.1 \ φ '' closedBox) := by
  intro y hy
  by_cases hC : y ∈ φ '' closedBox
  swap
  · exact subset_closure ⟨hy.1, hC⟩
  have hinj := hφ.1.injective
  obtain ⟨p, -, hlev, rfl⟩ := level_of_mem_outerSet hd hT hinj hy hC
  have hnot : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c q ≠ φ p := fun c q hq h => by
    rcases coupon_cases hT c with ⟨x, hx, -, hxe⟩ | ⟨-, hK⟩
    swap
    · exact hK q hq (h ▸ hC)
    obtain ⟨c₀, r, k, -, hk, hlo, hhi, hfun⟩ := exists_flatCoupon_of_isDrawing hd hx
    rw [hxe q hq, hfun] at h
    have h1 := congrArg (· 1) (hinj h)
    simp [RibbonExamples.flatCoupon_apply] at h1
    have hq0 : 0 ≤ q.2 := hq.1.2
    have hq1 : q.2 ≤ 1 := hq.2.2
    have : |p 1| < 1 := abs_lt.2 ⟨by rw [← h1]; nlinarith, by rw [← h1]; nlinarith⟩
    exact this.ne hlev
  rcases exists_mem_flowSet T.1 hy.1 with ⟨e, u, hu, hue⟩ | ⟨c, q, u, hu, hue⟩
  swap
  · exact absurd hue (hnot c _ (spoke_mem _ (portPoint_mem _ _) hu))
  have hdom : T.1.domain e ∈ 𝓝 u := by
    rcases e with i | i
    · exact univ_mem
    refine Icc_mem_nhds (hu.1.lt_of_ne fun h => ?_) (hu.2.lt_of_ne fun h => ?_)
    · have h0 := (ownPlacement_isAttached (T := T.1) i 0 _ (endpoint_eq T.2 i 0)).position
      exact hnot _ _ (portPoint_mem _ _) (h0.symm.trans (by simpa [ownPlacement, ← h] using hue))
    · have h1 := (ownPlacement_isAttached (T := T.1) i 1 _ (endpoint_eq T.2 i 1)).position
      exact hnot _ _ (portPoint_mem _ _) (h1.symm.trans (by simpa [ownPlacement, h] using hue))
  obtain ⟨x, hx, hxc, -, hxs, -⟩ := exists_drawn hT hinj (mem_of_mem_nhds hdom) (hue ▸ hC)
  have hxp : x.framed.proj = p := hinj (hxc.symm.trans hue)
  have hder : HasDerivAt (T.1.curve e) (speed T.1 e u) u := by
    have := ((contDiffOn_curve T.1 e).differentiableOn (by simp) u
      (mem_of_mem_nhds hdom)).hasDerivWithinAt
    rw [← speed_eq_derivWithin] at this
    exact this.hasDerivAt hdom
  by_contra hclo
  have hnear : ∀ᶠ t in 𝓝 u, T.1.curve e t ∈ φ '' closedBox := by
    have hev := hder.continuousAt.eventually_mem
      (isClosed_closure.isOpen_compl.mem_nhds (hue ▸ hclo :))
    filter_upwards [hev, hdom] with t ht htd
    by_contra hout
    obtain ⟨t', ht', -, hc, -⟩ := exists_unit_param T.1 e htd
    exact ht (subset_closure ⟨hc ▸ curve_mem_flowSet T.1 e ht', hout⟩)
  set g : ℝ → V := invFun φ ∘ T.1.curve e
  have hg : DifferentiableAt ℝ g u :=
    ((contDiffAt_invFun hφ ⟨p, hue.symm⟩).differentiableAt (by simp)).comp u hder.differentiableAt
  have hφg : φ ∘ g =ᶠ[𝓝 u] T.1.curve e := hnear.mono fun t ⟨z, _, hz⟩ => invFun_eq ⟨z, hz⟩
  have hgu : g u = p := by simp [g, hue, leftInverse_invFun hinj p]
  have hv : fderiv ℝ φ p (deriv g u) = speed T.1 e u := by
    have h' := (((FrameParity.contDiff_of_isPositiveEmbedding hφ).differentiable (by simp)
      (g u)).hasFDerivAt.comp_hasDerivAt u hg.hasDerivAt).congr_of_eventuallyEq hφg.symm
    rw [hgu] at h'
    exact h'.unique hder
  have hvd : deriv g u = x.direction.2 := FrameParity.injective_fderiv hφ p
    (hv.trans (hxp ▸ hxs))
  have hne : deriv g u 1 ≠ 0 := by
    have := hT.2.2 x hx (hxp ▸ hlev)
    rw [hvd]
    exact this
  have hy1 : HasDerivAt (fun t => g t 1) (deriv g u 1) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt u hg.hasDerivAt
  have hbd : ∀ᶠ t in 𝓝 u, |g t 1| ≤ 1 := hnear.mono fun t ⟨z, hz, hzt⟩ => by
    simp [g, ← hzt, leftInverse_invFun hinj z, hz 1]
  rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.1 hlev with h | h
  · exact hne (IsLocalMax.hasDerivAt_eq_zero
      (hbd.mono fun t ht => by rw [hgu, h]; exact (abs_le.1 ht).2) hy1)
  · exact hne (IsLocalMin.hasDerivAt_eq_zero
      (hbd.mono fun t ht => by rw [hgu, h]; exact (abs_le.1 ht).1) hy1)

/-- Off the closed cube the flow of one graph runs on that of the other. -/
lemma flowSet_diff_subset (hT : GraphAgreesWith φ K P T) (hP : P.points ⊆ closedBox)
    (hS : GraphAgreesWith φ K P' S) :
    flowSet T.1 \ φ '' closedBox ⊆ flowSet S.1 \ φ '' closedBox := by
  rintro y ⟨hy, hC⟩
  refine ⟨?_, hC⟩
  rcases exists_mem_flowSet T.1 hy with ⟨e, u, hu, rfl⟩ | ⟨c, p, u, hu, rfl⟩
  · obtain ⟨e', u', hu', r, -, hc, -⟩ :=
      exists_same hT hP hS (by rcases e with i | i; exacts [trivial, hu]) hC
    exact hc ▸ curve_mem_flowSet S.1 e' hu'
  · have hq := spoke_mem _ (portPoint_mem (T.1.label c) p) hu
    rcases coupon_cases hT c with ⟨x, hx, -, hxe⟩ | ⟨hK, -⟩
    · exact absurd ⟨_, hP (.inr (mem_iUnion₂.2 ⟨x, hx, mem_range_self _⟩)), (hxe _ hq).symm⟩ hC
    obtain ⟨c', hc'⟩ : ((fun p : Icc (0 : ℝ × ℝ) 1 => T.1.coupon c p, T.1.label c) :
        (Icc (0 : ℝ × ℝ) 1 → V) × CouponLabel W (CouponColour W)) ∈
        (RibbonPicture.ofGraph S.1).coupons := by
      rw [hS.2.1]
      exact Or.inl hK
    simp only [Prod.mk.injEq] at hc'
    obtain ⟨g, hg⟩ := exists_port_equiv hc'.2.symm
    refine mem_iUnion.2 ⟨.inr ⟨c', g p⟩, u, hu, ?_⟩
    show S.1.coupon c' (spoke ((S.1.label c').portPoint (g p)) u) = _
    rw [(hg p).2.1]
    exact congrFun hc'.1 ⟨_, hq⟩

/-- Graphs that agree outside the cube have the same points of the flow off the open cube. -/
theorem outerSet_eq (hφ : IsPositiveEmbedding (standardOrientation 3) φ)
    {s' t' : List (TangleEnd W)}
    {d' : SlicedTangle W (CouponColour W) s' t'} (hd : IsDrawing P d) (hd' : IsDrawing P' d')
    (hT : GraphAgreesWith φ K P T) (hS : GraphAgreesWith φ K P' S) :
    outerSet φ T.1 = outerSet φ S.1 := by
  have key : ∀ {P P' : SpacePicture W (CouponColour W)} {s t : List (TangleEnd W)}
      {d : SlicedTangle W (CouponColour W) s t}
      {T S : ClosedEmbeddedRibbonGraph W (CouponColour W) (𝓡 3) V}, IsDrawing P d →
      GraphAgreesWith φ K P T → GraphAgreesWith φ K P' S →
      outerSet φ T.1 ⊆ outerSet φ S.1 := fun {P P' s t d T S} hd hT hS => by
    have hcl : IsClosed (outerSet φ S.1) :=
      (isCompact_flowSet S.1).isClosed.inter (hφ.1.isOpenMap _ isOpen_modelBox).isClosed_compl
    exact (outerSet_subset_closure hφ hd hT).trans (closure_minimal
      ((flowSet_diff_subset hT (points_subset_closedBox hd) hS).trans
        (sdiff_subset_sdiff_right (image_mono fun z hz i => (hz i).le))) hcl)
  exact (key hd hT hS).antisymm (key hd' hS hT)

end Canon.Skein.RibbonLinking
