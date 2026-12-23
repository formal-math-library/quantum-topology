import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TrackedPolygons
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurnedStrips

/-!
# Inscribed polygons of ribbon graphs with turned legs

When one ribbon graph is another one with the legs in strips at the coupons turned by slow angles
of their height, its fine polygons have near layouts that differ from regular layouts near those
of the other one by turns round the coupons.

## Main definitions

* `Canon.Skein.RibbonLevel.Layout.turnVertices`: a layout with vertices turned round coupons.

## Main statements

* `Canon.Skein.RibbonLevel.Strands.Family.eventually_isTurned`,
  `Canon.Skein.RibbonLevel.Strands.Family.eventually_wordIsotopic_of_turned`
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

namespace Layout

variable {S : Shape κ Coupon}

/-- The layout with every vertex assigned to a coupon turned round it, framing and all, by the
angle of its height above the coupon. -/
def turnVertices (L : Layout S) (leg : Fin S.numVertices → Option (Fin S.numCoupons))
    (ψ : Fin S.numCoupons → ℝ → ℝ) : Layout S :=
  { L with
    vertex := fun v => (leg v).elim (L.vertex v) fun c =>
      (L.coupon c + turnVector (ψ c ((L.vertex v).1 1 - L.coupon c 1))
          ((L.vertex v).1 - L.coupon c),
        turnVector (ψ c ((L.vertex v).1 1 - L.coupon c 1)) (L.vertex v).2) }

variable {L : Layout S} {leg : Fin S.numVertices → Option (Fin S.numCoupons)}
  {ψ : Fin S.numCoupons → ℝ → ℝ}

theorem turnVertices_pos_one (n : S.Node) : (L.turnVertices leg ψ).pos n 1 = L.pos n 1 := by
  rcases n with v | c | i | i <;> try rfl
  cases h : leg v <;> simp [turnVertices, pos, h]

theorem turnVertices_height (a : S.EventNode) : (L.turnVertices leg ψ).height a = L.height a := by
  rw [height_eq, height_eq, turnVertices_pos_one]

/-- Turning does not move the segments at a coupon there, nor their framings. -/
theorem turnVertices_frame_stop {k : Fin S.numSegments} {b : Bool} {c : Fin S.numCoupons}
    (hb : S.node k b = .inr (.inl c)) :
    (L.turnVertices leg ψ).pos (S.node k b) = L.pos (S.node k b) ∧
      (L.turnVertices leg ψ).frame k b = L.frame k b := by
  refine ⟨by rw [hb]; rfl, ?_⟩
  obtain ⟨a, -, hseg, rfl⟩ := S.exists_stop_of_node (k := k) (b := b) (by simp [hb])
  rw [← hseg, Shape.frame_segmentAtStop, Shape.frame_segmentAtStop]
  rcases a with p | i | i <;> rfl

end Layout

namespace Strands.Family

variable {K : Strands κ Coupon}

/-- A vertex of two inscribed polygons lies on both systems of curves at one parameter. -/
lemma exists_vertex_param {F F' : K.Family} {s s' : ℝ} (hs : F.IsRibbon s) (hs' : F'.IsRibbon s')
    {N : ℕ} (v : Fin (K.shape N).numVertices) :
    ∃ q, ∃ t ∈ Icc (0 : ℝ) 1, (F.polygon N s).vertex v = F.curve q s t ∧
      (F'.polygon N s').vertex v = F'.curve q s' t := by
  obtain ⟨q, j, hj⟩ := K.exists_segment_eq N ((K.shape N).segmentAt v true)
  have hn := (K.shape N).node_segmentAt v true
  rw [← hj] at hn
  refine ⟨q, _, pieceParam_mem N j true, ?_, ?_⟩
  · rw [← polygon_segment hs N q j true, hn, Shape.frame_eq_vertex hn]
    rfl
  · rw [← polygon_segment hs' N q j true, hn, Shape.frame_eq_vertex hn]
    rfl

variable {F F' : K.Family} {s s' : ℝ} {Z : ∀ c, CouponStrip (K.label c)}
  {r ρ μ : Fin K.numCoupons → ℝ} {g : ℝ} {turns : Fin K.numCoupons → ℤ}
  {ψ : Fin K.numCoupons → ℝ → ℝ}

/-- For many pieces there are layouts, as near as one likes to the polygons of a ribbon graph with
turned legs and of the straight one, the second regular, that differ by turns round the coupons. -/
theorem eventually_isTurned (hs : F.IsRibbon s) (hs' : F'.IsRibbon s')
    (hadm : ∀ᶠ N : ℕ in atTop, ∃ η > 0, ∀ L, (F.polygon N s).IsNear L η → L.IsAdmissible)
    (hadm' : ∀ᶠ N : ℕ in atTop, ∃ η > 0, ∀ L, (F'.polygon N s').IsNear L η → L.IsAdmissible)
    (hg : 0 < g) (hZ : ∀ c, F'.IsStrip s' c (Z c)) (hsc : ∀ c, (Z c).IsScale (r c) g (ρ c) (μ c))
    (hψ : ∀ c y₀, (Z c).IsAngle (r c) g (μ c) (turns c) y₀ fun y => ψ c (y - y₀))
    (apart : ∀ c c', c ≠ c' →
      (Z c).radius + (Z c').radius < |(Z c).centre 1 - (Z c').centre 1|)
    (hleft : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, 0 < F'.velocity q s' t 0 * (F'.curve q s' t).2 1 -
      F'.velocity q s' t 1 * (F'.curve q s' t).2 0)
    (hcoupon : ∀ c, F.coupon c s = F'.coupon c s') (hbot : F.bottom = F'.bottom)
    (htop : F.top = F'.top)
    (hturn : ∀ c q, ∀ t ∈ Icc (0 : ℝ) 1,
      |(F'.curve q s' t).1 1 - (Z c).centre 1| ≤ (Z c).radius →
      ∀ p, (Z c).OnStrand (F'.curve q s' t).1 (.inr p) →
        F.curve q s t =
          ((Z c).centre + turnVector (ψ c ((F'.curve q s' t).1 1 - (Z c).centre 1))
              ((F'.curve q s' t).1 - (Z c).centre),
            turnVector (ψ c ((F'.curve q s' t).1 1 - (Z c).centre 1)) (F'.curve q s' t).2))
    (hsame : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ c p, |(F'.curve q s' t).1 1 - (Z c).centre 1| ≤ (Z c).radius →
        ¬(Z c).OnStrand (F'.curve q s' t).1 (.inr p)) → F.curve q s t = F'.curve q s' t) :
    ∀ᶠ N : ℕ in atTop, ∀ η > 0, ∃ L L', (F.polygon N s).IsNear L η ∧
      (F'.polygon N s').IsNear L' η ∧ L.IsAdmissible ∧ L'.IsAdmissible ∧
      L.IsRegular ∧ L'.IsRegular ∧
      ∃ width angle, L.IsTurned L' turns g r width angle := by
  classical
  have hP : ∀ᶠ N : ℕ in atTop, (F'.polygon N s').IsAdmissible :=
    hadm'.mono fun N ⟨η, hη, hA⟩ =>
      hA _ ⟨rfl, rfl, fun v => by simpa using hη, fun c => by simpa using hη⟩
  filter_upwards [hadm, hadm',
    eventually_all.2 fun c => eventually_isTracked hs' (hZ c) (hsc c) hleft hP,
    eventually_all.2 fun c => eventually_isStripPolygon hs' (hZ c) (hsc c) hP,
    eventually_dir_lt hs' hg] with N ⟨ε, hε, hA⟩ ⟨ε', hε', hA'⟩ htr hpoly hshort η hη
  set P := F.polygon N s
  set P' := F'.polygon N s'
  have centre : ∀ c, P'.coupon c = (Z c).centre := fun c => (hZ c).centre_eq
  -- the vertices on legs in the strips
  set onLeg : Fin (K.shape N).numVertices → Fin K.numCoupons → Prop := fun v c =>
    |(P'.vertex v).1 1 - (Z c).centre 1| ≤ (Z c).radius ∧
      ∃ p, (Z c).OnStrand (P'.vertex v).1 (.inr p)
  set leg : Fin (K.shape N).numVertices → Option (Fin (K.shape N).numCoupons) := fun v =>
    if h : ∃ c, onLeg v c then some h.choose else none with hleg
  have leg_some : ∀ v c, leg v = some c ↔ onLeg v c := fun v c => by
    constructor
    · intro e
      simp only [hleg] at e
      split_ifs at e with h
      cases e
      exact h.choose_spec
    · intro hc
      have h : ∃ c, onLeg v c := ⟨c, hc⟩
      simp only [hleg, dif_pos h]
      refine congrArg some ?_
      by_contra hne
      have h₁ := apart _ _ hne
      obtain ⟨a, a'⟩ := abs_le.1 h.choose_spec.1
      obtain ⟨b, b'⟩ := abs_le.1 hc.1
      exact h₁.not_ge (abs_le.2 ⟨by linarith, by linarith⟩)
  have hψc : ∀ c, Continuous (ψ c) := fun c => by simpa using (hψ c 0).continuous_angle
  -- turning is continuous and takes the one polygon to the other
  have lim : ∀ v, Tendsto (fun L => (L.turnVertices leg ψ).vertex v) P'.nearby
      (𝓝 (P.vertex v)) := fun v => by
    obtain ⟨q, t, ht, hv, hv'⟩ := exists_vertex_param hs hs' v
    cases hl : leg v with
    | none =>
      have e : P.vertex v = P'.vertex v := by
        refine hv.trans ((hsame q t ht fun c p hb ho => ?_).trans hv'.symm)
        exact Option.some_ne_none c (((leg_some v c).2 ⟨hv' ▸ hb, p, hv' ▸ ho⟩).symm.trans hl)
      rw [e]
      simpa [Layout.turnVertices, hl] using P'.tendsto_vertex v
    | some c =>
      obtain ⟨hb, p, hp⟩ := (leg_some v c).1 hl
      have e : P.vertex v =
          ((Z c).centre + turnVector (ψ c ((P'.vertex v).1 1 - (Z c).centre 1))
              ((P'.vertex v).1 - (Z c).centre),
            turnVector (ψ c ((P'.vertex v).1 1 - (Z c).centre 1)) (P'.vertex v).2) := by
        rw [hv'] at hb hp
        rw [hv, hv']
        exact hturn c q t ht hb p hp
      rw [e, ← centre c]
      have := hψc c
      have cont : Continuous fun x : (Point × Point) × Point =>
          (x.2 + turnVector (ψ c (x.1.1 1 - x.2 1)) (x.1.1 - x.2),
            turnVector (ψ c (x.1.1 1 - x.2 1)) x.1.2) := by fun_prop
      simpa [Layout.turnVertices, hl, Function.comp_def] using
        (cont.tendsto (P'.vertex v, P'.coupon c)).comp
          ((P'.tendsto_vertex v).prodMk_nhds (P'.tendsto_coupon c))
  have near : ∀ ξ > 0, ∀ᶠ L in P'.nearby, P.IsNear (L.turnVertices leg ψ) ξ := fun ξ hξ => by
    filter_upwards [P'.eventually_ends,
      eventually_all.2 fun v => Metric.tendsto_nhds.1 (lim v) ξ hξ,
      eventually_all.2 fun c => Metric.tendsto_nhds.1 (P'.tendsto_coupon c) ξ hξ] with L he hv hc
    refine ⟨he.1.trans hbot.symm, he.2.trans htop.symm, hv, fun c => ?_⟩
    exact lt_of_eq_of_lt (congrArg (dist (L.coupon c)) (hcoupon c)) (hc c)
  have height : ∀ a, Tendsto (fun L => L.height a) P'.nearby (𝓝 (P'.height a)) :=
    P'.tendsto_height
  have centre₁ : ∀ c, P'.height (.inr c) = (Z c).centre 1 := fun c =>
    congrArg (fun z : Point => z 1) (centre c)
  have hsep : ∀ᶠ L in P'.nearby, ∀ c c', c ≠ c' →
      r c + r c' < |L.height (.inr c) - L.height (.inr c')| := by
    refine eventually_all.2 fun c => eventually_all.2 fun c' => ?_
    rcases eq_or_ne c c' with rfl | hne
    · simp
    refine (((height (.inr c)).sub (height (.inr c'))).abs.eventually_const_lt ?_).mono
      fun _ h _ => h
    erw [centre₁, centre₁]
    have := apart c c' hne
    linarith [(hsc c).add_lt, (hsc c').add_lt, (hsc c).error_pos, (hsc c').error_pos]
  have hclose : ∀ᶠ L in P'.nearby, ∀ v c,
      |L.height (.inl v) - L.height (.inr c) - ((P'.vertex v).1 1 - (Z c).centre 1)| < g := by
    refine eventually_all.2 fun v => eventually_all.2 fun c => ?_
    refine Tendsto.eventually_lt_const hg ?_
    have := (((height (.inl v)).sub (height (.inr c))).sub_const
      ((P'.vertex v).1 1 - (Z c).centre 1)).abs
    erw [centre₁] at this
    simpa [Layout.height] using this
  have hdir : ∀ᶠ L in P'.nearby, ∀ k, |L.dir k 1| < g := eventually_all.2 fun k =>
    (((PiLp.continuous_apply 2 _ 1).continuousAt.tendsto.comp
      (P'.tendsto_dir k)).abs.eventually_lt_const (hshort k))
  obtain ⟨η', hη', all⟩ := P'.exists_isNear_of_eventually
    ((eventually_all.2 htr).and (hsep.and (hclose.and (hdir.and
      ((eventually_all.2 fun c => eventually_outside (hpoly c) (hsc c)).and
        ((near η hη).and (near ε hε)))))))
  obtain ⟨L', hR, hL'⟩ := P'.exists_isRegular_isNear (lt_min hη (lt_min hη' hε'))
  obtain ⟨hT, hap, hcl, hd, hout, hnear, hnear'⟩ :=
    all L' (hL'.mono ((min_le_right _ _).trans (min_le_left _ _)))
  have hAL' := hA' L' (hL'.mono ((min_le_right _ _).trans (min_le_right _ _)))
  set L := L'.turnVertices leg ψ
  have hAL := hA L hnear'
  refine ⟨L, L', hnear, hL'.mono (min_le_left _ _), hAL, hAL', fun a b e =>
    hR ((Layout.turnVertices_height a).symm.trans (e.trans (Layout.turnVertices_height b))), hR,
    fun c => (Z c).halfWidth, fun c y => ψ c (y - L'.height (.inr c)), ?_⟩
  have hpos : ∀ n, L.pos n 1 = L'.pos n 1 := Layout.turnVertices_pos_one
  -- in the bands the nodes on legs are turned and the others stay
  have hIT : ∀ c, L.IsTurnedAt L' c (Z c) (r c) (F'.segmentName s' (Z c) N)
      fun y => ψ c (y - L'.height (.inr c)) := fun c => by
    have band : ∀ k h, |h - L'.height (.inr c)| < r c → L'.Reaches k h →
        F'.IsSegmentInBand s' (Z c) N k := by
      intro k h hh hk
      by_contra hn
      obtain ⟨h1, h2⟩ := abs_lt.1 hh
      simp only [show L'.height (.inr c) = L'.coupon c 1 from rfl] at h1 h2
      rcases hout c k hn with hpos | hneg
      · exact absurd hk.1 (not_le.2 (mul_pos (by linarith [hpos false]) (by linarith [hpos true])))
      · exact absurd hk.1 (not_le.2 (mul_pos_of_neg_of_neg (by linarith [hneg false])
          (by linarith [hneg true])))
    have vert : ∀ k h, |h - L'.height (.inr c)| < r c → L'.Reaches k h → ∀ ℓ,
        F'.segmentName s' (Z c) N k = some ℓ → ∀ b v, (K.shape N).node k b = .inl v →
        |(P'.vertex v).1 1 - (Z c).centre 1| < (Z c).radius ∧
          (P'.vertex v).1 ≠ (Z c).centre ∧ (Z c).OnStrand (P'.vertex v).1 ℓ := by
      intro k h hh hk ℓ hℓ b v hv
      obtain ⟨ℓ', hℓ', hon⟩ := exists_onStrand (hpoly c) (band k h hh hk)
      obtain rfl : ℓ' = ℓ := Option.some.inj (hℓ'.symm.trans hℓ)
      have hb := abs_node_lt (hpoly c) (band k h hh hk) b
      have ho := hon b
      rw [hv] at hb ho
      refine ⟨hb, fun e => ?_, ho⟩
      exact Sum.inl_ne_inr ((hpoly c).isAdmissible.pos_injective
        (show P'.pos (.inl v) = P'.pos (.inr (.inl c)) from e.trans (centre c).symm))
    refine ⟨hpos, rfl, fun k h hh hk i hi b => ?_, fun k h hh hk p hp b => ?_⟩
    · rcases node_cases (hpoly c) (band k h hh hk) b with ⟨v, hv⟩ | hv
      · obtain ⟨hb, hne, ho⟩ := vert k h hh hk _ hi b v hv
        have hnone : leg v = none := Option.eq_none_iff_forall_ne_some.2 fun c' e => by
          obtain ⟨hb', p', ho'⟩ := (leg_some v c').1 e
          rcases eq_or_ne c c' with rfl | hcc
          · exact Sum.inl_ne_inr (CouponStrip.onStrand_unique hb.le hne ho ho')
          · obtain ⟨a, a'⟩ := abs_lt.1 hb
            obtain ⟨x, x'⟩ := abs_le.1 hb'
            exact (apart c c' hcc).not_ge (abs_le.2 ⟨by linarith, by linarith⟩)
        simp [L, Layout.turnVertices, Layout.pos, hv, hnone, Shape.frame_eq_vertex hv]
      · exact Layout.turnVertices_frame_stop hv
    · rcases node_cases (hpoly c) (band k h hh hk) b with ⟨v, hv⟩ | hv
      · obtain ⟨hb, hne, ho⟩ := vert k h hh hk _ hp b v hv
        have hsome : leg v = some c := (leg_some v c).2 ⟨hb.le, p, ho⟩
        simp [L, Layout.turnVertices, Layout.pos, hv, hsome, Shape.frame_eq_vertex hv,
          Layout.height]
      · obtain ⟨e₀, e₁⟩ := Layout.turnVertices_frame_stop (L := L') (leg := leg) (ψ := ψ) hv
        rw [e₀, e₁, hv]
        have z : ψ c (L'.pos (.inr (.inl c)) 1 - L'.height (.inr c)) = 0 := by
          refine (hψ c (L'.height (.inr c))).eq_zero _ ?_
          simp [Layout.pos, Layout.height, hg.le]
        rw [z]
        simp [turnVector_zero, Layout.pos]
  exact
    { pos_one := hpos
      bottom_eq := rfl
      top_eq := rfl
      coupon_eq := rfl
      gap_pos := hg
      gap_lt := fun c => (hsc c).gap_lt
      radius_lt := fun c => (hT c).radius_lt
      apart := hap
      short := hd
      isOpenBy := fun c => (hT c).isOpenBy (hsc c) hd hR
      vertex_eq := fun v hne => by
        cases hl : leg v with
        | none => exact absurd (by simp [L, Layout.turnVertices, hl]) hne
        | some c =>
          obtain ⟨hb, p, hp⟩ := (leg_some v c).1 hl
          have hA := hψ c (L'.height (.inr c))
          have notInt : ∀ i : ℤ, ψ c ((L'.vertex v).1 1 - L'.coupon c 1) ≠ i := fun i e =>
            hne (by simp [L, Layout.turnVertices, hl, e, turnVector_intCast])
          have hin : |L'.height (.inl v) - L'.height (.inr c)| ∈ Ioo (3 * g) (r c - 3 * g) := by
            refine ⟨lt_of_not_ge fun hle => notInt 0 ?_,
              lt_of_not_ge fun hle => notInt (turns c) ?_⟩
            · simpa [Layout.height] using hA.eq_zero _ hle
            · simpa [Layout.height] using hA.eq_turns _ hle
          refine ⟨c, hin, ?_⟩
          obtain ⟨a, a'⟩ := abs_lt.1 (hcl v c)
          obtain ⟨σ, hσ, hz⟩ := hp
          have e : (P'.vertex v).1 1 - (Z c).centre 1 = (Z c).legRise p σ := by simp [hz]
          rw [e] at a a'
          simp only [CouponStrip.legRise, CouponStrip.side_eq] at a a'
          have hn : 0 ≤ (Z c).boxHeight * σ := mul_nonneg (Z c).boxHeight_pos.le hσ.1
          rcases p with i | i <;> simp at a a' <;> split_ifs with hside
          · exact List.ne_nil_of_length_pos i.pos
          · rw [abs_of_nonneg (sub_nonneg.2 (not_lt.1 hside))] at hin
            linarith [hin.1]
          · rw [abs_of_neg (sub_neg.2 hside)] at hin
            linarith [hin.1]
          · exact List.ne_nil_of_length_pos i.pos
      pass := fun v c hv => by
        obtain ⟨x, k₀, k₁, e, -⟩ := (hT c).pass (.inl v) (by simp) hv
        exact ⟨x, k₀, k₁, e⟩
      dense_below := fun c hne => (hT c).dense_below (hsc c) hd hAL' hR hne
      dense_above := fun c hne => (hT c).dense_above (hsc c) hd hAL' hR hne
      angle_continuous := fun c => (hψ c _).continuous_angle
      angle_zero := fun c => (hψ c _).eq_zero
      angle_turns := fun c => (hψ c _).eq_turns
      follows_below := fun c => (hT c).follows_below (hsc c) hd hAL' hR (hIT c) (hψ c _)
      follows_above := fun c => (hT c).follows_above (hsc c) hd hAL' hR (hIT c) (hψ c _)
      mem_below := fun c _ _ => (hT c).mem_below (hsc c) hd hR
      mem_above := fun c _ _ => (hT c).mem_above (hsc c) hd hR }

/-- For many pieces regular layouts near the polygons of a ribbon graph with turned legs and of
the straight one have one word, given that regular layouts near one fine layout have. -/
theorem eventually_wordIsotopic_of_turned
    (hnear : ∀ (N : ℕ) (L : Layout (K.shape N)) (η : ℝ), 0 < η →
      (∀ L', L.IsNear L' η → L'.IsAdmissible ∧ L'.IsFine) →
      ∀ L₁ L₂, L.IsNear L₁ η → L.IsNear L₂ η → L₁.IsRegular → L₂.IsRegular →
        SlicedTangle.WordIsotopic (levelEnds (K.shape N).bottom L.bottom)
          (levelEnds (K.shape N).top L.top) L₁.word L₂.word)
    (hs : F.IsRibbon s) (hs' : F'.IsRibbon s')
    (hgood : ∀ᶠ N : ℕ in atTop, ∃ η > 0, ∀ L, (F.polygon N s).IsNear L η →
      L.IsAdmissible ∧ L.IsFine)
    (hgood' : ∀ᶠ N : ℕ in atTop, ∃ η > 0, ∀ L, (F'.polygon N s').IsNear L η →
      L.IsAdmissible ∧ L.IsFine)
    (hg : 0 < g) (hZ : ∀ c, F'.IsStrip s' c (Z c)) (hsc : ∀ c, (Z c).IsScale (r c) g (ρ c) (μ c))
    (hψ : ∀ c y₀, (Z c).IsAngle (r c) g (μ c) (turns c) y₀ fun y => ψ c (y - y₀))
    (apart : ∀ c c', c ≠ c' →
      (Z c).radius + (Z c').radius < |(Z c).centre 1 - (Z c').centre 1|)
    (hleft : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, 0 < F'.velocity q s' t 0 * (F'.curve q s' t).2 1 -
      F'.velocity q s' t 1 * (F'.curve q s' t).2 0)
    (hcoupon : ∀ c, F.coupon c s = F'.coupon c s') (hbot : F.bottom = F'.bottom)
    (htop : F.top = F'.top)
    (hturn : ∀ c q, ∀ t ∈ Icc (0 : ℝ) 1,
      |(F'.curve q s' t).1 1 - (Z c).centre 1| ≤ (Z c).radius →
      ∀ p, (Z c).OnStrand (F'.curve q s' t).1 (.inr p) →
        F.curve q s t =
          ((Z c).centre + turnVector (ψ c ((F'.curve q s' t).1 1 - (Z c).centre 1))
              ((F'.curve q s' t).1 - (Z c).centre),
            turnVector (ψ c ((F'.curve q s' t).1 1 - (Z c).centre 1)) (F'.curve q s' t).2))
    (hsame : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ c p, |(F'.curve q s' t).1 1 - (Z c).centre 1| ≤ (Z c).radius →
        ¬(Z c).OnStrand (F'.curve q s' t).1 (.inr p)) → F.curve q s t = F'.curve q s' t) :
    ∀ᶠ N : ℕ in atTop, ∃ η > 0, ∀ L L', (F.polygon N s).IsNear L η →
      (F'.polygon N s').IsNear L' η → L.IsRegular → L'.IsRegular →
        SlicedTangle.WordIsotopic (levelEnds (K.shape N).bottom F.bottom)
          (levelEnds (K.shape N).top F.top) L.word L'.word := by
  filter_upwards [hgood, hgood', eventually_isTurned hs hs'
    (hgood.mono fun N ⟨η, hη, h⟩ => ⟨η, hη, fun L hL => (h L hL).1⟩)
    (hgood'.mono fun N ⟨η, hη, h⟩ => ⟨η, hη, fun L hL => (h L hL).1⟩)
    hg hZ hsc hψ apart hleft hcoupon hbot htop hturn hsame] with N ⟨η, hη, hA⟩ ⟨η', hη', hA'⟩ hN
  refine ⟨min η η', lt_min hη hη', fun L L' hL hL' hr hr' => ?_⟩
  obtain ⟨L₁, L₁', h₁, h₁', a₁, a₁', r₁, r₁', width, angle, hT⟩ := hN _ (lt_min hη hη')
  have k := hnear N _ η hη hA L L₁ (hL.mono (min_le_left _ _)) (h₁.mono (min_le_left _ _)) hr r₁
  have k' := hnear N _ η' hη' hA' L₁' L' (h₁'.mono (min_le_right _ _))
    (hL'.mono (min_le_right _ _)) r₁' hr'
  have e₀ : L₁'.bottom = F.bottom := h₁'.1.trans hbot.symm
  have e₁ : L₁'.top = F.top := h₁'.2.1.trans htop.symm
  exact (k.trans ((hT.wordIsotopic_word a₁ a₁' r₁').cast (by rw [e₀]; rfl) (by rw [e₁]; rfl))).trans
    (k'.cast (congrArg (levelEnds _) hbot.symm) (congrArg (levelEnds _) htop.symm))

end Strands.Family

end Canon.Skein.RibbonLevel

end
