import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.EventShape
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.StripSegments

/-!
# Inscribed polygons track strips

Polygons with short enough pieces that are inscribed in curves forming a strip at a coupon track
this strip, their segments named by the strands on which they lie, and so does every layout near
them.

## Main statements

* `Canon.Skein.RibbonLevel.Strands.Family.eventually_isTracked`.
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

namespace CouponStrip

variable {l : CouponLabel κ Coupon} {Z : CouponStrip l}

/-- The height parameter of a point on a leg is positive away from the middle. -/
theorem exists_param_of_onStrand {z : Point} {p : l.Port} (h : Z.OnStrand z (.inr p))
    (hne : z ≠ Z.centre) (hband : |z 1 - Z.centre 1| < Z.radius) :
    ∃ σ, 0 < σ ∧ σ < 2 * Z.radius / Z.boxHeight ∧
      σ = (z 1 - Z.centre 1) / (Z.boxHeight * (centredPlace l p).2) ∧
      z 0 - Z.centre 0 = Z.legOffset p σ ∧ z 2 = Z.centre 2 := by
  obtain ⟨σ, hσ, hz⟩ := h
  have h1 : z 1 - Z.centre 1 = Z.legRise p σ := by simp [hz]
  refine ⟨σ, hσ.1.lt_of_ne fun h0 => hne ?_, ?_, ?_, by simp [hz], by simp [hz]⟩
  · rw [hz, ← h0]
    ext k; fin_cases k <;> simp [legOffset, legRise]
  · rw [lt_div_iff₀ Z.boxHeight_pos]
    rw [h1, legRise, abs_mul, abs_mul, abs_of_pos Z.boxHeight_pos, abs_of_nonneg hσ.1,
      side_eq] at hband
    split_ifs at hband <;> norm_num at hband <;> linarith
  · rw [h1, eq_div_iff (mul_ne_zero Z.boxHeight_pos.ne' (side_ne_zero p)), legRise]
    ring

end CouponStrip

namespace Strands.Family

variable {K : Strands κ Coupon} {F : K.Family} {s : ℝ} {c : Fin K.numCoupons}
  {Z : CouponStrip (K.label c)} {N : ℕ} {r g ρ μ : ℝ}

/-- With many pieces an admissible polygon inscribed in a strip is fine enough for it. -/
lemma eventually_isStripPolygon (hs : F.IsRibbon s) (hZ : F.IsStrip s c Z)
    (hsc : Z.IsScale r g ρ μ) (hadm : ∀ᶠ N : ℕ in atTop, (F.polygon N s).IsAdmissible) :
    ∀ᶠ N : ℕ in atTop, F.IsStripPolygon s Z N g := by
  filter_upwards [hadm, eventually_segment_dist F s hsc.gap_pos] with N hN hd
  refine ⟨hs, hZ, hN, fun e j t ht t' ht' => ?_, fun p q h2 h1 => ?_⟩
  · refine lt_of_le_of_lt ?_ (hd e j t ht t' ht')
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _))
    rw [dist_eq_norm]
    simpa using PiLp.norm_apply_le ((F.curve e s t).1 - (F.curve e s t').1) 1
  · have h := hsc.leg_apart p q h2 h1
    have hW := Z.boxWidth_pos
    have h' : Z.boxWidth * (16 * g / Z.boxHeight) <
        Z.boxWidth * ((centredPlace (K.label c) q).1 - (centredPlace (K.label c) p).1) := by
      rw [show Z.boxWidth * (16 * g / Z.boxHeight) = 8 * (2 * g * Z.boxWidth / Z.boxHeight) by ring]
      linarith [hsc.legError_pos]
    have := lt_of_mul_lt_mul_left h' hW.le
    have : 0 < g / Z.boxHeight := div_pos hsc.gap_pos Z.boxHeight_pos
    rw [mul_div_assoc] at *
    linarith

variable (h : F.IsStripPolygon s Z N g)
include h

/-- Near the polygon no segment outside the band comes near the middle height. -/
lemma eventually_outside (hsc : Z.IsScale r g ρ μ) :
    ∀ᶠ L in (F.polygon N s).nearby, ∀ k, ¬F.IsSegmentInBand s Z N k →
      (∀ b, r < L.pos ((K.shape N).node k b) 1 - L.coupon c 1) ∨
        ∀ b, L.pos ((K.shape N).node k b) 1 - L.coupon c 1 < -r := by
  refine eventually_all.2 fun k => ?_
  by_cases hk : F.IsSegmentInBand s Z N k
  · exact Eventually.of_forall fun L hL => absurd hk hL
  have hfar : ∀ b, r + 2 * g ≤ |(F.polygon N s).pos ((K.shape N).node k b) 1 - Z.centre 1| :=
    fun b => not_lt.1 fun hlt => hk (isSegmentInBand_of_node h
      (by linarith [hsc.add_lt, hsc.error_pos]) hlt)
  have hlim : ∀ b, Tendsto (fun L => L.pos ((K.shape N).node k b) 1 - L.coupon c 1)
      (F.polygon N s).nearby
      (𝓝 ((F.polygon N s).pos ((K.shape N).node k b) 1 - Z.centre 1)) := fun b => by
    have hc : Z.centre = (F.polygon N s).coupon c := h.isStrip.centre_eq.symm
    rw [hc]
    exact ((PiLp.continuous_apply 2 _ 1).continuousAt.tendsto.comp (Layout.tendsto_pos _ _)).sub
      ((PiLp.continuous_apply 2 _ 1).continuousAt.tendsto.comp
        (Layout.tendsto_coupon (F.polygon N s) c))
  have hd := abs_lt.1 (abs_node_sub_lt h (k := k) false true)
  rcases le_abs.1 (hfar false) with hpos | hneg
  · have ev : ∀ b, ∀ᶠ L in (F.polygon N s).nearby,
        r < L.pos ((K.shape N).node k b) 1 - L.coupon c 1 := fun b => by
      refine (hlim b).eventually_const_lt ?_
      cases b <;> linarith [hsc.gap_pos]
    exact (eventually_all.2 ev).mono fun L hL _ => Or.inl hL
  · have ev : ∀ b, ∀ᶠ L in (F.polygon N s).nearby,
        L.pos ((K.shape N).node k b) 1 - L.coupon c 1 < -r := fun b => by
      refine (hlim b).eventually_lt_const ?_
      cases b <;> linarith [hsc.gap_pos]
    exact (eventually_all.2 ev).mono fun L hL _ => Or.inr hL

/-- Segments of one name in the band do not overlap in height at the layouts near the polygon. -/
lemma eventually_unique :
    ∀ᶠ L in (F.polygon N s).nearby, ∀ (h' : ℝ) (k k' : L.Crossing h'),
      F.IsSegmentInBand s Z N k.1 → F.IsSegmentInBand s Z N k'.1 →
        F.segmentName s Z N k.1 = F.segmentName s Z N k'.1 → k = k' := by
  set P := F.polygon N s
  have hord : ∀ᶠ L in P.nearby, ∀ n n' : (K.shape N).Node,
      P.pos n 1 < P.pos n' 1 → L.pos n 1 < L.pos n' 1 := by
    refine eventually_all.2 fun n => eventually_all.2 fun n' => ?_
    by_cases hlt : P.pos n 1 < P.pos n' 1
    · exact (Filter.Tendsto.eventually_lt
        ((PiLp.continuous_apply 2 _ 1).continuousAt.tendsto.comp (Layout.tendsto_pos _ n))
        ((PiLp.continuous_apply 2 _ 1).continuousAt.tendsto.comp (Layout.tendsto_pos _ n'))
        hlt).mono fun L hL _ => hL
    · exact Eventually.of_forall fun L h' => absurd h' hlt
  filter_upwards [hord] with L hL h' k k' hk hk' hn
  by_contra hne
  obtain ⟨ℓ, hℓ, hon⟩ := exists_onStrand h hk
  obtain ⟨ℓ', hℓ', hon'⟩ := exists_onStrand h hk'
  obtain rfl : ℓ' = ℓ := Option.some.inj (hℓ'.symm.trans (hn.symm.trans hℓ))
  have updown : ∀ j, F.IsSegmentInBand s Z N j → ∃ b : Bool,
      P.pos ((K.shape N).node j (!b)) 1 < P.pos ((K.shape N).node j b) 1 := fun j hj => by
    have hd := dir_ne_zero h hj
    rw [Layout.dir_apply_one, sub_ne_zero] at hd
    rcases hd.lt_or_gt with hd | hd
    exacts [⟨false, hd⟩, ⟨true, hd⟩]
  obtain ⟨b, hb⟩ := updown _ hk
  obtain ⟨b', hb'⟩ := updown _ hk'
  have prod : ∀ (M : Layout (K.shape N)) j (b : Bool) y,
      (M.pos ((K.shape N).node j false) 1 - y) * (M.pos ((K.shape N).node j true) 1 - y) =
        (M.pos ((K.shape N).node j (!b)) 1 - y) * (M.pos ((K.shape N).node j b) 1 - y) := by
    intro M j b y
    cases b <;> simp [mul_comm]
  have inside : ∀ (M : Layout (K.shape N)) j (b : Bool) y,
      M.pos ((K.shape N).node j (!b)) 1 < M.pos ((K.shape N).node j b) 1 →
      (M.pos ((K.shape N).node j false) 1 - y) * (M.pos ((K.shape N).node j true) 1 - y) < 0 →
      M.pos ((K.shape N).node j (!b)) 1 < y ∧ y < M.pos ((K.shape N).node j b) 1 := by
    intro M j b y hlt hneg
    rw [prod M j b] at hneg
    rcases mul_neg_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  -- in the polygon one of the two segments lies below the other
  have apart : P.pos ((K.shape N).node k.1 b) 1 ≤ P.pos ((K.shape N).node k'.1 (!b')) 1 ∨
      P.pos ((K.shape N).node k'.1 b') 1 ≤ P.pos ((K.shape N).node k.1 (!b)) 1 := by
    by_contra hov
    simp only [not_or, not_le] at hov
    obtain ⟨y, hy, hy'⟩ := exists_between (lt_min (max_lt hb hov.1) (max_lt hov.2 hb') :
      max (P.pos ((K.shape N).node k.1 (!b)) 1) (P.pos ((K.shape N).node k'.1 (!b')) 1) <
        min (P.pos ((K.shape N).node k.1 b) 1) (P.pos ((K.shape N).node k'.1 b') 1))
    obtain ⟨h1, h2⟩ := max_lt_iff.1 hy
    obtain ⟨h3, h4⟩ := lt_min_iff.1 hy'
    refine hne (Subtype.ext (segment_eq_of_height h hk hk' hn (y := y) ?_ ?_))
    · rw [prod P k.1 b]; exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    · rw [prod P k'.1 b']; exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have order : ∀ n n', Z.OnStrand (P.pos n) ℓ' → Z.OnStrand (P.pos n') ℓ' →
      P.pos n 1 ≤ P.pos n' 1 → L.pos n 1 ≤ L.pos n' 1 := by
    intro n n' h1 h2 hle
    rcases hle.lt_or_eq with hlt | heq
    · exact (hL n n' hlt).le
    · rw [h.isAdmissible.pos_injective (CouponStrip.eq_of_onStrand h1 h2 heq)]
  obtain ⟨h1, h2⟩ := inside L k.1 b h' (hL _ _ hb) k.2
  obtain ⟨h3, h4⟩ := inside L k'.1 b' h' (hL _ _ hb') k'.2
  rcases apart with ha | ha
  · linarith [order _ _ (hon b) (hon' (!b')) ha]
  · linarith [order _ _ (hon' b') (hon (!b)) ha]

/-- Near the polygon the directions in height keep their signs in the band. -/
lemma eventually_sign :
    ∀ᶠ L in (F.polygon N s).nearby, ∀ k, F.IsSegmentInBand s Z N k →
      L.dir k 1 ≠ 0 ∧ (0 < L.dir k 1 ↔ 0 < (F.polygon N s).dir k 1) := by
  refine eventually_all.2 fun k => ?_
  by_cases hk : F.IsSegmentInBand s Z N k
  swap
  · exact Eventually.of_forall fun L hL => absurd hL hk
  have hlim := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).continuousAt.tendsto.comp
    (Layout.tendsto_dir (F.polygon N s) k)
  rcases (dir_ne_zero h hk).lt_or_gt with hlt | hgt
  · exact (hlim.eventually_lt_const hlt).mono fun L hL _ =>
      ⟨hL.ne, iff_of_false hL.not_gt hlt.not_gt⟩
  · exact (hlim.eventually_const_lt hgt).mono fun L hL _ => ⟨hL.ne', iff_of_true hL hgt⟩

/-- Near the polygon a vertex near the middle height is passed along one strand, and no other
coupon is there. -/
lemma eventually_pass (hsc : Z.IsScale r g ρ μ) :
    ∀ᶠ L in (F.polygon N s).nearby, ∀ a : (K.shape N).EventNode, a ≠ .inr c →
      |L.height a - L.height (.inr c)| < r → ∃ x k₀ k₁,
        L.eventAt a = ⟨.pass x, fun _ => k₀, fun _ => k₁⟩ ∧
          F.segmentName s Z N k₀ = F.segmentName s Z N k₁ := by
  set P := F.polygon N s
  have hc : P.height (.inr c) = Z.centre 1 := congrArg (fun z : Point => z 1) h.isStrip.centre_eq
  have hclose : ∀ᶠ L in P.nearby, ∀ a : (K.shape N).EventNode,
      |L.height a - L.height (.inr c)| < r → |P.height a - Z.centre 1| < r + g := by
    refine eventually_all.2 fun a => ?_
    by_cases ha : |P.height a - Z.centre 1| < r + g
    · exact Eventually.of_forall fun L _ => ha
    · have hlim := ((Layout.tendsto_height P a).sub (Layout.tendsto_height P (.inr c))).abs
      rw [hc] at hlim
      filter_upwards [hlim.eventually_const_lt (show r < |P.height a - Z.centre 1| by
        linarith [not_lt.1 ha, hsc.gap_pos])] with L hL hlt
      exact absurd hlt hL.not_gt
  filter_upwards [hclose, eventually_sign h] with L hL hsign a ha hlt
  have hP := hL a hlt
  rcases a with v | c'
  swap
  · have hne : c' ≠ c := fun e => ha (by rw [e])
    obtain ⟨h1, h2⟩ := abs_lt.1 hP
    have he : P.height (.inr c') = F.coupon c' s 1 := rfl
    have hR : r + g < Z.radius := by linarith [hsc.add_lt, hsc.gap_pos, hsc.error_pos]
    exact absurd (show F.coupon c' s 1 ∈ Icc (Z.centre 1 - Z.radius) (Z.centre 1 + Z.radius) from
      ⟨by linarith, by linarith⟩)
      (h.isStrip.coupon_notMem c' hne)
  have band : ∀ b, F.IsSegmentInBand s Z N ((K.shape N).segmentAt v b) := fun b =>
    isSegmentInBand_of_node h (x := r + g) (b := b) (by linarith [hsc.add_lt, hsc.gap_pos,
      hsc.error_pos]) (by rw [(K.shape N).node_segmentAt]; exact hP)
  obtain ⟨hname, hiff⟩ := vertex_segments h (band true) (band false)
  obtain ⟨-, s₀⟩ := hsign _ (band true)
  obtain ⟨-, s₁⟩ := hsign _ (band false)
  by_cases p₀ : 0 < L.dir ((K.shape N).segmentAt v true) 1
  · exact ⟨_, _, _, L.eventAt_pass_up p₀ (s₁.2 (hiff.1 (s₀.1 p₀))), hname⟩
  · exact ⟨_, _, _, L.eventAt_pass_down p₀ fun p₁ => p₀ (s₀.2 (hiff.2 (s₁.1 p₁))), hname.symm⟩

/-- Near the polygon the segments on the strands beside the coupon stay near these. -/
lemma eventually_near_other (hρ : 0 < ρ) :
    ∀ᶠ L in (F.polygon N s).nearby, ∀ k, F.IsSegmentInBand s Z N k →
      ∀ i, F.segmentName s Z N k = some (.inl i) → ∀ b,
        L.pos ((K.shape N).node k b) 1 ∈ Icc (Z.centre 1 - Z.radius) (Z.centre 1 + Z.radius) ∧
          |L.pos ((K.shape N).node k b) 0 - Z.other i (L.pos ((K.shape N).node k b) 1) 0| < ρ := by
  refine eventually_all.2 fun k => ?_
  by_cases hk : F.IsSegmentInBand s Z N k
  swap
  · exact Eventually.of_forall fun L hL => absurd hL hk
  have all : ∀ i b, ∀ᶠ L in (F.polygon N s).nearby, F.segmentName s Z N k = some (.inl i) →
      L.pos ((K.shape N).node k b) 1 ∈ Icc (Z.centre 1 - Z.radius) (Z.centre 1 + Z.radius) ∧
        |L.pos ((K.shape N).node k b) 0 - Z.other i (L.pos ((K.shape N).node k b) 1) 0| < ρ := by
    intro i b
    by_cases hi : F.segmentName s Z N k = some (.inl i)
    swap
    · exact Eventually.of_forall fun L hL => absurd hL hi
    obtain ⟨ℓ, hℓ, hon⟩ := exists_onStrand h hk
    obtain rfl : ℓ = .inl i := Option.some.inj (hℓ.symm.trans hi)
    set z := (F.polygon N s).pos ((K.shape N).node k b)
    have hy := abs_lt.1 (abs_node_lt h hk b)
    have hnhds : Icc (Z.centre 1 - Z.radius) (Z.centre 1 + Z.radius) ∈ 𝓝 (z 1) :=
      Icc_mem_nhds (by linarith [hy.1]) (by linarith [hy.2])
    have h1 := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).continuousAt.tendsto.comp
      (Layout.tendsto_pos (F.polygon N s) ((K.shape N).node k b))
    have h0 := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).continuousAt.tendsto.comp
      (Layout.tendsto_pos (F.polygon N s) ((K.shape N).node k b))
    have hoth := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).continuousAt.tendsto.comp
      (((Z.continuousOn_other i).continuousAt hnhds).tendsto.comp h1)
    have hdist := (h0.sub hoth).abs
    have hz : |z 0 - Z.other i (z 1) 0| < ρ := by
      rw [← show z = Z.other i (z 1) from hon b]
      simpa using hρ
    filter_upwards [h1.eventually_mem hnhds, hdist.eventually_lt_const hz] with L hL1 hL2 _
    exact ⟨hL1, hL2⟩
  exact (eventually_all.2 fun i => eventually_all.2 (all i)).mono fun L hL _ i hi b => hL i b hi

/-- Near the polygon the segments on the legs stay near these with their framings. -/
lemma eventually_near_leg (hsc : Z.IsScale r g ρ μ) :
    ∀ᶠ L in (F.polygon N s).nearby, ∀ k, F.IsSegmentInBand s Z N k →
      ∀ p, F.segmentName s Z N k = some (.inr p) → ∀ b,
        ∃ σ ∈ Icc (0 : ℝ) (2 * Z.radius / Z.boxHeight),
          L.pos ((K.shape N).node k b) 1 - L.height (.inr c) = Z.legRise p σ ∧
          |L.pos ((K.shape N).node k b) 0 - L.coupon c 0 - Z.legOffset p σ| ≤ μ * σ ∧
          |L.pos ((K.shape N).node k b) 2 - L.coupon c 2| ≤ μ * σ ∧
          16 * |L.frame k b 1| * (|L.dir k 0| + |L.dir k 2| + Z.halfWidth + 1) * (Z.halfWidth + 1) <
            |L.dir k 1| * (L.frame k b 0 * frameSign ((K.label c).portEnd p)) ∧
          8 * |L.frame k b 2| < L.frame k b 0 * frameSign ((K.label c).portEnd p) := by
  set P := F.polygon N s
  refine eventually_all.2 fun k => ?_
  by_cases hk : F.IsSegmentInBand s Z N k
  swap
  · exact Eventually.of_forall fun L hL => absurd hL hk
  suffices H : ∀ p b, F.segmentName s Z N k = some (.inr p) → ∀ᶠ L in P.nearby, _ from
    (eventually_all.2 fun p => eventually_all.2 fun b => (eventually_imp_distrib_left.2 (H p b))
      ).mono fun L hL _ p hp b => hL p b hp
  intro p b hp
  rcases node_cases h hk b with ⟨v, hv⟩ | hv
  · -- at a vertex everything is strict
    set ch := Z.boxHeight * (centredPlace (K.label c) p).2
    have hc : P.coupon c = Z.centre := h.isStrip.centre_eq
    have hne : P.pos ((K.shape N).node k b) ≠ Z.centre := fun e => by
      have : (K.shape N).node k b = .inr (.inl c) :=
        h.isAdmissible.pos_injective (e.trans hc.symm)
      rw [hv] at this
      exact Sum.inl_ne_inr this
    obtain ⟨ℓ, hℓ, hon⟩ := exists_onStrand h hk
    obtain rfl : ℓ = .inr p := Option.some.inj (hℓ.symm.trans hp)
    obtain ⟨σ, hσ0, hσR, hσ, hx, hz⟩ :=
      CouponStrip.exists_param_of_onStrand (hon b) hne (abs_node_lt h hk b)
    obtain ⟨hf1, hf2, hf0⟩ := leg_frame h hk hp hne
    set z := P.pos ((K.shape N).node k b)
    have hp3 : ∀ i : Fin 3, Tendsto (fun L => L.pos ((K.shape N).node k b) i - L.coupon c i)
        P.nearby (𝓝 (z i - Z.centre i)) := fun i => by
      rw [← hc]
      exact ((PiLp.continuous_apply 2 _ i).continuousAt.tendsto.comp (Layout.tendsto_pos _ _)).sub
        ((PiLp.continuous_apply 2 _ i).continuousAt.tendsto.comp (Layout.tendsto_coupon P c))
    have hS : Tendsto (fun L => (L.pos ((K.shape N).node k b) 1 - L.coupon c 1) / ch)
        P.nearby (𝓝 σ) := hσ ▸ (hp3 1).div_const ch
    have hX := ((hp3 0).sub ((show Continuous (Z.legOffset p) by
      unfold CouponStrip.legOffset; fun_prop).continuousAt.tendsto.comp hS)).abs
    have hf : ∀ i : Fin 3, Tendsto (fun L => L.frame k b i) P.nearby (𝓝 (P.frame k b i)) :=
      fun i => (PiLp.continuous_apply 2 _ i).continuousAt.tendsto.comp (Layout.tendsto_frame _ k b)
    have hd : ∀ i : Fin 3, Tendsto (fun L => |L.dir k i|) P.nearby (𝓝 |P.dir k i|) :=
      fun i => ((PiLp.continuous_apply 2 _ i).continuousAt.tendsto.comp
        (Layout.tendsto_dir _ k)).abs
    have hμσ := hS.const_mul μ
    have hμ0 : 0 < μ * σ := mul_pos hsc.legError_pos hσ0
    filter_upwards [hS.eventually_const_lt hσ0, hS.eventually_lt_const hσR,
      hX.eventually_lt hμσ (by rwa [hx, sub_self, abs_zero]),
      (hp3 2).abs.eventually_lt hμσ (by rwa [hz, sub_self, abs_zero]),
      Tendsto.eventually_lt ((((hf 1).abs.const_mul 16).mul
        ((((hd 0).add (hd 2)).add_const Z.halfWidth).add_const 1)).mul_const (Z.halfWidth + 1))
        ((hd 1).mul ((hf 0).mul_const (frameSign ((K.label c).portEnd p))))
        (by rw [hf1, abs_zero, mul_zero, zero_mul, zero_mul]
            exact mul_pos (abs_pos.2 (dir_ne_zero h hk)) hf0),
      ((hf 2).abs.const_mul 8).eventually_lt ((hf 0).mul_const _)
        (by rwa [hf2, abs_zero, mul_zero])] with L l1 l2 l3 l4 l5 l6
    refine ⟨_, ⟨l1.le, l2.le⟩, ?_, l3.le, l4.le, l5, l6⟩
    show L.pos ((K.shape N).node k b) 1 - L.coupon c 1 = Z.legRise p _
    have : (centredPlace (K.label c) p).2 ≠ 0 := CouponStrip.side_ne_zero p
    have := Z.boxHeight_pos.ne'
    simp only [CouponStrip.legRise, ch]
    field_simp
  · -- at the coupon the leg begins exactly
    obtain ⟨⟨c', q⟩ | a, ha, hseg, hb⟩ :=
      (K.shape N).exists_stop_of_node (k := k) (b := b) (by simp [hv])
    swap
    · simp [Shape.stopNode, hv] at ha
    obtain rfl : c' = c := Sum.inl_injective (by simpa [Shape.stopNode, hv] using ha)
    obtain rfl : q = p := by
      have h' := segmentName_stop h (by linarith [hsc.add_lt, hsc.gap_lt, hsc.error_pos,
        hsc.gap_pos]) q
      rw [hseg, hp] at h'
      exact (Sum.inr_injective (Option.some.inj h')).symm
    filter_upwards [eventually_sign h] with L hL
    have hfr : L.frame k b = !₂[frameSign ((K.label c').portEnd q), 0, 0] := by
      rw [← hseg, ← hb, Shape.frame_segmentAtStop]
      rfl
    have hfs := frameSign_sq ((K.label c').portEnd q)
    refine ⟨0, ⟨le_rfl, div_nonneg (by linarith [Z.radius_pos]) Z.boxHeight_pos.le⟩, ?_⟩
    rw [hv, hfr]
    simp [Layout.pos, Layout.height, CouponStrip.legRise, CouponStrip.legOffset, hfs,
      (hL k hk).1]

omit h in
/-- With many pieces a polygon inscribed in a strip, and every layout near it, tracks the strip,
each segment named by its strand. -/
theorem eventually_isTracked (hs : F.IsRibbon s) (hZ : F.IsStrip s c Z)
    (hsc : Z.IsScale r g ρ μ)
    (hleft : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < F.velocity q s t 0 * (F.curve q s t).2 1 - F.velocity q s t 1 * (F.curve q s t).2 0)
    (hadm : ∀ᶠ N : ℕ in atTop, (F.polygon N s).IsAdmissible) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ L in (F.polygon N s).nearby,
      L.IsTracked c Z r ρ μ (F.segmentName s Z N) := by
  filter_upwards [eventually_isStripPolygon hs hZ hsc hadm,
    eventually_frame_det_pos hs hleft] with N h hl
  set P := F.polygon N s
  have hC : P.coupon c = Z.centre := h.isStrip.centre_eq
  have hrR : r < Z.radius := by linarith [hsc.add_lt, hsc.gap_pos, hsc.error_pos]
  have hin : r < 1 - |P.height (.inr c)| := by
    have hR := Z.radius_pos
    have h1 := hZ.band_subset (left_mem_Icc.2 (by linarith))
    have h2 := hZ.band_subset (right_mem_Icc.2 (by linarith))
    rw [show P.height (.inr c) = Z.centre 1 from congrArg (fun z : Point => z 1) hC,
      lt_sub_iff_add_lt, ← lt_sub_iff_add_lt']
    exact abs_lt.2 ⟨by linarith [h1.1], by linarith [h2.2]⟩
  have hleft' : ∀ᶠ L in P.nearby, ∀ k b,
      0 < L.dir k 0 * L.frame k b 1 - L.dir k 1 * L.frame k b 0 := by
    refine eventually_all.2 fun k => eventually_all.2 fun b => ?_
    have hx : ∀ i : Fin 3, Tendsto (fun L => L.dir k i) P.nearby (𝓝 (P.dir k i)) := fun i =>
      (PiLp.continuous_apply 2 _ i).continuousAt.tendsto.comp (Layout.tendsto_dir _ k)
    have hy : ∀ i : Fin 3, Tendsto (fun L => L.frame k b i) P.nearby (𝓝 (P.frame k b i)) :=
      fun i => (PiLp.continuous_apply 2 _ i).continuousAt.tendsto.comp (Layout.tendsto_frame _ k b)
    exact (((hx 0).mul (hy 1)).sub ((hx 1).mul (hy 0))).eventually_const_lt (hl k b)
  filter_upwards [(tendsto_iff_dist_tendsto_zero.1 (Layout.tendsto_coupon P c)).eventually_lt_const
      hsc.error_pos, ((Layout.tendsto_height P (.inr c)).abs.const_sub 1).eventually_const_lt hin,
    eventually_outside h hsc, eventually_unique h, eventually_pass h hsc,
    eventually_near_other h hsc.error_pos, eventually_near_leg h hsc, hleft']
    with L hd hr hout huni hpass hother hleg hlf
  have band : ∀ k h', |h' - L.height (.inr c)| < r → L.Reaches k h' →
      F.IsSegmentInBand s Z N k := by
    intro k h' hh hk
    by_contra hn
    obtain ⟨h1, h2⟩ := abs_lt.1 hh
    simp only [show L.height (.inr c) = L.coupon c 1 from rfl] at h1 h2
    rcases hout k hn with hpos | hneg
    · exact absurd hk.1 (not_le.2 (mul_pos (by linarith [hpos false]) (by linarith [hpos true])))
    · exact absurd hk.1 (not_le.2 (mul_pos_of_neg_of_neg (by linarith [hneg false])
        (by linarith [hneg true])))
  have hg : g ≤ Z.radius / 2 := by
    linarith [hsc.add_lt, hsc.gap_lt, hsc.error_pos, hsc.gap_pos]
  exact {
    dist_centre := hC ▸ hd
    radius_lt := hr
    pass := fun a ha hlt => hpass a ha hlt
    unique := fun h' hh _ k k' hn => huni h' k k' (band _ h' hh (L.reaches_of_crossing k))
      (band _ h' hh (L.reaches_of_crossing k')) hn
    name_below := fun j => segmentName_stop h hg (.inl j)
    name_above := fun j => segmentName_stop h hg (.inr j)
    isSome_name := fun k h' hh hk => by
      obtain ⟨ℓ, hℓ, -⟩ := exists_onStrand h (band k h' hh hk)
      exact Option.isSome_iff_exists.2 ⟨ℓ, hℓ⟩
    left := fun k _ _ _ b => hlf k b
    near_other := fun k h' hh hk i hi b => hother k (band k h' hh hk) i hi b
    near_leg := fun k h' hh hk p hp b => hleg k (band k h' hh hk) p hp b }

end Strands.Family

end Canon.Skein.RibbonLevel

end
