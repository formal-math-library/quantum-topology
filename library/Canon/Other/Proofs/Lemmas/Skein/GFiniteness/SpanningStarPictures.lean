import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningStatePictures
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.CollaredPicture

/-!
# A graph with the middles of a state in the cubes at the vertices

A graph that has, across each edge, the turn of a state under legs that lead into the exits, and
above these only pieces within the bands at the exits, is collared in the cube of each vertex and
shows there near the bottom face, and outside all these cubes, what the state shows.

## Main definitions

* `Canon.Skein.GraphModel.SpanningFrame.HasMiddles`: the graph has the middles of a state.

## Main statements

* `Canon.Skein.GraphModel.SpanningFrame.HasMiddles.restrict_bottom`
* `Canon.Skein.GraphModel.SpanningFrame.HasMiddles.exists_isCollared`
* `Canon.Skein.GraphModel.SpanningFrame.HasMiddles.restrict_compl`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonTangle (Space IsCollared isCollared_iff)

universe u v w

section Strand

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- The image of a strand lies over the points of the strand. -/
lemma exists_point_of_mem_picture_map {φ : Space → M} {S : StepStrand κ} {d : RibbonPoint κ I M}
    (hd : d ∈ ((S.picture : SpacePicture κ Coupon).map φ : RibbonPicture κ Coupon I M).ribbons) :
    ∃ y ∈ Icc S.lo S.hi, d.framed.proj = φ (S.point y) := by
  obtain ⟨_, ⟨t, ht, r, hr, rfl⟩, rfl⟩ := hd
  exact ⟨_, S.bijOn_height.mapsTo ht, rfl⟩

end Strand

namespace GraphModel.SpanningFrame

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {Γ : GraphModel o}
  (F : Γ.SpanningFrame) {κ : Type u} {col : Γ.Edge → κ}
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The squares on the ends are low. -/
lemma bandHeight_lt_one : F.bandHeight < 1 := by
  have h : F.layer ≤ F.band := div_le_self F.band_pos.le (by simp)
  unfold bandHeight
  linarith [F.band_lt_size, F.size_le, F.band_pos]

/-- The squares on the ends are no higher than the gaps below them. -/
lemma bandHeight_le_bandBottom (h : Γ.Edge × Bool) : F.bandHeight ≤ F.bandBottom h := by
  unfold bandBottom bandHeight
  nlinarith [mul_nonneg F.layer_pos.le (Nat.cast_nonneg (α := ℝ) (F.slot h))]

/-- A point of the cube across an edge in the band at an exit, above the lower side of the square
on the end there. -/
def IsBandPoint (e : Γ.Edge) (q : Space) : Prop :=
  q 2 = 0 ∧ ∃ s, |q 0 - F.top (e, s)| ≤ F.size ∧ q 1 ∈ Icc (1 - F.band + F.bandBottom (e, s)) 1

/-- A point in the band lies inside the cube of the vertex of its end, above the height of the
squares. -/
lemma exists_of_isBandPoint {e : Γ.Edge} {q : Space} (hq : F.IsBandPoint e q) :
    ∃ v, ∃ z ∈ modelBox, -1 + F.bandHeight ≤ z 1 ∧ F.mid e q = F.star v z := by
  obtain ⟨h2, s, h0, h1⟩ := hq
  have hb := F.band_bounds (e, s)
  have hl := F.layer_pos
  have hk := F.bandHeight_le_bandBottom (e, s)
  refine ⟨Γ.endPoint (e, s), !₂[q 0 - F.top (e, s) + F.exit (e, s), q 1 - 2 + F.band, q 2],
    fun j => ?_, by simp; linarith [h1.1], ?_⟩
  · have := F.exit_mem (e, s)
    fin_cases j <;> simp [abs_lt, h2] <;> constructor <;>
      linarith [abs_le.1 h0, abs_le.1 (le_refl |F.exit (e, s)|), F.size_pos, h1.1, h1.2,
        F.band_lt_size, F.size_le]
  · refine F.mid_eq_star e s h0 ?_ ?_ (by rw [h2, abs_zero]; exact F.size_pos.le)
    all_goals rw [abs_le]; constructor <;> linarith [h1.1, h1.2, F.band_pos, F.band_lt_size]

/-- A point in the band meets the closed cube of a vertex only inside and above the height of the
squares. -/
lemma mem_of_bandPoint {e : Γ.Edge} {q : Space} (hq : F.IsBandPoint e q) {v : Γ.Vertex}
    {z : Space} (he : F.mid e q = F.star v z) : z ∈ modelBox ∧ -1 + F.bandHeight ≤ z 1 := by
  obtain ⟨v', z', hz', h1, he'⟩ := F.exists_of_isBandPoint hq
  obtain rfl : v' = v := by
    by_contra hne
    exact F.star_ne_star hne _ _ (he'.symm.trans he)
  rw [← (F.isPositiveEmbedding_star v').1.injective (he'.symm.trans he)]
  exact ⟨hz', h1⟩

variable (L : F.StateLabels col Coupon)

/-- The turn of a state, as a coupon. -/
def turnCoupon (e : Γ.Edge) : (Icc (0 : ℝ × ℝ) 1 → M) × CouponLabel κ Coupon :=
  (fun p => F.mid e ((F.stateSquare L (.inl e)).map p), (F.stateSquare L (.inl e)).label)

/-- Across each edge the graph has the turn of the state and the legs from it to the squares on
the ends, and nothing else outside the bands at the exits. -/
structure HasMiddles (H : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) M) : Prop where
  leg : ∀ h : Γ.Edge × Bool,
    ((((F.stateStrand col (.inl h)).picture : SpacePicture κ Coupon).map (F.mid h.1) :
      RibbonPicture κ Coupon (𝓡 3) M)).ribbons ⊆ (RibbonPicture.ofGraph H.1).ribbons
  turn : ∀ e, F.turnCoupon L e ∈ (RibbonPicture.ofGraph H.1).coupons
  ribbon : ∀ e, ∀ d ∈ (RibbonPicture.ofGraph H.1).ribbons,
    d.framed.proj ∈ F.mid e '' closedBox →
      (∃ s, d ∈ (((F.stateStrand col (.inl (e, s))).picture : SpacePicture κ Coupon).map
        (F.mid e) : RibbonPicture κ Coupon (𝓡 3) M).ribbons) ∨
      ∃ q, d.framed.proj = F.mid e q ∧ F.IsBandPoint e q
  coupon : ∀ e, ∀ c ∈ (RibbonPicture.ofGraph H.1).coupons, (∃ p, c.1 p ∈ F.mid e '' closedBox) →
    c = F.turnCoupon L e ∨ ∀ p, ∃ q, c.1 p = F.mid e q ∧ F.IsBandPoint e q

variable {L} {H T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) M}

/-- A leg of a graph with the middles of a state is a strand of the state. -/
lemma mem_stateGraph_of_mem_leg {h : Γ.Edge × Bool} {d : RibbonPoint κ (𝓡 3) M}
    (hd : d ∈ (((F.stateStrand col (.inl h)).picture : SpacePicture κ Coupon).map (F.mid h.1) :
      RibbonPicture κ Coupon (𝓡 3) M).ribbons) :
    d ∈ (RibbonPicture.ofGraph (F.stateGraph L).1).ribbons := by
  rw [ofGraph_stateGraph]
  exact mem_iUnion.2 ⟨.inl h, hd⟩

/-- A leg across an edge lies below the height of the top of the band. -/
lemma leg_height_le (h : Γ.Edge × Bool) {y : ℝ}
    (hy : y ∈ Icc (F.stateStrand col (.inl h)).lo (F.stateStrand col (.inl h)).hi) :
    y ∈ Icc (-1 / 2) (1 - F.band + F.bandBottom h) :=
  hy

variable (col) in
/-- The sides of the cube of a vertex keep off the legs across the edges. -/
lemma leg_mem_sides {h : Γ.Edge × Bool} {y : ℝ}
    (hy : y ∈ Icc (-1 / 2) (1 - F.band + F.bandBottom h)) {v : Γ.Vertex} {z : Space}
    (hz : z ∈ closedBox) (he : F.mid h.1 ((F.stateStrand col (.inl h)).point y) = F.star v z) :
    |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 < 1 := by
  obtain ⟨-, -, rfl⟩ := F.midLeg_eq_star col h hy hz he
  have := F.exit_mem h
  have hb := F.band_bounds h
  simp [abs_lt]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
    linarith [abs_le.1 (le_refl |F.exit h|), F.size_pos, hy.2, F.bandHeight_pos, F.band_lt_size,
      F.size_le, F.layer_pos]

/-- A state is collared in the cube of each vertex below the squares. -/
theorem isCollared_stateGraph (v : Γ.Vertex) {δ : ℝ} (hδ : 0 < δ) (hle : δ < F.bandHeight) :
    IsCollared (F.star v) (F.stateGraph L) δ := by
  have hφ := F.isPositiveEmbedding_star v
  have hbot : ∀ i : Fin (F.line col v).length,
      -1 + δ < ((F.legShape v).reindex (List.length_map _)).bottom i := fun i => by
    show -1 + δ < -1 + F.bandBottom ((F.ends v).get _)
    linarith [F.bandHeight_le_bandBottom ((F.ends v).get (i.cast (List.length_map _)))]
  refine isCollared_iff.2 ⟨hδ, fun d hd z hz he => ?_, fun c hc p z hz he => ?_⟩
  · obtain ⟨d₀, ⟨hd₀, hin⟩, rfl⟩ :=
      (Set.ext_iff.1 (congrArg Prod.fst (F.restrict_stateGraph_star L v)) d).1
        ⟨hd, he ▸ mem_image_of_mem _ hz⟩
    obtain ⟨i, t, ht, r, hr, rfl⟩ := (mem_ribbons_stepPicture _ _).1 hd₀
    obtain rfl : _ = z := hφ.1.injective he
    set S := ((F.legShape v).reindex (List.length_map _)).strand (s := F.line col v) F.unit_pos
    set y := (S i).height t
    have hy : y ∈ Icc (S i).lo (S i).hi := (S i).bijOn_height.mapsTo ht
    rcases i with i | i
    · have hx := ((F.legShape v).reindex (List.length_map _)).mem i
      have hw := ((F.legShape v).reindex (List.length_map _)).halfWidth_pos i
      have hb := (((F.legShape v).reindex (List.length_map _)).bottom_mem i).2
      have hh := ((F.legShape v).reindex (List.length_map _)).height_pos i
      refine ⟨abs_lt.2 ⟨?_, ?_⟩, ?_, ?_, fun _ => ⟨rfl,
        (r • (S (.inl i)).rate • (S (.inl i)).slope y : Space), (S (.inl i)).framing, rfl, rfl,
        ?_, ?_, ?_⟩⟩
      · show -1 < ((F.legShape v).reindex _).place i
        linarith [hx.1]
      · show ((F.legShape v).reindex _).place i < 1
        linarith [hx.2]
      · show |(0 : ℝ)| < 1
        simp
      · show y < 1
        exact hy.2.trans_lt (show ((F.legShape v).reindex _).bottom i < 1 by linarith)
      all_goals
        have hw := (S (.inl i)).width_pos
        have hr' := (S (.inl i)).rate_pos
        have hsl : (S (.inl i)).slope y = !₂[0, 1, 0] := by
          simp [S, LegShape.strand, StepStrand.vertical, StepStrand.slope]
        cases hu : (S (.inl i)).up <;> rw [hu] at hr' <;>
          simp [hsl, StepStrand.framing, hu, hr.ne'] at hr' ⊢ <;>
          first
            | exact hr'.ne
            | exact hr'.ne'
            | exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr hr') hw
            | positivity
    · have hlo : ((F.legShape v).reindex (List.length_map _)).bottom i +
        ((F.legShape v).reindex (List.length_map _)).height i ≤ y := hy.1
      have hh := ((F.legShape v).reindex (List.length_map _)).height_pos i
      have hx := ((F.legShape v).reindex (List.length_map _)).mem i
      have hw := ((F.legShape v).reindex (List.length_map _)).halfWidth_pos i
      have hp := portPlace_mem (c := 0) (d := 1 / 2) one_half_pos i.2
      refine ⟨abs_lt.2 (ramp_mem ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [hp.1], by linarith [hp.2]⟩ _ _ y), ?_, ?_, fun hz1 => ?_⟩
      · show |(0 : ℝ)| < 1
        simp
      · exact hy.2.trans_lt (show (1 / 2 : ℝ) < 1 by norm_num)
      · exfalso
        change y ≤ -1 + δ at hz1
        linarith [hbot i]
  · obtain ⟨c₀, ⟨⟨j, rfl⟩, -⟩, rfl⟩ :=
      (Set.ext_iff.1 (congrArg Prod.snd (F.restrict_stateGraph_star L v)) c).1
        ⟨hc, p, he ▸ mem_image_of_mem _ hz⟩
    obtain rfl : _ = z := hφ.1.injective he
    set Lv := (F.legShape v).reindex (List.length_map (as := F.ends v) (F.tip col))
    set Qv := Lv.square (s := F.line col v)
      (fun i => (F.stateSquare L (.inr (.inl ⟨v, i.cast (List.length_map _)⟩))).label)
      (L.atVertex v) with hQv
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, h2⟩ := (Qv j).map_mem p
    rcases j with i | _
    · obtain ⟨hx0, hx1⟩ := Lv.mem i
      obtain ⟨-, hb⟩ := Lv.bottom_mem i
      simp [hQv, LegShape.square, centredSquare] at a0 a1 b0 b1 h2 ⊢
      refine ⟨fun k => ?_, by linarith [hbot i]⟩
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · exact abs_lt.2 ⟨by linarith, by linarith⟩
      · exact abs_lt.2 ⟨by linarith [Lv.bottom_mem i], by linarith⟩
      · simp [h2]
    · simp [hQv, LegShape.square, centredSquare] at a0 a1 b0 b1 h2 ⊢
      have := F.bandHeight_lt_one
      refine ⟨fun k => ?_, by linarith⟩
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · exact abs_lt.2 ⟨by linarith, by linarith⟩
      · exact abs_lt.2 ⟨by linarith, by linarith⟩
      · simp [h2]

namespace HasMiddles

variable {F} (hH : F.HasMiddles L H)
  (hout : (RibbonPicture.ofGraph H.1).restrict (⋃ e, F.mid e '' closedBox)ᶜ =
    (RibbonPicture.ofGraph T.1).restrict (⋃ e, F.mid e '' closedBox)ᶜ)

include hout in
omit L in
/-- A ribbon outside the cubes across the edges is one of the other graph. -/
lemma ribbon_of_notMem {d : RibbonPoint κ (𝓡 3) M} (hd : d ∈ (RibbonPicture.ofGraph H.1).ribbons)
    (hm : d.framed.proj ∉ ⋃ e, F.mid e '' closedBox) :
    d ∈ (RibbonPicture.ofGraph T.1).ribbons :=
  ((Set.ext_iff.1 (congrArg Prod.fst hout) d).1 ⟨hd, hm⟩).1

include hout in
omit L in
/-- A coupon that leaves the cubes across the edges is one of the other graph. -/
lemma coupon_of_notMem {c : (Icc (0 : ℝ × ℝ) 1 → M) × CouponLabel κ Coupon}
    (hc : c ∈ (RibbonPicture.ofGraph H.1).coupons) {p : Icc (0 : ℝ × ℝ) 1}
    (hm : c.1 p ∉ ⋃ e, F.mid e '' closedBox) : c ∈ (RibbonPicture.ofGraph T.1).coupons :=
  ((Set.ext_iff.1 (congrArg Prod.snd hout) c).1 ⟨hc, p, hm⟩).1

include hout in
omit L in
/-- A point of the graph outside the cubes across the edges is one of the other graph. -/
lemma mem_image_of_notMem {x : M} (hx : x ∈ (RibbonPicture.ofGraph H.1).points)
    (hm : x ∉ ⋃ e, F.mid e '' closedBox) : x ∈ T.1.image := by
  rw [← RibbonPicture.points_ofGraph T.1]
  rcases hx with ⟨d, hd, rfl⟩ | hx
  · exact .inl ⟨d, ribbon_of_notMem hout hd hm, rfl⟩
  · simp only [mem_iUnion] at hx
    obtain ⟨c, hc, p, rfl⟩ := hx
    exact .inr (mem_iUnion₂.2 ⟨c, coupon_of_notMem hout hc hm, p, rfl⟩)

include hH in
omit hout in
/-- Where a ribbon of the graph meets a cube of a vertex in a cube across an edge it is one of the
state or lies above the height of the squares. -/
lemma ribbon_cases {d : RibbonPoint κ (𝓡 3) M} (hd : d ∈ (RibbonPicture.ofGraph H.1).ribbons)
    (hm : d.framed.proj ∈ ⋃ e, F.mid e '' closedBox) {v : Γ.Vertex} {z : Space}
    (hz : z ∈ closedBox) (he : d.framed.proj = F.star v z) :
    (|z 0| < 1 ∧ |z 2| < 1 ∧ z 1 < 1) ∧
      (d ∈ (RibbonPicture.ofGraph (F.stateGraph L).1).ribbons ∨ -1 + F.bandHeight ≤ z 1) := by
  obtain ⟨e, hm⟩ := mem_iUnion.1 hm
  rcases hH.ribbon e d hd hm with ⟨s, hs⟩ | ⟨q, hq, hband⟩
  · obtain ⟨y, hy, hp⟩ := exists_point_of_mem_picture_map hs
    exact ⟨F.leg_mem_sides col (F.leg_height_le (e, s) hy) hz (hp.symm.trans he),
      .inl (F.mem_stateGraph_of_mem_leg hs)⟩
  · obtain ⟨hbox, h1⟩ := F.mem_of_bandPoint hband (hq.symm.trans he)
    exact ⟨⟨hbox 0, hbox 2, (abs_lt.1 (hbox 1)).2⟩, .inr h1⟩

include hH in
omit hout in
/-- A coupon of the graph in a cube across an edge meets a cube of a vertex only inside, above the
height of the squares. -/
lemma coupon_cases {c : (Icc (0 : ℝ × ℝ) 1 → M) × CouponLabel κ Coupon}
    (hc : c ∈ (RibbonPicture.ofGraph H.1).coupons) {p : Icc (0 : ℝ × ℝ) 1}
    (hm : c.1 p ∈ ⋃ e, F.mid e '' closedBox) {v : Γ.Vertex} {z : Space}
    (hz : z ∈ closedBox) (he : c.1 p = F.star v z) :
    z ∈ modelBox ∧ -1 + F.bandHeight ≤ z 1 := by
  obtain ⟨e, hm⟩ := mem_iUnion.1 hm
  rcases hH.coupon e c hc ⟨p, hm⟩ with rfl | hall
  · obtain ⟨s, -, -, hq, -⟩ := F.eq_of_mid_eq_star (F.turn_isMidPoint L e p.2) hz he
    obtain ⟨-, -, -, h1⟩ := F.square_spec L (.inl e) p.2
    linarith [hq.1, F.band_lt_size, F.size_le]
  · obtain ⟨q, hq, hband⟩ := hall p
    exact F.mem_of_bandPoint hband (hq.symm.trans he)

include hH hout in
/-- Near the bottom face of the cube of a vertex the graph looks like the state, if the other
graph is there inside the cubes across the edges. -/
theorem restrict_bottom {v : Γ.Vertex} {δ : ℝ} (hδ : δ < F.bandHeight)
    (hlow : ∀ z ∈ bottomSlab δ, F.star v z ∈ T.1.image →
      F.star v z ∈ ⋃ e, F.mid e '' closedBox) :
    (RibbonPicture.ofGraph H.1).restrict (F.star v '' bottomSlab δ) =
      (RibbonPicture.ofGraph (F.stateGraph L).1).restrict (F.star v '' bottomSlab δ) := by
  have hm : ∀ z ∈ bottomSlab δ, F.star v z ∈ (RibbonPicture.ofGraph H.1).points →
      F.star v z ∈ ⋃ e, F.mid e '' closedBox := fun z hz hx => by_contra fun hn =>
    hn (hlow z hz (mem_image_of_notMem hout hx hn))
  have hk := F.bandHeight_lt_one
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (Set.ext fun c => ⟨?_, ?_⟩)
  · rintro ⟨hd, z, hz, he⟩
    refine ⟨?_, z, hz, he⟩
    rcases (hH.ribbon_cases hd (he ▸ hm z hz (he ▸ .inl ⟨d, hd, rfl⟩)) hz.1 he.symm).2 with h | h
    · exact h
    · linarith [hz.2]
  · rintro ⟨hd, z, hz, he⟩
    refine ⟨?_, z, hz, he⟩
    rw [ofGraph_stateGraph] at hd
    obtain ⟨i | x, hd⟩ := mem_iUnion.1 hd
    · exact hH.leg i hd
    · exfalso
      obtain ⟨y, hy, hp⟩ := exists_point_of_mem_picture_map hd
      obtain rfl : x.1 = v := by
        by_contra hne
        exact F.star_ne_star hne _ _ (hp.symm.trans he.symm)
      have h1 : y = z 1 := congrArg (fun q : Space => q 1)
        ((F.isPositiveEmbedding_star x.1).1.injective (hp.symm.trans he.symm))
      have hlo : -1 + F.bandBottom ((F.ends x.1).get x.2) + F.bandHeight ≤ y := hy.1
      linarith [hz.2, (F.band_bounds ((F.ends x.1).get x.2)).1]
  · rintro ⟨hc, p, z, hz, he⟩
    exfalso
    have := (hH.coupon_cases hc (he ▸ hm z hz (he ▸ .inr (mem_iUnion₂.2 ⟨c, hc, p, rfl⟩))) hz.1
      he.symm).2
    linarith [hz.2]
  · rintro ⟨hc, p, z, hz, he⟩
    exfalso
    rw [ofGraph_stateGraph] at hc
    obtain ⟨j, rfl⟩ := hc
    rcases F.square_meets_star p.2 ⟨z, hz.1, he⟩ with ⟨i, rfl⟩ | rfl
    all_goals
      have h1 : z 1 = _ :=
        congrArg (fun q : Space => q 1) ((F.isPositiveEmbedding_star v).1.injective he)
    · obtain ⟨-, -, hlo, -⟩ := F.square_spec L (.inr (.inl ⟨v, i⟩)) p.2
      linarith [hz.2, F.bandHeight_le_bandBottom ((F.ends v).get i)]
    · obtain ⟨-, -, hlo, -⟩ := F.square_spec L (.inr (.inr v)) p.2
      linarith [hz.2]

include hH hout in
/-- A graph with the middles of a state is collared in the cube of a vertex, if the other graph
is. -/
theorem exists_isCollared {v : Γ.Vertex} {δ : ℝ} (hT : IsCollared (F.star v) T δ)
    (hlow : ∀ z ∈ bottomSlab δ, F.star v z ∈ T.1.image →
      F.star v z ∈ ⋃ e, F.mid e '' closedBox) :
    ∃ δ' > 0, δ' ≤ δ ∧ δ' < F.bandHeight ∧ IsCollared (F.star v) H δ' := by
  set δ' := min δ (F.bandHeight / 2) with hδ'
  have hpos : 0 < δ' := lt_min hT.pos (half_pos F.bandHeight_pos)
  have hlt : δ' < F.bandHeight := (min_le_right _ _).trans_lt (half_lt_self F.bandHeight_pos)
  have hbot := hH.restrict_bottom hout (v := v) hlt fun z hz =>
    hlow z ⟨hz.1, hz.2.trans (by linarith [min_le_left δ (F.bandHeight / 2)])⟩
  obtain ⟨-, hTd, -⟩ := isCollared_iff.1 hT
  obtain ⟨-, hSd, -⟩ := isCollared_iff.1 (F.isCollared_stateGraph (L := L) v hpos hlt)
  refine ⟨δ', hpos, min_le_left _ _, hlt,
    isCollared_iff.2 ⟨hpos, fun d hd z hz he => ?_, fun c hc p z hz he => ?_⟩⟩
  · by_cases hm : d.framed.proj ∈ ⋃ e, F.mid e '' closedBox
    · obtain ⟨h0, h2, h1⟩ := (hH.ribbon_cases hd hm hz he).1
      refine ⟨h0, h2, h1, fun hle => ?_⟩
      have hS := ((Set.ext_iff.1 (congrArg Prod.fst hbot) d).1 ⟨hd, z, ⟨hz, hle⟩, he.symm⟩).1
      exact (hSd d hS z hz he).2.2.2 hle
    · obtain ⟨h0, h2, h1, hcol⟩ := hTd d (ribbon_of_notMem hout hd hm) z hz he
      exact ⟨h0, h2, h1, fun hle =>
        hcol (hle.trans (by linarith [min_le_left δ (F.bandHeight / 2)]))⟩
  · by_cases hm : c.1 p ∈ ⋃ e, F.mid e '' closedBox
    · obtain ⟨hbox, h1⟩ := hH.coupon_cases hc hm hz he
      exact ⟨hbox, by linarith⟩
    · obtain ⟨k, rfl⟩ := coupon_of_notMem hout hc hm
      obtain ⟨hbox, h1⟩ := hT.coupon_mem k p p.2 z hz he
      exact ⟨hbox, by linarith [min_le_left δ (F.bandHeight / 2)]⟩

include hH hout in
/-- Outside the cubes of all vertices the graph looks like the state, if the other graph is
covered by the cubes. -/
theorem restrict_compl
    (hcov : T.1.image ⊆ (⋃ v, F.star v '' closedBox) ∪ ⋃ e, F.mid e '' closedBox) :
    (RibbonPicture.ofGraph H.1).restrict (⋃ v, F.star v '' closedBox)ᶜ =
      (RibbonPicture.ofGraph (F.stateGraph L).1).restrict (⋃ v, F.star v '' closedBox)ᶜ := by
  have hm : ∀ x ∈ (RibbonPicture.ofGraph H.1).points, x ∉ ⋃ v, F.star v '' closedBox →
      x ∈ ⋃ e, F.mid e '' closedBox := fun x hx hs => by_contra fun hn =>
    (hcov (mem_image_of_notMem hout hx hn)).elim hs hn
  have hband : ∀ {e q}, F.IsBandPoint e q → F.mid e q ∈ ⋃ v, F.star v '' closedBox := fun hq => by
    obtain ⟨v, z, hz, -, he⟩ := F.exists_of_isBandPoint hq
    exact mem_iUnion.2 ⟨v, z, RibbonTangle.modelBox_subset_closedBox hz, he.symm⟩
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (Set.ext fun c => ⟨?_, ?_⟩)
  · rintro ⟨hd, hs⟩
    refine ⟨?_, hs⟩
    obtain ⟨e, he⟩ := mem_iUnion.1 (hm _ (.inl ⟨d, hd, rfl⟩) hs)
    rcases hH.ribbon e d hd he with ⟨s, h⟩ | ⟨q, hq, hb⟩
    · exact F.mem_stateGraph_of_mem_leg h
    · exact absurd (hq ▸ hband hb) hs
  · rintro ⟨hd, hs⟩
    refine ⟨?_, hs⟩
    rw [ofGraph_stateGraph] at hd
    obtain ⟨i | x, hd⟩ := mem_iUnion.1 hd
    · exact hH.leg i hd
    · exfalso
      obtain ⟨y, hy, hp⟩ := exists_point_of_mem_picture_map hd
      have hlo : -1 + F.bandBottom ((F.ends x.1).get x.2) + F.bandHeight ≤ y := hy.1
      have hhi : y ≤ 1 / 2 := hy.2
      refine hs (mem_iUnion.2 ⟨x.1, _, (F.starLeg_spec col x ⟨?_, hhi⟩).1, hp.symm⟩)
      linarith [(F.band_bounds ((F.ends x.1).get x.2)).1, F.bandHeight_pos]
  · rintro ⟨hc, p, hs⟩
    refine ⟨?_, p, hs⟩
    obtain ⟨e, he⟩ := mem_iUnion.1 (hm _ (.inr (mem_iUnion₂.2 ⟨c, hc, p, rfl⟩)) hs)
    rcases hH.coupon e c hc ⟨p, he⟩ with rfl | hall
    · rw [ofGraph_stateGraph]
      exact ⟨.inl e, rfl⟩
    · obtain ⟨q, hq, hb⟩ := hall p
      exact absurd (hq ▸ hband hb) hs
  · rintro ⟨hc, p, hs⟩
    refine ⟨?_, p, hs⟩
    rw [ofGraph_stateGraph] at hc
    obtain ⟨e | x, rfl⟩ := hc
    · exact hH.turn e
    · refine absurd (mem_iUnion.2 ⟨Sum.elim (fun y => y.1) id x, ?_⟩) hs
      exact F.square_mem_star x p.2

end HasMiddles

end GraphModel.SpanningFrame

end Canon.Skein

end
