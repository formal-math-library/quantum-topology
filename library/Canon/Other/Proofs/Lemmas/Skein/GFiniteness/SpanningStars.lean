import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Components
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Layered
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningStarPictures
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningStates
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.BottomAgreement
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Glue

/-!
# The stage at the vertices

In the cube at a vertex a graph with the middles of a state is collared and shows near the bottom
face the legs of the state. So it has the class of a graph that shows there a drawing, and by one
relation that of the graph that shows there the state with the value of the drawing as the coupon
at the vertex. Vertex by vertex this leads to a state.

## Main statements

* `Canon.Skein.GraphModel.SpanningFrame.IsMidHybrid.classIn_mem_span_states`
-/

noncomputable section

open Set Function TensorProduct
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace Canon.Skein

open RibbonTangle (Space IsCollared Tangle IsBoxed bottomStrip)
open RibbonSkeinModule (classIn classIn_eq_of_eval_eq classIn_eq_of_hasPieces)

universe u v w

namespace RibbonPicture

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M]

/-- A picture has one part in two regions when its points in the larger lie in the smaller. -/
lemma restrict_eq_restrict_of_subset (P : RibbonPicture κ Coupon I M) {U V : Set M} (hVU : V ⊆ U)
    (h : P.points ∩ U ⊆ V) : P.restrict U = P.restrict V :=
  Prod.ext
    (Set.ext fun d => ⟨fun hd => ⟨hd.1, h ⟨.inl ⟨d, hd.1, rfl⟩, hd.2⟩⟩,
      fun hd => ⟨hd.1, hVU hd.2⟩⟩)
    (Set.ext fun c => ⟨fun ⟨hc, p, hp⟩ =>
      ⟨hc, p, h ⟨.inr (mem_iUnion₂.2 ⟨c, hc, p, rfl⟩), hp⟩⟩,
      fun ⟨hc, p, hp⟩ => ⟨hc, p, hVU hp⟩⟩)

/-- Changing a picture in a region changes nothing away from it. -/
lemma restrict_replace_of_disjoint (P Q : RibbonPicture κ Coupon I M) {U V : Set M}
    (hQ : Q.points ⊆ U) (hV : Disjoint V U) :
    ((P.restrict Uᶜ).union Q).restrict V = P.restrict V := by
  refine Prod.ext (Set.ext fun d => ⟨?_, fun hd => ⟨.inl ⟨hd.1, hV.notMem_of_mem_left hd.2⟩,
    hd.2⟩⟩) (Set.ext fun c => ⟨?_, fun ⟨hc, p, hp⟩ =>
      ⟨.inl ⟨hc, p, hV.notMem_of_mem_left hp⟩, p, hp⟩⟩)
  · rintro ⟨hd | hd, hd'⟩
    · exact ⟨hd.1, hd'⟩
    · exact absurd (hQ (.inl ⟨d, hd, rfl⟩)) (hV.notMem_of_mem_left hd')
  · rintro ⟨hc | hc, p, hp⟩
    · exact ⟨hc.1, p, hp⟩
    · exact absurd (hQ (.inr (mem_iUnion₂.2 ⟨c, hc, p, rfl⟩))) (hV.notMem_of_mem_left hp)

/-- A picture changed in a region shows there the new part. -/
lemma restrict_replace_self (P Q : RibbonPicture κ Coupon I M) {U : Set M}
    (hQ : Q.points ⊆ U) (hP : Disjoint (P.restrict Uᶜ).points U) :
    ((P.restrict Uᶜ).union Q).restrict U = Q := by
  refine Prod.ext (Set.ext fun d => ⟨?_, fun hd => ⟨.inr hd, hQ (.inl ⟨d, hd, rfl⟩)⟩⟩)
    (Set.ext fun c => ⟨?_, fun hc => ⟨.inr hc, ⟨0, left_mem_Icc.2 zero_le_one⟩,
      hQ (.inr (mem_iUnion₂.2 ⟨c, hc, _, rfl⟩))⟩⟩)
  · rintro ⟨hd | hd, hd'⟩
    · exact absurd hd' hd.2
    · exact hd
  · rintro ⟨hc | hc, p, hp⟩
    · exact absurd hp (hP.notMem_of_mem_left (.inr (mem_iUnion₂.2 ⟨c, hc, p, rfl⟩)))
    · exact hc

/-- Pictures that agree in every region of a family agree in their union. -/
lemma restrict_iUnion₂_congr {α : Type*} {S : Set α} (P Q : RibbonPicture κ Coupon I M)
    (U : α → Set M) (h : ∀ a ∈ S, P.restrict (U a) = Q.restrict (U a)) :
    P.restrict (⋃ a ∈ S, U a) = Q.restrict (⋃ a ∈ S, U a) := by
  have key : ∀ {A B : RibbonPicture κ Coupon I M}, (∀ a ∈ S, A.restrict (U a) = B.restrict (U a)) →
      (A.restrict (⋃ a ∈ S, U a)).1 ⊆ (B.restrict (⋃ a ∈ S, U a)).1 ∧
        (A.restrict (⋃ a ∈ S, U a)).2 ⊆ (B.restrict (⋃ a ∈ S, U a)).2 := fun h => by
    refine ⟨?_, ?_⟩
    · rintro d ⟨hd, hd'⟩
      obtain ⟨a, ha, hda⟩ := mem_iUnion₂.1 hd'
      exact ⟨((Set.ext_iff.1 (congrArg Prod.fst (h a ha)) d).1 ⟨hd, hda⟩).1, hd'⟩
    · rintro c ⟨hc, p, hp⟩
      obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 hp
      exact ⟨((Set.ext_iff.1 (congrArg Prod.snd (h a ha)) c).1 ⟨hc, p, hpa⟩).1, p, hp⟩
  exact Prod.ext ((key h).1.antisymm (key fun a ha => (h a ha).symm).1)
    ((key h).2.antisymm (key fun a ha => (h a ha).symm).2)

end RibbonPicture

/-- In a picture of step strands every ribbon changes its height. -/
lemma coord_direction_ne_zero_of_mem_stepPicture {κ : Type u}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι ι' : Type*}
    {S : ι → StepStrand κ} {Q : ι' → FlatSquare κ Coupon} {d : RibbonPoint κ (𝓡 3) Space}
    (hd : d ∈ (stepPicture S Q).ribbons) : coord 1 d.direction ≠ 0 := by
  obtain ⟨i, t, -, r, hr, rfl⟩ := (mem_ribbons_stepPicture S Q).1 hd
  have hr' := (S i).rate_pos
  show (r • (S i).rate • (S i).slope ((S i).height t)) 1 ≠ 0
  cases hu : (S i).up <;> rw [hu] at hr' <;> simp at hr' <;>
    simp [StepStrand.slope, hr.ne', hr'.ne, hr'.ne']

namespace GraphModel.SpanningFrame

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {Γ : GraphModel o}
  (F : Γ.SpanningFrame)
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V] [Preadditive V] {R : Type w} [CommRing R] [Linear R V]
  (C : SkeinColours V R)

/-- A point of the middle part of a cube across an edge, or near one of its exits, is in the
closed cube. -/
lemma mem_closedBox_of_isMidPoint {e : Γ.Edge} {q : Space} (hq : F.IsMidPoint e q)
    (h1 : q 1 ≤ 1) : q ∈ closedBox := by
  obtain ⟨h2, hq⟩ := hq
  intro j
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · rcases hq with ⟨h0, -⟩ | ⟨s, h0, -⟩
    · exact h0.trans (by norm_num)
    · have := F.top_mem (e, s)
      exact abs_le.2 ⟨by linarith [abs_le.1 h0, abs_le.1 (le_refl |F.top (e, s)|), F.size_pos],
        by linarith [abs_le.1 h0, abs_le.1 (le_refl |F.top (e, s)|), F.size_pos]⟩
  · refine abs_le.2 ⟨?_, h1⟩
    rcases hq with ⟨-, h1'⟩ | ⟨s, -, h1'⟩ <;> linarith [h1'.1, F.size_le]
  · rw [h2, abs_zero]
    exact zero_le_one

/-- A hybrid of all middles has the middles of the states of its colours. -/
theorem IsMidHybrid.exists_hasMiddles {T H : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
    {N : ℕ} (h : F.IsMidHybrid C T Finset.univ N H) :
    ∃ a : Γ.Edge → C.Colour, (∀ e, a e ∈ C.colours N) ∧
      ∀ L : F.StateLabels (fun e => C.obj (a e)) (CouponColour V),
        (∀ e, L.turn e = C.bendUp (a e)) → F.HasMiddles L H := by
  choose a ha l r pl pr hl hr hl' hr' f g heq using fun e =>
    h.restrict_mid e (Finset.mem_univ e)
  refine ⟨a, ha, ?_⟩
  set col : Γ.Edge → V := fun e => C.obj (a e)
  intro L hL
  set sh := fun e => F.midShape e (pl e) (pr e) (hl e) (hr e) (hl' e) (hr' e)
  have hstrand : ∀ e k, (sh e).strand F.unit_pos (C.obj (a e), true) (C.obj (a e), false)
      (.inl k) = F.stateStrand col (.inl (e, !k)) := fun e k => by cases k <;> rfl
  have hturn : ∀ e, F.turnCoupon L e = (fun p : Icc (0 : ℝ × ℝ) 1 => F.mid e
      (((sh e).square (C.bendUp (a e)) (f e)
      (g e) none).map p), ((sh e).square (C.bendUp (a e)) (f e) (g e) none).label) := fun e => by
    simp only [turnCoupon, stateSquare, BranchShape.square]
    rw [hL e]
  refine ⟨fun x d hd => ?_, fun e => ?_, fun e d hd hm => ?_, fun e c hc hm => ?_⟩
  · obtain ⟨e, s⟩ := x
    obtain ⟨d₀, ⟨t, ht, r', hr₀, rfl⟩, rfl⟩ := hd
    refine ((Set.ext_iff.1 (congrArg Prod.fst (heq e)) _).2 ⟨_, ⟨?_, ?_⟩, rfl⟩).1
    · refine mem_iUnion.2 ⟨.inl (!s), ?_⟩
      rw [hstrand, Bool.not_not]
      exact ⟨t, ht, r', hr₀, rfl⟩
    · obtain ⟨hmid, -⟩ := F.midLeg_spec col (e, s)
        ((F.stateStrand col (.inl (e, s))).bijOn_height.mapsTo ht)
      refine F.mem_closedBox_of_isMidPoint hmid ?_
      have := ((F.stateStrand col (.inl (e, s))).bijOn_height.mapsTo ht).2
      have hb := F.band_bounds (e, s)
      show (F.stateStrand col (.inl (e, s))).height t ≤ 1
      change _ ≤ 1 - F.band + F.bandBottom (e, s) at this
      linarith [F.bandHeight_pos, F.layer_pos]
  · rw [hturn]
    refine ((Set.ext_iff.1 (congrArg Prod.snd (heq e)) _).2
      ⟨_, ⟨⟨none, rfl⟩, ⟨0, left_mem_Icc.2 zero_le_one⟩, ?_⟩, rfl⟩).1
    refine F.mem_closedBox_of_isMidPoint (F.turn_isMidPoint L e (left_mem_Icc.2 zero_le_one)) ?_
    obtain ⟨-, -, -, h1⟩ := F.square_spec L (.inl e) (left_mem_Icc.2 (zero_le_one' (ℝ × ℝ)))
    show (F.stateSquare L (.inl e)).map 0 1 ≤ 1
    linarith
  · obtain ⟨d₀, ⟨hd₀, hbox⟩, rfl⟩ :=
      (Set.ext_iff.1 (congrArg Prod.fst (heq e)) d).1 ⟨hd, hm⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hd₀
    rcases i with k | i
    · refine .inl ⟨!k, d₀, ?_, rfl⟩
      rw [← hstrand]
      exact hi
    refine .inr ⟨d₀.framed.proj, rfl, ?_⟩
    obtain ⟨t, ht, r', -, rfl⟩ := hi
    have hy := ((sh e).strand F.unit_pos (C.obj (a e), true) (C.obj (a e), false)
      (.inr i)).bijOn_height.mapsTo ht
    have hy1 : ((sh e).strand F.unit_pos (C.obj (a e), true) (C.obj (a e), false)
      (.inr i)).height t ≤ 1 := (abs_le.1 (hbox 1)).2
    have hw : F.bandWidth < F.size := by
      unfold bandWidth
      linarith [F.size_pos]
    rcases i with i | i
    · refine ⟨rfl, true, abs_le.2 ⟨?_, ?_⟩, ?_, hy1⟩
      rotate_left 2
      · have := hy.1
        change 1 - F.band + F.bandBottom (e, true) + F.bandHeight ≤ _ at this
        show _ ≤ ((sh e).strand F.unit_pos
            (C.obj (a e), true) (C.obj (a e), false) (.inr (.inl i))).height t
        linarith [F.bandHeight_pos]
      all_goals
        have hp := portPlace_mem (c := F.top (e, true)) (d := F.bandWidth)
          (half_pos F.size_pos) i.2
        have hq := abs_lt.1 (hl' e i)
        obtain ⟨h₁, h₂⟩ := ramp_mem (L := F.top (e, true) - F.size)
          (R := F.top (e, true) + F.size) (u := portPlace (F.top (e, true)) F.bandWidth _ i)
          ⟨by linarith [hp.1], by linarith [hp.2]⟩ (v := pl e i)
          ⟨by linarith [hq.1], by linarith [hq.2]⟩
          (1 - F.band + F.bandBottom (e, true) + F.bandHeight) (1 - F.layer / 4)
          (((sh e).strand F.unit_pos (C.obj (a e), true) (C.obj (a e), false)
            (.inr (.inl i))).height t)
      · show _ ≤ (((sh e).strand F.unit_pos
            (C.obj (a e), true) (C.obj (a e), false) (.inr (.inl i))).x _) - _
        exact le_sub_iff_add_le.2 (le_trans (le_of_eq (by ring)) h₁.le)
      · show (((sh e).strand F.unit_pos
            (C.obj (a e), true) (C.obj (a e), false) (.inr (.inl i))).x _) - _ ≤ _
        exact sub_le_iff_le_add.2 (h₂.le.trans (le_of_eq (by ring)))
    · refine ⟨rfl, false, abs_le.2 ⟨?_, ?_⟩, ?_, hy1⟩
      rotate_left 2
      · have := hy.1
        change 1 - F.band + F.bandBottom (e, false) + F.bandHeight ≤ _ at this
        show _ ≤ ((sh e).strand F.unit_pos
            (C.obj (a e), true) (C.obj (a e), false) (.inr (.inr i))).height t
        linarith [F.bandHeight_pos]
      all_goals
        have hp := portPlace_mem (c := F.top (e, false)) (d := F.bandWidth)
          (half_pos F.size_pos) i.2
        have hq := abs_lt.1 (hr' e i)
        obtain ⟨h₁, h₂⟩ := ramp_mem (L := F.top (e, false) - F.size)
          (R := F.top (e, false) + F.size) (u := portPlace (F.top (e, false)) F.bandWidth _ i)
          ⟨by linarith [hp.1], by linarith [hp.2]⟩ (v := pr e i)
          ⟨by linarith [hq.1], by linarith [hq.2]⟩
          (1 - F.band + F.bandBottom (e, false) + F.bandHeight) (1 - F.layer / 4)
          (((sh e).strand F.unit_pos (C.obj (a e), true) (C.obj (a e), false)
            (.inr (.inr i))).height t)
      · show _ ≤ (((sh e).strand F.unit_pos
            (C.obj (a e), true) (C.obj (a e), false) (.inr (.inr i))).x _) - _
        exact le_sub_iff_add_le.2 (le_trans (le_of_eq (by ring)) h₁.le)
      · show (((sh e).strand F.unit_pos
            (C.obj (a e), true) (C.obj (a e), false) (.inr (.inr i))).x _) - _ ≤ _
        exact sub_le_iff_le_add.2 (h₂.le.trans (le_of_eq (by ring)))
  · obtain ⟨c₀, ⟨⟨j, rfl⟩, -⟩, rfl⟩ := (Set.ext_iff.1 (congrArg Prod.snd (heq e)) c).1 ⟨hc, hm⟩
    rcases j with _ | k
    · exact .inl (hturn e).symm
    refine .inr fun p => ⟨((sh e).square (C.bendUp (a e)) (f e) (g e) (some k)).map p, rfl, ?_⟩
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, h2⟩ :=
      ((sh e).square (C.bendUp (a e)) (f e) (g e) (some k)).map_mem p
    have hb := F.band_bounds (e, !k)
    cases k <;>
      simp [sh, BranchShape.square, midShape, centredSquare, bandWidth] at a0 a1 b0 b1 h2 ⊢
    · exact ⟨h2, true, abs_le.2 ⟨by linarith [F.size_pos], by linarith [F.size_pos]⟩,
        by linarith, by linarith [F.layer_pos, (F.band_bounds (e, true)).2,
          (F.band_bounds (e, false)).2]⟩
    · exact ⟨h2, false, abs_le.2 ⟨by linarith [F.size_pos], by linarith [F.size_pos]⟩,
        by linarith, by linarith [F.layer_pos, (F.band_bounds (e, true)).2,
          (F.band_bounds (e, false)).2]⟩

/-! ### A state in the cube of a vertex -/

variable (a : Γ.Edge → C.Colour)

/-- The picture in the cube of a vertex of a state with identities on the ends. -/
private def starView (v : Γ.Vertex)
    (g : CouponColour V (F.line (fun e => C.obj (a e)) v) []) :
    SpacePicture V (CouponColour V) :=
  (stepPicture (((F.legShape v).reindex (List.length_map _)).strand
      (s := F.line (fun e => C.obj (a e)) v) F.unit_pos)
    (((F.legShape v).reindex (List.length_map _)).square
      (fun i => squareLabel ((F.line (fun e => C.obj (a e)) v).get i) (𝟙 _)) g)).restrict closedBox

/-- The colours of a state with identities on the ends. -/
private abbrev idLabels (f : ∀ v, C.lineObject (F.colourLine C a v) ⟶ 𝟙_ V) :
    F.StateLabels (fun e => C.obj (a e)) (CouponColour V) :=
  F.colourLabels C a (fun _ => 𝟙 _) f

/-- The graph of a state with identities on the ends. -/
private abbrev idState (f : ∀ v, C.lineObject (F.colourLine C a v) ⟶ 𝟙_ V) :
    ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M :=
  F.stateGraph (F.idLabels C a f)

/-- A state shows in the cube of a vertex its coupon there over identities. -/
private lemma restrict_idState_star (f : ∀ v, C.lineObject (F.colourLine C a v) ⟶ 𝟙_ V)
    (v : Γ.Vertex) : (RibbonPicture.ofGraph (F.idState C a f).1).restrict (F.star v '' closedBox) =
      (F.starView C a v ((F.idLabels C a f).atVertex v)).map (F.star v) := by
  have hlab : (fun i : Fin (F.line (fun e => C.obj (a e)) v).length =>
      (F.stateSquare (F.idLabels C a f) (.inr (.inl ⟨v, i.cast (List.length_map _)⟩))).label) =
      fun i => squareLabel ((F.line (fun e => C.obj (a e)) v).get i) (𝟙 _) := by
    funext i
    have key : ∀ t, t = F.tip (fun e => C.obj (a e))
        ((F.ends v).get (i.cast (List.length_map _))) →
        (F.stateSquare (F.idLabels C a f) (.inr (.inl ⟨v, i.cast (List.length_map _)⟩))).label =
          squareLabel t (𝟙 _) := by
      rintro t rfl
      rfl
    exact key _ (by simp)
  rw [F.restrict_stateGraph_star (F.idLabels C a f) v, hlab]
  rfl

/-- The picture in the cube of a vertex lies in the closed cube. -/
private lemma points_starView_subset (v : Γ.Vertex)
    (g : CouponColour V (F.line (fun e => C.obj (a e)) v) []) :
    (F.starView C a v g).points ⊆ closedBox := by
  set L := (F.legShape v).reindex (List.length_map (as := F.ends v) (F.tip fun e => C.obj (a e)))
  rintro z (⟨d, hd, rfl⟩ | hz)
  · exact hd.2
  simp only [mem_iUnion] at hz
  obtain ⟨_, ⟨⟨j, rfl⟩, -⟩, p, rfl⟩ := hz
  set Qj := L.square (s := F.line (fun e => C.obj (a e)) v)
    (fun i => squareLabel ((F.line (fun e => C.obj (a e)) v).get i) (𝟙 _)) g j with hQj
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, h2⟩ := Qj.map_mem p
  rcases j with i | _
  · have := L.mem i
    have := L.bottom_mem i
    have := L.height_pos i
    simp [hQj, LegShape.square, centredSquare] at a0 a1 b0 b1 h2 ⊢
    intro k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp [hQj, LegShape.square, centredSquare] at a0 a1 b0 b1 h2 ⊢
    intro k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The picture in the cube of a vertex draws the coupon over identities. -/
private lemma isDrawing_starView (v : Γ.Vertex)
    (g : CouponColour V (F.line (fun e => C.obj (a e)) v) []) :
    IsDrawing (F.starView C a v g) (identityStar _ g) := by
  have h := isDrawing_identityStar (F.line (fun e => C.obj (a e)) v)
    ((F.legShape v).reindex (List.length_map _)) F.unit_pos g
  rw [RibbonPicture.restrict_eq_restrict_of_subset _ (U := {z : Space | z 1 ∈ Icc (-1 : ℝ) 1})
    (V := closedBox) (fun z hz => abs_le.1 (hz 1))] at h
  · exact h
  rintro z ⟨hz, hz1⟩
  set L := (F.legShape v).reindex (List.length_map (as := F.ends v) (F.tip fun e => C.obj (a e)))
  rcases (mem_points_stepPicture _ _).1 hz with ⟨i, y, hy, rfl⟩ | ⟨j, p, rfl⟩
  · intro k
    fin_cases k
    · rcases i with i | i
      · have := L.mem i
        have := L.halfWidth_pos i
        exact abs_le.2 ⟨show -1 ≤ L.place i by linarith, show L.place i ≤ 1 by linarith⟩
      · have := L.mem i
        have := L.halfWidth_pos i
        have hp := portPlace_mem (c := 0) (d := 1 / 2) one_half_pos i.2
        obtain ⟨h₁, h₂⟩ := ramp_mem (L := -1) (R := 1) (u := L.place i)
          ⟨by linarith, by linarith⟩ (v := portPlace 0 (1 / 2) _ i)
          ⟨by linarith [hp.1], by linarith [hp.2]⟩ (1 / 4) (1 / 2) y
        exact abs_le.2 ⟨h₁.le, h₂.le⟩
    · exact abs_le.2 hz1
    · rcases i with i | i <;> exact (show |(0 : ℝ)| ≤ 1 by simp)
  · refine F.points_starView_subset C a v g (.inr (mem_iUnion₂.2 ⟨_, ⟨⟨j, rfl⟩, p, ?_⟩, p, rfl⟩))
    set Qj := L.square (s := F.line (fun e => C.obj (a e)) v)
      (fun i => squareLabel ((F.line (fun e => C.obj (a e)) v).get i) (𝟙 _)) g j with hQj
    obtain ⟨⟨a0, a1⟩, -, h2⟩ := Qj.map_mem p
    intro k
    fin_cases k
    · rcases j with i | _ <;> simp [hQj, LegShape.square, centredSquare] at a0 a1 ⊢
      · have := L.mem i
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact abs_le.2 hz1
    · rcases j with i | _ <;> simp [hQj, LegShape.square, centredSquare] at h2 ⊢ <;>
        exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A graph that consists of a part off the cube of a vertex and that of a state in it agrees
there with the picture of the state. -/
private lemma graphAgreesWith_idState {v : Γ.Vertex}
    {K : RibbonPicture V (CouponColour V) (𝓡 3) M}
    (hK : Disjoint K.points (F.star v '' closedBox))
    {f : ∀ v, C.lineObject (F.colourLine C a v) ⟶ 𝟙_ V}
    {Y : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
    (hY : RibbonPicture.ofGraph Y.1 =
      K.union ((RibbonPicture.ofGraph (F.idState C a f).1).restrict (F.star v '' closedBox))) :
    GraphAgreesWith (F.star v) K (F.starView C a v ((F.idLabels C a f).atVertex v)) Y :=
  ⟨hK, hY.trans (congrArg K.union (F.restrict_idState_star C a f v)),
    fun _ hd _ => coord_direction_ne_zero_of_mem_stepPicture hd.1⟩

/-- States that differ in the coupons at the vertices are alike at the bottom of the cubes. -/
private lemma restrict_bottom_idState (f f' : ∀ v, C.lineObject (F.colourLine C a v) ⟶ 𝟙_ V)
    (v : Γ.Vertex) {δ : ℝ} (hδ : δ < F.bandHeight) :
    (RibbonPicture.ofGraph (F.idState C a f).1).restrict (F.star v '' bottomSlab δ) =
      (RibbonPicture.ofGraph (F.idState C a f').1).restrict (F.star v '' bottomSlab δ) := by
  have := F.restrict_stateGraph_compl_eq (F.idLabels C a f) (L' := F.idLabels C a f')
    (U := (F.star v '' bottomSlab δ)ᶜ) fun c => ?_
  · simpa only [compl_compl] using this
  rcases c with e | x | w
  · exact .inl rfl
  · exact .inl rfl
  refine .inr fun p ⟨z, hz, he⟩ => ?_
  obtain ⟨-, -, hlo, -⟩ := F.square_spec (F.idLabels C a f) (.inr (.inr w)) p.2
  by_cases hw : w = v
  · subst hw
    have h1 : z 1 = _ :=
      congrArg (fun q : Space => q 1) ((F.isPositiveEmbedding_star w).1.injective he)
    linarith [hz.2, F.bandHeight_lt_one]
  · exact F.star_ne_star hw _ _ he.symm

variable [T2Space M] {K : Type*} [Field K] [Algebra R K]

/-- A graph collared in the cube of a vertex that shows there at the bottom the legs of a state
has the class of any graph that agrees with it off the cube and shows in it the state with one
coupon at the vertex, and there is such a graph. -/
private lemma exists_star_step {v : Γ.Vertex}
    {X : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M} (hX : X.1.image ⊆ Γ.regionOpens)
    {δ : ℝ} (hδ : δ < F.bandHeight) (hc : IsCollared (F.star v) X δ)
    {f₀ : ∀ v, C.lineObject (F.colourLine C a v) ⟶ 𝟙_ V}
    (hb : (RibbonPicture.ofGraph X.1).restrict (F.star v '' bottomSlab δ) =
      (RibbonPicture.ofGraph (F.idState C a f₀).1).restrict (F.star v '' bottomSlab δ)) :
    Disjoint ((RibbonPicture.ofGraph X.1).restrict (F.star v '' closedBox)ᶜ).points
        (F.star v '' closedBox) ∧
      ∃ g : C.lineObject (F.colourLine C a v) ⟶ 𝟙_ V,
        ∀ f : ∀ v, C.lineObject (F.colourLine C a v) ⟶ 𝟙_ V, f v = g →
          ∃ (Y : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M)
            (hY : Y.1.image ⊆ Γ.regionOpens),
            RibbonPicture.ofGraph Y.1 =
              ((RibbonPicture.ofGraph X.1).restrict (F.star v '' closedBox)ᶜ).union
                ((RibbonPicture.ofGraph (F.idState C a f).1).restrict (F.star v '' closedBox)) ∧
            classIn o R K Γ.regionOpens X hX = classIn o R K Γ.regionOpens Y hY := by
  have hφ := F.isPositiveEmbedding_star v
  have himm : ∀ p, Injective (mfderiv (𝓡 3) (𝓡 3) (F.star v) p) :=
    fun p => (hφ.bijective_mfderiv p).1
  obtain ⟨G, δ', s, d, T', hT', ε, hε, hG, hd, -, htr, hdis, hpic, hcls, hbot, -⟩ :=
    hc.exists_drawing_of_subset (R := R) (K := K) hφ (F.star_mem_region v) hX
  set ε' := min ε δ
  have hε' : 0 < ε' := lt_min hε hc.pos
  have hsub : bottomSlab ε' ⊆ bottomSlab ε := fun z hz =>
    ⟨hz.1, hz.2.trans (by linarith [min_le_left ε δ])⟩
  have hsub' : bottomSlab ε' ⊆ bottomSlab δ := fun z hz =>
    ⟨hz.1, hz.2.trans (by linarith [min_le_right ε δ])⟩
  have hclosed : bottomSlab ε' ⊆ closedBox := fun z hz => hz.1
  set g₀ := (F.idLabels C a f₀).atVertex v
  have hmap : ((RibbonPicture.ofGraph G).restrict (bottomSlab ε')).map (F.star v) =
      (((F.starView C a v g₀).restrict (bottomSlab ε')).map (F.star v) :
        RibbonPicture V (CouponColour V) (𝓡 3) M) := by
    have key : ∀ (P : SpacePicture V (CouponColour V)) {U : Set Space} (_ : bottomSlab ε' ⊆ U),
        ((P.restrict (bottomSlab ε')).map (F.star v) : RibbonPicture V (CouponColour V) (𝓡 3) M) =
          ((P.restrict U).map (F.star v) :
            RibbonPicture V (CouponColour V) (𝓡 3) M).restrict (F.star v '' bottomSlab ε') := by
      intro P U hU
      rw [RibbonPicture.restrict_map, hφ.1.injective.preimage_image,
        RibbonPicture.restrict_restrict _ hU]
    rw [key _ hsub, ← hbot, RibbonPicture.restrict_restrict _ (image_mono hsub)]
    rw [← RibbonPicture.restrict_restrict (RibbonPicture.ofGraph X.1) (image_mono hsub'),
      hb, RibbonPicture.restrict_restrict _ (image_mono hsub'),
      ← RibbonPicture.restrict_restrict _ (image_mono hclosed), F.restrict_idState_star C a f₀ v,
      RibbonPicture.restrict_map, hφ.1.injective.preimage_image]
  have hslab : (RibbonPicture.ofGraph G).restrict (bottomSlab ε') =
      (F.starView C a v g₀).restrict (bottomSlab ε') := by
    have := congrArg (RibbonPicture.preimage (I := 𝓡 3) (F.star v)) hmap
    rwa [RibbonPicture.preimage_map hφ.1.injective himm,
      RibbonPicture.preimage_map hφ.1.injective himm] at this
  have hGbox : (RibbonPicture.ofGraph G).points ⊆ closedBox := by
    rintro z (⟨_, ⟨e, t, ht, r, -, rfl⟩, rfl⟩ | hz)
    · intro j
      obtain ⟨h0, h1, h1', h2⟩ := hG.curve_mem e ht
      fin_cases j
      exacts [h0.le, abs_le.2 ⟨h1, h1'⟩, h2.le]
    · simp only [mem_iUnion] at hz
      obtain ⟨_, ⟨c, rfl⟩, p, rfl⟩ := hz
      exact RibbonTangle.modelBox_subset_closedBox (hG.coupon_mem c p p.2).1
  have hstrip : ∀ P : SpacePicture V (CouponColour V), P.points ⊆ closedBox →
      P.restrict (bottomStrip ε') =
        (P.restrict (bottomSlab ε')).restrict (bottomStrip ε' ∩ closedBox) := by
    intro P hP
    rw [RibbonPicture.restrict_restrict P
      (U := bottomSlab ε') (fun z hz => ⟨hz.2, (show z 1 < -1 + ε' from hz.1).le⟩)]
    exact P.restrict_eq_restrict_of_subset inter_subset_left fun z hz => ⟨hz.2, hP hz.1⟩
  obtain rfl : s = F.line (fun e => C.obj (a e)) v :=
    RibbonTangle.bottom_eq_of_restrict_eq hε' (by
      rw [hstrip _ hGbox, hstrip _ (F.points_starView_subset C a v g₀), hslab]) hd
      (F.isDrawing_starView C a v g₀)
  refine ⟨hdis, eqToHom (congrArg (endsObject id) (F.line_eq_map C a v)).symm ≫
    d.eval id (fun _ _ g => g), fun f hf => ?_⟩
  obtain ⟨Y, -, hYpic⟩ := RibbonTangle.exists_glue hφ hc
    (F.isCollared_stateGraph (L := F.idLabels C a f) v hc.pos hδ) hc.pos (by
      rw [hb]
      exact F.restrict_bottom_idState C a f₀ f v hδ)
  have hYU : Y.1.image ⊆ Γ.regionOpens := by
    rw [← RibbonPicture.points_ofGraph, hYpic, RibbonPicture.points_union]
    refine union_subset ?_ ?_
    · refine (RibbonPicture.points_restrict_subset _ _).trans ?_
      rw [RibbonPicture.points_ofGraph]
      exact hX
    · refine (RibbonPicture.points_restrict_subset _ _).trans ?_
      rw [RibbonPicture.points_ofGraph]
      exact F.image_stateGraph_subset _
  have hg : (F.idLabels C a f).atVertex v = d.eval id (fun _ _ g => g) := by
    simp only [idLabels, colourLabels, hf]
    exact (eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)
  refine ⟨Y, hYU, hYpic, hcls.trans ?_⟩
  exact classIn_eq_of_eval_eq hφ (F.star_mem_region v) hT' hYU hd ⟨hdis, hpic, htr⟩
    (F.isDrawing_starView C a v _) (F.graphAgreesWith_idState C a hdis hYpic)
    (hg.symm.trans (eval_identityStar _ _).symm)

/-- A graph with the picture of a state has its class. -/
private lemma classIn_eq_idState (v : Γ.Vertex)
    {X : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M} (hX : X.1.image ⊆ Γ.regionOpens)
    (f : ∀ v, C.lineObject (F.colourLine C a v) ⟶ 𝟙_ V)
    (hpic : RibbonPicture.ofGraph X.1 = RibbonPicture.ofGraph (F.idState C a f).1) :
    classIn o R K Γ.regionOpens X hX =
      classIn o R K Γ.regionOpens (F.idState C a f) (F.image_stateGraph_subset _) := by
  have hφ := F.isPositiveEmbedding_star v
  have hlt : F.bandHeight / 2 < F.bandHeight := half_lt_self F.bandHeight_pos
  have hc : IsCollared (F.star v) X (F.bandHeight / 2) :=
    (F.isCollared_stateGraph (L := F.idLabels C a f) v (half_pos F.bandHeight_pos) hlt
      ).of_restrict_eq (by rw [hpic])
  obtain ⟨hdis, -⟩ := F.exists_star_step C a (K := K) hX hlt hc (f₀ := f) (by rw [hpic])
  have hsplit : RibbonPicture.ofGraph (F.idState C a f).1 =
      ((RibbonPicture.ofGraph X.1).restrict (F.star v '' closedBox)ᶜ).union
        ((RibbonPicture.ofGraph (F.idState C a f).1).restrict (F.star v '' closedBox)) := by
    rw [hpic, RibbonPicture.union_restrict_compl]
  exact classIn_eq_of_eval_eq hφ (F.star_mem_region v) hX _ (F.isDrawing_starView C a v _)
    (F.graphAgreesWith_idState C a hdis (hpic.trans hsplit)) (F.isDrawing_starView C a v _)
    (F.graphAgreesWith_idState C a hdis hsplit) rfl

/-- The stage at the vertices: a hybrid of all middles is a combination of states of its colours,
if the graph that it replaces is collared in the cubes of the vertices, there in the cubes across
the edges near the bottom faces, and covered by the cubes. -/
theorem IsMidHybrid.classIn_mem_span_states
    {T H : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M} {N : ℕ}
    (h : F.IsMidHybrid C T Finset.univ N H)
    (hT : ∀ v, ∃ δ, IsCollared (F.star v) T δ ∧ ∀ z ∈ bottomSlab δ,
      F.star v z ∈ T.1.image → F.star v z ∈ ⋃ e, F.mid e '' closedBox)
    (hcov : T.1.image ⊆ (⋃ v, F.star v '' closedBox) ∪ ⋃ e, F.mid e '' closedBox) :
    classIn o R K Γ.regionOpens H h.image_subset ∈ Submodule.span K
      {x | ∃ a : Γ.Edge → C.Colour, (∀ e, a e ∈ C.colours N) ∧ ∃ f,
        x = classIn o R K Γ.regionOpens (F.colourState C a (fun _ => 𝟙 _) f)
          (F.image_stateGraph_subset _)} := by
  classical
  obtain ⟨a, ha, hmid⟩ := h.exists_hasMiddles
  have hH : ∀ f, F.HasMiddles (F.idLabels C a f) H := fun f => hmid _ fun _ => rfl
  have hout : (RibbonPicture.ofGraph H.1).restrict (⋃ e, F.mid e '' closedBox)ᶜ =
      (RibbonPicture.ofGraph T.1).restrict (⋃ e, F.mid e '' closedBox)ᶜ := by
    simpa using h.restrict_compl
  set f₀ : ∀ v, C.lineObject (F.colourLine C a v) ⟶ 𝟙_ V := fun _ => 0
  have main : ∀ done : Finset Γ.Vertex, ∃ (f : ∀ v, C.lineObject (F.colourLine C a v) ⟶ 𝟙_ V)
      (X : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M)
      (hX : X.1.image ⊆ Γ.regionOpens),
      classIn o R K Γ.regionOpens H h.image_subset = classIn o R K Γ.regionOpens X hX ∧
      (RibbonPicture.ofGraph X.1).restrict (⋃ w ∈ done, F.star w '' closedBox)ᶜ =
        (RibbonPicture.ofGraph H.1).restrict (⋃ w ∈ done, F.star w '' closedBox)ᶜ ∧
      ∀ w ∈ done, (RibbonPicture.ofGraph X.1).restrict (F.star w '' closedBox) =
        (RibbonPicture.ofGraph (F.idState C a f).1).restrict (F.star w '' closedBox) := by
    intro done
    induction done using Finset.induction_on with
    | empty => exact ⟨f₀, H, h.image_subset, rfl, rfl, by simp⟩
    | insert v done hv ih =>
      obtain ⟨f, X, hX, hcls, hXout, hXin⟩ := ih
      set D := ⋃ w ∈ done, F.star w '' closedBox
      have hvD : F.star v '' closedBox ⊆ Dᶜ := by
        rintro _ ⟨z, -, rfl⟩ hm
        obtain ⟨w, hw, z', -, he⟩ := mem_iUnion₂.1 hm
        exact F.star_ne_star (fun e : v = w => hv (e ▸ hw)) _ _ he.symm
      have hXv : ∀ U ⊆ F.star v '' closedBox, (RibbonPicture.ofGraph X.1).restrict U =
          (RibbonPicture.ofGraph H.1).restrict U := fun U hU => by
        rw [← RibbonPicture.restrict_restrict _ (hU.trans hvD), hXout,
          RibbonPicture.restrict_restrict _ (hU.trans hvD)]
      obtain ⟨δ, hTc, hlow⟩ := hT v
      obtain ⟨δ', hδ', hle, hlt, hHc⟩ := (hH f₀).exists_isCollared hout hTc hlow
      have hXc : IsCollared (F.star v) X δ' := hHc.of_restrict_eq (hXv _ subset_rfl)
      have hXb := (hXv _ (image_mono fun z (hz : z ∈ bottomSlab δ') => hz.1)).trans
        ((hH f₀).restrict_bottom hout hlt fun z hz =>
          hlow z ⟨hz.1, hz.2.trans (by linarith)⟩)
      obtain ⟨hdis, g, hg⟩ := F.exists_star_step C a (K := K) hX hlt hXc hXb
      obtain ⟨Y, hY, hYpic, hYcls⟩ := hg (update f v g) (update_self v g f)
      have hQ : ((RibbonPicture.ofGraph (F.idState C a (update f v g)).1).restrict
          (F.star v '' closedBox)).points ⊆ F.star v '' closedBox := by
        rw [F.restrict_idState_star, RibbonPicture.points_map]
        exact image_mono (F.points_starView_subset C a v _)
      refine ⟨update f v g, Y, hY, hcls.trans hYcls, ?_, fun w hw => ?_⟩
      · have hsub : (⋃ w ∈ insert v done, F.star w '' closedBox)ᶜ ⊆ Dᶜ :=
          compl_subset_compl.2 (biUnion_subset_biUnion_left fun w => Finset.mem_insert_of_mem)
        rw [hYpic, RibbonPicture.restrict_replace_of_disjoint _ _ hQ
          (show Disjoint (⋃ w ∈ insert v done, F.star w '' closedBox)ᶜ (F.star v '' closedBox) from
            disjoint_left.2 fun x hx hx' =>
              hx (mem_iUnion₂.2 ⟨v, Finset.mem_insert_self v done, hx'⟩)),
          ← RibbonPicture.restrict_restrict _ hsub, hXout,
          RibbonPicture.restrict_restrict _ hsub]
      · rcases Finset.mem_insert.1 hw with rfl | hw
        · rw [hYpic, RibbonPicture.restrict_replace_self _ _ hQ hdis]
        · have hne : w ≠ v := fun e => hv (e ▸ hw)
          rw [hYpic, RibbonPicture.restrict_replace_of_disjoint _ _ hQ (disjoint_left.2 (by
            rintro _ ⟨z, -, rfl⟩ ⟨z', -, he⟩
            exact F.star_ne_star hne _ _ he.symm)), hXin w hw, F.restrict_idState_star,
            F.restrict_idState_star]
          simp [idLabels, colourLabels, update_of_ne hne]
  obtain ⟨f, X, hX, hcls, hXout, hXin⟩ := main Finset.univ
  refine Submodule.subset_span ⟨a, ha, f, hcls.trans ?_⟩
  rcases isEmpty_or_nonempty Γ.Vertex with hV | hV
  · have hR : (Γ.regionOpens : Set M) ⊆ ∅ := by
      rintro x (hx | hx)
      · exact isEmptyElim (mem_iUnion.1 hx).choose
      · exact isEmptyElim (Γ.endPoint ((mem_iUnion.1 hx).choose, true))
    exact classIn_eq_of_hasPieces ((ClosedEmbeddedRibbonGraph.hasPieces_of_image_eq_empty X
      (subset_empty_iff.1 (hX.trans hR))).trans
      (ClosedEmbeddedRibbonGraph.hasPieces_of_image_eq_empty _
        (subset_empty_iff.1 ((F.image_stateGraph_subset _).trans hR))).symm) _ _
  · obtain ⟨v₀⟩ := hV
    refine F.classIn_eq_idState C a v₀ hX f ?_
    simp only [Finset.mem_univ, iUnion_true] at hXout
    rw [← RibbonPicture.union_restrict_compl (RibbonPicture.ofGraph X.1)
      (⋃ w, F.star w '' closedBox), hXout, (hH f).restrict_compl hout hcov]
    refine Eq.trans (congrArg _ ?_) (RibbonPicture.union_restrict_compl
      (RibbonPicture.ofGraph (F.idState C a f).1) (⋃ w, F.star w '' closedBox))
    have := RibbonPicture.restrict_iUnion₂_congr (S := (univ : Set Γ.Vertex))
      (RibbonPicture.ofGraph X.1) (RibbonPicture.ofGraph (F.idState C a f).1)
      (fun w => F.star w '' closedBox) fun w _ => hXin w (Finset.mem_univ w)
    simpa using this

end GraphModel.SpanningFrame

end Canon.Skein

end
