import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningMaster
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutPicture

/-!
# What the cubes show of a state

In the closed cube of a vertex a state shows squares on legs under a coupon, in the closed cube
across an edge a turn under two squares. Outside any region that contains the squares in which two
states differ they look alike.

## Main statements

* `Canon.Skein.GraphModel.SpanningFrame.restrict_stateGraph_star`
* `Canon.Skein.GraphModel.SpanningFrame.restrict_stateGraph_mid`
* `Canon.Skein.GraphModel.SpanningFrame.restrict_stateGraph_compl_eq`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

universe u v

/-- The same places for equally many squares. -/
def LegShape.reindex {n m : ℕ} (L : LegShape n) (h : m = n) : LegShape m where
  place i := L.place (i.cast h)
  halfWidth i := L.halfWidth (i.cast h)
  bottom i := L.bottom (i.cast h)
  height i := L.height (i.cast h)
  level := L.level
  level_zero := L.level_zero
  level_le := h ▸ L.level_le
  mem_level i := L.mem_level (i.cast h)
  halfWidth_pos i := L.halfWidth_pos (i.cast h)
  height_pos i := L.height_pos (i.cast h)
  mem i := L.mem (i.cast h)
  sep i j hij := L.sep (i.cast h) (j.cast h) hij

namespace GraphModel.SpanningFrame

open RibbonTangle (Space)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {Γ : GraphModel o}
  (F : Γ.SpanningFrame) {κ : Type u} {col : Γ.Edge → κ}
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} (L : F.StateLabels col Coupon)

/-! ### Which pieces meet a cube -/

variable (col) in
/-- The place of an end among those at its vertex. -/
lemma exists_index (h : Γ.Edge × Bool) :
    ∃ i : Fin (F.ends (Γ.endPoint h)).length, (F.ends (Γ.endPoint h)).get i = h :=
  List.get_of_mem (((F.ends_spec (Γ.endPoint h)).2 h).2 rfl)

variable {L} in
/-- A square meets the closed cube of a vertex only if it is on an end there or is its coupon. -/
lemma square_meets_star {v : Γ.Vertex} {c : F.StateSquare} {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1)
    (h : F.squareChart c ((F.stateSquare L c).map p) ∈ F.star v '' closedBox) :
    (∃ i, c = .inr (.inl ⟨v, i⟩)) ∨ c = .inr (.inr v) := by
  obtain ⟨z, hz, he⟩ := h
  rcases c with e | x | w
  · obtain ⟨s, -, -, hq, -⟩ := F.eq_of_mid_eq_star (F.turn_isMidPoint L e hp) hz he.symm
    obtain ⟨-, -, -, h1⟩ := F.square_spec L (.inl e) hp
    linarith [hq.1, F.band_lt_size, F.size_le]
  · by_cases hv : x.1 = v
    · subst hv
      exact .inl ⟨x.2, rfl⟩
    · exact absurd he.symm (F.star_ne_star hv _ _)
  · by_cases hv : w = v
    · subst hv
      exact .inr rfl
    · exact absurd he.symm (F.star_ne_star hv _ _)

variable {L} in
/-- The squares at a vertex lie in its closed cube. -/
lemma square_mem_star (x : (Σ v, Fin (F.ends v).length) ⊕ Γ.Vertex) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    F.squareChart (.inr x) ((F.stateSquare L (.inr x)).map p) ∈
      F.star (Sum.elim (fun y => y.1) id x) '' closedBox := by
  refine ⟨_, F.square_mem_closedBox L x hp, ?_⟩
  rcases x with x | v <;> rfl

/-- A point near the exit of an end in the cube of its vertex, translated into the cube across its
edge. -/
lemma star_eq_mid (h : Γ.Edge × Bool) {z : Space} (h0 : |z 0 - F.exit h| ≤ F.size)
    (h1 : z 1 ∈ Icc (-1 - F.size + F.band) (-1 + F.size)) (h2 : |z 2| ≤ F.size) :
    F.star (Γ.endPoint h) z = F.mid h.1 (z + !₂[F.top h - F.exit h, 2 - F.band, 0]) := by
  rw [F.mid_eq_star h.1 h.2 (z := z + !₂[F.top h - F.exit h, 2 - F.band, 0])]
  · congr 1
    ext i
    fin_cases i <;> simp <;> ring
  · simpa [show z 0 + (F.top h - F.exit h) - F.top h = z 0 - F.exit h by ring] using h0
  · simp
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, F.band_pos]
  · simp
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, F.band_pos]
  · simpa using h2

variable (col) in
/-- A leg at a vertex meets the closed cube across an edge only in the band of an end of that
edge. -/
lemma starLeg_meets_mid {x : Σ v, Fin (F.ends v).length} {y : ℝ}
    (hy : y ∈ Icc (-1 : ℝ) (1 / 2)) {e : Γ.Edge}
    (h : F.star x.1 ((F.stateStrand col (.inr x)).point y) ∈ F.mid e '' closedBox) :
    ((F.ends x.1).get x.2).1 = e ∧ y ≤ -1 + F.band := by
  obtain ⟨q, hq, he⟩ := h
  obtain ⟨hbox, h34, hlow⟩ := F.starLeg_spec col x hy
  obtain ⟨p, ⟨hp, -⟩, hpe⟩ := F.range_mid e (mem_range_self q)
  rcases le_total (-1 + F.size) y with hy' | hy'
  · obtain ⟨s, hv, -⟩ := F.star_slab x.1 e _ hbox p hp (he.symm.trans hpe.symm)
    refine absurd ?_ (F.star_central (e, s) _ h34 ⟨hy', by simpa using hy.2.trans (by norm_num)⟩
      (F.point_two col _ y))
    exact ⟨q, hq, hv ▸ he⟩
  · set g := (F.ends x.1).get x.2
    have hz := hlow (by linarith [F.size_le])
    rw [hz] at he
    have hv : Γ.endPoint (g.1, g.2) = x.1 := F.endPoint_get x.1 x.2
    rw [← hv, F.star_eq g.1 g.2 _ (by simp [g, F.size_pos.le])
      (by simp; rw [abs_le]; constructor <;> linarith [hy.1, F.size_pos])
      (by simp [F.size_pos.le]), ← hpe] at he
    obtain rfl : g.1 = e := by
      by_contra hne
      have hp' : !₂[endSign g.2 * (3 / 2 + F.scale * (y + 1)), (0 : ℝ), 0] ∈ closedSlab := by
        have hk := F.scale_pos
        have hb : F.scale * (y + 1) ∈ Icc (0 : ℝ) (1 / 2) :=
          ⟨mul_nonneg hk.le (by linarith [hy.1]), by
            nlinarith [F.scale_mul_le, F.band_pos, mul_pos hk F.band_pos]⟩
        refine ⟨?_, by simp, by simp⟩
        cases g.2 <;> simp [endSign, abs_le] <;> constructor <;> linarith [hb.1, hb.2]
      refine (Γ.disjoint_tube g.1 e hne).le_bot ⟨⟨_, hp', ?_⟩, p,
        ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩, rfl⟩
      rw [he]
      simp [g]
    refine ⟨rfl, ?_⟩
    have hp0 := congrArg (fun w : Space => w 0) ((Γ.isPositiveEmbedding_tube g.1).1.injective he)
    have habs := F.mid_slab g.1 q hq p hp hpe.symm
    simp at hp0
    rw [hp0] at habs
    have hk := F.scale_pos
    have hc : F.scale * (y + 1) ≤ F.scale * F.band := by
      cases hg : g.2 <;> simp [hg, endSign, abs_le] at habs <;> linarith [habs.1, habs.2]
    linarith [le_of_mul_le_mul_left hc hk]

variable {L} in
/-- A square meets the closed cube across an edge only if it is its turn or on one of its ends. -/
lemma square_meets_mid {e : Γ.Edge} {c : F.StateSquare} {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1)
    (h : F.squareChart c ((F.stateSquare L c).map p) ∈ F.mid e '' closedBox) :
    c = .inl e ∨ ∃ x, c = .inr (.inl x) ∧ ((F.ends x.1).get x.2).1 = e := by
  rcases c with e' | x | v
  · obtain ⟨z, -, he⟩ := h
    by_cases hne : e' = e
    · exact .inl (by rw [hne])
    · exact absurd he.symm (F.mid_ne_mid hne _ _)
  · refine .inr ⟨x, rfl, ?_⟩
    obtain ⟨q, hq, he⟩ := h
    obtain ⟨h2, h0, h1⟩ := F.square_spec L (.inr (.inl x)) hp
    set g := (F.ends x.1).get x.2
    set z := (F.stateSquare L (.inr (.inl x))).map p
    have hb := F.band_bounds g
    have he' : F.mid e q = F.mid g.1 (z + !₂[F.top g - F.exit g, 2 - F.band, 0]) := by
      rw [← F.star_eq_mid g (z := z) (abs_le.2 ⟨by linarith [abs_le.1 h0, F.size_pos],
        by linarith [abs_le.1 h0, F.size_pos]⟩)
        ⟨by linarith [h1.1, F.band_lt_size], by linarith [h1.2, F.band_lt_size, F.layer_pos]⟩
        (by rw [h2, abs_zero]; exact F.size_pos.le), F.endPoint_get x.1 x.2]
      exact he
    by_contra hne
    exact F.mid_ne_mid (fun h => hne h.symm) _ _ he'
  · exfalso
    obtain ⟨q, hq, he⟩ := h
    obtain ⟨p', ⟨hp', -⟩, hpe⟩ := F.range_mid e (mem_range_self q)
    obtain ⟨h2, h0, h1⟩ := F.square_spec L (.inr (.inr v)) hp
    obtain ⟨s, hv, -⟩ := F.star_slab v e _ (F.square_mem_closedBox L (.inr v) hp) p' hp'
      (he.symm.trans hpe.symm)
    exact F.star_central (e, s) _ h0 ⟨by linarith [h1.1, F.size_le], h1.2⟩ h2 ⟨q, hq, hv ▸ he⟩

/-! ### The parts in the cubes -/

/-- In the closed cube of a vertex a state shows squares on legs under a coupon. -/
theorem restrict_stateGraph_star (v : Γ.Vertex) :
    (RibbonPicture.ofGraph (F.stateGraph L).1).restrict (F.star v '' closedBox) =
      ((stepPicture (((F.legShape v).reindex (List.length_map _)).strand (s := F.line col v)
          F.unit_pos)
        (((F.legShape v).reindex (List.length_map _)).square
          (fun i => (F.stateSquare L (.inr (.inl ⟨v, i.cast (List.length_map _)⟩))).label)
          (L.atVertex v))).restrict closedBox).map (F.star v) := by
  set S := ((F.legShape v).reindex (List.length_map _)).strand (s := F.line col v) F.unit_pos
  set Q := ((F.legShape v).reindex (List.length_map _)).square
    (fun i => (F.stateSquare L (.inr (.inl ⟨v, i.cast (List.length_map _)⟩))).label)
    (L.atVertex v)
  have hφ := F.isPositiveEmbedding_star v
  rw [ofGraph_stateGraph, ← restrict_layoutPicture_image (Q := Q) hφ.1.injective]
  have hsm : ∀ i, ContMDiff (𝓡 3) (𝓡 3) ∞ (F.strandChart i) := fun i => by
    rcases i with h | x
    exacts [(F.isPositiveEmbedding_mid _).2.1, (F.isPositiveEmbedding_star _).2.1]
  refine Prod.ext (subset_antisymm ?_ ?_) (subset_antisymm ?_ ?_)
  rotate_left 2
  · rintro _ ⟨⟨c, rfl⟩, p, hp⟩
    rcases F.square_meets_star p.2 hp with ⟨i, rfl⟩ | rfl
    · exact ⟨⟨.inl (i.cast (List.length_map _).symm), rfl⟩, p, hp⟩
    · exact ⟨⟨.inr (), rfl⟩, p, hp⟩
  · rintro _ ⟨⟨c, rfl⟩, p, hp⟩
    rcases c with i | ⟨⟩
    · exact ⟨⟨.inr (.inl ⟨v, i.cast (List.length_map _)⟩), rfl⟩, p, hp⟩
    · exact ⟨⟨.inr (.inr v), rfl⟩, p, hp⟩
  · refine (restrict_layoutPicture_subset_of_shift (fun i y hy hU => ?_) (fun _ => hφ.2.1)
      fun c hc => ?_).1
    · rcases i with h | x
      · obtain ⟨z, hz, he⟩ := hU
        obtain ⟨rfl, hy1, hz'⟩ := F.midLeg_eq_star col h hy hz he.symm
        obtain ⟨i, hi⟩ := F.exists_index h
        have hy4 : (-1 / 4 : ℝ) ≤ y := by linarith [F.band_lt_size, F.size_le]
        have hy2 : y ≤ 1 - F.band + F.bandBottom h := hy.2
        have hb := F.band_bounds h
        have hpt := (F.midLeg_spec col h hy).2 hy4
        refine ⟨.inl (i.cast (List.length_map _).symm), !₂[F.exit h - F.top h, F.band - 2, 0], ?_,
          ?_, rfl, ⟨?_, ?_⟩, ?_, ?_⟩
        · rw [hpt]
          have c0 : Continuous fun w : Space => |w 0 - F.top h| := by fun_prop
          have c1 : Continuous fun w : Space => |w 1 - 1| := by fun_prop
          have c1' : Continuous fun w : Space => |w 1 - 1 + F.band| := by fun_prop
          have c2 : Continuous fun w : Space => |w 2| := by fun_prop
          have hnhds : ∀ᶠ w : Space in 𝓝 !₂[F.top h, y, 0], |w 0 - F.top h| < F.size ∧
              (|w 1 - 1| < F.size ∧ |w 1 - 1 + F.band| < F.size) ∧ |w 2| < F.size := by
            refine (c0.continuousAt.eventually_lt continuousAt_const ?_).and
              (((c1.continuousAt.eventually_lt continuousAt_const ?_).and
                (c1'.continuousAt.eventually_lt continuousAt_const ?_)).and
                (c2.continuousAt.eventually_lt continuousAt_const ?_))
            all_goals simp [abs_lt, F.size_pos]
            all_goals constructor <;>
              linarith [F.band_lt_size, F.layer_pos, F.bandHeight_pos, F.size_pos]
          filter_upwards [hnhds] with w hw
          refine Eq.trans ?_ (F.mid_eq_star h.1 h.2 hw.1.le hw.2.1.1.le hw.2.1.2.le hw.2.2.le).symm
          show F.star (Γ.endPoint h) _ = F.star (Γ.endPoint (h.1, h.2)) _
          congr 1
          ext k
          fin_cases k <;> simp <;> ring
        · show ((F.line col (Γ.endPoint h)).get (i.cast _)) = F.tip col h
          rw [← congrArg (F.tip col) hi]
          simp
        · simp [S, LegShape.strand, StepStrand.vertical]
          linarith [F.band_pos]
        · show y + (!₂[F.exit h - F.top h, F.band - 2, 0] : Space) 1 ≤
            -1 + F.bandBottom ((F.ends (Γ.endPoint h)).get i)
          rw [hi]
          simp
          linarith
        · show (!₂[F.exit ((F.ends (Γ.endPoint h)).get i),
            y + (!₂[F.exit h - F.top h, F.band - 2, 0] : Space) 1, 0] : Space) = _
          rw [hpt, hi]
          ext k
          fin_cases k <;> simp
        · simp only [S, LegShape.strand, StepStrand.vertical, StepStrand.slope, stateStrand,
            rampStrand]
          rw [deriv_const_add, deriv_const_mul _
            ((contDiff_heightRamp _ _).differentiable (by simp) _),
            deriv_heightRamp (by norm_num) (.inr hy4)]
          simp
      · obtain ⟨z, hz, he⟩ := hU
        obtain rfl : x.1 = v := by
          by_contra hne
          exact F.star_ne_star hne _ _ he.symm
        exact ⟨.inr (x.2.cast (List.length_map _).symm), 0, .of_forall fun w => by
          simp [strandChart], by
            show ((F.line col x.1).get (x.2.cast _)) = F.tip col ((F.ends x.1).get x.2)
            simp, rfl, by rw [PiLp.zero_apply, add_zero]; exact hy, by
            rw [PiLp.zero_apply, add_zero, add_zero]
            rfl, by rw [PiLp.zero_apply, add_zero]; rfl⟩
    · obtain ⟨p, hp⟩ := hc
      rcases F.square_meets_star p.2 hp with ⟨i, rfl⟩ | rfl
      · exact ⟨.inl (i.cast (List.length_map _).symm), rfl, fun _ => rfl⟩
      · exact ⟨.inr (), rfl, fun _ => rfl⟩
  · refine (restrict_layoutPicture_subset_of_shift (fun i y hy hU => ?_) hsm
      fun c _ => ?_).1
    · obtain ⟨z, hz, he⟩ := hU
      obtain rfl := hφ.1.injective he
      rcases i with i | i
      · set g := (F.ends v).get (i.cast (List.length_map _))
        have hg : Γ.endPoint g = v := F.endPoint_get v _
        have hy1 : -1 ≤ y := (abs_le.1 (hz 1)).1
        have hy2 : y ≤ -1 + F.bandBottom g := hy.2
        have hb := F.band_bounds g
        refine ⟨.inl g, !₂[F.top g - F.exit g, 2 - F.band, 0], ?_, ?_, rfl, ⟨?_, ?_⟩, ?_, ?_⟩
        · have hpt : (S (.inl i)).point y = !₂[F.exit g, y, 0] := rfl
          rw [hpt]
          have c0 : Continuous fun w : Space => |w 0 - F.exit g| := by fun_prop
          have c1 : Continuous fun w : Space => w 1 := by fun_prop
          have c2 : Continuous fun w : Space => |w 2| := by fun_prop
          have hnhds : ∀ᶠ w : Space in 𝓝 !₂[F.exit g, y, 0], |w 0 - F.exit g| < F.size ∧
              (-1 - F.size + F.band < w 1 ∧ w 1 < -1 + F.size) ∧ |w 2| < F.size := by
            refine (c0.continuousAt.eventually_lt continuousAt_const ?_).and
              (((continuousAt_const.eventually_lt c1.continuousAt ?_).and
                (c1.continuousAt.eventually_lt continuousAt_const ?_)).and
                (c2.continuousAt.eventually_lt continuousAt_const ?_))
            all_goals simp [F.size_pos]
            all_goals linarith [F.band_lt_size, F.layer_pos, F.bandHeight_pos]
          filter_upwards [hnhds] with w hw
          refine (F.star_eq_mid g hw.1.le ⟨hw.2.1.1.le, hw.2.1.2.le⟩ hw.2.2.le).symm.trans ?_
          rw [hg]
        · show F.tip col g = (F.line col v).get i
          simp [g]
        · simp [stateStrand, rampStrand]
          linarith [F.band_lt_size, F.size_le]
        · simp [stateStrand, rampStrand]
          linarith
        · have h4 : -1 / 4 ≤ y + (!₂[F.top g - F.exit g, 2 - F.band, 0] : Space) 1 := by
            simp
            linarith [F.band_lt_size, F.size_le]
          rw [(F.midLeg_spec col g ⟨by linarith [h4], by simp; linarith⟩).2 h4]
          ext k
          fin_cases k <;> simp [S, g, LegShape.strand, LegShape.reindex, legShape,
            StepStrand.vertical, StepStrand.point]
        · simp only [S, LegShape.strand, StepStrand.vertical, StepStrand.slope, stateStrand,
            rampStrand]
          rw [deriv_const_add, deriv_const_mul _
            ((contDiff_heightRamp _ _).differentiable (by simp) _),
            deriv_heightRamp (by norm_num) (.inr (by simp; linarith [F.band_lt_size, F.size_le]))]
          simp
      · exact ⟨.inr ⟨v, i.cast (List.length_map _)⟩, 0, .of_forall fun w => by
          simp [strandChart], by
            show F.tip col ((F.ends v).get (i.cast (List.length_map _))) = (F.line col v).get i
            simp, rfl, by rw [PiLp.zero_apply, add_zero]; exact hy, by
            rw [PiLp.zero_apply, add_zero, add_zero]
            rfl, by rw [PiLp.zero_apply, add_zero]; rfl⟩
    · rcases c with i | ⟨⟩
      · exact ⟨.inr (.inl ⟨v, i.cast (List.length_map _)⟩), rfl, fun _ => rfl⟩
      · exact ⟨.inr (.inr v), rfl, fun _ => rfl⟩

/-- The places of the fans of the cube across an edge in a state: one straight up on either
side. -/
abbrev stateMidShape (e : Γ.Edge) : BranchShape 1 1 :=
  F.midShape e (fun _ => F.top (e, true)) (fun _ => F.top (e, false))
    (Subsingleton.strictMono _) (Subsingleton.strictMono _)
    (fun _ => by rw [sub_self, abs_zero]; exact F.size_pos)
    (fun _ => by rw [sub_self, abs_zero]; exact F.size_pos)

/-- In the closed cube across an edge a state shows a turn under two squares. -/
theorem restrict_stateGraph_mid (e : Γ.Edge) :
    (RibbonPicture.ofGraph (F.stateGraph L).1).restrict (F.mid e '' closedBox) =
      ((stepPicture ((F.stateMidShape e).strand (l := [F.tip col (e, true)])
          (r := [F.tip col (e, false)]) F.unit_pos (F.tip col (e, true)) (F.tip col (e, false)))
        ((F.stateMidShape e).square (l := [F.tip col (e, true)]) (r := [F.tip col (e, false)])
          (L.turn e) (L.onEnd (e, true)) (L.onEnd (e, false)))).restrict
          closedBox).map (F.mid e) := by
  set S := (F.stateMidShape e).strand (l := [F.tip col (e, true)]) (r := [F.tip col (e, false)])
    F.unit_pos (F.tip col (e, true)) (F.tip col (e, false))
  set Q := (F.stateMidShape e).square (l := [F.tip col (e, true)]) (r := [F.tip col (e, false)])
    (L.turn e) (L.onEnd (e, true)) (L.onEnd (e, false))
  have hφ := F.isPositiveEmbedding_mid e
  rw [ofGraph_stateGraph, ← restrict_layoutPicture_image (Q := Q) hφ.1.injective]
  have hsm : ∀ i, ContMDiff (𝓡 3) (𝓡 3) ∞ (F.strandChart i) := fun i => by
    rcases i with h | x
    exacts [(F.isPositiveEmbedding_mid _).2.1, (F.isPositiveEmbedding_star _).2.1]
  -- the strand above the square on an end of the edge
  set fan : Bool → Bool ⊕ (Fin 1 ⊕ Fin 1) := fun s => .inr (bif s then .inl 0 else .inr 0)
  have hfan : ∀ s t, (S (fan s)).point t = !₂[F.top (e, s), t, 0] ∧
      (S (fan s)).slope t = !₂[0, 1, 0] ∧ (S (fan s)).tip = F.tip col (e, s) ∧
      (S (fan s)).width = F.unit ∧ (S (fan s)).hi = 2 ∧
      (S (fan s)).lo = 1 - F.band + F.bandBottom (e, s) + F.bandHeight := fun s t => by
    cases s <;>
      simp [fan, S, BranchShape.strand, stateMidShape, midShape, rampStrand, StepStrand.point,
        StepStrand.slope, StepStrand.tip, portPlace_one]
  have hleg : ∀ s, S (.inl (!s)) = F.stateStrand col (.inl (e, s)) := fun s => by cases s <;> rfl
  have hsq : ∀ (x : Σ v, Fin (F.ends v).length) (hx : ((F.ends x.1).get x.2).1 = e),
      ∃ c, (Q c).label = (F.stateSquare L (.inr (.inl x))).label ∧
        ∀ p : Icc (0 : ℝ × ℝ) 1,
          F.mid e ((Q c).map p) = F.star x.1 ((F.stateSquare L (.inr (.inl x))).map p) := by
    intro x hx
    obtain ⟨v, i⟩ := x
    generalize hg : (F.ends v).get i = g at hx
    obtain ⟨e', s⟩ := g
    obtain rfl : e' = e := hx
    refine ⟨some (!s), ?_, fun p => ?_⟩
    · have key : ∀ g, g = (e', s) → (⟨[F.tip col g], [F.tip col g], L.onEnd g⟩ :
          CouponLabel κ Coupon) = ⟨[F.tip col (e', s)], [F.tip col (e', s)], L.onEnd (e', s)⟩ := by
        rintro g rfl
        rfl
      cases s <;> exact (key _ hg).symm
    · have hv : Γ.endPoint (e', s) = v := hg ▸ F.endPoint_get v i
      obtain ⟨h2, h0, h1⟩ := F.square_spec L (.inr (.inl ⟨v, i⟩)) p.2
      simp only [hg] at h0 h1
      have hb := F.band_bounds (e', s)
      set z := (F.stateSquare L (.inr (.inl ⟨v, i⟩))).map p with hz
      rw [show F.star v z = F.mid e' (z + !₂[F.top (e', s) - F.exit (e', s), 2 - F.band, 0]) by
        rw [← F.star_eq_mid (e', s) (z := z) (abs_le.2 ⟨by linarith [abs_le.1 h0, F.size_pos],
            by linarith [abs_le.1 h0, F.size_pos]⟩)
          ⟨by linarith [h1.1, F.band_lt_size], by linarith [h1.2, F.band_lt_size, F.layer_pos]⟩
          (by rw [h2, abs_zero]; exact F.size_pos.le), hv]]
      congr 1
      simp only [List.get_eq_getElem] at hg
      ext k
      fin_cases k <;> cases s <;>
        simp [hz, Q, BranchShape.square, stateMidShape, midShape, centredSquare, stateSquare, hg,
          FlatSquare.map, RibbonExamples.flatCoupon_apply, bandWidth] <;> ring
  have hsq' : ∀ k, ∃ x, (Q (some k)).label = (F.stateSquare L (.inr (.inl x))).label ∧
      ∀ p : Icc (0 : ℝ × ℝ) 1,
        F.mid e ((Q (some k)).map p) = F.star x.1 ((F.stateSquare L (.inr (.inl x))).map p) :=
    fun k => by
      obtain ⟨x, hx⟩ := F.endEquiv.surjective (e, !k)
      obtain ⟨c, hlab, hmap⟩ := hsq x (congrArg Prod.fst hx)
      have hl : (Q c).label.bottom = [F.tip col (e, !k)] := by
        rw [hlab]
        exact congrArg (fun g => [F.tip col g]) hx
      obtain rfl : c = some k := by
        rcases c with _ | k'
        · simp [Q, BranchShape.square, centredSquare] at hl
        · cases k <;> cases k' <;> simp [Q, BranchShape.square, centredSquare] at hl ⊢
      exact ⟨x, hlab, hmap⟩
  refine Prod.ext (subset_antisymm ?_ ?_) (subset_antisymm ?_ ?_)
  rotate_left 2
  · rintro _ ⟨⟨c, rfl⟩, p, hp⟩
    rcases F.square_meets_mid p.2 hp with rfl | ⟨x, rfl, hx⟩
    · exact ⟨⟨none, rfl⟩, p, hp⟩
    · obtain ⟨c, hlab, hmap⟩ := hsq x hx
      exact ⟨⟨c, Prod.ext (funext hmap) hlab⟩, p, hp⟩
  · rintro _ ⟨⟨c, rfl⟩, p, hp⟩
    rcases c with _ | k
    · exact ⟨⟨.inl e, rfl⟩, p, hp⟩
    · obtain ⟨x, hlab, hmap⟩ := hsq' k
      exact ⟨⟨.inr (.inl x), Prod.ext (funext fun q => (hmap q).symm) hlab.symm⟩, p, hp⟩
  · refine (restrict_layoutPicture_subset_of_shift (fun i y hy hU => ?_) (fun _ => hφ.2.1)
      fun c hc => ?_).1
    · rcases i with h | x
      · obtain ⟨z, hz, he⟩ := hU
        obtain rfl : h.1 = e := by
          by_contra hne
          exact F.mid_ne_mid hne _ _ he.symm
        refine ⟨.inl (!h.2), 0, .of_forall fun w => by simp [strandChart], ?_, ?_, ?_, ?_, ?_⟩ <;>
          rw [hleg h.2] <;>
          first | rfl | (rw [PiLp.zero_apply, add_zero]; exact hy) |
            (rw [PiLp.zero_apply, add_zero, add_zero]) | (rw [PiLp.zero_apply, add_zero])
      · have hy1 : -1 + F.bandBottom ((F.ends x.1).get x.2) + F.bandHeight ≤ y := hy.1
        have hy2 : y ≤ 1 / 2 := hy.2
        have hb := F.band_bounds ((F.ends x.1).get x.2)
        have hyI : y ∈ Icc (-1 : ℝ) (1 / 2) := ⟨by linarith [F.bandHeight_pos], hy2⟩
        obtain ⟨hge, hyb⟩ := F.starLeg_meets_mid col hyI hU
        obtain ⟨v, i⟩ := x
        generalize hg : (F.ends v).get i = g at hge hb hy1
        obtain ⟨e', s⟩ := g
        obtain rfl : e' = e := hge
        have hv : Γ.endPoint (e', s) = v := hg ▸ F.endPoint_get v i
        have hpt : (F.stateStrand col (.inr ⟨v, i⟩)).point y = !₂[F.exit (e', s), y, 0] := by
          rw [(F.starLeg_spec col ⟨v, i⟩ hyI).2.2 (by linarith [F.band_lt_size, F.size_le]), hg]
        obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6⟩ :=
          hfan s (y + (!₂[F.top (e', s) - F.exit (e', s), 2 - F.band, 0] : Space) 1)
        refine ⟨fan s, !₂[F.top (e', s) - F.exit (e', s), 2 - F.band, 0], ?_,
          hf3.trans (congrArg (F.tip col) hg.symm), hf4, ⟨?_, ?_⟩, ?_, ?_⟩
        · rw [hpt]
          have c0 : Continuous fun w : Space => |w 0 - F.exit (e', s)| := by fun_prop
          have c1 : Continuous fun w : Space => w 1 := by fun_prop
          have c2 : Continuous fun w : Space => |w 2| := by fun_prop
          have hnhds : ∀ᶠ w : Space in 𝓝 !₂[F.exit (e', s), y, 0],
              |w 0 - F.exit (e', s)| < F.size ∧
              (-1 - F.size + F.band < w 1 ∧ w 1 < -1 + F.size) ∧ |w 2| < F.size := by
            refine (c0.continuousAt.eventually_lt continuousAt_const ?_).and
              (((continuousAt_const.eventually_lt c1.continuousAt ?_).and
                (c1.continuousAt.eventually_lt continuousAt_const ?_)).and
                (c2.continuousAt.eventually_lt continuousAt_const ?_))
            all_goals simp [F.size_pos]
            all_goals linarith [F.band_lt_size, F.bandHeight_pos]
          filter_upwards [hnhds] with w hw
          refine (F.star_eq_mid (e', s) hw.1.le ⟨hw.2.1.1.le, hw.2.1.2.le⟩ hw.2.2.le).symm.trans ?_
          rw [hv]
          rfl
        · rw [hf6]
          simp
          linarith
        · rw [hf5]
          simp
          linarith [F.band_lt_size, F.size_le]
        · rw [hf1, hpt]
          ext k
          fin_cases k <;> simp
        · rw [hf2]
          simp only [StepStrand.slope, stateStrand, rampStrand]
          rw [deriv_const_add, deriv_const_mul _
            ((contDiff_heightRamp _ _).differentiable (by simp) _),
            deriv_heightRamp (by norm_num) (.inl (by linarith [F.band_lt_size, F.size_le]))]
          simp
    · obtain ⟨p, hp⟩ := hc
      rcases F.square_meets_mid p.2 hp with rfl | ⟨x, rfl, hx⟩
      · exact ⟨none, rfl, fun _ => rfl⟩
      · obtain ⟨c, hlab, hmap⟩ := hsq x hx
        exact ⟨c, hlab, hmap⟩
  · refine (restrict_layoutPicture_subset_of_shift (fun i y hy hU => ?_) hsm
      fun c _ => ?_).1
    · obtain ⟨z, hz, he⟩ := hU
      obtain rfl := hφ.1.injective he
      obtain ⟨s, rfl | rfl⟩ : ∃ s, i = .inl (!s) ∨ i = fan s := by
        rcases i with k | i | i
        · exact ⟨!k, .inl (by rw [Bool.not_not])⟩
        all_goals
          change Fin 1 at i
          obtain rfl : i = 0 := Subsingleton.elim _ _
        exacts [⟨true, .inr rfl⟩, ⟨false, .inr rfl⟩]
      · refine ⟨.inl (e, s), 0, .of_forall fun w => by simp [strandChart], ?_, ?_, ?_, ?_, ?_⟩ <;>
          rw [hleg s] at * <;>
          first | rfl | (rw [PiLp.zero_apply, add_zero]; exact hy) |
            (rw [PiLp.zero_apply, add_zero, add_zero]) | (rw [PiLp.zero_apply, add_zero])
      · obtain ⟨x, hx⟩ := F.endEquiv.surjective (e, s)
        have hg : (F.ends x.1).get x.2 = (e, s) := hx
        obtain ⟨v, i⟩ := x
        have hv : Γ.endPoint (e, s) = v := hg ▸ F.endPoint_get v i
        obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6⟩ := hfan s y
        have hy1 : 1 - F.band + F.bandBottom (e, s) + F.bandHeight ≤ y := hf6 ▸ hy.1
        have hy2 : y ≤ 1 := by
          have := (abs_le.1 (hz 1)).2
          rw [hf1] at this
          simpa using this
        have hb := F.band_bounds (e, s)
        refine ⟨.inr ⟨v, i⟩, !₂[F.exit (e, s) - F.top (e, s), F.band - 2, 0], ?_,
          (congrArg (F.tip col) hg).trans hf3.symm, hf4.symm, ⟨?_, ?_⟩, ?_, ?_⟩
        · rw [hf1]
          have c0 : Continuous fun w : Space => |w 0 - F.top (e, s)| := by fun_prop
          have c1 : Continuous fun w : Space => |w 1 - 1| := by fun_prop
          have c1' : Continuous fun w : Space => |w 1 - 1 + F.band| := by fun_prop
          have c2 : Continuous fun w : Space => |w 2| := by fun_prop
          have hnhds : ∀ᶠ w : Space in 𝓝 !₂[F.top (e, s), y, 0], |w 0 - F.top (e, s)| < F.size ∧
              (|w 1 - 1| < F.size ∧ |w 1 - 1 + F.band| < F.size) ∧ |w 2| < F.size := by
            refine (c0.continuousAt.eventually_lt continuousAt_const ?_).and
              (((c1.continuousAt.eventually_lt continuousAt_const ?_).and
                (c1'.continuousAt.eventually_lt continuousAt_const ?_)).and
                (c2.continuousAt.eventually_lt continuousAt_const ?_))
            all_goals simp [abs_lt, F.size_pos]
            all_goals constructor <;> linarith [F.band_lt_size, F.bandHeight_pos, F.size_pos]
          filter_upwards [hnhds] with w hw
          refine Eq.trans ?_ (F.mid_eq_star e s hw.1.le hw.2.1.1.le hw.2.1.2.le hw.2.2.le).symm
          rw [hv]
          show F.star v _ = F.star v _
          congr 1
          ext k
          fin_cases k <;> simp <;> ring
        · show -1 + F.bandBottom ((F.ends v).get i) + F.bandHeight ≤ _
          rw [hg]
          simp
          linarith
        · show _ ≤ (1 / 2 : ℝ)
          simp
          linarith [F.band_lt_size, F.size_le]
        · rw [hf1, (F.starLeg_spec col ⟨v, i⟩ ⟨by simp; linarith [F.bandHeight_pos],
            by simp; linarith [F.band_lt_size, F.size_le]⟩).2.2
              (by simp; linarith [F.band_lt_size, F.size_le]), hg]
          ext k
          fin_cases k <;> simp
        · rw [hf2]
          simp only [StepStrand.slope, stateStrand, rampStrand]
          rw [deriv_const_add, deriv_const_mul _
            ((contDiff_heightRamp _ _).differentiable (by simp) _),
            deriv_heightRamp (by norm_num) (.inl (by simp; linarith [F.band_lt_size, F.size_le]))]
          simp
    · rcases c with _ | k
      · exact ⟨.inl e, rfl, fun _ => rfl⟩
      · obtain ⟨x, hlab, hmap⟩ := hsq' k
        exact ⟨.inr (.inl x), hlab.symm, fun q => (hmap q).symm⟩

/-! ### States that differ in a region only -/

/-- States with the same strands whose squares have the same labels unless they lie in a region
look alike outside it. -/
theorem restrict_stateGraph_compl_eq {L' : F.StateLabels col Coupon} {U : Set M}
    (h : ∀ c, (F.stateSquare L c).label = (F.stateSquare L' c).label ∨
      ∀ p : Icc (0 : ℝ × ℝ) 1, F.squareChart c ((F.stateSquare L c).map p) ∈ U) :
    (RibbonPicture.ofGraph (F.stateGraph L).1).restrict Uᶜ =
      (RibbonPicture.ofGraph (F.stateGraph L').1).restrict Uᶜ := by
  have hmap : ∀ c, (F.stateSquare L' c).map = (F.stateSquare L c).map := fun c => by
    rcases c with e | x | v <;> rfl
  have hlab : ∀ c, (∃ p : Icc (0 : ℝ × ℝ) 1, F.squareChart c ((F.stateSquare L c).map p) ∈ Uᶜ) →
      (F.stateSquare L c).label = (F.stateSquare L' c).label := fun c ⟨p, hp⟩ =>
    (h c).resolve_right fun hall => hp (hall p)
  rw [ofGraph_stateGraph, ofGraph_stateGraph]
  exact restrict_layoutPicture_eq (fun i y hy _ => ⟨i, rfl, rfl, rfl, hy, rfl, rfl⟩)
    (fun i y hy _ => ⟨i, rfl, rfl, rfl, hy, rfl, rfl⟩)
    (fun c hc => ⟨c, (hlab c hc).symm, fun p => by rw [hmap c]⟩)
    fun c ⟨p, hp⟩ => ⟨c, hlab c ⟨p, by rwa [hmap c] at hp⟩, fun p => by rw [hmap c]⟩

end GraphModel.SpanningFrame

end Canon.Skein
