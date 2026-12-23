import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningShapes
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutParts

/-!
# The graphs of states

In a frame a state consists of a turn in the cube across each edge, a square at each exit, in the
band where both cubes are present, and a coupon in the cube of each vertex, joined by step
strands. Colourings of one shape with these pieces will span.

## Main definitions

* `Canon.Skein.GraphModel.SpanningFrame.StateLabels`: what a state carries.
* `Canon.Skein.GraphModel.SpanningFrame.stateGraph`: the graph of a state.

## Main statements

* `Canon.Skein.GraphModel.SpanningFrame.eq_of_mid_eq_star`: where the two kinds of cubes meet.
* `Canon.Skein.GraphModel.SpanningFrame.ofGraph_stateGraph`: the picture of a state.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.GraphModel.SpanningFrame

open RibbonTangle (Space)

universe u v

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {Γ : GraphModel o}
  (F : Γ.SpanningFrame)

/-! ### Where the cubes meet -/

/-- A point in the plane of the cube across an edge, in its middle part or near one of its exits. -/
def IsMidPoint (e : Γ.Edge) (q : Space) : Prop :=
  q 2 = 0 ∧ ((|q 0| ≤ 3 / 4 ∧ q 1 ∈ Icc (-(3 / 4)) (1 - F.size)) ∨
    ∃ s, |q 0 - F.top (e, s)| ≤ F.size ∧ q 1 ∈ Icc (1 - F.size) 1)

/-- Points of two different cubes across edges differ. -/
lemma mid_ne_mid {e e' : Γ.Edge} (hne : e ≠ e') (q q' : Space) : F.mid e q ≠ F.mid e' q' := by
  obtain ⟨p, ⟨hp, -⟩, he⟩ := F.range_mid e (mem_range_self q)
  obtain ⟨p', ⟨hp', -⟩, he'⟩ := F.range_mid e' (mem_range_self q')
  intro h
  refine (Γ.disjoint_tube e e' hne).le_bot ⟨⟨p, ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩, he⟩,
    p', ⟨hp'.1.le, hp'.2.1.le, hp'.2.2.le⟩, ?_⟩
  rw [he', ← h]

/-- Points of the cubes of two different vertices differ. -/
lemma star_ne_star {v v' : Γ.Vertex} (hne : v ≠ v') (z z' : Space) : F.star v z ≠ F.star v' z' := by
  obtain ⟨q, hq, he⟩ := F.range_star v (mem_range_self z)
  obtain ⟨q', hq', he'⟩ := F.range_star v' (mem_range_self z')
  intro h
  refine (Γ.disjoint_ball v v' hne).le_bot ⟨⟨q, Metric.ball_subset_closedBall hq, he⟩,
    q', Metric.ball_subset_closedBall hq', ?_⟩
  rw [he', ← h]

/-- A point in the plane of the cube across an edge lies in the closed cube of a vertex only in
the band at an exit leading there, and there the two differ by the translation. -/
theorem eq_of_mid_eq_star {e : Γ.Edge} {q : Space} (hq : F.IsMidPoint e q) {v : Γ.Vertex}
    {z : Space} (hz : z ∈ closedBox) (he : F.mid e q = F.star v z) :
    ∃ s, Γ.endPoint (e, s) = v ∧ |q 0 - F.top (e, s)| ≤ F.size ∧ q 1 ∈ Icc (1 - F.band) 1 ∧
      z = !₂[q 0 - F.top (e, s) + F.exit (e, s), q 1 - 2 + F.band, q 2] := by
  obtain ⟨h2, hc | ⟨s, h0, h1⟩⟩ := hq
  · obtain ⟨p, hp, hp0, hpe⟩ := F.mid_central e q hc.1 hc.2 h2
    obtain ⟨s, -, hs⟩ := F.star_slab v e z hz p hp (he.symm.trans hpe)
    rcases s <;> simp [endSign] at hs <;> linarith [abs_lt.1 hp0]
  have h1' : |q 1 - 1| ≤ F.size := abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2, F.size_pos]⟩
  have h2' : |q 2| ≤ F.size := by rw [h2, abs_zero]; exact F.size_pos.le
  have hk := F.scale_pos
  have hkb := F.scale_mul_le
  have hkbp := mul_pos hk F.band_pos
  have hksp := mul_pos hk F.size_pos
  have hkq := mul_le_mul_of_nonneg_left h1.1 hk.le
  have hkq' := mul_le_mul_of_nonneg_left h1.2 hk.le
  set p : Space := !₂[endSign s * (3 / 2 + F.scale * F.band + F.scale * (q 1 - 1)),
    -(endSign s * F.scale * (q 0 - F.top (e, s))), F.scale * q 2] with hp_def
  have hpe : F.mid e q = Γ.tube e p := F.mid_eq e s q h0 h1' h2'
  have hp : p ∈ openSlab := by
    obtain ⟨p', ⟨hp', -⟩, hp''⟩ := F.range_mid e (mem_range_self q)
    rwa [(Γ.isPositiveEmbedding_tube e).1.injective (hpe.symm.trans hp''.symm)]
  obtain ⟨s', hv, hs⟩ := F.star_slab v e z hz p hp (he.symm.trans hpe)
  have hp0 : p 0 = endSign s * (3 / 2 + F.scale * F.band + F.scale * (q 1 - 1)) := by simp [p]
  rw [hp0] at hs
  obtain rfl : s' = s := by
    cases s <;> cases s' <;> first | rfl | (simp [endSign] at hs; nlinarith)
  replace hs : 3 / 2 ≤ 3 / 2 + F.scale * F.band + F.scale * (q 1 - 1) := by
    revert hs
    rw [← mul_assoc, show ∀ t : Bool, endSign t * endSign t = 1 from
      fun t => by cases t <;> norm_num [endSign], one_mul]
    exact id
  have hq1 : 1 - F.band ≤ q 1 := by nlinarith
  refine ⟨_, hv, h0, ⟨hq1, h1.2⟩, ?_⟩
  have hb : |q 1 - 1 + F.band| ≤ F.size :=
    abs_le.2 ⟨by linarith [F.size_pos], by linarith [h1.2, F.band_lt_size]⟩
  subst hv
  exact (F.isPositiveEmbedding_star _).1.injective
    (he.symm.trans (F.mid_eq_star e _ h0 h1' hb h2'))

/-- The squares on the ends have positive height. -/
lemma bandHeight_pos : 0 < F.bandHeight := div_pos F.layer_pos (by norm_num)

/-! ### States -/

/-- The position of each end among those at its vertex. -/
def endEquiv : (Σ v, Fin (F.ends v).length) ≃ Γ.Edge × Bool :=
  Equiv.ofBijective (fun x => (F.ends x.1).get x.2) ⟨fun x y h => by
    obtain ⟨v, i⟩ := x
    obtain ⟨w, j⟩ := y
    obtain rfl : v = w :=
      (F.endPoint_get v i).symm.trans ((congrArg Γ.endPoint h).trans (F.endPoint_get w j))
    obtain rfl : i = j := (F.ends_spec v).1.get_inj_iff.1 h
    rfl, fun h => by
    obtain ⟨i, hi⟩ := List.get_of_mem (((F.ends_spec (Γ.endPoint h)).2 h).2 rfl)
    exact ⟨⟨_, i⟩, hi⟩⟩

variable {κ : Type u} (col : Γ.Edge → κ)

/-- The end of a strand at an end of an edge, upwards into the vertex exactly at the true end. -/
abbrev tip (_ : Γ.SpanningFrame) (h : Γ.Edge × Bool) : TangleEnd κ := (col h.1, h.2)

/-- The line of the strands at a vertex. -/
abbrev line (v : Γ.Vertex) : List (TangleEnd κ) := (F.ends v).map (F.tip col)

variable (Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v)

/-- What a state carries: a turn on each edge, a square on each end and a coupon at each vertex. -/
structure StateLabels where
  /-- The turns. -/
  turn : ∀ e, Coupon [] [(col e, true), (col e, false)]
  /-- The squares on the ends. -/
  onEnd : ∀ h, Coupon [F.tip col h] [F.tip col h]
  /-- The coupons at the vertices. -/
  atVertex : ∀ v, Coupon (F.line col v) []

/-- The strands of a state: one below and one above the square on each end. -/
abbrev StateStrand : Type := (Γ.Edge × Bool) ⊕ Σ v, Fin (F.ends v).length

/-- The squares of a state. -/
abbrev StateSquare : Type := Γ.Edge ⊕ (Σ v, Fin (F.ends v).length) ⊕ Γ.Vertex

/-- The charts of the strands of a state. -/
def strandChart : F.StateStrand → Space → M :=
  Sum.elim (fun h => F.mid h.1) fun x => F.star x.1

/-- The charts of the squares of a state. -/
def squareChart : F.StateSquare → Space → M :=
  Sum.elim F.mid (Sum.elim (fun x => F.star x.1) F.star)

/-- The strands of a state. -/
def stateStrand : F.StateStrand → StepStrand κ
  | .inl h => rampStrand (F.tip col h) F.unit_pos (portPlace 0 (1 / 2) 2 (bif h.2 then 0 else 1))
      (F.top h) (lo := -1 / 2) (A := -1 / 2) (B := -1 / 4) (hi := 1 - F.band + F.bandBottom h)
      le_rfl (by norm_num) (by linarith [(F.band_bounds h).1, F.band_lt_size, F.size_le])
  | .inr x => rampStrand (F.tip col ((F.ends x.1).get x.2)) F.unit_pos
      (F.exit ((F.ends x.1).get x.2)) (portPlace 0 (1 / 2) (F.line col x.1).length x.2)
      (lo := -1 + F.bandBottom ((F.ends x.1).get x.2) + F.bandHeight) (A := 1 / 4) (B := 1 / 2)
      (hi := 1 / 2)
      (by linarith [(F.band_bounds ((F.ends x.1).get x.2)).2, F.band_lt_size, F.size_le,
        F.layer_pos])
      (by norm_num) le_rfl

variable {col Coupon} (L : F.StateLabels col Coupon)

/-- The squares of a state. -/
def stateSquare : F.StateSquare → FlatSquare κ Coupon
  | .inl e => centredSquare 0 (d := 1 / 2) one_half_pos (-3 / 4) (h := 1 / 4) (by norm_num)
      ⟨[], [(col e, true), (col e, false)], L.turn e⟩
  | .inr (.inl x) => centredSquare (F.exit ((F.ends x.1).get x.2)) (half_pos F.size_pos)
      (-1 + F.bandBottom ((F.ends x.1).get x.2))
      (show 0 < F.bandHeight from div_pos F.layer_pos (by norm_num))
      ⟨[F.tip col ((F.ends x.1).get x.2)], [F.tip col ((F.ends x.1).get x.2)],
        L.onEnd ((F.ends x.1).get x.2)⟩
  | .inr (.inr v) => centredSquare 0 (d := 1 / 2) one_half_pos (1 / 2) (h := 1 / 4) (by norm_num)
      ⟨F.line col v, [], L.atVertex v⟩

/-- The place of each end of a strand of a state. -/
def statePlace : F.StateStrand × Bool → Σ c, (F.stateSquare L c).label.Port
  | (.inl h, false) => ⟨.inl h.1, .inr (bif h.2 then (0 : Fin 2) else (1 : Fin 2))⟩
  | (.inl h, true) => ⟨.inr (.inl (F.endEquiv.symm h)), .inl (0 : Fin 1)⟩
  | (.inr x, false) => ⟨.inr (.inl x), .inr (0 : Fin 1)⟩
  | (.inr x, true) => ⟨.inr (.inr x.1), .inl (x.2.cast (by simp [stateSquare, centredSquare]))⟩

/-! ### Where the pieces lie -/

variable (col)

/-- The plane of the pieces. -/
lemma point_two (i : F.StateStrand) (y : ℝ) : (F.stateStrand col i).point y 2 = 0 := by
  rcases i with h | x <;> simp [stateStrand, rampStrand]

/-- A leg across an edge stays in the plane of its cube, and in the upper part is at the place of
its exit. -/
lemma midLeg_spec (h : Γ.Edge × Bool) {y : ℝ}
    (hy : y ∈ Icc (-1 / 2) (1 - F.band + F.bandBottom h)) :
    F.IsMidPoint h.1 ((F.stateStrand col (.inl h)).point y) ∧
      (-1 / 4 ≤ y → (F.stateStrand col (.inl h)).point y = !₂[F.top h, y, 0]) := by
  have hx : (F.stateStrand col (.inl h)).point y =
      !₂[portPlace 0 (1 / 2) 2 (bif h.2 then 0 else 1) +
        (F.top h - portPlace 0 (1 / 2) 2 (bif h.2 then 0 else 1)) *
          heightRamp (-1 / 2) (-1 / 4) y, y, 0] :=
    rampStrand_point _ F.unit_pos _ _ le_rfl (by norm_num)
      (by linarith [(F.band_bounds h).1, F.band_lt_size, F.size_le]) y
  have hhigh : -1 / 4 ≤ y → (F.stateStrand col (.inl h)).point y = !₂[F.top h, y, 0] :=
      fun hy' => by
    rw [hx, heightRamp_of_ge (by norm_num) hy']
    simp
  refine ⟨⟨F.point_two col _ y, ?_⟩, hhigh⟩
  rcases le_total y (1 - F.size) with hy' | hy'
  · refine .inl ⟨?_, by simp [hx]; linarith [hy.1], by simp [hx, hy']⟩
    have hp := portPlace_mem (c := 0) (d := 1 / 2) one_half_pos
      (show (bif h.2 then 0 else 1) < 2 by cases h.2 <;> simp)
    have ht := F.top_mem h
    have := abs_le.1 (le_refl |F.top h|)
    have := ramp_mem (L := -(3 / 4)) (R := 3 / 4)
      (u := portPlace 0 (1 / 2) 2 (bif h.2 then 0 else 1))
      ⟨by linarith [hp.1], by linarith [hp.2]⟩
      (v := F.top h) ⟨by linarith [F.size_pos], by linarith [F.size_pos]⟩ (-1 / 2) (-1 / 4) y
    rw [hx]
    exact abs_le.2 ⟨by simpa using this.1.le, by simpa using this.2.le⟩
  · refine .inr ⟨h.2, ?_, by simp [hhigh (by linarith [F.size_le]), hy'], ?_⟩
    · simp [hhigh (by linarith [F.size_le]), F.size_pos.le]
    · simp [hhigh (by linarith [F.size_le])]
      linarith [hy.2, (F.band_bounds h).2, F.layer_pos, F.bandHeight_pos]

/-- The part of the plane in which the pieces at a vertex lie. -/
lemma starLeg_spec (x : Σ v, Fin (F.ends v).length) {y : ℝ}
    (hy : y ∈ Icc (-1 : ℝ) (1 / 2)) :
    (F.stateStrand col (.inr x)).point y ∈ closedBox ∧
      |(F.stateStrand col (.inr x)).point y 0| ≤ 3 / 4 ∧
      (y ≤ 1 / 4 →
        (F.stateStrand col (.inr x)).point y = !₂[F.exit ((F.ends x.1).get x.2), y, 0]) := by
  set h := (F.ends x.1).get x.2
  set P := portPlace 0 (1 / 2) (F.line col x.1).length x.2
  have hx : (F.stateStrand col (.inr x)).point y =
      !₂[F.exit h + (P - F.exit h) * heightRamp (1 / 4) (1 / 2) y, y, 0] :=
    rampStrand_point _ F.unit_pos _ _ (by
      linarith [(F.band_bounds h).2, F.band_lt_size, F.size_le, F.layer_pos]) (by norm_num) le_rfl y
  have hp : P ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
    simpa only [zero_sub, zero_add] using portPlace_mem (c := 0) (d := 1 / 2) one_half_pos
      (show (x.2 : ℕ) < (F.line col x.1).length by simp)
  have ht := F.exit_mem h
  have := abs_le.1 (le_refl |F.exit h|)
  have hr := ramp_mem (L := -(3 / 4)) (R := 3 / 4) (u := F.exit h) (v := P)
    ⟨by linarith [F.size_pos], by linarith [F.size_pos]⟩
    ⟨by linarith [hp.1], by linarith [hp.2]⟩ (1 / 4) (1 / 2) y
  refine ⟨fun j => ?_, ?_, fun hy' => ?_⟩
  · rw [hx]
    fin_cases j <;> simp [abs_le] <;> constructor <;> linarith [hr.1, hr.2, hy.1, hy.2]
  · rw [hx]
    exact abs_le.2 ⟨by simpa using hr.1.le, by simpa using hr.2.le⟩
  · rw [hx, heightRamp_of_le (by norm_num) hy']
    simp

variable {col}

/-- The coordinates of a point of a square of a state. -/
lemma square_spec (c : F.StateSquare) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    (F.stateSquare L c).map p 2 = 0 ∧ Sum.elim
      (fun _ => |(F.stateSquare L c).map p 0| ≤ 3 / 4 ∧
        (F.stateSquare L c).map p 1 ∈ Icc (-3 / 4 : ℝ) (-1 / 2))
      (Sum.elim
        (fun x => |(F.stateSquare L c).map p 0 - F.exit ((F.ends x.1).get x.2)| ≤ F.size / 2 ∧
          (F.stateSquare L c).map p 1 ∈ Icc (-1 + F.bandBottom ((F.ends x.1).get x.2))
            (-1 + F.bandBottom ((F.ends x.1).get x.2) + F.bandHeight))
        fun _ => |(F.stateSquare L c).map p 0| ≤ 3 / 4 ∧
          (F.stateSquare L c).map p 1 ∈ Icc (1 / 2 : ℝ) (3 / 4)) c := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, hz⟩ := (F.stateSquare L c).map_mem ⟨p, hp⟩
  rcases c with e | x | v <;>
    simp [stateSquare, centredSquare] at a0 a1 b0 b1 hz ⊢ <;>
    refine ⟨hz, abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The squares at a vertex lie in its cube. -/
lemma square_mem_closedBox (x : (Σ v, Fin (F.ends v).length) ⊕ Γ.Vertex) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) : (F.stateSquare L (.inr x)).map p ∈ closedBox := by
  obtain ⟨h2, h⟩ := F.square_spec L (.inr x) hp
  rcases x with x | v <;> simp only [Sum.elim_inr, Sum.elim_inl] at h <;> intro j <;>
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      rw [abs_le]
  all_goals first
    | simp [h2]
    | constructor <;> linarith [abs_le.1 h.1, h.2.1, h.2.2, F.size_pos, F.size_le,
        F.band_lt_size, F.layer_pos, F.bandHeight_pos,
        (F.band_bounds ((F.ends x.1).get x.2)).1, (F.band_bounds ((F.ends x.1).get x.2)).2,
        abs_le.1 (le_refl |F.exit ((F.ends x.1).get x.2)|), F.exit_mem ((F.ends x.1).get x.2)]
    | constructor <;> linarith [abs_le.1 h.1, h.2.1, h.2.2]

/-- A square across an edge is in the middle part of its cube. -/
lemma turn_isMidPoint (e : Γ.Edge) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    F.IsMidPoint e ((F.stateSquare L (.inl e)).map p) := by
  obtain ⟨h2, h0, h1, h1'⟩ := F.square_spec L (.inl e) hp
  exact ⟨h2, .inl ⟨h0, by linarith, by linarith [F.size_le]⟩⟩

variable (col)

/-- A leg across an edge meets the cube of a vertex only below the square on its own end. -/
lemma midLeg_eq_star (h : Γ.Edge × Bool) {y : ℝ}
    (hy : y ∈ Icc (-1 / 2) (1 - F.band + F.bandBottom h)) {v : Γ.Vertex} {z : Space}
    (hz : z ∈ closedBox) (he : F.mid h.1 ((F.stateStrand col (.inl h)).point y) = F.star v z) :
    Γ.endPoint h = v ∧ 1 - F.band ≤ y ∧ z = !₂[F.exit h, y - 2 + F.band, 0] := by
  obtain ⟨hm, hhigh⟩ := F.midLeg_spec col h hy
  obtain ⟨s, hv, h0, hq1, rfl⟩ := F.eq_of_mid_eq_star hm hz he
  have h1 : (F.stateStrand col (.inl h)).point y 1 = y := rfl
  rw [h1] at hq1
  have hp := hhigh (by linarith [hq1.1, F.band_lt_size, F.size_le])
  rw [hp] at h0 ⊢
  obtain ⟨e, t⟩ := h
  obtain rfl : s = t := by
    simp only [Matrix.cons_val_zero] at h0
    cases s <;> cases t <;> first | rfl | (exfalso; linarith [F.top_sep e, abs_le.1 h0, F.size_pos])
  refine ⟨hv, hq1.1, ?_⟩
  simp

variable {col}

/-- Ends at one vertex whose exits are near are equal. -/
lemma get_inj_of_near {v : Γ.Vertex} {i j : Fin (F.ends v).length}
    (h : |F.exit ((F.ends v).get i) - F.exit ((F.ends v).get j)| ≤ 2 * F.size) : i = j := by
  by_contra hne
  exact (F.exit_sep _ _ (fun e => hne ((F.ends_spec v).1.get_inj_iff.1 e))
    ((F.endPoint_get v i).trans (F.endPoint_get v j).symm)).not_ge h

/-- An end of an edge with an exit near that of an end listed at its vertex is that end. -/
lemma eq_get_of_near {v : Γ.Vertex} {h : Γ.Edge × Bool} (hv : Γ.endPoint h = v)
    {i : Fin (F.ends v).length} (hx : |F.exit h - F.exit ((F.ends v).get i)| ≤ 2 * F.size) :
    h = (F.ends v).get i := by
  by_contra hne
  exact (F.exit_sep _ _ hne (hv.trans (F.endPoint_get v i).symm)).not_ge hx

/-! ### The graph -/

/-- The strands of a state are apart. -/
theorem strand_ne_strand (i j : F.StateStrand) (hij : i ≠ j) (y : ℝ)
    (hy : y ∈ Icc (F.stateStrand col i).lo (F.stateStrand col i).hi) (z : ℝ)
    (hz : z ∈ Icc (F.stateStrand col j).lo (F.stateStrand col j).hi) :
    F.strandChart i ((F.stateStrand col i).point y) ≠
      F.strandChart j ((F.stateStrand col j).point z) := by
  have cross : ∀ (h : Γ.Edge × Bool) (x : Σ v, Fin (F.ends v).length) (y z : ℝ),
      y ∈ Icc (-1 / 2) (1 - F.band + F.bandBottom h) →
      z ∈ Icc (-1 + F.bandBottom ((F.ends x.1).get x.2) + F.bandHeight) (1 / 2) →
      F.mid h.1 ((F.stateStrand col (.inl h)).point y) ≠
        F.star x.1 ((F.stateStrand col (.inr x)).point z) := fun h x y z hy hz he => by
    have hb := F.band_bounds ((F.ends x.1).get x.2)
    have hz' : z ∈ Icc (-1 : ℝ) (1 / 2) := ⟨by linarith [hz.1, F.bandHeight_pos], hz.2⟩
    obtain ⟨hbox, -, hlow⟩ := F.starLeg_spec col x hz'
    obtain ⟨hv, hy1, hp⟩ := F.midLeg_eq_star col h hy hbox he
    have e1 : z = y - 2 + F.band := congrArg (fun q : Space => q 1) hp
    rw [hlow (by linarith [hy.2, (F.band_bounds h).2, F.band_lt_size, F.size_le, F.layer_pos,
      F.bandHeight_pos])] at hp
    have e0 : F.exit ((F.ends x.1).get x.2) = F.exit h := congrArg (fun q : Space => q 0) hp
    obtain rfl := F.eq_get_of_near hv (by rw [e0, sub_self, abs_zero]; linarith [F.size_pos])
    linarith [hy.2, hz.1, F.bandHeight_pos]
  rcases i with h | x <;> rcases j with h' | x'
  · intro he
    have he1 : h.1 = h'.1 := by
      by_contra hne
      exact F.mid_ne_mid hne _ _ he
    obtain ⟨e, s⟩ := h
    obtain ⟨e', s'⟩ := h'
    obtain rfl : e = e' := he1
    have hp := (F.isPositiveEmbedding_mid e).1.injective he
    have hyz : y = z := congrArg (fun q : Space => q 1) hp
    subst hyz
    have h0 : (F.stateStrand col (.inl (e, s))).x y = (F.stateStrand col (.inl (e, s'))).x y :=
      congrArg (fun q : Space => q 0) hp
    have hlt : ∀ t, (F.stateStrand col (.inl (e, true))).x t <
        (F.stateStrand col (.inl (e, false))).x t := fun t =>
      ramp_lt (portPlace_lt one_half_pos Nat.zero_lt_one)
        (by linarith [F.top_sep e, F.size_pos]) _ _ _
    cases s <;> cases s' <;> first | exact hij rfl | linarith [hlt y]
  · exact cross h x' y z hy hz
  · exact (cross h' x z y hz hy).symm
  · intro he
    have he1 : x.1 = x'.1 := by
      by_contra hne
      exact F.star_ne_star hne _ _ he
    obtain ⟨v, i⟩ := x
    obtain ⟨v', i'⟩ := x'
    obtain rfl : v = v' := he1
    have hp := (F.isPositiveEmbedding_star v).1.injective he
    have hyz : y = z := congrArg (fun q : Space => q 1) hp
    subst hyz
    have hlt : ∀ a b : Fin (F.ends v).length, a < b → (F.stateStrand col (.inr ⟨v, a⟩)).x y <
        (F.stateStrand col (.inr ⟨v, b⟩)).x y := fun a b hab =>
      ramp_lt (F.exit_strictMono v hab) (portPlace_lt one_half_pos hab) _ _ _
    have h0 : (F.stateStrand col (.inr ⟨v, i⟩)).x y = (F.stateStrand col (.inr ⟨v, i'⟩)).x y :=
      congrArg (fun q : Space => q 0) hp
    rcases lt_trichotomy i i' with h | h | h
    · linarith [hlt i i' h]
    · exact hij (h ▸ rfl)
    · linarith [hlt i' i h]

/-- The squares of a state are apart. -/
theorem square_ne_square (c c' : F.StateSquare) (hc : c ≠ c') (p : ℝ × ℝ)
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) (q : ℝ × ℝ) (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    F.squareChart c ((F.stateSquare L c).map p) ≠
      F.squareChart c' ((F.stateSquare L c').map q) := by
  have cross : ∀ (e : Γ.Edge) (x : (Σ v, Fin (F.ends v).length) ⊕ Γ.Vertex) (p q : ℝ × ℝ),
      p ∈ Icc (0 : ℝ × ℝ) 1 → q ∈ Icc (0 : ℝ × ℝ) 1 →
      F.mid e ((F.stateSquare L (.inl e)).map p) ≠
        F.squareChart (.inr x) ((F.stateSquare L (.inr x)).map q) := fun e x p q hp hq he => by
    obtain ⟨-, -, -, h1⟩ := F.square_spec L (.inl e) hp
    have hm := F.turn_isMidPoint L e hp
    rcases x with x | v <;>
    · obtain ⟨s, -, -, hq1, -⟩ := F.eq_of_mid_eq_star hm (F.square_mem_closedBox L _ hq) he
      linarith [hq1.1, F.band_lt_size, F.size_le]
  have level : ∀ (x : Σ v, Fin (F.ends v).length) (v : Γ.Vertex) (p q : ℝ × ℝ),
      p ∈ Icc (0 : ℝ × ℝ) 1 → q ∈ Icc (0 : ℝ × ℝ) 1 →
      F.star x.1 ((F.stateSquare L (.inr (.inl x))).map p) ≠
        F.star v ((F.stateSquare L (.inr (.inr v))).map q) := fun x v p q hp hq he => by
    obtain rfl : x.1 = v := by
      by_contra hne
      exact F.star_ne_star hne _ _ he
    have e1 := congrArg (fun w : Space => w 1) ((F.isPositiveEmbedding_star x.1).1.injective he)
    obtain ⟨-, -, -, h1⟩ := F.square_spec L (.inr (.inl x)) hp
    obtain ⟨-, -, h2, -⟩ := F.square_spec L (.inr (.inr x.1)) hq
    linarith [(F.band_bounds ((F.ends x.1).get x.2)).2, F.band_lt_size, F.size_le, F.layer_pos]
  rcases c with e | x | v <;> rcases c' with e' | x' | v'
  · exact F.mid_ne_mid (fun h => hc (congrArg _ h)) _ _
  · exact cross e _ p q hp hq
  · exact cross e _ p q hp hq
  · exact (cross e' _ q p hq hp).symm
  · intro he
    have he1 : x.1 = x'.1 := by
      by_contra hne
      exact F.star_ne_star hne _ _ he
    obtain ⟨v, i⟩ := x
    obtain ⟨v', i'⟩ := x'
    obtain rfl : v = v' := he1
    have e0 := congrArg (fun w : Space => w 0) ((F.isPositiveEmbedding_star v).1.injective he)
    obtain ⟨-, h0, -⟩ := F.square_spec L (.inr (.inl ⟨v, i⟩)) hp
    obtain ⟨-, h0', -⟩ := F.square_spec L (.inr (.inl ⟨v, i'⟩)) hq
    refine hc ?_
    rw [F.get_inj_of_near (i := i) (j := i') (abs_le.2 ⟨?_, ?_⟩)] <;>
      linarith [abs_le.1 h0, abs_le.1 h0', F.size_pos]
  · exact level x v' p q hp hq
  · exact (cross e' _ q p hq hp).symm
  · exact (level x' v q p hq hp).symm
  · exact F.star_ne_star (fun h => hc (congrArg (fun v => Sum.inr (Sum.inr v)) h)) _ _

/-- The strands of a state meet its squares only at their ends. -/
theorem strand_ne_square (i : F.StateStrand) (y : ℝ)
    (hy : y ∈ Ioo (F.stateStrand col i).lo (F.stateStrand col i).hi) (c : F.StateSquare)
    (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    F.strandChart i ((F.stateStrand col i).point y) ≠
      F.squareChart c ((F.stateSquare L c).map p) := by
  intro he
  obtain ⟨-, hs⟩ := F.square_spec L c hp
  rcases i with h | x
  · have hyI : y ∈ Icc (-1 / 2) (1 - F.band + F.bandBottom h) := Ioo_subset_Icc_self hy
    have hy2 : y < 1 - F.band + F.bandBottom h := hy.2
    rcases c with e | x' | v
    · by_cases hne : h.1 = e
      · subst hne
        have : y = _ :=
          congrArg (fun q : Space => q 1) ((F.isPositiveEmbedding_mid h.1).1.injective he)
        have : -1 / 2 < y := hy.1
        linarith [hs.2.2]
      · exact F.mid_ne_mid hne _ _ he
    · obtain ⟨hv, hy1, hz⟩ := F.midLeg_eq_star col h hyI (F.square_mem_closedBox L _ hp) he
      have e0 := congrArg (fun q : Space => q 0) hz
      have e1 := congrArg (fun q : Space => q 1) hz
      simp only [Sum.elim_inr, Sum.elim_inl] at hs
      simp at e0 e1
      obtain rfl := F.eq_get_of_near (v := x'.1) (i := x'.2) hv (abs_le.2
        ⟨by linarith [abs_le.1 hs.1, F.size_pos], by linarith [abs_le.1 hs.1, F.size_pos]⟩)
      linarith [hs.2.1]
    · obtain ⟨-, hy1, hz⟩ := F.midLeg_eq_star col h hyI (F.square_mem_closedBox L _ hp) he
      have e1 := congrArg (fun q : Space => q 1) hz
      simp only [Sum.elim_inr] at hs
      simp at e1
      linarith [hs.2.1, (F.band_bounds h).2, F.band_lt_size, F.size_le, F.layer_pos,
        F.bandHeight_pos]
  · set h := (F.ends x.1).get x.2
    have hb := F.band_bounds h
    have hlo : -1 + F.bandBottom h + F.bandHeight < y := hy.1
    have hhi : y < 1 / 2 := hy.2
    have hy' : y ∈ Icc (-1 : ℝ) (1 / 2) := ⟨by linarith [F.bandHeight_pos], hhi.le⟩
    obtain ⟨hbox, -, hlow⟩ := F.starLeg_spec col x hy'
    rcases c with e | x' | v
    · obtain ⟨s, -, -, hq1, -⟩ := F.eq_of_mid_eq_star (F.turn_isMidPoint L e hp) hbox he.symm
      simp only [Sum.elim_inl] at hs
      linarith [hq1.1, hs.2.2, F.band_lt_size, F.size_le]
    · have he1 : x.1 = x'.1 := by
        by_contra hne
        exact F.star_ne_star hne _ _ he
      obtain ⟨v, i⟩ := x
      obtain ⟨v', i'⟩ := x'
      obtain rfl : v = v' := he1
      have e := (F.isPositiveEmbedding_star v).1.injective he
      have e1 : y = _ := congrArg (fun q : Space => q 1) e
      simp only [Sum.elim_inr, Sum.elim_inl] at hs
      rw [hlow (by linarith [hs.2.2, (F.band_bounds ((F.ends v).get i')).2, F.band_lt_size,
        F.size_le, F.layer_pos])] at e
      have e0 : F.exit h = _ := congrArg (fun q : Space => q 0) e
      have hh : i = i' := F.get_inj_of_near (abs_le.2
        ⟨by linarith [abs_le.1 hs.1, F.size_pos], by linarith [abs_le.1 hs.1, F.size_pos]⟩)
      subst hh
      linarith [hs.2.2]
    · by_cases hne : x.1 = v
      · subst hne
        have e1 : y = _ := congrArg (fun q : Space => q 1)
          ((F.isPositiveEmbedding_star x.1).1.injective he)
        simp only [Sum.elim_inr] at hs
        linarith [hs.2.1]
      · exact F.star_ne_star hne _ _ he

/-- Each end of a strand of a state lies at its place, where the square is flat in the chart of
the strand. -/
theorem statePlace_spec (i : F.StateStrand) (s : Bool) :
    (F.statePlace L (i, s)).2.isLeft = s ∧
      (F.stateSquare L (F.statePlace L (i, s)).1).label.portEnd (F.statePlace L (i, s)).2 =
        (F.stateStrand col i).tip ∧
      ∃ (corner : Space) (r t : ℝ), 0 < r ∧ 0 < t ∧
        (∀ᶠ x in 𝓝[Icc (0 : ℝ × ℝ) 1] ((F.stateSquare L (F.statePlace L (i, s)).1).label.portPoint
            (F.statePlace L (i, s)).2),
          F.squareChart (F.statePlace L (i, s)).1
              ((F.stateSquare L (F.statePlace L (i, s)).1).map x) =
            F.strandChart i (flatCoupon corner r t x)) ∧
        flatCoupon corner r t ((F.stateSquare L (F.statePlace L (i, s)).1).label.portPoint
            (F.statePlace L (i, s)).2) =
          (F.stateStrand col i).point ((F.stateStrand col i).endHeight s) := by
  rcases i with h | x <;> cases s
  · refine ⟨rfl, by obtain ⟨e, t⟩ := h; cases t <;> rfl, _, _, _,
      (F.stateSquare L (.inl h.1)).width_pos, (F.stateSquare L (.inl h.1)).height_pos,
      eventually_nhdsWithin_of_forall fun _ _ => rfl, ?_⟩
    refine (centredSquare_map_portPoint (c := 0) (d := 1 / 2) (a := -3 / 4) (h := 1 / 4)
      one_half_pos (by norm_num) _ _).trans ?_
    obtain ⟨e, t⟩ := h
    cases t <;> norm_num [statePlace, stateSquare, centredSquare, stateStrand, rampStrand,
      StepStrand.endHeight, StepStrand.point, heightRamp_of_le] <;> exact ⟨rfl, rfl⟩
  · set x := F.endEquiv.symm h
    have hx : (F.ends x.1).get x.2 = h := F.endEquiv.apply_symm_apply h
    have hv : Γ.endPoint (h.1, h.2) = x.1 := hx ▸ F.endPoint_get x.1 x.2
    refine ⟨rfl, congrArg (F.tip col) hx, (F.stateSquare L (.inr (.inl x))).corner +
      !₂[F.top h - F.exit h, 2 - F.band, 0], _, _, (F.stateSquare L (.inr (.inl x))).width_pos,
      (F.stateSquare L (.inr (.inl x))).height_pos,
      eventually_nhdsWithin_of_forall fun y hy => ?_, ?_⟩
    · obtain ⟨h2, h0, h1⟩ := F.square_spec L (.inr (.inl x)) hy
      rw [hx] at h0 h1
      show F.star x.1 ((F.stateSquare L (.inr (.inl x))).map y) = F.mid h.1 _
      set q := flatCoupon ((F.stateSquare L (.inr (.inl x))).corner +
        !₂[F.top h - F.exit h, 2 - F.band, 0]) (F.stateSquare L (.inr (.inl x))).width
        (F.stateSquare L (.inr (.inl x))).height y
      have hq : q = (F.stateSquare L (.inr (.inl x))).map y +
          !₂[F.top h - F.exit h, 2 - F.band, 0] := by
        simp only [q, FlatSquare.map]
        ext i
        fin_cases i <;> simp [RibbonExamples.flatCoupon_apply] <;> ring
      have hb := F.band_bounds h
      rw [F.mid_eq_star h.1 h.2 (z := q) (by
          rw [hq]
          simp
          rw [abs_le]
          constructor <;> linarith [abs_le.1 h0, F.size_pos]) (by
          rw [hq]
          simp
          rw [abs_le]
          constructor <;> linarith [h1.1, h1.2, F.band_lt_size, F.layer_pos, F.bandHeight_pos])
          (by
          rw [hq]
          simp
          rw [abs_le]
          constructor <;> linarith [h1.1, h1.2, F.band_lt_size, F.layer_pos, F.bandHeight_pos])
          (by
          rw [hq]
          simp [h2, F.size_pos.le]), hv]
      refine congrArg _ ?_
      rw [hq]
      ext i
      fin_cases i <;> simp <;> ring
    · obtain ⟨e, t⟩ := h
      have hx' : (F.ends (F.endEquiv.symm (e, t)).1)[((F.endEquiv.symm (e, t)).2 : ℕ)] = (e, t) :=
        hx
      ext i
      fin_cases i <;> simp [statePlace, stateSquare, centredSquare, stateStrand, rampStrand,
        StepStrand.endHeight, StepStrand.point, RibbonExamples.flatCoupon_apply,
        CouponLabel.portPoint, x, hx']
      · rw [heightRamp_of_ge (by norm_num)
          (by linarith [(F.band_bounds (e, t)).1, F.band_lt_size, F.size_le])]
        ring
      · ring
  · obtain ⟨v, i⟩ := x
    refine ⟨rfl, rfl, _, _, _, (F.stateSquare L (.inr (.inl ⟨v, i⟩))).width_pos,
      (F.stateSquare L (.inr (.inl ⟨v, i⟩))).height_pos,
      eventually_nhdsWithin_of_forall fun _ _ => rfl, ?_⟩
    refine (centredSquare_map_portPoint (c := F.exit ((F.ends v).get i))
      (a := -1 + F.bandBottom ((F.ends v).get i)) (h := F.bandHeight) (half_pos F.size_pos)
      F.bandHeight_pos _ _).trans ?_
    have hle : -1 + F.bandBottom ((F.ends v).get i) + F.bandHeight ≤ 1 / 4 := by
      linarith [(F.band_bounds ((F.ends v).get i)).2, F.band_lt_size, F.size_le, F.layer_pos]
    simp [statePlace, stateSquare, centredSquare, stateStrand, rampStrand, StepStrand.endHeight,
      StepStrand.point, portPlace_one]
    exact .inr (heightRamp_of_le (by norm_num) (by simpa using hle))
  · obtain ⟨v, i⟩ := x
    refine ⟨rfl, ?_, _, _, _, (F.stateSquare L (.inr (.inr v))).width_pos,
      (F.stateSquare L (.inr (.inr v))).height_pos,
      eventually_nhdsWithin_of_forall fun _ _ => rfl, ?_⟩
    · simp [statePlace, stateSquare, centredSquare, stateStrand, rampStrand, StepStrand.tip,
        CouponLabel.portEnd]
      exact ⟨rfl, rfl⟩
    refine (centredSquare_map_portPoint (c := 0) (d := 1 / 2) (a := 1 / 2) (h := 1 / 4)
      one_half_pos (by norm_num) _ _).trans ?_
    simp [statePlace, stateSquare, centredSquare, stateStrand, rampStrand, StepStrand.endHeight,
      StepStrand.point]
    rw [heightRamp_of_ge (by norm_num) le_rfl, mul_one, add_sub_cancel]
    rfl

/-- Each place is used. -/
theorem bijective_statePlace : Bijective (F.statePlace L) := by
  refine bijective_place (χ := F.strandChart) (S := F.stateStrand col) (χ' := F.squareChart)
    (Q := F.stateSquare L) (fun i => ?_) (fun q => ?_) F.strand_ne_strand ?_
  · rcases i with h | x
    exacts [(F.isPositiveEmbedding_mid _).1.injective, (F.isPositiveEmbedding_star _).1.injective]
  · obtain ⟨-, -, corner, r, t, -, -, hev, hpt⟩ := F.statePlace_spec L q.1 q.2
    rw [← hpt]
    exact (hev.self_of_nhdsWithin (CouponLabel.portPoint_mem _ _)).symm
  · rintro ⟨c, p⟩
    rcases c with e | x | v <;> rcases p with j | j
    · exact j.elim0
    · refine ⟨(.inl (e, decide (j.1 = 0)), false), ?_⟩
      change Fin 2 at j
      fin_cases j <;> rfl
    · refine ⟨(.inl (F.endEquiv x), true), ?_⟩
      have key : ∀ y, y = x →
          (⟨.inr (.inl y), .inl (0 : Fin 1)⟩ : Σ c, (F.stateSquare L c).label.Port) =
            ⟨.inr (.inl x), .inl j⟩ := by
        rintro y rfl
        change Fin 1 at j
        obtain rfl : j = 0 := Subsingleton.elim _ _
        rfl
      exact key _ (F.endEquiv.symm_apply_apply x)
    · refine ⟨(.inr x, false), ?_⟩
      change Fin 1 at j
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
    · refine ⟨(.inr ⟨v, j.cast (by simp [stateSquare, centredSquare])⟩, true), ?_⟩
      rfl
    · exact j.elim0

/-- The layout of a state. -/
def stateLayout : StepLayout κ Coupon M :=
  StepLayout.ofPlaces F.strandChart (F.stateStrand col) F.squareChart (F.stateSquare L)
    (F.statePlace L) (F.bijective_statePlace L)

/-- A state is laid out. -/
theorem isLaidOut_stateLayout : (F.stateLayout L).IsLaidOut (𝓡 3) :=
  StepLayout.isLaidOut_ofPlaces _
    (fun i => by
      have hφ : IsPositiveEmbedding o (F.strandChart i) := by
        rcases i with h | x
        exacts [F.isPositiveEmbedding_mid _, F.isPositiveEmbedding_star _]
      exact ⟨hφ.2.1, hφ.1.injective, fun p => (hφ.bijective_mfderiv p).1⟩)
    (fun c => by
      have hφ : IsPositiveEmbedding o (F.squareChart c) := by
        rcases c with e | x | v
        exacts [F.isPositiveEmbedding_mid _, F.isPositiveEmbedding_star _,
          F.isPositiveEmbedding_star _]
      exact ⟨hφ.2.1, hφ.1.injective, fun p => (hφ.bijective_mfderiv p).1⟩)
    F.strand_ne_strand (F.square_ne_square L) (F.strand_ne_square L) (F.statePlace_spec L)

/-- The graph of a state. -/
def stateGraph : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) M :=
  StepLayout.graph (F.isLaidOut_stateLayout L)

/-- The picture of a state. -/
theorem ofGraph_stateGraph : RibbonPicture.ofGraph (F.stateGraph L).1 =
    layoutPicture F.strandChart (F.stateStrand col) F.squareChart (F.stateSquare L) :=
  (StepLayout.ofGraph_graph_eq _).trans (StepLayout.layoutPicture_ofPlaces _)

end Canon.Skein.GraphModel.SpanningFrame
