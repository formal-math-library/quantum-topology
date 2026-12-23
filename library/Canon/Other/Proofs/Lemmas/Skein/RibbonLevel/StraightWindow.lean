import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.AdjacentPlan
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.PairWindow

/-!
# Windows round two adjacent vertices at one height

When the two ends of a segment are alone at one height and the segment and its neighbours have
almost one direction, the layout gives a good model. In a short window at a near time the lines of
the models on a path to a flat one stay apart, and only the segments through the common height
and the three of the pair pass the window.

## Main definitions

* `Canon.Skein.RibbonLevel.Shape.IsMiddle`: a segment between two vertices with two neighbours.
* `Canon.Skein.RibbonLevel.Layout.pairModel`: the model of a layout.
* `Canon.Skein.RibbonLevel.Layout.pairPlan`: the plan of a model.
* `Canon.Skein.RibbonLevel.Layout.IsStraightWindow`: windows in which models carry the plans.

## Main results

* `Canon.Skein.RibbonLevel.Layout.IsFamily.exists_straightWindow`: near a meeting of the ends of
  one segment there are such windows.
-/

noncomputable section

open Set Filter
open scoped Topology RealInnerProductSpace

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

theorem linePoint_neg (c : ℝ × ℝ) (a : ℝ) (d f g : Point) :
    linePoint c a (-d) f g = linePoint c a d f g := by
  funext x y
  simp [linePoint, slope_neg, horizontalPart_neg]

theorem linePoint_eq_otherLine (c : ℝ × ℝ) (a h : ℝ) (d f g : Point) :
    linePoint c a d f g =
      otherLine h (linePoint c a d f g h h, (slope d, horizontalPart d g)) := by
  funext x y
  simp only [otherLine, linePoint, horizontalPart_add_smul]
  refine congrArg₂ Prod.mk ?_ ?_ <;> module

theorem _root_.ContinuousAt.linePoint {X : Type*} [TopologicalSpace X] {c : X → ℝ × ℝ}
    {a x y : X → ℝ} {d f g : X → Point} {z : X} (hc : ContinuousAt c z) (ha : ContinuousAt a z)
    (hd : ContinuousAt d z) (hne : d z 1 ≠ 0) (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (hx : ContinuousAt x z) (hy : ContinuousAt y z) :
    ContinuousAt (fun t => RibbonLevel.linePoint (c t) (a t) (d t) (f t) (g t) (x t) (y t)) z := by
  simp only [RibbonLevel.linePoint, horizontalPart_eq_slope]
  have hs := hd.slope hne
  have hF := hf.add ((hy.sub ha).smul hg)
  exact (hc.add ((hx.sub ha).smul hs)).prodMk ((continuous_planeCoords.continuousAt.comp hF).sub
    (((PiLp.continuous_apply 2 _ 1).continuousAt.comp hF).smul hs))

namespace Shape

/-- The departing segment of `u` arrives at `v`, and the outer nodes of its neighbours are other
ones. -/
structure IsMiddle (u v : Fin S.numVertices) : Prop where
  ne : u ≠ v
  segmentAt_eq : S.segmentAt v true = S.segmentAt u false
  first_ne : S.node (S.segmentAt u true) false ≠ .inl u ∧ S.node (S.segmentAt u true) false ≠ .inl v
  last_ne : S.node (S.segmentAt v false) true ≠ .inl u ∧ S.node (S.segmentAt v false) true ≠ .inl v

namespace IsMiddle

variable {u v : Fin S.numVertices} (H : S.IsMiddle u v)
include H

theorem first_ne_middle : S.segmentAt u true ≠ S.segmentAt u false := fun e =>
  H.first_ne.1 (e ▸ S.node_segmentAt u false)

theorem last_ne_middle : S.segmentAt v false ≠ S.segmentAt u false := fun e =>
  H.last_ne.2 (e ▸ H.segmentAt_eq ▸ S.node_segmentAt v true)

theorem first_ne_last : S.segmentAt u true ≠ S.segmentAt v false := fun e =>
  H.first_ne.2 (e ▸ S.node_segmentAt v false)

omit H in
/-- A segment other than those at a vertex has other nodes. -/
theorem node_ne {w : Fin S.numVertices} {m : Fin S.numSegments} (h₁ : m ≠ S.segmentAt w true)
    (h₂ : m ≠ S.segmentAt w false) (b : Bool) : S.node m b ≠ .inl w := fun e => by
  rw [S.node_eq_inl_iff] at e
  cases b
  exacts [h₂ e.symm, h₁ e.symm]

end IsMiddle

end Shape

namespace Layout

variable {L : Layout S} {u v : Fin S.numVertices}

/-- How the framing changes along a segment for one unit of height. -/
def frameRate (L : Layout S) (k : Fin S.numSegments) : Point :=
  (L.dir k 1)⁻¹ • (L.frame k true - L.frame k false)

/-- A segment that is not horizontal is the line through either of its nodes. -/
theorem levelPoint_eq_linePoint {k : Fin S.numSegments} (hd : L.dir k 1 ≠ 0) (b : Bool) :
    L.levelPoint k = linePoint (planeCoords (L.pos (S.node k b))) (L.pos (S.node k b) 1) (L.dir k)
      (L.frame k b) (L.frameRate k) := by
  funext x y
  refine Prod.ext ?_ ?_
  · have e := L.levelPoint_fst_node hd b x
    simp only [linePoint, ← e]
    have := L.levelPoint_fst_sub k x (L.pos (S.node k b) 1) y x
    rw [sub_eq_iff_eq_add'] at this
    exact this
  · simp only [linePoint, levelPoint, frameRate, frameAt]
    congr 1
    have e : L.pos (S.node k true) 1 = L.pos (S.node k false) 1 + L.dir k 1 := by
      rw [dir_apply_one]; ring
    cases b
    · rw [paramAt, div_eq_mul_inv]
      module
    · have e' : L.paramAt k y = (y - L.pos (S.node k true) 1) * (L.dir k 1)⁻¹ + 1 := by
        rw [paramAt, e]
        field_simp
        ring
      rw [e']
      module

/-- The model of a layout at two vertices and the segments `q`, seen at the height `h`. -/
def pairModel (L : Layout S) (u v : Fin S.numVertices) (h : ℝ) (q : Fin S.numSegments → Prop) :
    PairModel (Subtype q) :=
  ((planeCoords (L.vertex u).1, L.dir (S.segmentAt u true), (L.vertex u).2,
      L.frameRate (S.segmentAt u true)),
    (planeCoords (L.vertex v).1, -L.dir (S.segmentAt v false), (L.vertex v).2,
      L.frameRate (S.segmentAt v false)),
    fun i => (linePoint (planeCoords (L.pos (S.node i.1 false))) (L.pos (S.node i.1 false) 1)
        (L.dir i.1) (L.frame i.1 false) (L.frameRate i.1) h h,
      (slope (L.dir i.1), horizontalPart (L.dir i.1) (L.frameRate i.1))))

open Classical in
/-- The plan of a model with the vertices at the heights `a` and `b`. -/
def pairPlan (u v : Fin S.numVertices) {q : Fin S.numSegments → Prop} (h : ℝ)
    (M : PairModel (Subtype q)) (a b : ℝ) : LevelPlan S := fun m =>
  if m = S.segmentAt u true then M.armA.line a
  else if m = S.segmentAt u false then middleLine M.armA M.armB a b
  else if m = S.segmentAt v false then M.armB.line b
  else if hm : q m then otherLine h (M.others ⟨m, hm⟩) else 0

section Plan

variable {q : Fin S.numSegments → Prop} {h a b : ℝ} {M : PairModel (Subtype q)}

theorem pairPlan_first : pairPlan u v h M a b (S.segmentAt u true) = M.armA.line a := by
  simp [pairPlan]

theorem pairPlan_middle (H : S.IsMiddle u v) :
    pairPlan u v h M a b (S.segmentAt u false) = middleLine M.armA M.armB a b := by
  simp [pairPlan, H.first_ne_middle.symm]

theorem pairPlan_last (H : S.IsMiddle u v) :
    pairPlan u v h M a b (S.segmentAt v false) = M.armB.line b := by
  simp [pairPlan, H.first_ne_last.symm, H.last_ne_middle]

theorem pairPlan_rest {i : Subtype q} (h₁ : i.1 ≠ S.segmentAt u true)
    (h₂ : i.1 ≠ S.segmentAt u false) (h₃ : i.1 ≠ S.segmentAt v false) :
    pairPlan u v h M a b i.1 = otherLine h (M.others i) := by
  simp [pairPlan, h₁, h₂, h₃, i.2]

/-- The plan of the model of a layout is the layout. -/
theorem pairPlan_pairModel (H : S.IsMiddle u v) {m : Fin S.numSegments} (hd : L.dir m 1 ≠ 0)
    (hm : m = S.segmentAt u true ∨ m = S.segmentAt u false ∨ m = S.segmentAt v false ∨ q m) :
    pairPlan u v h (L.pairModel u v h q) (L.height (.inl u)) (L.height (.inl v)) m =
      L.levelPoint m := by
  rw [L.height_eq, L.height_eq]
  by_cases h₁ : m = S.segmentAt u true
  · subst h₁
    rw [pairPlan_first, L.levelPoint_eq_linePoint hd true, S.node_segmentAt]
    simp [Arm.line, pairModel, Shape.frame_eq_vertex (S.node_segmentAt u true), pos,
      Shape.eventNode]
  by_cases h₂ : m = S.segmentAt u false
  · subst h₂
    rw [pairPlan_middle H, L.levelPoint_eq_linePoint hd false, S.node_segmentAt]
    have hv := S.node_segmentAt v true
    rw [H.segmentAt_eq] at hv
    have hk : L.dir (S.segmentAt u false) = (L.vertex v).1 - (L.vertex u).1 := by
      simp [dir, hv, S.node_segmentAt, pos]
    have e : liftPoint (planeCoords (L.vertex v).1 - planeCoords (L.vertex u).1)
        ((L.vertex v).1 1 - (L.vertex u).1 1) = L.dir (S.segmentAt u false) :=
      eq_of_planeCoords_eq (by simp [hk]) (by simp [hk])
    simp [middleLine, pairModel, pos, Shape.eventNode, e, frameRate,
      Shape.frame_eq_vertex (S.node_segmentAt u false), Shape.frame_eq_vertex hv]
    congr 2
    simp [hk]
  by_cases h₃ : m = S.segmentAt v false
  · subst h₃
    rw [pairPlan_last H, L.levelPoint_eq_linePoint hd false, S.node_segmentAt]
    simp [Arm.line, pairModel, linePoint_neg, Shape.frame_eq_vertex (S.node_segmentAt v false),
      pos, Shape.eventNode]
  · have hq := ((hm.resolve_left h₁).resolve_left h₂).resolve_left h₃
    rw [show m = (⟨m, hq⟩ : Subtype q).1 from rfl, pairPlan_rest h₁ h₂ h₃,
      L.levelPoint_eq_linePoint hd false]
    exact (linePoint_eq_otherLine _ _ _ _ _ _).symm

end Plan

/-- At the common height of the ends of a segment with almost aligned neighbours, alone there,
the layout has a good model whose arms point towards each other. -/
theorem IsMeeting.exists_isMiddle (hL : L.IsAdmissible) (hfine : L.IsFine)
    (hk : S.segmentAt v true = S.segmentAt u false) (hm : L.IsMeeting (.inl u) (.inl v)) :
    S.IsMiddle u v ∧
      (L.pairModel u v (L.height (.inl u))
          fun m => (L.pos (S.node m false) 1 - L.height (.inl u)) *
            (L.pos (S.node m true) 1 - L.height (.inl u)) < 0).IsGood
        (L.dir (S.segmentAt u true) 1) (-L.dir (S.segmentAt v false) 1) ∧
      0 < ⟪L.dir (S.segmentAt u true), liftPoint (planeCoords (L.vertex v).1 -
          planeCoords (L.vertex u).1) 0⟫ ∧
      0 < ⟪-L.dir (S.segmentAt v false), liftPoint (-(planeCoords (L.vertex v).1 -
          planeCoords (L.vertex u).1)) 0⟫ := by
  set h := L.height (.inl u) with hh
  have huv : u ≠ v := fun e => hm.ne (e ▸ rfl)
  set k := S.segmentAt u false with hkdef
  have hu : S.node k false = .inl u := S.node_segmentAt u false
  have hv : S.node k true = .inl v := hk ▸ S.node_segmentAt v true
  obtain ⟨n₁, n₂, -, -⟩ := hfine k u v hu hv
  have inner_pos : ∀ {x y : Point}, IsNarrow x y → 0 < ⟪x, y⟫ := fun hn =>
    lt_of_le_of_lt (by positivity) hn
  have hdk : L.dir k = (L.vertex v).1 - (L.vertex u).1 := by simp [dir, hu, hv, pos]
  have lift : liftPoint (planeCoords (L.vertex v).1 - planeCoords (L.vertex u).1) 0 = L.dir k :=
    eq_of_planeCoords_eq (by simp [hdk]) (by
      have := hm.height_eq
      simp only [height, Sum.elim_inl] at this
      simp [hdk, this])
  have lift' : liftPoint (-(planeCoords (L.vertex v).1 - planeCoords (L.vertex u).1)) 0 =
      -L.dir k := by rw [← lift, ← liftPoint_neg, neg_zero]
  have p₁ := inner_pos n₁
  have p₂ := inner_pos n₂
  have H : S.IsMiddle u v := by
    refine ⟨huv, hk, ⟨fun e => ?_, fun e => ?_⟩, ⟨fun e => ?_, fun e => ?_⟩⟩
    · have := hL.end_unique (e.trans (S.node_segmentAt u true).symm); simp at this
    · have e' : L.dir (S.segmentAt u true) = -L.dir k := by
        rw [hdk]
        simp [dir, e, S.node_segmentAt, pos]
      rw [e', inner_neg_left] at p₁
      linarith [real_inner_self_nonneg (x := L.dir k)]
    · have e' : L.dir (S.segmentAt v false) = -L.dir k := by
        rw [hdk]
        simp [dir, e, S.node_segmentAt, pos]
      rw [e', inner_neg_right] at p₂
      linarith [real_inner_self_nonneg (x := L.dir k)]
    · have := hL.end_unique ((S.node_segmentAt v false).trans e.symm); simp at this
  have off : ∀ n : S.Node, n ≠ .inl u → n ≠ .inl v → L.pos n 1 ≠ h := by
    intro n hnu hnv
    obtain ⟨c, rfl⟩ | ⟨i, rfl⟩ := S.exists_eventNode_or_end n
    · rw [← L.height_eq]
      exact hm.height_ne (fun e => hnu (by rw [e]; rfl)) fun e => hnv (by rw [e]; rfl)
    · have := hL.height_mem (.inl u)
      rw [← hh, mem_Ioo] at this
      rcases i with i | j <;> simp [pos] <;> linarith
  have s₀ : L.dir (S.segmentAt u true) 1 ≠ 0 := fun e => off _ H.first_ne.1 H.first_ne.2 (by
    rw [dir_apply_one, S.node_segmentAt, sub_eq_zero] at e
    exact e.symm)
  have s₂ : L.dir (S.segmentAt v false) 1 ≠ 0 := fun e => off _ H.last_ne.1 H.last_ne.2 (by
    rw [dir_apply_one, S.node_segmentAt, sub_eq_zero] at e
    rw [e, hh, hm.height_eq]
    rfl)
  refine ⟨H, ⟨?_, ⟨fun i j e => ?_, fun i => ?_⟩, fun i x hx e => ?_, ⟨?_, fun α hα => ?_⟩,
    ⟨?_, fun α hα => ?_⟩, fun x hx => ?_⟩, by rwa [lift],
    by rwa [lift', inner_neg_neg, real_inner_comm]⟩
  · show planeCoords (L.vertex v).1 - planeCoords (L.vertex u).1 ≠ 0
    exact sub_ne_zero.2 fun e => huv (Sum.inl_injective (hL.pos_injective
      (eq_of_planeCoords_eq (p := L.pos (.inl u)) (q := L.pos (.inl v)) e.symm hm.height_eq)))
  · have line : ∀ i : L.Crossing h, (L.pairModel u v h fun m =>
        (L.pos (S.node m false) 1 - h) * (L.pos (S.node m true) 1 - h) < 0).others i =
        (L.levelPoint i.1 h h, (slope (L.dir i.1), horizontalPart (L.dir i.1) (L.frameRate i.1))) :=
      fun i => by rw [L.levelPoint_eq_linePoint (L.reaches_of_crossing i).2 false]; rfl
    simp only [line] at e
    rcases hL.eq_or_node_eq (L.reaches_of_crossing i) (L.reaches_of_crossing j) e with
      e' | ⟨b, -, -, hb⟩
    · exact Subtype.ext e'
    · have := i.2
      cases b <;> simp [hb] at this
  · show (linePoint _ _ _ _ _ h h).2 ≠ 0
    rw [← L.levelPoint_eq_linePoint (L.reaches_of_crossing i).2 false]
    exact hL.levelPoint_snd_ne_zero (L.reaches_of_crossing i) h
  · have hd := (L.reaches_of_crossing i).2
    change (linePoint _ _ _ _ _ h h).1 = planeCoords (L.vertex u).1 +
      x • (planeCoords (L.vertex v).1 - planeCoords (L.vertex u).1) at e
    rw [← L.levelPoint_eq_linePoint hd false] at e
    have e' : L.point i.1 (L.paramAt i.1 h) = L.point k x := by
      refine eq_of_planeCoords_eq (e.trans ?_) ?_
      · simp [point, hu, pos, hdk]
      · rw [L.point_paramAt_one hd]
        simp [point, hu, pos, hdk, hh, height]
        have := hm.height_eq
        simp only [height, Sum.elim_inl] at this
        rw [this]; simp
    rcases hL.embedded i.1 k _ (L.paramAt_mem (L.reaches_of_crossing i)) x hx e' with
      ⟨hik, -⟩ | ⟨b, _, hb, -, -⟩
    · have := i.2
      rw [hik] at this
      simp [hu, hh, pos, height] at this
    · have := i.2
      have e₁ := L.point_paramAt_one hd h
      cases b <;> simp [hb] at e₁ <;> simp [e₁] at this
  · exact mul_self_pos.2 s₀
  · show LinearIndependent ℝ ![_ + α • liftPoint (planeCoords (L.vertex v).1 -
      planeCoords (L.vertex u).1) 0, _]
    rw [lift]
    exact hL.independent_turn u α hα
  · simpa [pairModel] using mul_self_pos.2 s₂
  · show LinearIndependent ℝ ![_ + α • liftPoint (-(planeCoords (L.vertex v).1 -
      planeCoords (L.vertex u).1)) 0, _]
    rw [lift']
    have h' := LinearIndependent.pair_iff.1
      (hL.independent_turn v (1 - α) ⟨by linarith [hα.2], by linarith [hα.1]⟩)
    refine LinearIndependent.pair_iff.2 fun x y e => ?_
    obtain ⟨hx, hy⟩ := h' (-x) y (by rw [← e, hk]; simp only [pairModel]; module)
    exact ⟨neg_eq_zero.1 hx, hy⟩
  · show LinearIndependent ℝ ![liftPoint (planeCoords (L.vertex v).1 -
      planeCoords (L.vertex u).1) 0, (1 - x) • (L.vertex u).2 + x • (L.vertex v).2]
    rw [lift]
    simpa [frameAt, Shape.frame_eq_vertex hu, Shape.frame_eq_vertex hv] using
      hL.independent k x hx

/-- A window round the height `h` of a layout `L` near `L₀` in which the plans of the models `M`
are those of a straightening at two vertices. -/
structure IsStraightWindow (L₀ L : Layout S) (u v : Fin S.numVertices) (h w : ℝ)
    (M : ℝ → PairModel (L₀.Crossing h)) : Prop where
  admissible : L.IsAdmissible
  heights_eq : L₀.height (.inl u) = h ∧ L₀.height (.inl v) = h
  far : ∀ n, n ≠ .inl u → n ≠ .inl v → (L₀.pos n 1 < h ∧ L.pos n 1 < h - w) ∨
    (h < L₀.pos n 1 ∧ h + w < L.pos n 1)
  first_mem : L.height (.inl u) ∈ Ioo (h - w) (h + w)
  last_mem : L.height (.inl v) ∈ Ioo (h - w) (h + w)
  first_sign : 0 < L₀.dir (S.segmentAt u true) 1 * L.dir (S.segmentAt u true) 1
  last_sign : 0 < L₀.dir (S.segmentAt v false) 1 * L.dir (S.segmentAt v false) 1
  rest_sign : ∀ m : L₀.Crossing h, 0 < L₀.dir m.1 1 * L.dir m.1 1
  neg_one_lt : -1 < h - w
  lt_one : h + w < 1
  continuous_model : Continuous M
  tight : ∀ r, (M r).IsTight (L₀.dir (S.segmentAt u true) 1) (-L₀.dir (S.segmentAt v false) 1) h
    (L.height (.inl u)) (L.height (.inl v)) w
  model_zero : M 0 = L.pairModel u v h fun m =>
    (L₀.pos (S.node m false) 1 - h) * (L₀.pos (S.node m true) 1 - h) < 0

theorem continuousAt_pairModel {L : ℝ → Layout S} (hF : IsFamily L) {q : Fin S.numSegments → Prop}
    {h t : ℝ} (h₀ : (L t).dir (S.segmentAt u true) 1 ≠ 0)
    (h₂ : (L t).dir (S.segmentAt v false) 1 ≠ 0) (hq : ∀ i : Subtype q, (L t).dir i.1 1 ≠ 0) :
    ContinuousAt (fun s => (L s).pairModel u v h q) t := by
  have rate : ∀ k, (L t).dir k 1 ≠ 0 → ContinuousAt (fun s => (L s).frameRate k) t := fun k hk =>
    (((PiLp.continuous_apply 2 _ 1).comp (hF.continuous_dir k)).continuousAt.inv₀ hk).smul
      ((hF.continuous_frame k true).sub (hF.continuous_frame k false)).continuousAt
  have coords : ∀ n, Continuous fun s => planeCoords ((L s).pos n) := fun n =>
    continuous_planeCoords.comp (hF.continuous_pos n)
  refine ((coords (.inl u)).continuousAt.prodMk ((hF.continuous_dir _).continuousAt.prodMk
    ((hF.continuous_vertex u).snd.continuousAt.prodMk (rate _ h₀)))).prodMk
    (((coords (.inl v)).continuousAt.prodMk ((hF.continuous_dir _).neg.continuousAt.prodMk
    ((hF.continuous_vertex v).snd.continuousAt.prodMk (rate _ h₂)))).prodMk
    (continuousAt_pi.2 fun i => ?_))
  have hd := (hF.continuous_dir i.1).continuousAt (x := t)
  refine (ContinuousAt.linePoint (coords _).continuousAt
    ((PiLp.continuous_apply 2 _ 1).comp (hF.continuous_pos _)).continuousAt hd (hq i)
    (hF.continuous_frame _ _).continuousAt (rate _ (hq i)) continuousAt_const
    continuousAt_const).prodMk ((hd.slope (hq i)).prodMk ?_)
  simp only [horizontalPart_eq_slope]
  exact (continuous_planeCoords.continuousAt.comp (rate _ (hq i))).sub
    (((PiLp.continuous_apply 2 _ 1).continuousAt.comp (rate _ (hq i))).smul (hd.slope (hq i)))

/-- The part of the time of a path that lies in the unit interval. -/
def clamp (r : ℝ) : ℝ := max 0 (min r 1)

theorem clamp_mem (r : ℝ) : clamp r ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- Near a meeting of the two ends of a segment in a fine family there are short windows carried
by models that end at a flat one, the times near the meeting. -/
theorem IsFamily.exists_straightWindow {L : ℝ → Layout S} (hF : IsFamily L)
    (hL : ∀ t, (L t).IsAdmissible) {τ : ℝ} (hfine : (L τ).IsFine)
    (hk : S.segmentAt v true = S.segmentAt u false)
    (hm : (L τ).IsMeeting (.inl u) (.inl v)) :
    let h := (L τ).height (.inl u)
    let σ := (L τ).dir (S.segmentAt u true) 1
    let ρ := -(L τ).dir (S.segmentAt v false) 1
    S.IsMiddle u v ∧ ∃ (M : ℝ → ℝ → PairModel ((L τ).Crossing h)) (x₀ μ : ℝ)
      (o : Level ((L τ).Crossing h)), 0 < μ ∧ (Function.Injective fun i => (o i).1.1) ∧
      (∀ i, (o i).1.2 = 0 ∧ (o i).2 = drawnFrame ((L τ).segmentEnd i.1) ∧
        2 * μ < |(o i).1.1 - x₀|) ∧
      (∀ t, M t 1 = flatModel (x₀, 0) (μ, 0) σ ρ o) ∧
      ∀ᶠ w in 𝓝[>] (0 : ℝ), 4 * w < |σ| ∧ 4 * w < |ρ| ∧ ∀ᶠ t in 𝓝 τ,
        IsStraightWindow (L τ) (L t) u v h w (M t) ∧
          ∀ r, ContinuousAt (fun x : ℝ × ℝ => M x.1 x.2) (t, r) := by
  intro h σ ρ
  let q : Fin S.numSegments → Prop := fun m =>
    ((L τ).pos (S.node m false) 1 - h) * ((L τ).pos (S.node m true) 1 - h) < 0
  obtain ⟨H, good, hA, hB⟩ : S.IsMiddle u v ∧ ((L τ).pairModel u v h q).IsGood σ ρ ∧ _ ∧ _ :=
    hm.exists_isMiddle (hL τ) hfine hk
  refine ⟨H, ?_⟩
  obtain ⟨x₀, μ, o, ⟨γ, hγ⟩, hμ, hinj, ho⟩ := good.exists_joinedIn_flat hA hB
    (f := fun i => drawnFrame ((L τ).segmentEnd i.1)) fun i => drawnFrame_ne_zero _
  let M₀ : PairModel (Subtype q) := (L τ).pairModel u v h q
  let M : ℝ → ℝ → PairModel (Subtype q) := fun t r =>
    γ.extend (clamp r) + (1 - clamp r) • ((L t).pairModel u v h q - M₀)
  have sA : σ ≠ 0 := left_ne_zero_of_mul good.isGood_armA.1.ne'
  have sB : ρ ≠ 0 := left_ne_zero_of_mul good.isGood_armB.1.ne'
  refine ⟨M, x₀, μ, o, hμ, hinj, ho, fun t => by simp [M, clamp], ?_⟩
  -- the signs of the directions
  have cdir : ∀ k, Continuous fun t => (L τ).dir k 1 * (L t).dir k 1 := fun k =>
    continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp (hF.continuous_dir k))
  have nsign : ∀ᶠ t in 𝓝 τ,
      0 < (L τ).dir (S.segmentAt u true) 1 * (L t).dir (S.segmentAt u true) 1 ∧
      0 < (L τ).dir (S.segmentAt v false) 1 * (L t).dir (S.segmentAt v false) 1 ∧
      ∀ m : (L τ).Crossing h, 0 < (L τ).dir m.1 1 * (L t).dir m.1 1 :=
    (((cdir _).tendsto τ).eventually_const_lt (mul_self_pos.2 sA)).and <|
      (((cdir _).tendsto τ).eventually_const_lt (mul_self_pos.2 (neg_ne_zero.1 sB))).and <|
        eventually_all.2 fun m => ((cdir _).tendsto τ).eventually_const_lt
          (mul_self_pos.2 ((L τ).reaches_of_crossing m).2)
  have : ContinuousSMul ℝ (PairModel (Subtype q)) :=
    @Prod.continuousSMul _ _ _ _ _ _ _ _ inferInstance
      (@Prod.continuousSMul _ _ _ _ _ _ _ _ inferInstance inferInstance)
  have hmodel : ∀ t, ((L t).dir (S.segmentAt u true) 1 ≠ 0) →
      ((L t).dir (S.segmentAt v false) 1 ≠ 0) → (∀ m : Subtype q, (L t).dir m.1 1 ≠ 0) →
      ∀ r, ContinuousAt (fun x : ℝ × ℝ => M x.1 x.2) (t, r) := fun t h₀ h₂ hq r => by
    have hc : Continuous fun x : ℝ × ℝ => clamp x.2 := by unfold clamp; fun_prop
    exact (γ.continuous_extend.comp hc).continuousAt.add
      ((continuous_const.sub hc).continuousAt.smul
        ((ContinuousAt.comp (x := (t, r)) (continuousAt_pairModel hF h₀ h₂ hq)
          continuousAt_fst).sub continuousAt_const))
  have hne : ∀ m : Subtype q, (L τ).dir m.1 1 ≠ 0 := fun m => ((L τ).reaches_of_crossing m).2
  -- tight near the time and the height
  have tight : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, τ), ∀ r ∈ Icc (0 : ℝ) 1,
      (M z.2 r).IsTight σ ρ h ((L z.2).height (.inl u)) ((L z.2).height (.inl v)) z.1 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
    have g : (γ.extend (clamp r)).IsGood σ ρ := by
      rw [Path.extend_apply _ (clamp_mem r)]
      exact hγ _
    have e : M τ r = γ.extend (clamp r) := by simp [M, M₀]
    have cont : ContinuousAt (fun x : (ℝ × ℝ) × ℝ =>
        ((M x.1.2 x.2, (L x.1.2).height (.inl u), (L x.1.2).height (.inl v)), x.1.1))
        ((0, τ), r) :=
      ((ContinuousAt.comp (f := fun x : (ℝ × ℝ) × ℝ => (x.1.2, x.2)) (x := ((0, τ), r))
          (hmodel τ sA (neg_ne_zero.1 sB) hne r) (by fun_prop)).prodMk
        (((hF.continuous_height _).comp (by fun_prop)).continuousAt.prodMk
          ((hF.continuous_height _).comp (by fun_prop)).continuousAt)).prodMk (by fun_prop)
    have key := g.eventually_isTight h
    rw [← e] at key
    have hv' : (L τ).height (.inl v) = h := hm.height_eq.symm
    exact cont.eventually
      (p := fun z => z.1.1.IsTight σ ρ h z.1.2.1 z.1.2.2 z.2) (by simpa only [hv'] using key)
  -- the other nodes
  have off : ∀ n : S.Node, n ≠ .inl u → n ≠ .inl v → (L τ).pos n 1 ≠ h := fun n hnu hnv => by
    obtain ⟨c, rfl⟩ | ⟨i, rfl⟩ := S.exists_eventNode_or_end n
    · rw [← (L τ).height_eq]
      exact hm.height_ne (fun e => hnu (by rw [e]; rfl)) fun e => hnv (by rw [e]; rfl)
    · have := (hL τ).height_mem (.inl u)
      rw [mem_Ioo] at this
      rcases i with i | j <;> simp [pos] <;> linarith
  have far : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, τ), ∀ n : S.Node, n ≠ .inl u → n ≠ .inl v →
      ((L τ).pos n 1 < h ∧ (L z.2).pos n 1 < h - z.1) ∨
        (h < (L τ).pos n 1 ∧ h + z.1 < (L z.2).pos n 1) := eventually_all.2 fun n => by
    by_cases hn : n ≠ .inl u ∧ n ≠ .inl v
    · have hc : Continuous fun z : ℝ × ℝ => (L z.2).pos n 1 :=
        ((PiLp.continuous_apply 2 _ 1).comp (hF.continuous_pos n)).comp continuous_snd
      rcases (off n hn.1 hn.2).lt_or_gt with hlt | hlt
      · filter_upwards [(isOpen_lt hc (continuous_const.sub continuous_fst)).mem_nhds
          (show (L τ).pos n 1 < h - (0, τ).1 by simpa using hlt)] with z hz _ _
        exact .inl ⟨hlt, hz⟩
      · filter_upwards [(isOpen_lt (continuous_const.add continuous_fst) hc).mem_nhds
          (show h + (0, τ).1 < (L τ).pos n 1 by simpa using hlt)] with z hz _ _
        exact .inr ⟨hlt, hz⟩
    · exact .of_forall fun z h₁ h₂ => absurd ⟨h₁, h₂⟩ hn
  have inside := (hL τ).height_mem (.inl u)
  have small : ∀ᶠ w in 𝓝[>] (0 : ℝ), 4 * w < |σ| ∧ 4 * w < |ρ| ∧ -1 < h - w ∧ h + w < 1 ∧
      (0 : ℝ) < w := by
    have lt : ∀ {f : ℝ → ℝ} {c : ℝ}, Continuous f → f 0 < c → ∀ᶠ w in 𝓝[>] (0 : ℝ), f w < c :=
      fun hf hc => ((hf.tendsto 0).eventually_lt_const hc).filter_mono nhdsWithin_le_nhds
    refine (lt (by fun_prop) (by simpa using sA)).and <| (lt (by fun_prop) (by simpa using sB)).and
      <| ?_
    filter_upwards [lt (f := fun w : ℝ => -h + w) (c := 1) (by fun_prop) (by linarith [inside.1]),
      lt (f := fun w : ℝ => h + w) (c := 1) (by fun_prop) (by linarith [inside.2]),
      self_mem_nhdsWithin] with w h₁ h₂ h₃
    exact ⟨by linarith, h₂, h₃⟩
  have both := ((tight.and far).filter_mono
    (le_of_eq nhds_prod_eq.symm)).curry.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  filter_upwards [small, both] with w ⟨w₁, w₂, w₃, w₄, w₀⟩ hw
  refine ⟨w₁, w₂, ?_⟩
  have win : ∀ a : S.EventNode, (L τ).height a = h →
      ∀ᶠ t in 𝓝 τ, (L t).height a ∈ Ioo (h - w) (h + w) := fun a ha =>
    ((hF.continuous_height a).tendsto τ).eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hw, nsign, win _ rfl, win _ hm.height_eq.symm] with t ⟨T, F⟩ ⟨n₀, n₂, nq⟩ a b
  have cont := hmodel t (right_ne_zero_of_mul n₀.ne') (right_ne_zero_of_mul n₂.ne')
    fun m => right_ne_zero_of_mul (nq m).ne'
  refine ⟨⟨hL t, ⟨rfl, hm.height_eq.symm⟩, F, a, b, n₀, n₂, nq, w₃, w₄,
    continuous_iff_continuousAt.2 fun r =>
    (cont r).comp (continuousAt_const.prodMk continuousAt_id), fun r => ?_, ?_⟩, cont⟩
  · have : M t r = M t (clamp r) := by simp [M, clamp]
    rw [this]
    exact T _ (clamp_mem r)
  · show M t 0 = _
    simp [M, clamp, M₀]
    rfl

end Layout

end Canon.Skein.RibbonLevel

end
