import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ClosedUp
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.DrawingSlabs

/-!
# The drawing of the model graph

Seen from the eye the model graph shows its word. A picture that differs from that of the graph
only between two heights below the maxima of the points, and shows slices `mid` there, shows the
word with these slices put in.

## Main results

* `Canon.JohnsonModel.isWordPicture_word`: the word is what a picture shows.
* `Canon.JohnsonModel.exists_isDrawing`: the graph is isotopic to a drawing of its diagram.
-/

noncomputable section

open Real Set
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

universe u v

open StandardSurface (holeAbscissa)
open Skein (RibbonPicture SpacePicture IsSlice IsWordPicture IsDrawing flatCoupon)
open SlicedTangle (Slice)
open Layout (bottom)

variable {l : Layout} {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

variable {C : Colouring l κ} {B : Boxes C Coupon} (hP : (pieces C B).IsValid)

/-- The branches in the upper half of the zone of the pair. -/
lemma branch_of_mem_pairZone {x : Strand l} {h : ℝ}
    (hh : h ∈ Icc (holeAbscissa l.pair + 13 / 10) (holeAbscissa l.pair + 8 / 5))
    (hx : h ∈ Icc (branch C x).lo (branch C x).hi) :
    ∃ j s m, x = .leg j s m ∧
      (j.1 = l.pair ∧ h ≤ l.upperBottom m ∨
        j ∈ holes l (l.pair + 1) l.genus ∧ l.upperTop m ≤ h) := by
  rcases branch_of_mem_zone C (i := l.pair) ⟨by linarith [hh.1], hh.2⟩ hx with
    ⟨j, s, m, rfl, hij, hside, hpair⟩ | ⟨b, j, rfl, hj⟩
  · refine ⟨j, s, m, rfl, ?_⟩
    rcases hij.lt_or_eq with h' | h'
    · rcases hside le_rfl with e | ⟨-, e⟩
      · omega
      · exact .inr ⟨mem_holes.2 ⟨h', j.2⟩, e⟩
    · exact .inl ⟨h'.symm, hpair h'.symm⟩
  · have := hx.2
    simp only [branch, hj] at this
    linarith [Layout.sqrt_two_mem.2, hh.1]

variable (C) in
lemma upperLeg_span {m : Bool} {y : Strand l}
    (hy : y ∈ sideStrands m (holes l (l.pair + 1) l.genus) 0) :
    (branch C y).lo = l.upperTop m ∧ holeAbscissa l.pair + 2 < (branch C y).hi := by
  rcases mem_sideStrands.1 hy with ⟨j, hj, u, rfl⟩ | ⟨j, hj, -⟩
  · have h := (mem_holes.1 hj).1
    refine ⟨?_, l.lt_endHeight (show l.pair < j.1 by omega) m⟩
    simp only [branch, Layout.startHeight, if_neg (show ¬j.1 ≤ l.pair by omega)]
  · exact absurd hj (Nat.not_lt_zero _)

variable (C) in
lemma pairLeg_span (s m : Bool) :
    (branch C (.leg ⟨l.pair, l.pair_lt⟩ s m)).lo = Layout.lowerTop m ∧
      (branch C (.leg ⟨l.pair, l.pair_lt⟩ s m)).hi = l.upperBottom m := by
  simp [branch, Layout.startHeight, Layout.endHeight]

variable (C) in
/-- The two legs of the pair stay in their order. -/
lemma point_pairLeg_lt (h : ℝ) :
    (branch C (.leg ⟨l.pair, l.pair_lt⟩ false false)).point h 0 <
        (branch C (.leg ⟨l.pair, l.pair_lt⟩ true false)).point h 0 ∧
      (branch C (.leg ⟨l.pair, l.pair_lt⟩ true true)).point h 0 <
        (branch C (.leg ⟨l.pair, l.pair_lt⟩ false true)).point h 0 := by
  have h1 := fun m => l.legAbscissa_false_lt_true (m := m) (h := h) l.pair_lt (.inr rfl)
  simp only [← fold_branch_leg C ⟨l.pair, l.pair_lt⟩] at h1
  exact ⟨by simpa [fold] using h1 false, by simpa [fold] using h1 true⟩

include hP in
/-- The circle of the pair and the upper coupons, below what follows them. -/
theorem isWordPicture_pairWord {w : List (Slice κ Coupon)} {s : List (TangleEnd κ)} {top : ℝ}
    (htop : bottom (l.pair + 1) < top)
    (hw : IsWordPicture (RibbonPicture.ofGraph hP.toGraph) w
      (Colouring.rowEnds C.upperEnds) (bottom (l.pair + 1)) top) :
    IsWordPicture (RibbonPicture.ofGraph hP.toGraph)
      (circleWord C ⟨l.pair, l.pair_lt⟩ [] ++ ([⟨[], .coupon B.upper,
        Colouring.mirrorEnds C.middleEnds⟩, ⟨C.upperEnds, .coupon B.upperMirror, []⟩] ++ w))
      s (bottom l.pair) top := by
  set p : Fin l.genus := ⟨l.pair, l.pair_lt⟩
  set U := sideStrands false (holes l (l.pair + 1) l.genus) 0
  set U' := (sideStrands true (holes l (l.pair + 1) l.genus) 0).reverse
  have hrow : ((U ++ [Strand.leg p false false, .leg p true false]) ++
      ([Strand.leg p true true, .leg p false true] ++ U')).Pairwise (Before C) := by
    have h := pairwise_rowStrands (C := C) (pairwise_holes (l := l) (a := l.pair) (b := l.genus)) 0
    rw [holes_eq_append_singleton l.pair_lt l.pair_lt] at h
    simpa [rowStrands, sideStrands, U, U', p] using h
  obtain ⟨hA, hA', hAA'⟩ := List.pairwise_append.1 hrow
  obtain ⟨hU, hS, hUS⟩ := List.pairwise_append.1 hA
  obtain ⟨hS', hU', -⟩ := List.pairwise_append.1 hA'
  have hc := Layout.three_le_holeAbscissa l.pair
  have := four_le_centre l
  have hz : l.zoneTop l.pair = l.pair + 1 := by simp [Layout.zoneTop]
  rw [Layout.bottom_succ] at htop hw
  have e : ([] : List (TangleEnd κ)) = C.legPairs (holes l (p.1 + 1) (l.zoneTop p)) := by
    show _ = C.legPairs (holes l (l.pair + 1) (l.zoneTop l.pair))
    rw [hz, holes_eq_nil le_rfl]
    rfl
  conv in circleWord C p [] => rw [e]
  refine isWordPicture_circleWord hP isCircleTop_pair (by linarith)
    ⟨holeAbscissa l.pair + 1485 / 1000, ⟨by linarith, by linarith⟩, ?_,
      holeAbscissa l.pair + 8 / 5, ⟨by linarith, htop⟩, ?_, ?_⟩
  · refine isSlice_box hP 2 (o := !₂[-2, l.upperBottom false, 0]) (w := 7 / 10) (h := 3 / 100) rfl
      (box := B.upper) rfl (L := []) (R := [Strand.leg p true true, .leg p false true])
      (S := [Strand.leg p false false, .leg p true false]) (T := U) (by norm_num) (by norm_num)
      (by simp [Layout.upperBottom]; norm_num) (by simp [Layout.upperBottom]; linarith) rfl ?_ ?_ ?_
      (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) hS' (by simp) (fun z hz y hy => ?_)
      ?_ hU ?_ ?_ (by simp) ?_
    · simp [branch, Colouring.middleEnds, Colouring.mirrorEnds, p]
    · simp [branch, Colouring.middleEnds, p]
    · rw [tips_spine, C.upperEnds_eq]
      simp
    · obtain ⟨u, rfl⟩ : ∃ u, y = .leg p u true := by
        simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> exact ⟨_, rfl⟩
      rw [(pairLeg_span C _ _).1, (pairLeg_span C _ _).2]
      norm_num [Layout.lowerTop, Layout.upperBottom]
      linarith
    · obtain ⟨u, rfl⟩ : ∃ u, y = .leg p u false := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> exact ⟨_, rfl⟩
      rw [(pairLeg_span C _ _).1, (pairLeg_span C _ _).2]
      norm_num [Layout.lowerTop]
      linarith
    · rw [(upperLeg_span C hy).1]
      refine ⟨?_, by linarith [(upperLeg_span C hy).2]⟩
      simp [Layout.upperTop, Layout.upperBottom]
      ring
    · refine hAA' z ?_ y (List.mem_append_left _ hy)
      simp only [List.mem_append] at hz ⊢
      exact hz.symm
    · exact List.pairwise_pair.2 fun v _ => (point_pairLeg_lt C v).1
    · intro y v hv hy
      obtain ⟨j, u, m, rfl, ⟨hj, -⟩ | ⟨hj, hlo⟩⟩ :=
        branch_of_mem_pairZone ⟨hv.1, hv.2.trans (by linarith)⟩ hy
      · obtain rfl : j = p := Fin.ext hj
        cases u <;> cases m <;> simp
      · cases m
        · exact .inr (.inl (List.mem_append_right _ (mem_sideStrands.2 (.inl ⟨j, hj, u, rfl⟩))))
        · norm_num [Layout.upperTop] at hlo
          linarith [hv.2]
    · intro d hd q hq hv
      rcases couponSquare_mem (l := l) d hq with ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩ | ⟨rfl, -⟩ | ⟨rfl, h, -⟩
      · linarith [h.2, hv.1, (Layout.lowerTop_mem false).2]
      · linarith [h.2, hv.1, (Layout.lowerTop_mem true).2]
      · exact hd rfl
      · norm_num [Layout.upperBottom] at h
        linarith [h.1, hv.2]
    · intro y hy v hv
      have hy' : y ∈ sideStrands true (holes l l.pair l.genus) 0 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        refine mem_sideStrands.2 (.inl ⟨p, mem_holes.2 ⟨le_rfl, l.pair_lt⟩, ?_⟩)
        rcases hy with rfl | rfl <;> exact ⟨_, rfl⟩
      simp only [Matrix.cons_val] at hv ⊢
      have h1 : v ∈ Icc (branch C y).lo (branch C y).hi := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> rw [(pairLeg_span C _ _).1, (pairLeg_span C _ _).2] <;>
          norm_num [Layout.lowerTop, Layout.upperBottom] at hv ⊢ <;>
          constructor <;> linarith [hv.1, hv.2]
      have := (fold_le_centre hy' h1).1
      simp only [fold, cond_true] at this
      linarith
  · refine isSlice_box hP 3 (o := !₂[2 * l.centre + 13 / 10, l.upperBottom true, Layout.depth])
      (w := 7 / 10) (h := 3 / 100) rfl (box := B.upperMirror) rfl (L := U) (R := [])
      (S := [Strand.leg p true true, .leg p false true]) (T := U') (by norm_num) (by norm_num)
      (by simp [Layout.upperBottom]; norm_num) (by simp [Layout.upperBottom]; linarith) ?_ rfl ?_ ?_
      (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) (by simpa using hU)
      (fun y hy z hz => hAA' y (List.mem_append_left _ hy) z hz) (by simp) ?_ hU' ?_ ?_ ?_ (by simp)
    · rw [tips_spine, C.upperEnds_eq]
      simp
    · simp [branch, Colouring.middleEnds, Colouring.mirrorEnds, p]
    · rw [tips_mirror, C.upperEnds_eq]
      simp
    · rw [List.append_nil] at hy
      rw [(upperLeg_span C hy).1]
      refine ⟨?_, by linarith [(upperLeg_span C hy).2]⟩
      norm_num [Layout.upperTop]
    · obtain ⟨u, rfl⟩ : ∃ u, y = .leg p u true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> exact ⟨_, rfl⟩
      rw [(pairLeg_span C _ _).1, (pairLeg_span C _ _).2]
      norm_num [Layout.lowerTop]
      linarith
    · rw [(upperLeg_span C (List.mem_reverse.1 hy)).1]
      refine ⟨?_, by linarith [(upperLeg_span C (List.mem_reverse.1 hy)).2]⟩
      simp [Layout.upperTop, Layout.upperBottom]
      ring
    · exact List.pairwise_pair.2 fun v _ => (point_pairLeg_lt C v).2
    · intro y v hv hy
      obtain ⟨j, u, m, rfl, ⟨hj, hle⟩ | ⟨hj, -⟩⟩ :=
        branch_of_mem_pairZone ⟨le_trans (by linarith) hv.1, hv.2⟩ hy
      · obtain rfl : j = p := Fin.ext hj
        cases m
        · norm_num [Layout.upperBottom] at hle
          linarith [hv.1]
        · cases u <;> simp
      · cases m
        · exact .inl (mem_sideStrands.2 (.inl ⟨j, hj, u, rfl⟩))
        · exact .inr (.inl (List.mem_append_right _
            (List.mem_reverse.2 (mem_sideStrands.2 (.inl ⟨j, hj, u, rfl⟩)))))
    · intro d hd q hq hv
      rcases couponSquare_mem (l := l) d hq with ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩ | ⟨rfl, -⟩
      · linarith [h.2, hv.1, (Layout.lowerTop_mem false).2]
      · linarith [h.2, hv.1, (Layout.lowerTop_mem true).2]
      · norm_num [Layout.upperTop] at h
        linarith [h.2, hv.1]
      · exact hd rfl
    · intro y hy v hv
      simp only [Matrix.cons_val] at hv ⊢
      obtain ⟨h3, h4⟩ := upperLeg_span C hy
      have := (fold_le_centre (C := C) hy (h := v) ⟨by
        rw [h3]; norm_num [Layout.upperTop, Layout.upperBottom] at hv ⊢; linarith [hv.1], by
        norm_num [Layout.upperBottom] at hv; linarith [hv.2]⟩).1
      simp only [fold, cond_false] at this
      linarith
  · simpa [Slice.tgt, SlicedTangle.Generator.tgt, Colouring.rowEnds] using hw

include hP in
/-- Above the maxima of the points the picture shows the rest of the word. -/
theorem isWordPicture_upperWord :
    IsWordPicture (RibbonPicture.ofGraph hP.toGraph)
      (pointCaps C l.points ++ (handlesWord C 0 (l.pair + 1) l.pair ++
        (circleWord C ⟨l.pair, l.pair_lt⟩ [] ++ ([⟨[], .coupon B.upper,
          Colouring.mirrorEnds C.middleEnds⟩, ⟨C.upperEnds, .coupon B.upperMirror, []⟩] ++
            handlesWord C (l.pair + 1) l.genus l.genus))))
      (Colouring.rowEnds C.lowerEnds) (l.capLevel l.points) (bottom l.genus + 1) := by
  have hlt : ∀ {i}, i ≤ l.genus → bottom i < bottom l.genus + 1 := fun h => by
    linarith [Layout.bottom_le_bottom h]
  rw [C.lowerEnds_eq]
  refine isWordPicture_pointCaps hP (l.capLevel_zero ▸ hlt (Nat.zero_le _)) ?_ _ le_rfl
  rw [C.pointRow_zero, l.capLevel_zero]
  refine isWordPicture_handlesWord hP (Nat.zero_le _) l.pair_lt.le (fun i _ hi => ⟨hi.ne, by
    simp [Layout.zoneTop, hi.le]⟩) (hlt l.pair_lt.le) ?_
  refine isWordPicture_pairWord hP (hlt l.pair_lt) ?_
  rw [C.upperEnds_eq, ← List.append_nil (handlesWord C (l.pair + 1) l.genus l.genus)]
  refine isWordPicture_handlesWord hP l.pair_lt le_rfl (fun i hi _ => ⟨by omega, by
    simp [Layout.zoneTop, show ¬i ≤ l.pair by omega]⟩) (hlt le_rfl) ?_
  rw [holes_eq_nil le_rfl]
  refine (isBranched hP).isWordPicture_nil [] rfl (by simp) (by simp) (fun x y hy hx => ?_) ?_
  · exfalso
    have hmax : (branch C x).hi < bottom l.genus := by
      have htop : ∀ i : Fin l.genus, holeAbscissa i + 8 / 5 ≤ bottom l.genus := fun i => by
        rw [← Layout.bottom_succ]
        exact Layout.bottom_le_bottom i.2
      cases x with
      | leg i u m =>
        show l.endHeight i m < _
        unfold Layout.endHeight
        split_ifs with h
        · have := htop i
          rw [h] at this
          linarith [(l.upperBottom_mem m).2]
        · linarith [htop i, (Layout.loopTop_mem i m).2]
      | point j m =>
        have := htop ⟨l.pair, l.pair_lt⟩
        show l.pointTop j < _
        linarith [(Layout.pointTop_mem (l := l) j.2).2, Layout.three_le_holeAbscissa l.pair]
      | arm i b =>
        show holeAbscissa i + 3 / 4 + √2 / 20 < _
        linarith [htop i, Layout.sqrt_two_mem.2]
    linarith [hy.1, hx.2]
  · intro d hd q hq
    have : holeAbscissa l.pair + 8 / 5 ≤ bottom l.genus := by
      rw [← Layout.bottom_succ]
      exact Layout.bottom_le_bottom l.pair_lt
    rcases coupon_height hP hd q with h | h
    · linarith [h.2, hq.1, Layout.three_le_holeAbscissa l.pair]
    · linarith [h.2, hq.1, (l.upperTop_mem true).2]

include hP in
/-- A picture that is that of the graph but between the lower coupons and the maxima of the points,
and shows `mid` there, shows the word. -/
theorem isWordPicture_word {P : SpacePicture κ Coupon} {mid : List (Slice κ Coupon)} {a₀ : ℝ}
    (h₀ : -(3 / 4) < a₀) (h₁ : a₀ ≤ l.capLevel l.points)
    (hlow : (RibbonPicture.ofGraph hP.toGraph).restrict {z | z 1 ∈ Icc (-2) a₀} =
      P.restrict {z | z 1 ∈ Icc (-2) a₀})
    (hhigh : (RibbonPicture.ofGraph hP.toGraph).restrict
        {z | z 1 ∈ Icc (l.capLevel l.points) (bottom l.genus + 1)} =
      P.restrict {z | z 1 ∈ Icc (l.capLevel l.points) (bottom l.genus + 1)})
    (hmid : ∀ {w : List (Slice κ Coupon)}, IsWordPicture P w (Colouring.rowEnds C.lowerEnds)
        (l.capLevel l.points) (bottom l.genus + 1) →
      IsWordPicture P (mid ++ w) (Colouring.rowEnds C.lowerEnds) a₀ (bottom l.genus + 1)) :
    IsWordPicture P (word C B mid) [] (-2) (bottom l.genus + 1) := by
  have htop : a₀ < bottom l.genus + 1 := by
    have h := Layout.bottom_le_bottom (Nat.zero_le l.genus)
    rw [← l.capLevel_zero] at h
    linarith [h₁, (l.capLevel_mem (le_refl l.points)).2, show l.capLevel 0 = 8 / 5 from rfl]
  have key : ∀ {a b : ℝ}, -2 ≤ a → b ≤ a₀ →
      (RibbonPicture.ofGraph hP.toGraph).restrict {z | z 1 ∈ Icc a b} =
        P.restrict {z | z 1 ∈ Icc a b} := fun ha hb => by
    have hV : {z : EuclideanSpace ℝ (Fin 3) | z 1 ∈ Icc _ _} ⊆ {z | z 1 ∈ Icc (-2) a₀} :=
      fun z hz => ⟨ha.trans hz.1, hz.2.trans hb⟩
    rw [← RibbonPicture.restrict_restrict _ hV, hlow, RibbonPicture.restrict_restrict P hV]
  simp only [word, List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨-(7 / 8), ⟨by norm_num, by linarith⟩,
    Skein.RibbonLevel.isSlice_congr (key le_rfl (by linarith)) (isSlice_lower hP),
    a₀, ⟨by linarith, htop⟩,
    Skein.RibbonLevel.isSlice_congr (key (by norm_num) le_rfl) (isSlice_lowerMirror hP h₀ h₁), ?_⟩
  simpa [Slice.tgt, SlicedTangle.Generator.tgt, Colouring.rowEnds] using
    hmid (Skein.RibbonLevel.isWordPicture_congr hhigh (isWordPicture_upperWord hP))

variable (C B)

/-- Everything of the graph is between the lowest and the highest level. -/
lemma points_height {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (RibbonPicture.ofGraph (isValid_pieces C B).toGraph).points) :
    z 1 ∈ Icc (-2) (bottom l.genus + 1) := by
  have htop : ∀ i : ℕ, i < l.genus → holeAbscissa i + 8 / 5 ≤ bottom l.genus := fun i hi => by
    rw [← Layout.bottom_succ]
    exact Layout.bottom_le_bottom hi
  have hp := htop l.pair l.pair_lt
  have hc := Layout.three_le_holeAbscissa l.pair
  rcases hz with hz | hz
  · obtain ⟨x, y, hy, rfl⟩ := (isBranched (isValid_pieces C B)).exists_of_mem_ribbonSet hz
    rw [branch_point_one]
    obtain ⟨h1, h2⟩ := hy
    cases x with
    | leg i u m =>
      simp only [branch, Layout.startHeight, Layout.endHeight] at h1 h2
      have := htop i i.2
      constructor
      · split_ifs at h1 <;> linarith [(Layout.lowerTop_mem m).1, (l.upperTop_mem m).1]
      · split_ifs at h2 <;> linarith [(Layout.loopTop_mem i m).2, (l.upperBottom_mem m).2]
    | point j m =>
      simp only [branch] at h1 h2
      constructor <;> linarith [(Layout.lowerTop_mem m).1, (Layout.pointTop_mem (l := l) j.2).2]
    | arm i b =>
      simp only [branch] at h1 h2
      have := htop i i.2
      constructor <;> linarith [Layout.sqrt_two_mem.2, Layout.three_le_holeAbscissa i]
  · obtain ⟨d, hd, p, rfl⟩ := mem_iUnion₂.1 hz
    rcases coupon_height (isValid_pieces C B) hd p with h | h <;>
      constructor <;> linarith [h.1, h.2, (l.upperTop_mem true).2, (l.upperBottom_mem false).1]

/-- The model graph is isotopic to a drawing of its diagram. -/
theorem exists_isDrawing :
    ∃ G : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      (graph C B).IsIsotopic G ∧ IsDrawing (RibbonPicture.ofGraph G.1) (diagram C B) := by
  obtain ⟨R, hR⟩ := ((graph C B).1.isCompact_image).exists_bound_of_continuousOn
    (f := fun z : EuclideanSpace ℝ (Fin 3) => z) continuousOn_id
  have hcap := l.capLevel_mem (le_refl l.points)
  refine Skein.exists_drawn_in_cube (graph C B) (R := |R| + 1) (by positivity)
    (lo := -2) (hi := bottom l.genus + 1) ?_ (fun z hz => ⟨points_height C B hz, ?_⟩) _
    (isWordPicture_word (mid := []) (isValid_pieces C B) (by linarith [hcap.1]) le_rfl rfl rfl
      fun h => h)
  · linarith [Layout.bottom_le_bottom (Nat.zero_le l.genus), l.capLevel_zero,
      show l.capLevel 0 = 8 / 5 from rfl]
  · rw [RibbonPicture.points_ofGraph] at hz
    have h := fun k => ((PiLp.norm_apply_le z k).trans (hR z hz)).trans
      (show R ≤ |R| + 1 by linarith [le_abs_self R])
    exact ⟨h 0, h 2⟩

end Canon.JohnsonModel

end
