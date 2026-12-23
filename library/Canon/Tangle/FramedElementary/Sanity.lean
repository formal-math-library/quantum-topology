/-
Tests of the elementary framed tangles: their underlying tangles and end words, the blackboard
framing of the strands, crossings, caps and cups, the strands as an identity for the product,
the second Reidemeister move for the framed crossings, the zigzag relations for the framed cap
and cup, their framings in the convention of Chmutov, Duzhin and Mostovoy, whose blackboard
framing is parallel to the plane of the diagram and whose framing vectors at the end points are
`(ε, 0, 0)`, and the framing of the twisted strand: its values, the total angle by which it turns,
its handedness; which of these framed tangles differ; the framing number, by which twisted
strands with different numbers of turns are not isotopic, and by which the twisted strands
exhaust the framings of the straight strand; the first Reidemeister move, by which the strand
with one full turn is the strand with a positive kink, or the curl with a positive crossing that
is made of a cup, a crossing and a cap, in the blackboard framing; and these facts for the
twist, the strand with one right-handed full turn.
-/
import Canon.Tangle.FramedElementary
import Canon.Tangle.EndWord
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.FramedRound
import Canon.Lemmas.Tangle.Curl
import Canon.Lemmas.Tangle.FramingClass
import Canon.Lemmas.Tangle.FramedIdentity
import Canon.Lemmas.Tangle.PlanarFrame
import Canon.Models.EndFraming.Basic

namespace FramedTangleB.ElementarySanity

open Set

/-! ### Strands -/

/-- The tangle under the framed strands is the tangle of vertical strands. -/
theorem strands_toTangle (w : List Bool) : (strands w).toTangleB = TangleB.strands w :=
  rfl

/-- The framed strands carry the blackboard framing. -/
theorem strands_isBlackboard (w : List Bool) : (strands w).IsBlackboard :=
  ⟨fun _ _ _ => rfl, fun j => j.elim0⟩

/-- The single strand of the word `+` runs down the segment over `x = 1/2` from the height `1`
to the height `0`, and its framing vector points at the viewer all the way. -/
theorem strands_plus (t : ℝ) :
    (strands [true]).arc 0 t = ((1 / 2 : ℝ), (0 : ℝ), 1 - t) ∧
      (strands [true]).arcFrame 0 t = ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) := by
  refine ⟨?_, rfl⟩
  change TangleB.Curve.strand (1 / 2 + ((0 : Fin 1) : ℕ)) 1 true t = _
  simp [TangleB.Curve.strand]

/-- The framing vector of the strands is perpendicular to the strand it sits on. -/
theorem strands_arcFrame_perp (w : List Bool) (i : Fin w.length) (t : ℝ) :
    ((strands w).arcFrame i t).1 * (deriv ((strands w).arc i) t).1 +
      ((strands w).arcFrame i t).2.1 * (deriv ((strands w).arc i) t).2.1 +
      ((strands w).arcFrame i t).2.2 * (deriv ((strands w).arc i) t).2.2 = 0 := by
  have h : deriv ((strands w).arc i) t = (0, 0, if w.get i then -1 else 1) :=
    TangleB.Curve.deriv_strand _ _ _ t
  have h' : (strands w).arcFrame i t = (0, -1, 0) := rfl
  rw [h, h']
  simp

/-- The word on the top line of the framed strands of `w` is `w`. -/
theorem strands_topWord (w : List Bool) : (strands w).topWord = w :=
  TangleB.strands_topWord w

/-- The word on the bottom line of the framed strands of `w` is `w`. -/
theorem strands_botWord (w : List Bool) : (strands w).botWord = w :=
  TangleB.strands_botWord w

/-- The framed strands of two different words are different framed tangles. -/
theorem strands_plus_ne_minus : strands [true] ≠ strands [false] := by
  intro h
  have h1 := congrArg (fun T : FramedTangleB 1 0 => T.topWord) h
  simp only [strands_topWord] at h1
  simp at h1

/-- The framed strands are an identity for the product: a framed tangle with the blackboard
framing whose underlying tangle is a product of that of a framed tangle `T` with the blackboard
framing and the vertical strands of a word, put below `T` or on top of it, is isotopic to `T` as
a framed tangle. -/
theorem isotopic_of_isProduct_strands {a c : ℕ} (w : List Bool) {T U : FramedTangleB a c}
    (hT : T.IsBlackboard) (hU : U.IsBlackboard) :
    (T.toTangleB.IsProduct (strands w).toTangleB U.toTangleB → U.IsotopicB T) ∧
      ((strands w).toTangleB.IsProduct T.toTangleB U.toTangleB → U.IsotopicB T) := by
  refine ⟨fun h => isotopic_of_isProduct_vertical_right h (TangleB.strands_vertical w)
    (strands_isBlackboard w) ?_, fun h => isotopic_of_isProduct_vertical_left h
    (TangleB.strands_vertical w) (strands_isBlackboard w) ?_⟩ <;>
  rw [pairs_eq_of_isBlackboard U hU, pairs_eq_of_isBlackboard T hT,
    pairs_eq_of_isBlackboard _ (strands_isBlackboard w), h.carrier_eq, image_union, image_image,
    image_image]

/-! ### Crossings -/

/-- The tangle under the framed crossing is the elementary crossing. -/
theorem crossing_toTangle (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).toTangleB = TangleB.crossing pos up₀ up₁ :=
  rfl

/-- The framed crossing carries the blackboard framing. -/
theorem crossing_isBlackboard (pos up₀ up₁ : Bool) : (crossing pos up₀ up₁).IsBlackboard :=
  ⟨fun _ _ _ => rfl, fun j => j.elim0⟩

/-- The words of a framed crossing: the two strands exchange their places. -/
theorem crossing_words (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).botWord = [!up₀, !up₁] ∧
      (crossing pos up₀ up₁).topWord = [!up₁, !up₀] :=
  ⟨TangleB.crossing_botWord pos up₀ up₁, TangleB.crossing_topWord pos up₀ up₁⟩

/-- In the framed crossing with `pos = true` the strand from the lower left to the upper right
passes in front: over the double point `x = 1` of the diagram, at the height `1/2`, arc `0` is
at `y = -1/4`, on the side the framing vector points to, and arc `1` at `y = 1/4`. -/
theorem crossing_pos_arcs_half (up₀ up₁ : Bool) :
    (crossing true up₀ up₁).arc 0 (1 / 2) = ((1 : ℝ), (-(1 / 4) : ℝ), (1 / 2 : ℝ)) ∧
      (crossing true up₀ up₁).arc 1 (1 / 2) = ((1 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ)) := by
  constructor
  · change TangleB.Curve.directed up₀
      (TangleB.Curve.crossArc (1 / 2) 1 (TangleB.crossSign true)) (1 / 2) = _
    rw [TangleB.Curve.directed_half, TangleB.Curve.crossArc_half]
    norm_num [TangleB.crossSign]
  · change TangleB.Curve.directed up₁
      (TangleB.Curve.crossArc (3 / 2) (-1) (-TangleB.crossSign true)) (1 / 2) = _
    rw [TangleB.Curve.directed_half, TangleB.Curve.crossArc_half]
    norm_num [TangleB.crossSign]

/-- In the framed crossing with `pos = false` the strand from the lower left to the upper right
passes behind the other one. -/
theorem crossing_neg_arcs_half (up₀ up₁ : Bool) :
    (crossing false up₀ up₁).arc 0 (1 / 2) = ((1 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ)) ∧
      (crossing false up₀ up₁).arc 1 (1 / 2) = ((1 : ℝ), (-(1 / 4) : ℝ), (1 / 2 : ℝ)) := by
  constructor
  · change TangleB.Curve.directed up₀
      (TangleB.Curve.crossArc (1 / 2) 1 (TangleB.crossSign false)) (1 / 2) = _
    rw [TangleB.Curve.directed_half, TangleB.Curve.crossArc_half]
    norm_num [TangleB.crossSign]
  · change TangleB.Curve.directed up₁
      (TangleB.Curve.crossArc (3 / 2) (-1) (-TangleB.crossSign false)) (1 / 2) = _
    rw [TangleB.Curve.directed_half, TangleB.Curve.crossArc_half]
    norm_num [TangleB.crossSign]

/-- The two framed crossings with the same directions are different framed tangles. -/
theorem crossing_pos_ne_neg (up₀ up₁ : Bool) : crossing true up₀ up₁ ≠ crossing false up₀ up₁ := by
  intro h
  have h1 := (crossing_pos_arcs_half up₀ up₁).1
  rw [h, (crossing_neg_arcs_half up₀ up₁).1] at h1
  have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h1
  norm_num at h2

/-- The source's crossings `X₊` and `X₋`, in which both strands point the same way, are the
framed crossings with equal direction flags: both words are constant; arc `0` joins the lower
left end point `(1/2, 0, 0)` and the upper right one `(3/2, 0, 1)`, arc `1` the lower right and
the upper left one; and over the double point arc `0` is in front of arc `1`, on the side of
the viewer, exactly for `pos = true`: that crossing is the right-handed one, `X₊`. -/
theorem crossing_parallel (pos up : Bool) :
    (crossing pos up up).botWord = [!up, !up] ∧ (crossing pos up up).topWord = [!up, !up] ∧
      (crossing pos up up).arc 0 (if up then 0 else 1) = ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) ∧
      (crossing pos up up).arc 0 (if up then 1 else 0) = ((3 / 2 : ℝ), (0 : ℝ), (1 : ℝ)) ∧
      (crossing pos up up).arc 1 (if up then 0 else 1) = ((3 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) ∧
      (crossing pos up up).arc 1 (if up then 1 else 0) = ((1 / 2 : ℝ), (0 : ℝ), (1 : ℝ)) ∧
      (((crossing pos up up).arc 0 (1 / 2)).2.1 < ((crossing pos up up).arc 1 (1 / 2)).2.1 ↔
        pos = true) := by
  have h0 : ∀ t, (crossing pos up up).arc 0 t =
      TangleB.Curve.directed up (TangleB.Curve.crossArc (1 / 2) 1 (TangleB.crossSign pos)) t :=
    fun _ => rfl
  have h1 : ∀ t, (crossing pos up up).arc 1 t =
      TangleB.Curve.directed up (TangleB.Curve.crossArc (3 / 2) (-1) (-TangleB.crossSign pos)) t :=
    fun _ => rfl
  refine ⟨(crossing_words pos up up).1, (crossing_words pos up up).2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]
    cases up
    · simp only [Bool.false_eq_true, if_false]
      rw [TangleB.Curve.directed_one, if_neg Bool.false_ne_true, TangleB.Curve.crossArc_zero]
    · simp only [if_true]
      rw [TangleB.Curve.directed_zero, if_pos rfl, TangleB.Curve.crossArc_zero]
  · rw [h0]
    cases up
    · simp only [Bool.false_eq_true, if_false]
      rw [TangleB.Curve.directed_zero, if_neg Bool.false_ne_true, TangleB.Curve.crossArc_one]
      norm_num
    · simp only [if_true]
      rw [TangleB.Curve.directed_one, if_pos rfl, TangleB.Curve.crossArc_one]
      norm_num
  · rw [h1]
    cases up
    · simp only [Bool.false_eq_true, if_false]
      rw [TangleB.Curve.directed_one, if_neg Bool.false_ne_true, TangleB.Curve.crossArc_zero]
    · simp only [if_true]
      rw [TangleB.Curve.directed_zero, if_pos rfl, TangleB.Curve.crossArc_zero]
  · rw [h1]
    cases up
    · simp only [Bool.false_eq_true, if_false]
      rw [TangleB.Curve.directed_zero, if_neg Bool.false_ne_true, TangleB.Curve.crossArc_one]
      norm_num
    · simp only [if_true]
      rw [TangleB.Curve.directed_one, if_pos rfl, TangleB.Curve.crossArc_one]
      norm_num
  · cases pos
    · rw [(crossing_neg_arcs_half up up).1, (crossing_neg_arcs_half up up).2]
      norm_num
    · rw [(crossing_pos_arcs_half up up).1, (crossing_pos_arcs_half up up).2]
      norm_num

/-- Turaev's move `T2` for the framed crossings: a crossing of two upward strands put on top of
the opposite crossing is, with the blackboard framing, isotopic as a framed tangle to two
vertical strands. -/
theorem crossing_isProduct_isotopic_strands (pos : Bool) :
    ∃ U : FramedTangleB 2 0, U.IsBlackboard ∧
      (crossing pos true true).toTangleB.IsProduct (crossing (!pos) true true).toTangleB
        U.toTangleB ∧ U.IsotopicB (strands [false, false]) :=
  ⟨doubleCrossing pos, doubleCrossing_isBlackboard pos, TangleB.isProduct_doubleCrossing pos,
    isotopic_doubleCrossing pos (strands_isBlackboard _) rfl⟩

/-! ### Caps and cups -/

/-- The tangle under the framed cap is the elementary cap. -/
theorem cap_toTangle (rightward : Bool) : (cap rightward).toTangleB = TangleB.cap rightward :=
  rfl

/-- The tangle under the framed cup is the elementary cup. -/
theorem cup_toTangle (rightward : Bool) : (cup rightward).toTangleB = TangleB.cup rightward :=
  rfl

/-- The framed cap carries the blackboard framing. -/
theorem cap_isBlackboard (rightward : Bool) : (cap rightward).IsBlackboard :=
  ⟨fun _ _ _ => rfl, fun j => j.elim0⟩

/-- The framed cup carries the blackboard framing. -/
theorem cup_isBlackboard (rightward : Bool) : (cup rightward).IsBlackboard :=
  ⟨fun _ _ _ => rfl, fun j => j.elim0⟩

/-- The words of a framed cap: both end points are on the bottom line, and the arc leaves the
box downwards at the end point it is directed to. -/
theorem cap_words (rightward : Bool) :
    (cap rightward).botWord = [!rightward, rightward] ∧ (cap rightward).topWord = [] :=
  ⟨TangleB.cap_botWord rightward, TangleB.cap_topWord rightward⟩

/-- The words of a framed cup: both end points are on the top line. -/
theorem cup_words (rightward : Bool) :
    (cup rightward).topWord = [rightward, !rightward] ∧ (cup rightward).botWord = [] :=
  ⟨TangleB.cup_topWord rightward, TangleB.cup_botWord rightward⟩

/-- A framed cap is not a framed cup. -/
theorem cap_ne_cup (r r' : Bool) : cap r ≠ cup r' := by
  intro h
  have h1 := congrArg (fun T : FramedTangleB 1 0 => T.topWord) h
  simp only [(cap_words r).2, (cup_words r').1] at h1
  simp at h1

/-- The two directions of a framed cap give different framed tangles. -/
theorem cap_rightward_ne_leftward : cap true ≠ cap false := by
  intro h
  have h1 := congrArg (fun T : FramedTangleB 1 0 => T.botWord) h
  simp only [(cap_words _).1] at h1
  simp at h1

/-- Turaev's move `T4` for the framed cap and cup, `(max ⊗ id) · (id ⊗ min) = id`: a cap with a
vertical strand to its right can be put on top of a vertical strand with a cup to its right, and
every such product is, with the blackboard framing, isotopic as a framed tangle to one vertical
strand. -/
theorem cap_cup_zigzag (up : Bool) :
    (∃ (A B : TangleB 2 0) (U : FramedTangleB 1 0), U.IsBlackboard ∧
      (cap up).toTangleB.IsTensor (strands [!up]).toTangleB A ∧
      (strands [!up]).toTangleB.IsTensor (cup up).toTangleB B ∧ A.IsProduct B U.toTangleB) ∧
    ∀ {a₁ c₁ a₂ c₂ : ℕ} (A : TangleB a₁ c₁) (B : TangleB a₂ c₂) (U : FramedTangleB 1 0),
      U.IsBlackboard → (cap up).toTangleB.IsTensor (strands [!up]).toTangleB A →
      (strands [!up]).toTangleB.IsTensor (cup up).toTangleB B → A.IsProduct B U.toTangleB →
      U.FreeEndIsotopic (strands [!up]) :=
  have hA := TangleB.isTensor_tensor (TangleB.cap up) (TangleB.strands [!up]) rfl
  have hB := TangleB.isTensor_tensor (TangleB.strands [!up]) (TangleB.cup up) rfl
  ⟨⟨_, _, zigzagStrand 3 (1 / 2) 1 (mem_Ioo.2 ⟨by norm_num, by norm_num⟩)
      (mem_Ioo.2 ⟨by norm_num, by norm_num⟩) one_ne_zero up, ⟨fun _ _ _ => rfl, fun j => j.elim0⟩,
      hA, hB, TangleB.isProduct_zigzagRight up hA hB⟩,
    fun _ _ _ hU hA hB hZ => freeEndIsotopic_strands_of_isProduct_cap_cup up hU hA hB hZ
      ⟨fun _ _ _ => rfl, fun j => j.elim0⟩ rfl⟩

/-- The other zigzag, `(id ⊗ max) · (min ⊗ id) = id`: a vertical strand with a cap to its right
can be put on top of a cup with a vertical strand to its right, and every such product is, with
the blackboard framing, isotopic as a framed tangle to one vertical strand. -/
theorem cup_cap_zigzag (up : Bool) :
    (∃ (A B : TangleB 2 0) (U : FramedTangleB 1 0), U.IsBlackboard ∧
      (strands [!up]).toTangleB.IsTensor (cap (!up)).toTangleB A ∧
      (cup (!up)).toTangleB.IsTensor (strands [!up]).toTangleB B ∧ A.IsProduct B U.toTangleB) ∧
    ∀ {a₁ c₁ a₂ c₂ : ℕ} (A : TangleB a₁ c₁) (B : TangleB a₂ c₂) (U : FramedTangleB 1 0),
      U.IsBlackboard → (strands [!up]).toTangleB.IsTensor (cap (!up)).toTangleB A →
      (cup (!up)).toTangleB.IsTensor (strands [!up]).toTangleB B → A.IsProduct B U.toTangleB →
      U.FreeEndIsotopic (strands [!up]) :=
  have hA := TangleB.isTensor_tensor (TangleB.strands [!up]) (TangleB.cap (!up)) rfl
  have hB := TangleB.isTensor_tensor (TangleB.cup (!up)) (TangleB.strands [!up]) rfl
  ⟨⟨_, _, zigzagStrand 3 (5 / 2) (-1) (mem_Ioo.2 ⟨by norm_num, by norm_num⟩)
      (mem_Ioo.2 ⟨by norm_num, by norm_num⟩) (by norm_num) up,
      ⟨fun _ _ _ => rfl, fun j => j.elim0⟩, hA, hB, TangleB.isProduct_zigzagLeft up hA hB⟩,
    fun _ _ _ hU hA hB hZ => freeEndIsotopic_strands_of_isProduct_cup_cap up hU hA hB hZ
      ⟨fun _ _ _ => rfl, fun j => j.elim0⟩ rfl⟩

/-! ### The framings with a vector `(ε, 0, 0)` at the end points

The blackboard framing of Chmutov, Duzhin and Mostovoy is parallel to the plane of the diagram, and
their framed tangles have a vector `(ε, 0, 0)` with `ε > 0` at every end point. After stretching the
framing vectors it is `(1, 0, 0)`. A quarter turn of the framing about the vertical direction near
the two faces (`FramedTangleB.IsQuarterTurnOf`) carries it to `(0, -1, 0)`. -/

/-- **The blackboard framing turned into the plane of the diagram.** Along a tangle with the
blackboard framing, such as a framed crossing, cap or cup, the framing vector `(0, -1, 0)` can be
turned about the tangle by a quarter turn, without ever being tangent, into the vector
`(v_z, 0, -v_x)`, parallel to the plane of the diagram and normal to the projection of the
velocity `v`. -/
theorem isBlackboard_turned_ne_smul {a : ℕ} {F : FramedTangleB a 0} (hF : F.IsBlackboard)
    (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (φ r : ℝ) :
    Real.cos φ • F.arcFrame i t +
      Real.sin φ • ((deriv (F.arc i) t).2.2, 0, -(deriv (F.arc i) t).1) ≠
        r • deriv (F.arc i) t := by
  have h := F.arcFrame_not_tangent i t ht
  rw [hF.1 i t ht] at h ⊢
  exact TangleB.Curve.blackboard_turned_ne_smul (F.arc_deriv_ne_zero i t ht) h φ r

/-- **The framed crossing with the vector `(1, 0, 0)` at the end points.** The constant field
`(1, 0, 0)`, parallel to the plane of the diagram, is a framing of the crossing, and its quarter
turn is the framed crossing, up to isotopy with fixed end points. -/
theorem crossing_isQuarterTurnOf (pos up₀ up₁ : Bool) :
    (TangleB.crossing pos up₀ up₁).IsFraming (1, 0, 0) (fun _ _ => (1, 0, 0)) (fun j => j.elim0) ∧
      (crossing pos up₀ up₁).IsQuarterTurnOf (TangleB.crossing pos up₀ up₁)
        (fun _ _ => (1, 0, 0)) (fun j => j.elim0) ∧
      ∀ G : FramedTangleB 2 0, G.IsQuarterTurnOf (TangleB.crossing pos up₀ up₁)
        (fun _ _ => (1, 0, 0)) (fun j => j.elim0) → G.FixedEndIsotopic (crossing pos up₀ up₁) := by
  have hflat : ∀ i t, TangleB.Curve.IsFlatter (1, 0, 0)
      (deriv ((TangleB.crossing pos up₀ up₁).arc i) t) := by
    refine Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩
    · refine TangleB.Curve.isFlatter_of_snd_snd_ne_zero
        (ne_of_eq_of_ne (TangleB.Curve.deriv_directed_crossArc_snd_snd up₀ _ _ _ t) ?_)
      cases up₀ <;> norm_num
    · refine TangleB.Curve.isFlatter_of_snd_snd_ne_zero
        (ne_of_eq_of_ne (TangleB.Curve.deriv_directed_crossArc_snd_snd up₁ _ _ _ t) ?_)
      cases up₁ <;> norm_num
  have hfr : (TangleB.crossing pos up₀ up₁).IsFraming (1, 0, 0) (fun _ _ => (1, 0, 0))
      (fun j => j.elim0) :=
    ⟨fun i t _ r => (hflat i t).ne_smul r, fun _ => rfl, fun _ => rfl, fun _ => contDiff_const,
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  have hq : (crossing pos up₀ up₁).IsQuarterTurnOf (TangleB.crossing pos up₀ up₁)
      (fun _ _ => (1, 0, 0)) (fun j => j.elim0) :=
    ⟨rfl, fun _ => -(Real.pi / 2), ⟨contDiff_const, fun i t _ _ => hflat i t, fun j => j.elim0⟩,
      rfl, rfl, fun _ _ _ => TangleB.Curve.turn_neg_pi_div_two.symm, fun j => j.elim0⟩
  exact ⟨hfr, hq, fun G hG => hG.fixedEndIsotopic hfr hq⟩

/-- The cap and the cup meet the faces transversally. -/
theorem hasTransversalEnds_cap_cup (rightward : Bool) :
    (TangleB.cap rightward).HasTransversalEnds ∧ (TangleB.cup rightward).HasTransversalEnds := by
  have h := TangleB.Curve.deriv_directed_bendArc_ends rightward (1 / 2) 1
  exact ⟨fun _ => ⟨ne_of_eq_of_ne (h false).1 (by norm_num),
    ne_of_eq_of_ne (h false).2 (by norm_num)⟩, fun _ => ⟨ne_of_eq_of_ne (h true).1 (by norm_num),
    ne_of_eq_of_ne (h true).2 (by norm_num)⟩⟩

/-- **The framed cap with the vector `(1, 0, 0)` at the end points.** The framed cap is the quarter
turn of a framing of the cap with this vector at both end points, up to isotopy with fixed end
points. -/
theorem cap_isQuarterTurnOf (rightward : Bool) :
    ∃ ν μ, (TangleB.cap rightward).IsFraming (1, 0, 0) ν μ ∧
      (cap rightward).IsQuarterTurnOf (TangleB.cap rightward) ν μ ∧
      ∀ G : FramedTangleB 1 0, G.IsQuarterTurnOf (TangleB.cap rightward) ν μ →
        G.FixedEndIsotopic (cap rightward) := by
  obtain ⟨ν, μ, hfr, hq⟩ :=
    (cap rightward).exists_isQuarterTurnOf (hasTransversalEnds_cap_cup rightward).1
  exact ⟨ν, μ, hfr, hq, fun G hG => hG.fixedEndIsotopic hfr hq⟩

/-- **The framed cup with the vector `(1, 0, 0)` at the end points.** The framed cup is the quarter
turn of a framing of the cup with this vector at both end points, up to isotopy with fixed end
points. -/
theorem cup_isQuarterTurnOf (rightward : Bool) :
    ∃ ν μ, (TangleB.cup rightward).IsFraming (1, 0, 0) ν μ ∧
      (cup rightward).IsQuarterTurnOf (TangleB.cup rightward) ν μ ∧
      ∀ G : FramedTangleB 1 0, G.IsQuarterTurnOf (TangleB.cup rightward) ν μ →
        G.FixedEndIsotopic (cup rightward) := by
  obtain ⟨ν, μ, hfr, hq⟩ :=
    (cup rightward).exists_isQuarterTurnOf (hasTransversalEnds_cap_cup rightward).2
  exact ⟨ν, μ, hfr, hq, fun G hG => hG.fixedEndIsotopic hfr hq⟩

/-- **A cap or a cup has no framing in the plane of the diagram with vectors `(ε, 0, 0)`, `ε > 0`,
at both end points**: such a framing stays on one side of the arc, which is on the right at one end
point and on the left at the other. So for caps and cups in the blackboard framing the same vector
at all end points has to leave the plane of the diagram, as `(0, -1, 0)` does. -/
theorem not_exists_planar_frame (rightward : Bool) :
    (¬ ∃ ν : ℝ → ℝ × ℝ × ℝ, ContinuousOn ν (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, (ν t).2.1 = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, ν t ≠ r • deriv ((cap rightward).arc 0) t) ∧
      ∃ ε ε' : ℝ, 0 < ε ∧ 0 < ε' ∧ ν 0 = (ε, 0, 0) ∧ ν 1 = (ε', 0, 0)) ∧
    ¬ ∃ ν : ℝ → ℝ × ℝ × ℝ, ContinuousOn ν (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, (ν t).2.1 = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, ν t ≠ r • deriv ((cup rightward).arc 0) t) ∧
      ∃ ε ε' : ℝ, 0 < ε ∧ 0 < ε' ∧ ν 0 = (ε, 0, 0) ∧ ν 1 = (ε', 0, 0) := by
  have key : ∀ top : Bool, ¬ ∃ ν : ℝ → ℝ × ℝ × ℝ, ContinuousOn ν (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (ν t).2.1 = 0) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, ν t ≠
        r • deriv (TangleB.Curve.directed rightward (TangleB.Curve.bendArc (1 / 2) 1 top)) t) ∧
      ∃ ε ε' : ℝ, 0 < ε ∧ 0 < ε' ∧ ν 0 = (ε, 0, 0) ∧ ν 1 = (ε', 0, 0) := by
    intro top
    refine TangleB.Curve.not_exists_planar_frame
      (TangleB.Curve.directed_contDiff rightward (TangleB.Curve.bendArc_contDiff _ _ _))
      (fun _ => rfl) (TangleB.Curve.directed_deriv_ne_zero rightward fun t _ =>
        TangleB.Curve.bendArc_deriv_ne_zero _ one_ne_zero _ t) ?_
    rw [(TangleB.Curve.deriv_directed_bendArc_ends rightward _ _ top).1,
      (TangleB.Curve.deriv_directed_bendArc_ends rightward _ _ top).2]
    cases top <;> norm_num
  exact ⟨key false, key true⟩

/-! ### The twisted strand -/

/-- The tangle under every twisted strand is the single vertical strand directed downwards. -/
theorem twist_toTangle (n : ℤ) : (twist n).toTangleB = TangleB.strands [true] :=
  rfl

/-- Both words of a twisted strand are the one-letter word `+`. -/
theorem twist_words (n : ℤ) : (twist n).botWord = [true] ∧ (twist n).topWord = [true] :=
  ⟨TangleB.strands_botWord [true], TangleB.strands_topWord [true]⟩

/-- Up to the parameter `1/3` the framing of a twisted strand is the blackboard framing. -/
theorem twist_arcFrame_of_le (n : ℤ) {t : ℝ} (ht : t ≤ 1 / 3) :
    (twist n).arcFrame 0 t = ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) :=
  TangleB.Curve.turningFrame_of_le n ht

/-- From the parameter `2/3` on the framing of a twisted strand is the blackboard framing. -/
theorem twist_arcFrame_of_ge (n : ℤ) {t : ℝ} (ht : 2 / 3 ≤ t) :
    (twist n).arcFrame 0 t = ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) :=
  TangleB.Curve.turningFrame_of_ge n ht

/-- The strand with no turn is the framed straight strand. -/
theorem twist_zero : twist 0 = strands [true] :=
  ext_of rfl (fun _ t => TangleB.Curve.turningFrame_zero_turns t) fun j => j.elim0

/-- The framing vector of a twisted strand is a unit vector perpendicular to the strand. -/
theorem twist_arcFrame_unit_perp (n : ℤ) (t : ℝ) :
    ((twist n).arcFrame 0 t).2.2 = 0 ∧
      ((twist n).arcFrame 0 t).1 ^ 2 + ((twist n).arcFrame 0 t).2.1 ^ 2 = 1 ∧
      deriv ((twist n).arc 0) t = ((0 : ℝ), (0 : ℝ), (-1 : ℝ)) := by
  refine ⟨rfl, ?_, ?_⟩
  · change (-Real.sin _) ^ 2 + (-Real.cos _) ^ 2 = 1
    rw [neg_sq, neg_sq]
    exact Real.sin_sq_add_cos_sq _
  · have h : deriv ((twist n).arc 0) t = (0, 0, if [true].get 0 then -1 else 1) :=
      TangleB.Curve.deriv_strand _ _ _ t
    rw [h]
    simp

/-- The total angle by which the framing of `twist n` turns about the strand is `2πn`: with
`T = (0, 0, -1)` the unit tangent of the strand and `ν` the framing vector, the integral of
`(T × ν) · ν' = ν_y ν'_x - ν_x ν'_y` along the strand is `2πn`. So the framing makes `n` full
turns, right-handed ones for positive `n`. -/
theorem twist_total_turning (n : ℤ) :
    ∫ t in (0 : ℝ)..1, (((twist n).arcFrame 0 t).2.1 * (deriv ((twist n).arcFrame 0) t).1 -
        ((twist n).arcFrame 0 t).1 * (deriv ((twist n).arcFrame 0) t).2.1) = 2 * Real.pi * n :=
  TangleB.Curve.integral_turningFrame_rate n

/-- For `n ≥ 0` the framing of `twist n` never turns left-handedly: the component of the
derivative of the framing vector `ν` along `T × ν` is nowhere negative. -/
theorem twist_rate_nonneg {n : ℤ} (hn : 0 ≤ n) (t : ℝ) :
    0 ≤ ((twist n).arcFrame 0 t).2.1 * (deriv ((twist n).arcFrame 0) t).1 -
        ((twist n).arcFrame 0 t).1 * (deriv ((twist n).arcFrame 0) t).2.1 :=
  TangleB.Curve.turningFrame_rate_nonneg hn t

/-- Twisted strands with different numbers of turns are different framed tangles. -/
theorem twist_injective : Function.Injective twist := by
  intro m n h
  have h1 := twist_total_turning m
  rw [h, twist_total_turning n] at h1
  have h2 : (n : ℝ) = m := by
    have := Real.pi_pos
    nlinarith
  exact_mod_cast h2.symm

/-! ### The framing number -/

/-- **The framing of the twisted strand makes `n` right-handed full turns.** The framing number
of `twist n`, the linking integral of the strand with its push-off along the framing divided by
`4π`, is `n`: positive `n` gives right-handed turns. -/
theorem framingNumber_twist (n : ℤ) : (twist n).framingNumber 0 = n :=
  framingNumber_of_turningFrame (twist n) 0 one_pos n (fun _ _ => rfl) (fun _ _ => rfl)

/-- The framing of the framed strands does not turn: all their framing numbers vanish. -/
theorem framingNumber_strands (w : List Bool) (i : Fin w.length) :
    (strands w).framingNumber i = 0 := by
  have hθ : ContDiff ℝ 1 fun _ : ℝ => (0 : ℝ) := contDiff_const
  have hframe : ∀ t ∈ Icc (0 : ℝ) 1, (strands w).arcFrame i t =
      (-Real.sin ((fun _ : ℝ => (0 : ℝ)) t), -Real.cos ((fun _ : ℝ => (0 : ℝ)) t), 0) := by
    intro t _
    simp only [Real.sin_zero, Real.cos_zero, neg_zero]
    rfl
  have harc : ∀ t, (strands w).arc i t = TangleB.Curve.strand (1 / 2 + (i : ℕ)) 1 (w.get i) t :=
    fun _ => rfl
  cases hw : w.get i
  · have key := framingNumber_of_vertical_up (strands w) i (x₀ := 1 / 2 + (i : ℕ)) one_pos hθ
      (fun t _ => by rw [harc, hw]; simp [TangleB.Curve.strand]) hframe
    simpa using key
  · have key := framingNumber_of_vertical_down (strands w) i (x₀ := 1 / 2 + (i : ℕ)) one_pos hθ
      (fun t _ => by rw [harc, hw]; simp [TangleB.Curve.strand]) hframe
    simpa using key

/-- Framed tangles with one arc that are isotopic with free ends have the same framing number. -/
theorem framingNumber_eq_of_freeEndIsotopic {T T' : FramedTangleB 1 0}
    (h : T.FreeEndIsotopic T') : T'.framingNumber 0 = T.framingNumber 0 := by
  obtain ⟨T₁, ⟨f, g, hfg, harc, -⟩, F, ⟨⟨-, -, hF, -⟩, hFν, -⟩, ⟨σ₀, τ₀, φ₀, ψ₀, h₀, h₀', -⟩,
    ⟨σ₁, τ₁, φ₁, ψ₁, h₁, h₁', -⟩⟩ := h
  obtain ⟨σ, hσ⟩ :=
    exists_perm_framingNumber_eq hfg.1 hfg.2.1 hfg.2.2.2.2.2.2.1 harc hF hFν h₀ h₀' h₁ h₁'
  have e := hσ 0
  rwa [Subsingleton.elim (σ 0) 0] at e

/-- **Twisted strands with different numbers of turns are not isotopic**, not even with free
ends; in particular the strand with one full twist is not isotopic to the straight strand, and
the right-handed twist is not isotopic to the left-handed one. -/
theorem freeEndIsotopic_twist_iff (n m : ℤ) :
    ((twist n).FreeEndIsotopic (twist m) → n = m) ∧
      ¬ (twist 1).FreeEndIsotopic (strands [true]) ∧
      ¬ (twist 1).FreeEndIsotopic (twist (-1)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e := framingNumber_eq_of_freeEndIsotopic h
    rw [framingNumber_twist, framingNumber_twist] at e
    exact_mod_cast e.symm
  · have e := framingNumber_eq_of_freeEndIsotopic h
    rw [framingNumber_twist, framingNumber_strands] at e
    norm_num at e
  · have e := framingNumber_eq_of_freeEndIsotopic h
    rw [framingNumber_twist, framingNumber_twist] at e
    norm_num at e

/-- **The framings of the straight strand are classified by the framing number.** A framed
tangle whose underlying tangle is the straight strand directed downwards is fixed-end isotopic
to the twisted strand `twist n` exactly when its framing number is `n`: up to deformation a
framing of the strand is determined by one integer, however it turns along the strand. -/
theorem fixedEndIsotopic_twist_iff_framingNumber {T : FramedTangleB 1 0}
    (hT : T.toTangleB = TangleB.strands [true]) (n : ℤ) :
    T.FixedEndIsotopic (twist n) ↔ T.framingNumber 0 = n := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := h.exists_perm_framingNumber_eq
    rw [← hσ 0, Subsingleton.elim (σ 0) 0, framingNumber_twist]
  · intro h
    have hθ : ContDiff ℝ 1 fun t => 2 * Real.pi * n * TangleB.Curve.smoothStep t :=
      contDiff_const.mul (TangleB.Curve.smoothStep_contDiff.of_le (by exact_mod_cast le_top))
    refine (fixedEndIsotopic_of_framingNumber_eq_of_twistArcs (T := twist n) (T' := T) hT.symm
      (fun j => j.elim0) (fun k i => ?_) (fun i => ?_)).symm
    · rw [Subsingleton.elim i 0]
      refine framingNumber_twistArcs_of_vertical (twist n) 0 (x₀ := 1 / 2 + ((0 : Fin 1) : ℕ)) hθ
        (fun t _ => ?_) (fun _ _ => rfl) k
      show TangleB.Curve.strand (1 / 2 + ((0 : Fin 1) : ℕ)) 1 true t = _
      simp [TangleB.Curve.strand]
    · rw [Subsingleton.elim i 0, framingNumber_twist, h]

/-- **The twisted strands exhaust the framings of the straight strand.** Every framing of the
straight strand is fixed-end isotopic to exactly one of the twisted strands `twist n`. -/
theorem existsUnique_fixedEndIsotopic_twist {T : FramedTangleB 1 0}
    (hT : T.toTangleB = TangleB.strands [true]) : ∃! n : ℤ, T.FixedEndIsotopic (twist n) := by
  obtain ⟨n, hn⟩ := T.exists_int_framingNumber 0
  refine ⟨n, (fixedEndIsotopic_twist_iff_framingNumber hT n).2 hn, fun m hm => ?_⟩
  have := (fixedEndIsotopic_twist_iff_framingNumber hT m).1 hm
  rw [hn] at this
  exact_mod_cast this.symm

/-! ### The first Reidemeister move -/

/-- **The framed first Reidemeister move fixes the hand of the twist.** The strand with a
positive kink, in the blackboard framing, is fixed-end isotopic to the strand with one full
right-handed twist, `twist 1`, and the strand with a negative kink to `twist (-1)`: a kink of a
ribbon pulls straight into a full twist, and the positive kink, whose crossing is that of
`crossing true`, gives the right-handed one. -/
theorem curl_fixedEndIsotopic_twist :
    (curl true).FixedEndIsotopic (twist 1) ∧ (curl false).FixedEndIsotopic (twist (-1)) := by
  have hw : ∀ n : ℤ, (twist n).width = 1 := fun n => by
    show max (1 : ℝ) (([true] : List Bool).length : ℝ) = 1
    simp
  have harc : ∀ n : ℤ, ∀ t ∈ Icc (0 : ℝ) 1, (twist n).arc 0 t = (1 / 2, 0, 1 - t) := by
    intro n t _
    show TangleB.Curve.strand (1 / 2 + ((0 : Fin 1) : ℕ)) 1 true t = _
    simp [TangleB.Curve.strand]
  exact ⟨curl_fixedEndIsotopic true (hw 1) rfl (harc 1) (fun _ _ => rfl),
    curl_fixedEndIsotopic false (hw (-1)) rfl (harc (-1)) (fun _ _ => rfl)⟩

/-- The curl is drawn in the blackboard framing, and its diagram has a double point where the
branch through the parameter `1/4` passes in front of the branch through `3/4`; for the positive
kink the branch in front moves to the left while it descends and the other to the right, so the
strand in front runs from the lower left to the upper right, as in `crossing true`. -/
theorem curl_crossing :
    (curl true).IsBlackboard ∧
      (curl true).arc 0 (1 / 4) = (1 / 2, -(1 / 8), 1 / 2) ∧
      (curl true).arc 0 (3 / 4) = (1 / 2, 1 / 8, 1 / 2) ∧
      (deriv ((curl true).arc 0) (1 / 4)).1 < 0 ∧ (deriv ((curl true).arc 0) (1 / 4)).2.2 < 0 ∧
      0 < (deriv ((curl true).arc 0) (3 / 4)).1 ∧ (deriv ((curl true).arc 0) (3 / 4)).2.2 < 0 := by
  have hpi := Real.pi_pos
  refine ⟨curl_isBlackboard true, (curl_arc_quarter true).1, (curl_arc_quarter true).2, ?_, ?_,
    ?_, ?_⟩
  · rw [(deriv_curl_arc_quarter true).1]
    simp only [if_true]
    linarith
  · rw [(deriv_curl_arc_quarter true).1]
    show -1 - Real.pi / 2 < 0
    linarith
  · rw [(deriv_curl_arc_quarter true).2]
    simp only [if_true]
    linarith
  · rw [(deriv_curl_arc_quarter true).2]
    show -1 - Real.pi / 2 < 0
    linarith

/-- The framing number tells the hands apart: the strand with a positive kink is not isotopic,
even with free ends, to the strand with a left-handed twist, nor to the straight strand in the
blackboard framing; a kink of a ribbon cannot be removed. -/
theorem curl_not_freeEndIsotopic :
    ¬ (curl true).FreeEndIsotopic (twist (-1)) ∧ ¬ (curl true).FreeEndIsotopic (twist 0) := by
  have key : ∀ n : ℤ, (curl true).FreeEndIsotopic (twist n) → n = 1 := by
    intro n h
    obtain ⟨σ, hσ⟩ := h.exists_perm_framingNumber_eq
    have e := hσ 0
    rw [Subsingleton.elim (σ 0) 0, framingNumber_curl,
      framingNumber_of_turningFrame (twist n) 0 one_pos n (fun _ _ => rfl) (fun _ _ => rfl)] at e
    simp only [if_true] at e
    exact_mod_cast e
  exact ⟨fun h => by simpa using key _ h, fun h => by simpa using key _ h⟩

/-- The curl carries the blackboard framing, and it has one crossing in the projection along the
`y`-axis, a positive one: the arc comes down through `(1, 1/4, 3/2)`, behind the plane `y = 0`,
moving to the right, and later comes down through `(1, -1/4, 3/2)`, in front of that plane,
moving to the left. -/
theorem posCurl_crossing :
    posCurl.IsBlackboard ∧
      posCurl.arc 0 (3 / 14) = ((1 : ℝ), (1 / 4 : ℝ), (3 / 2 : ℝ)) ∧
      posCurl.arc 0 (11 / 14) = ((1 : ℝ), (-(1 / 4) : ℝ), (3 / 2 : ℝ)) ∧
      0 < (deriv (posCurl.arc 0) (3 / 14)).1 ∧ (deriv (posCurl.arc 0) (3 / 14)).2.2 < 0 ∧
      (deriv (posCurl.arc 0) (11 / 14)).1 < 0 ∧ (deriv (posCurl.arc 0) (11 / 14)).2.2 < 0 := by
  have hS : TangleB.Curve.smoothStep (1 / 2) = 1 / 2 := TangleB.Curve.smoothStep_eq_half_iff.2 rfl
  have hD : deriv TangleB.Curve.smoothStep (1 / 2) = 6 :=
    TangleB.Curve.smoothStep_hasDerivAt_half.deriv
  have e1 : (7 : ℝ) * (3 / 14) = 3 / 2 := by norm_num
  have e2 : (7 : ℝ) * (11 / 14) = 11 / 2 := by norm_num
  have l1 := TangleB.Curve.posCurl_of_le (show (3 / 2 : ℝ) ≤ 7 / 3 by norm_num)
  have l2 := TangleB.Curve.posCurl_of_ge (show (14 / 3 : ℝ) ≤ 11 / 2 by norm_num)
  have d1 := TangleB.Curve.posCurlD_of_le (show (3 / 2 : ℝ) ≤ 7 / 3 by norm_num)
  have d2 := TangleB.Curve.posCurlD_of_ge (show (14 / 3 : ℝ) ≤ 11 / 2 by norm_num)
  have a1 : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  have a2 : (11 / 2 : ℝ) - 5 = 1 / 2 := by norm_num
  rw [a1, hS] at l1
  rw [a2, hS] at l2
  rw [a1, hD] at d1
  rw [a2, hD] at d2
  refine ⟨posCurl_isBlackboard, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show TangleB.Curve.posCurl (7 * (3 / 14)) = _
    rw [e1, TangleB.Curve.posCurl, l1.1, l1.2.1, l1.2.2]
    norm_num
  · show TangleB.Curve.posCurl (7 * (11 / 14)) = _
    rw [e2, TangleB.Curve.posCurl, l2.1, l2.2.1, l2.2.2]
    norm_num
  · show 0 < (deriv (fun t : ℝ => TangleB.Curve.posCurl (7 * t)) (3 / 14)).1
    rw [TangleB.Curve.deriv_posCurl_comp_fst, e1, d1.1]
    norm_num
  · show (deriv (fun t : ℝ => TangleB.Curve.posCurl (7 * t)) (3 / 14)).2.2 < 0
    rw [TangleB.Curve.deriv_posCurl_comp_snd_snd, e1, d1.2]
    norm_num
  · show (deriv (fun t : ℝ => TangleB.Curve.posCurl (7 * t)) (11 / 14)).1 < 0
    rw [TangleB.Curve.deriv_posCurl_comp_fst, e2, d2.1]
    norm_num
  · show (deriv (fun t : ℝ => TangleB.Curve.posCurl (7 * t)) (11 / 14)).2.2 < 0
    rw [TangleB.Curve.deriv_posCurl_comp_snd_snd, e2, d2.2]
    norm_num

/-- The crossing of the curl is its only one: two different points of the arc lie over each
other in the direction of the `y`-axis only at the parameters `3/14` and `11/14`. -/
theorem posCurl_crossing_unique {t t' : ℝ} (hlt : t < t')
    (hx : (posCurl.arc 0 t).1 = (posCurl.arc 0 t').1)
    (hz : (posCurl.arc 0 t).2.2 = (posCurl.arc 0 t').2.2) : t = 3 / 14 ∧ t' = 11 / 14 := by
  have h := TangleB.Curve.posCurl_proj_eq (show 7 * t < 7 * t' by linarith) hx hz
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The curl is made of the elementary tangles: the tangle under a strand with the cap beside
it, on top of the tangle under the positive crossing with a strand beside it, on top of the
tangle under a strand with the cup beside it, is the tangle under the curl, for the directions
that make the three levels one arc. -/
theorem exists_isProduct_posCurl :
    ∃ (A : TangleB 2 0) (B : TangleB 3 0) (C P : TangleB 2 0),
      (strands [true]).toTangleB.IsTensor (cap false).toTangleB A ∧
        (crossing true false false).toTangleB.IsTensor (strands [false]).toTangleB B ∧
        (strands [true]).toTangleB.IsTensor (cup true).toTangleB C ∧ B.IsProduct C P ∧
        A.IsProduct P posCurl.toTangleB :=
  have hA := TangleB.isTensor_tensor (TangleB.strands [true]) (TangleB.cap false) rfl
  have hB := TangleB.isTensor_tensor (TangleB.crossing true false false) (TangleB.strands [false]) rfl
  have hC := TangleB.isTensor_tensor (TangleB.strands [true]) (TangleB.cup true) rfl
  ⟨_, _, _, _, hA, hB, hC, TangleB.isProduct_posCurlBase hB hC, TangleB.isProduct_posCurl hA⟩

/-- The first Reidemeister move for framed tangles: the curl with the blackboard framing, whose
only crossing is positive, is isotopic to the strand whose framing makes one full turn. So the
turn of `twist 1` is the one that a positive curl stands for. -/
theorem posCurl_freeEndIsotopic_twist_one : posCurl.FreeEndIsotopic (twist 1) :=
  freeEndIsotopic_posCurl rfl (fun _ _ => rfl)

/-- The two curls, the strand with a positive kink and the curl with a positive crossing made
of seven pieces, are isotopic framed tangles. -/
theorem posCurl_freeEndIsotopic_curl : posCurl.FreeEndIsotopic (curl true) :=
  posCurl_freeEndIsotopic_twist_one.trans
    curl_fixedEndIsotopic_twist.1.isotopic.freeEndIsotopic.symm

/-! ### The twist -/

/-- The tangle under the twist is the single vertical strand directed downwards, and both of
its words are the one-letter word `+`. -/
theorem fullTwist_toTangle :
    fullTwist.toTangleB = TangleB.strands [true] ∧ fullTwist.botWord = [true] ∧
      fullTwist.topWord = [true] :=
  ⟨rfl, (twist_words 1).1, (twist_words 1).2⟩

/-- Up to the parameter `1/3` and from `2/3` on the framing of the twist is the blackboard
framing, and half way along the strand the framing vector points away from the viewer: there
it has made half a turn. -/
theorem fullTwist_arcFrame :
    fullTwist.arcFrame 0 (1 / 3) = ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) ∧
      fullTwist.arcFrame 0 (1 / 2) = ((0 : ℝ), (1 : ℝ), (0 : ℝ)) ∧
      fullTwist.arcFrame 0 (2 / 3) = ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) :=
  ⟨twist_arcFrame_of_le 1 le_rfl, TangleB.Curve.turningFrame_one_half,
    twist_arcFrame_of_ge 1 le_rfl⟩

/-- The twist does not carry the blackboard framing, so it is not the framed straight strand. -/
theorem not_isBlackboard_fullTwist : ¬ fullTwist.IsBlackboard ∧ fullTwist ≠ strands [true] := by
  have key : ¬ fullTwist.IsBlackboard := by
    intro h
    have h1 := h.1 0 (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [fullTwist_arcFrame.2.1] at h1
    have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h1
    norm_num at h2
  exact ⟨key, fun h => key (h ▸ strands_isBlackboard [true])⟩

/-- Halfway along the twist, where the framing vector is `(0, 1, 0)` and the strand runs in the
direction `(0, 0, -1)`, the framing vector moves in the direction of the positive `x`-axis,
which is the direction of `(0, 0, -1) × (0, 1, 0)`: a right-handed turn. -/
theorem fullTwist_deriv_arcFrame_half :
    deriv (fullTwist.arcFrame 0) (1 / 2) = (12 * Real.pi, (0 : ℝ), (0 : ℝ)) :=
  TangleB.Curve.deriv_turningFrame_one_half

/-- The framing of the twist turns about the strand by the total angle `2π`, right-handedly:
with `T = (0, 0, -1)` the unit tangent of the strand and `ν` the framing vector, the integral of
`(T × ν) · ν' = ν_y ν'_x - ν_x ν'_y` along the strand is `2π`. -/
theorem fullTwist_total_turning :
    ∫ t in (0 : ℝ)..1, ((fullTwist.arcFrame 0 t).2.1 * (deriv (fullTwist.arcFrame 0) t).1 -
        (fullTwist.arcFrame 0 t).1 * (deriv (fullTwist.arcFrame 0) t).2.1) = 2 * Real.pi := by
  have h := twist_total_turning 1
  rw [Int.cast_one, mul_one] at h
  exact h

/-- **The framing of the twist makes exactly one right-handed full turn**: its framing number,
the linking integral of the strand with its push-off along the framing divided by `4π`, is
`1`. -/
theorem framingNumber_fullTwist : fullTwist.framingNumber 0 = 1 := by
  have h := framingNumber_twist 1
  rw [Int.cast_one] at h
  exact h

/-- The twist is not isotopic, even with free ends, to the straight ribbon, nor to the strand
with one left-handed full turn. -/
theorem not_freeEndIsotopic_fullTwist :
    ¬ fullTwist.FreeEndIsotopic (strands [true]) ∧ ¬ fullTwist.FreeEndIsotopic (twist (-1)) :=
  (freeEndIsotopic_twist_iff 1 1).2

/-- **The twist among the framings of the straight strand.** A framing of the straight strand
is fixed-end isotopic to the twist exactly when its framing number is `1`. -/
theorem fixedEndIsotopic_fullTwist_iff {T : FramedTangleB 1 0}
    (hT : T.toTangleB = TangleB.strands [true]) :
    T.FixedEndIsotopic fullTwist ↔ T.framingNumber 0 = 1 := by
  have h := fixedEndIsotopic_twist_iff_framingNumber hT 1
  rw [Int.cast_one] at h
  exact h

/-- **The first Reidemeister move gives the twist.** The strand with a positive kink, in the
blackboard framing, pulls straight into the twist, and so does the curl with a positive crossing
that is made of a cup, a crossing and a cap. -/
theorem curl_fixedEndIsotopic_fullTwist :
    (curl true).FixedEndIsotopic fullTwist ∧ posCurl.FreeEndIsotopic fullTwist :=
  ⟨curl_fixedEndIsotopic_twist.1, posCurl_freeEndIsotopic_twist_one⟩

/-- **The twist is the positive curl made of the elementary tangles.** There is a framed tangle
with the blackboard framing that is isotopic to the twist and whose tangle is a stack of three
levels: a strand with a cap beside it, on top of the positive crossing with a strand beside it,
on top of a strand with a cup beside it. So the hand of the twist is the one that the positive
crossing gives to a kink of a ribbon. -/
theorem exists_isProduct_freeEndIsotopic_fullTwist :
    ∃ (A : TangleB 2 0) (B : TangleB 3 0) (C P : TangleB 2 0) (K : FramedTangleB 1 0),
      (strands [true]).toTangleB.IsTensor (cap false).toTangleB A ∧
        (crossing true false false).toTangleB.IsTensor (strands [false]).toTangleB B ∧
        (strands [true]).toTangleB.IsTensor (cup true).toTangleB C ∧ B.IsProduct C P ∧
        A.IsProduct P K.toTangleB ∧ K.IsBlackboard ∧ K.FreeEndIsotopic fullTwist := by
  obtain ⟨A, B, C, P, hA, hB, hC, hP, hK⟩ := exists_isProduct_posCurl
  exact ⟨A, B, C, P, posCurl, hA, hB, hC, hP, hK, posCurl_isBlackboard,
    posCurl_freeEndIsotopic_twist_one⟩

end FramedTangleB.ElementarySanity
