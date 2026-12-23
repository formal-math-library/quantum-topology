/-
Tests of `TangleB.DiagramEquivalent`, equivalence of tangle diagrams: it is an equivalence relation
on the tangles in generic position; it does not see the parametrisation or the depth of a tangle;
horizontal rescalings, homotheties and vertical stretchings of the box give equivalent diagrams, and
so does bending a strand along the horizontal lines; a strand in a higher box is reached by two
moves and not by one;
it keeps the number of crossings, their signs, their heights relative to the box, and the words of
signs on the boundary lines; a strand is equivalent to a strand only if they are directed alike; a crossing is not equivalent to two strands, to the opposite crossing, or to itself with the
level of the crossing moved.
-/
import Canon.Tangle.DiagramEquivalence
import Canon.Lemmas.Tangle.DiagramEquivalence
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Tangle.Diagram.Sanity

namespace TangleB.DiagramEquivalenceSanity

open Set

variable {a c : ℕ} {T T' T'' : TangleB a c}

/-! ### An equivalence relation on the tangles in generic position -/

/-- A tangle has a diagram equivalent to itself exactly when it has a diagram at all, that is,
when it is in generic position. -/
theorem diagramEquivalent_self_iff (T : TangleB a c) :
    T.DiagramEquivalent T ↔ T.HasGenericProjection :=
  ⟨fun h => h.1, DiagramEquivalent.refl⟩

/-- Tangles with equivalent diagrams are both in generic position. -/
theorem hasGenericProjection_of_diagramEquivalent (h : T.DiagramEquivalent T') :
    T.HasGenericProjection ∧ T'.HasGenericProjection :=
  h.hasGenericProjection

/-- Equivalence of diagrams is an equivalence relation on the tangles in generic position. -/
theorem diagramEquivalent_equivalence :
    Equivalence fun S S' : {S : TangleB a c // S.HasGenericProjection} =>
      S.1.DiagramEquivalent S'.1 :=
  ⟨fun S => DiagramEquivalent.refl S.2, fun h => h.symm, fun h h' => h.trans h'⟩

/-- Each of the two moves gives equivalent diagrams, and so does every finite sequence of
moves. -/
theorem diagramEquivalent_of_moves (T₁ T₂ : TangleB a c)
    (h₁ : T.IsLevelMove T₁ ∨ T.IsScalingMove T₁) (h₂ : T₂.IsLevelMove T₁ ∨ T₂.IsScalingMove T₁)
    (h₃ : T₂.IsLevelMove T' ∨ T₂.IsScalingMove T') : T.DiagramEquivalent T' :=
  ((DiagramEquivalent.of_move h₁).trans (DiagramEquivalent.of_move h₂).symm).trans
    (DiagramEquivalent.of_move h₃)

/-! ### The diagram of an oriented tangle -/

/-- The diagram does not depend on the parametrisation: an orientation-preserving change of
parametrisation of a tangle in generic position has an equivalent diagram. -/
theorem diagramEquivalent_of_isReparam (hT : T.HasGenericProjection) (h : T.IsReparam T') :
    T.DiagramEquivalent T' :=
  DiagramEquivalent.of_move (Or.inl (isLevelMove_of_covers hT ((IsReparam.diagram_eq h).1.1 hT)
    h.height_eq.symm h (covers_self T)))

/-- The diagram does not depend on the depth of the points of a tangle, only on their order: two
tangles in generic position with the same height whose points at equal parameters differ by an
increasing change of the coordinate `y` have equivalent diagrams. -/
theorem diagramEquivalent_of_depth (hT : T.HasGenericProjection) (hT' : T'.HasGenericProjection)
    (hh : T'.height = T.height) {η : ℝ → ℝ} (hη : StrictMono η)
    (harc : ∀ i t, T'.arc i t = ((T.arc i t).1, η (T.arc i t).2.1, (T.arc i t).2.2))
    (hcirc : ∀ j t, T'.circle j t = ((T.circle j t).1, η (T.circle j t).2.1, (T.circle j t).2.2)) :
    T.DiagramEquivalent T' := by
  refine DiagramEquivalent.of_move (Or.inl (isLevelMove_of_covers hT hT' hh (IsReparam.refl T') ?_))
  have key : ∀ m ∈ T.matchedPoints T', m.2 = (m.1.1, η m.1.2.1, m.1.2.2) := by
    rintro m (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact harc i t
    · exact hcirc j t
  intro m hm m' hm'
  rw [key m hm, key m' hm']
  exact ⟨rfl, fun h => ⟨h.1, hη h.2⟩, fun h => ⟨h.1, hη.lt_iff_lt.1 h.2⟩⟩

/-! ### Rescalings -/

/-- Rescaling the box of a tangle in generic position by `(x, y, z) ↦ (f x, y, r z)`, with `f` an
increasing diffeomorphism of the `x`-axis and `r > 0`, gives an equivalent diagram: the homothety
of factor `r` is a move (b), and the remaining change of the `x`-coordinate is a move (a). -/
theorem diagramEquivalent_rescale (hT : T.HasGenericProjection) {f : ℝ → ℝ} (hf : IsIncrDiffeo f)
    (hf0 : f 0 = 0) {r : ℝ} (hr : 0 < r) :
    T.DiagramEquivalent (T.rescale f (fun z => r * z) hf (isIncrDiffeo_stretch hr) hf0
      (mul_zero r)) := by
  have h1 := isScalingMove_rescale hT hr
  have hf' : IsIncrDiffeo fun x => f (r⁻¹ * x) := hf.comp (isIncrDiffeo_stretch (inv_pos.2 hr))
  have hf'0 : f (r⁻¹ * 0) = 0 := by rw [mul_zero, hf0]
  have h2 := isLevelMove_rescale (hasGenericProjection_of_move (Or.inr h1)).2 hf' hf'0
  have e : ∀ x : ℝ, f (r⁻¹ * (r * x)) = f x := fun x => by rw [inv_mul_cancel_left₀ hr.ne']
  have he : (T.rescale (fun x => r * x) (fun z => r * z) (isIncrDiffeo_stretch hr)
      (isIncrDiffeo_stretch hr) (mul_zero r) (mul_zero r)).rescale (fun x => f (r⁻¹ * x))
        (fun z => z) hf' isIncrDiffeo_id hf'0 rfl =
      T.rescale f (fun z => r * z) hf (isIncrDiffeo_stretch hr) hf0 (mul_zero r) :=
    ext_of (e _) rfl (fun i t => Prod.ext (e _) rfl) (fun j t => Prod.ext (e _) rfl)
  rw [← he]
  exact (DiagramEquivalent.of_move (Or.inr h1)).trans (DiagramEquivalent.of_move (Or.inl h2))

/-- Stretching a tangle in generic position in height gives an equivalent diagram: the stretching
is a homothety followed by a rescaling of the width. -/
theorem diagramEquivalent_stretch (hT : T.HasGenericProjection) {r : ℝ} (hr : 0 < r) :
    T.DiagramEquivalent (T.stretch r hr) :=
  diagramEquivalent_rescale hT isIncrDiffeo_id rfl hr

/-- The elementary crossings, drawn in a box twice as high, have equivalent diagrams; the height
of the box is not kept by the equivalence. -/
theorem diagramEquivalent_crossing_stretch (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).DiagramEquivalent ((crossing pos up₀ up₁).stretch 2 two_pos) ∧
      ((crossing pos up₀ up₁).stretch 2 two_pos).height = 2 ∧ (crossing pos up₀ up₁).height = 1 :=
  ⟨diagramEquivalent_stretch (hasGenericProjection_crossing pos up₀ up₁) two_pos, by
    rw [stretch_height]
    show (2 : ℝ) * 1 = 2
    norm_num, rfl⟩

/-- A strand in a box twice as high has an equivalent diagram. -/
theorem diagramEquivalent_strands_stretch (b : Bool) :
    (strands [b]).DiagramEquivalent ((strands [b]).stretch 2 two_pos) :=
  diagramEquivalent_stretch (hasGenericProjection_strands [b]) two_pos

/-- No single move leads from a strand to the same strand in a box twice as high, so that
sequences of moves are needed: a move (a) keeps the height of the box, and the move (b) of factor
`2` carries the strand, which stands over `x = 1/2` in both boxes, to a strand over `x = 1`. -/
theorem not_move_strands_stretch (b : Bool) :
    ¬ ((strands [b]).IsLevelMove ((strands [b]).stretch 2 two_pos) ∨
      (strands [b]).IsScalingMove ((strands [b]).stretch 2 two_pos)) := by
  rintro (⟨hh, -⟩ | ⟨r, hr, hh, -, -, T₀, hre, hc⟩)
  · have : (2 : ℝ) * 1 = 1 := hh
    norm_num at this
  · have hr2 : r = 2 := by
      have : (2 : ℝ) * 1 = r * 1 := hh
      linarith
    have hm : ((strands [b]).arc 0 0, T₀.arc 0 0) ∈ (strands [b]).matchedPoints T₀ :=
      Or.inl ⟨0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have h1 : (T₀.arc 0 0).1 = r * ((strands [b]).arc 0 0).1 :=
      congrArg Prod.fst (hc _ hm _ hm).1
    have h2 : T₀.arc 0 0 ∈ ((strands [b]).stretch 2 two_pos).carrier := by
      rw [← hre.carrier_eq]
      exact Or.inl (mem_iUnion.2 ⟨0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
    have h3 : ∀ p ∈ ((strands [b]).stretch 2 two_pos).carrier, p.1 = 1 / 2 := by
      rintro p (hp | hp)
      · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hp
        have hi : ((i : ℕ) : ℝ) = 0 := by
          have hlt : (i : ℕ) < 1 := i.isLt
          have : (i : ℕ) = 0 := by omega
          rw [this]
          norm_num
        show 1 / 2 + ((i : ℕ) : ℝ) = 1 / 2
        rw [hi, add_zero]
      · obtain ⟨j, -⟩ := mem_iUnion.1 hp
        exact j.elim0
    have h4 : ((strands [b]).arc 0 0).1 = 1 / 2 := by
      show (1 : ℝ) / 2 + ((0 : Fin 1) : ℕ) = 1 / 2
      norm_num
    rw [h3 _ h2, h4, hr2] at h1
    norm_num at h1

/-- A strand that is bent to the right at every height but those of its end points has a diagram
equivalent to that of the straight strand: the isotopy `(x, t) ↦ (x + s t (1 - t), t)` of the
plane, which moves every horizontal line along itself by an amount that depends on its height,
carries one diagram to the other. -/
theorem diagramEquivalent_bentStrand : (bentStrand 0).DiagramEquivalent (bentStrand 1) := by
  have hΦ : IsLevelIsotopy fun s p => p.1 + s * (p.2 * (1 - p.2)) := by
    refine ⟨by fun_prop, fun p => by simp, fun s _ t => ⟨by fun_prop, fun x => ?_, fun y =>
      ⟨y - s * (t * (1 - t)), by ring⟩⟩⟩
    have hd : HasDerivAt (fun x : ℝ => x + s * (t * (1 - t))) 1 x :=
      (hasDerivAt_id x).add_const _
    rw [hd.deriv]
    exact one_pos
  refine DiagramEquivalent.of_move (Or.inl ⟨rfl, _, hΦ, hasGenericProjection_bentStrand 0,
    hasGenericProjection_bentStrand 1, bentStrand 1, IsReparam.refl _, ?_⟩)
  have key : ∀ m ∈ (bentStrand 0).matchedPoints (bentStrand 1),
      ∃ t : ℝ, m = ((1, 0, t), (1 + t * (1 - t), 0, t)) := by
    rintro m (⟨i, t, -, rfl⟩ | ⟨j, -⟩)
    · refine ⟨t, Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)⟩
      · show 1 + Real.smoothTransition 0 * (t * (1 - t)) = 1
        rw [Real.smoothTransition.zero]
        ring
      · show 1 + Real.smoothTransition 1 * (t * (1 - t)) = 1 + t * (1 - t)
        rw [Real.smoothTransition.one]
        ring
    · exact j.elim0
  intro m hm m' hm'
  obtain ⟨t, rfl⟩ := key m hm
  obtain ⟨t', rfl⟩ := key m' hm'
  refine ⟨Prod.ext ?_ rfl, fun h => absurd h.2 (lt_irrefl _), fun h => absurd h.2 (lt_irrefl _)⟩
  show 1 + t * (1 - t) = 1 + 1 * (t * (1 - t))
  ring

/-! ### Invariants -/

/-- A move keeps the heights of the positive crossings relative to the height of the
box. -/
theorem image_positive_eq_of_move {S S' : TangleB a c}
    (h : S.IsLevelMove S' ∨ S.IsScalingMove S') :
    (fun x : ℝ × ℝ => x.2 / S.height) '' {x | S.IsPositiveCrossing x} =
      (fun x : ℝ × ℝ => x.2 / S'.height) '' {x | S'.IsPositiveCrossing x} := by
  obtain ⟨H, r, hH, hh, -, -, T₀, hre, hc⟩ := exists_stripMap_of_move h
  have hc' : Covers H S T₀ := hc
  have e : {x | S'.IsPositiveCrossing x} = H '' {x | S.IsPositiveCrossing x} := by
    rw [← hc'.setOf_isPositiveCrossing_eq hH]
    ext x
    exact ((IsReparam.diagram_eq hre).2.2 x).symm
  rw [e, image_image]
  refine image_congr fun x _ => ?_
  rw [hH.2.1, hh, mul_div_mul_left _ _ hH.1.ne']

/-- Equivalent diagrams have the same number of crossings. -/
theorem encard_crossings_eq (h : T.DiagramEquivalent T') :
    T.crossings.encard = T'.crossings.encard :=
  h.apply_eq (fun S => S.crossings.encard) fun _ _ hm => encard_crossings_eq_of_move hm

/-- The moves keep every horizontal line, up to one common factor: equivalent diagrams have their
crossings at the same heights, relative to the height of the box. -/
theorem image_crossings_eq (h : T.DiagramEquivalent T') :
    (fun x : ℝ × ℝ => x.2 / T.height) '' T.crossings =
      (fun x : ℝ × ℝ => x.2 / T'.height) '' T'.crossings :=
  h.apply_eq (fun S => (fun x : ℝ × ℝ => x.2 / S.height) '' S.crossings)
    fun _ _ hm => image_crossings_eq_of_move hm

/-- The moves keep the branch in front at every crossing and the directions of the branches:
equivalent diagrams have their positive crossings at the same heights, relative to the height of
the box. -/
theorem image_positive_eq (h : T.DiagramEquivalent T') :
    (fun x : ℝ × ℝ => x.2 / T.height) '' {x | T.IsPositiveCrossing x} =
      (fun x : ℝ × ℝ => x.2 / T'.height) '' {x | T'.IsPositiveCrossing x} :=
  h.apply_eq (fun S => (fun x : ℝ × ℝ => x.2 / S.height) '' {x | S.IsPositiveCrossing x})
    fun _ _ hm => image_positive_eq_of_move hm

/-- Equivalent diagrams have the same words of signs on the top and on the bottom boundary
line. -/
theorem words_eq (h : T.DiagramEquivalent T') :
    T.topWord = T'.topWord ∧ T.botWord = T'.botWord :=
  h.apply_eq (fun S => (S.topWord, S.botWord))
    (fun _ _ hm => Prod.ext (words_eq_of_move hm).1 (words_eq_of_move hm).2) |> Prod.ext_iff.1

/-! ### Diagrams that are not equivalent -/

/-- The diagrams of two single strands are equivalent exactly when the strands are directed in the
same way: a diagram is the diagram of an oriented tangle. -/
theorem diagramEquivalent_strands_iff (b b' : Bool) :
    (strands [b]).DiagramEquivalent (strands [b']) ↔ b = b' := by
  constructor
  · intro h
    have h1 := (words_eq h).1
    rw [strands_topWord, strands_topWord] at h1
    simpa using h1
  · rintro rfl
    exact DiagramEquivalent.refl (hasGenericProjection_strands _)

/-- An elementary crossing and two parallel strands do not have equivalent diagrams. -/
theorem not_diagramEquivalent_crossing_strands (pos up₀ up₁ b₀ b₁ : Bool) :
    ¬ (crossing pos up₀ up₁).DiagramEquivalent (strands [b₀, b₁]) := by
  intro h
  have h1 := encard_crossings_eq h
  rw [crossings_crossing, crossings_strands] at h1
  simp at h1

/-- The crossings `X₊` and `X₋` with the same directions of their strands have the same
projection, but their diagrams are not equivalent: the branch in front is part of a diagram. -/
theorem not_diagramEquivalent_crossing_pos_neg (up₀ up₁ : Bool) :
    ¬ (crossing true up₀ up₁).DiagramEquivalent (crossing false up₀ up₁) := by
  intro h
  have h1 := image_positive_eq h
  have hp : ∀ pos : Bool, {x | (crossing pos up₀ up₁).IsPositiveCrossing x} =
      if (pos = true ↔ up₀ = up₁) then {(1, 1 / 2)} else ∅ := by
    intro pos
    ext x
    split_ifs with hc
    · constructor
      · intro hx
        have := IsPositiveCrossing.mem_crossings hx
        rwa [crossings_crossing] at this
      · rintro rfl
        exact (isPositiveCrossing_crossing pos up₀ up₁).2 hc
    · simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hx
      have hm := IsPositiveCrossing.mem_crossings hx
      rw [crossings_crossing] at hm
      rw [mem_singleton_iff.1 hm] at hx
      exact hc ((isPositiveCrossing_crossing pos up₀ up₁).1 hx)
  rw [hp true, hp false] at h1
  by_cases hu : up₀ = up₁
  · simp [hu] at h1
  · simp [hu] at h1

/-- Two isotopic tangles need not have equivalent diagrams: rescaling the height of the box of an
elementary crossing by `z ↦ (z + z³) / 2` gives an isotopic tangle in a box of the same height
whose crossing lies at the height `5/16` instead of `1/2`, and no sequence of moves changes the
relative height of a crossing. -/
theorem not_diagramEquivalent_crossing_cubic (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).IsotopicB ((crossing pos up₀ up₁).rescale (fun x => x)
      (fun z => (z + z ^ 3) / 2) isIncrDiffeo_id isIncrDiffeo_cubic rfl (by norm_num)) ∧
    ((crossing pos up₀ up₁).rescale (fun x => x) (fun z => (z + z ^ 3) / 2) isIncrDiffeo_id
      isIncrDiffeo_cubic rfl (by norm_num)).height = (crossing pos up₀ up₁).height ∧
    ¬ (crossing pos up₀ up₁).DiagramEquivalent ((crossing pos up₀ up₁).rescale (fun x => x)
      (fun z => (z + z ^ 3) / 2) isIncrDiffeo_id isIncrDiffeo_cubic rfl (by norm_num)) := by
  have hh : ((crossing pos up₀ up₁).rescale (fun x => x) (fun z => (z + z ^ 3) / 2)
      isIncrDiffeo_id isIncrDiffeo_cubic rfl (by norm_num)).height = 1 := by
    show ((1 : ℝ) + 1 ^ 3) / 2 = 1
    norm_num
  refine ⟨IsRescaling.isotopic ⟨_, _, isRescalingVia_rescale _ _ _ _ _⟩, hh, fun h => ?_⟩
  have h1 := image_crossings_eq h
  rw [crossings_rescale, crossings_crossing, hh] at h1
  have h2 : ((1 : ℝ) / 2) / (crossing pos up₀ up₁).height ∈
      (fun x : ℝ × ℝ => x.2 / (crossing pos up₀ up₁).height) '' {(1, 1 / 2)} :=
    ⟨_, rfl, rfl⟩
  rw [h1] at h2
  obtain ⟨x, ⟨x₀, hx₀, rfl⟩, hx⟩ := h2
  rw [mem_singleton_iff.1 hx₀] at hx
  have h3 : (crossing pos up₀ up₁).height = 1 := rfl
  rw [h3] at hx
  norm_num at hx

end TangleB.DiagramEquivalenceSanity
