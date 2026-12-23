/-
Tests of the elementary tangles: the strand, the crossings, the cap and the cup are elementary,
with each of their directions; so is a crossing with its arcs listed in the other order, and so
are a cap in a box of another size and a round cap, since a
tangle only has to be equivalent to one of the models; a crossing with a strand directed
downwards is elementary as an unoriented tangle but not as an oriented one; parallel strands,
the empty tangle, tangles with a closed component or with three arcs are not elementary; the
end points of an elementary tangle are counted; an elementary oriented tangle is equivalent to
exactly one of the eight models, and `X₊` is not equivalent to `X₋`; the generator of the braid
group on three strands that crosses the last two strands is a tensor product of two elementary
tangles, with the second strand over the third.
-/
import Canon.Tangle.IsElementary
import Canon.Lemmas.Tangle.IsElementary
import Canon.Lemmas.Tangle.CapCupCircle
import Canon.Lemmas.Tangle.Product

namespace TangleB.IsElementarySanity

variable {oriented : Bool} {a c : ℕ}

/-! ### The models -/

/-- The strand `id` and the strand `id*` are elementary, as oriented and as unoriented
tangles. -/
theorem strand_isElementary (oriented down : Bool) : IsElementary oriented (strands [down]) :=
  .strand down (IsotopicB.refl _)

/-- The crossings `X₊` and `X₋` with both strands directed upwards are elementary. -/
theorem crossing_isElementary (oriented pos : Bool) :
    IsElementary oriented (crossing pos true true) :=
  .cross pos true true (fun _ => ⟨rfl, rfl⟩) (IsotopicB.refl _)

/-- The two caps are elementary. -/
theorem cap_isElementary (oriented rightward : Bool) : IsElementary oriented (cap rightward) :=
  .max rightward (IsotopicB.refl _)

/-- The two cups are elementary. -/
theorem cup_isElementary (oriented rightward : Bool) : IsElementary oriented (cup rightward) :=
  .min rightward (IsotopicB.refl _)

/-! ### Tangles equivalent to the models -/

/-- A tangle equivalent to an elementary tangle is elementary. -/
theorem of_isotopicB {T T' : TangleB a c} (hT : IsElementary oriented T)
    (h : T'.IsotopicB T) : IsElementary oriented T' := by
  cases hT with
  | strand d hd => exact .strand d (h.trans hd)
  | cross pos u₀ u₁ hup hc => exact .cross pos u₀ u₁ hup (h.trans hc)
  | max r hr => exact .max r (h.trans hr)
  | min r hr => exact .min r (h.trans hr)

/-- Being elementary is a property of the equivalence class of a tangle. -/
theorem iff_of_isotopicB {T T' : TangleB a c} (h : T.IsotopicB T') :
    IsElementary oriented T ↔ IsElementary oriented T' :=
  ⟨fun hT => of_isotopicB hT h.symm, fun hT => of_isotopicB hT h⟩

/-- A cap drawn in a box of width `4` and height `3` is elementary: the box of a tangle may be
rescaled. -/
theorem stretched_cap_isElementary (oriented rightward : Bool) :
    IsElementary oriented ((cap rightward).scaleBox 2 3 two_pos three_pos) ∧
      ((cap rightward).scaleBox 2 3 two_pos three_pos).width = 4 ∧
      ((cap rightward).scaleBox 2 3 two_pos three_pos).height = 3 := by
  refine ⟨.max rightward (scaleBox_isotopicB _ _ _ _ _), ?_, ?_⟩
  · rw [scaleBox_width]
    show (2 : ℝ) * 2 = 4
    norm_num
  · rw [scaleBox_height]
    show (3 : ℝ) * 1 = 3
    norm_num

/-- The round cap, the upper half of the circle of radius `1/2` about the point `(1, 0, 0)`, is
elementary: the curve that draws a cap does not matter. -/
theorem round_cap_isElementary (oriented : Bool) :
    IsElementary oriented
      (halfCircleCap 2 1 1 (1 / 2) true (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)) :=
  .max true halfCircleCap_fixedEndIsotopic_cap.isotopic

/-- The components of a tangle are unnumbered: the crossing with its two arcs listed in the
other order, so that arc `1` starts at the lower left end point, is a tangle with two other
parametrising arcs, and it is elementary. -/
theorem renumbered_crossing_isElementary (oriented pos : Bool) :
    ∃ T : TangleB 2 0, T.arc 0 = (crossing pos true true).arc 1 ∧
      T.arc 1 = (crossing pos true true).arc 0 ∧ IsElementary oriented T := by
  let C := crossing pos true true
  let σ := Equiv.swap (0 : Fin 2) 1
  let T : TangleB 2 0 :=
    { C with
      arc := fun i => C.arc (σ i)
      arc_contDiff := fun i => C.arc_contDiff _
      arc_deriv_ne_zero := fun i => C.arc_deriv_ne_zero _
      arc_injective := fun i i' t ht t' ht' h =>
        have h' := C.arc_injective _ _ t ht t' ht' h
        ⟨σ.injective h'.1, h'.2⟩
      arc_ne_circle := fun _ j => j.elim0
      arc_mem_openBox := fun i => C.arc_mem_openBox _
      arc_zero_mem := fun i => C.arc_zero_mem _
      arc_one_mem := fun i => C.arc_one_mem _ }
  have hr : T.IsReparam C :=
    ⟨σ, 1, fun _ => id, fun _ => id, rfl, rfl,
      fun _ => ⟨⟨contDiff_id, fun t => by simp, Function.surjective_id⟩, rfl, rfl,
        fun _ _ => rfl⟩, fun j => j.elim0⟩
  exact ⟨T, congrArg C.arc (Equiv.swap_apply_left 0 1), congrArg C.arc (Equiv.swap_apply_right 0 1),
    .cross pos true true (fun _ => ⟨rfl, rfl⟩) hr.fixedEndIsotopic.isotopic⟩

/-! ### Oriented and unoriented tangles -/

/-- An elementary oriented tangle is elementary as an unoriented tangle. -/
theorem unoriented_of_oriented {T : TangleB a c} (h : IsElementary true T) :
    IsElementary false T := by
  cases h with
  | strand d hd => exact .strand d hd
  | cross pos u₀ u₁ hup hc => exact .cross pos u₀ u₁ (fun h => absurd h (by decide)) hc
  | max r hr => exact .max r hr
  | min r hr => exact .min r hr

/-- As unoriented tangles the crossings are elementary whichever way their strands are
directed. -/
theorem crossing_isElementary_unoriented (pos up₀ up₁ : Bool) :
    IsElementary false (crossing pos up₀ up₁) :=
  .cross pos up₀ up₁ (fun h => absurd h (by decide)) (IsotopicB.refl _)

/-- As an oriented tangle a crossing is elementary only when both its strands are directed
upwards: a crossing with a strand directed downwards is not an elementary oriented tangle. -/
theorem crossing_isElementary_oriented_iff (pos up₀ up₁ : Bool) :
    IsElementary true (crossing pos up₀ up₁) ↔ up₀ = true ∧ up₁ = true := by
  constructor
  · intro h
    cases h with
    | cross pos' v₀ v₁ hup hc =>
      obtain ⟨rfl, rfl⟩ := hup rfl
      exact (crossing_eq_of_freeEndIsotopic hc.freeEndIsotopic).2
  · rintro ⟨rfl, rfl⟩
    exact crossing_isElementary true pos

/-! ### Tangles that are not elementary -/

/-- An elementary tangle has no closed component, and one or two arcs. -/
theorem arcs_of_isElementary {T : TangleB a c} (h : IsElementary oriented T) :
    c = 0 ∧ (a = 1 ∨ a = 2) := by
  cases h with
  | strand d hd => exact ⟨rfl, Or.inl rfl⟩
  | cross pos u₀ u₁ hup hc => exact ⟨rfl, Or.inr rfl⟩
  | max r hr => exact ⟨rfl, Or.inl rfl⟩
  | min r hr => exact ⟨rfl, Or.inl rfl⟩

/-- The empty tangle is not elementary. -/
theorem not_isElementary_strands_nil (oriented : Bool) : ¬ IsElementary oriented (strands []) :=
  fun h => by
    have := (arcs_of_isElementary h).2
    simp at this

/-- Two parallel strands are not elementary, whatever their directions: they are not equivalent
to a crossing. -/
theorem not_isElementary_strands_pair (oriented d₀ d₁ : Bool) :
    ¬ IsElementary oriented (strands [d₀, d₁] : TangleB 2 0) := by
  intro h
  cases h with
  | cross pos u₀ u₁ hup hc =>
    exact crossing_not_freeEndIsotopic_strands pos u₀ u₁ d₀ d₁ hc.freeEndIsotopic.symm

/-! ### The end points of an elementary tangle -/

/-- The end points of an elementary tangle: one on the bottom and one on the top for a strand,
two and two for a crossing, two on the bottom and none on the top for a cap, none on the bottom
and two on the top for a cup. -/
theorem ends_of_isElementary {T : TangleB a c} (h : IsElementary oriented T) :
    (T.botWord.length, T.topWord.length) ∈
      ({(1, 1), (2, 2), (2, 0), (0, 2)} : Set (ℕ × ℕ)) := by
  cases h with
  | strand d hd => simp [hd.botWord_eq, hd.topWord_eq, strands_botWord, strands_topWord]
  | cross pos u₀ u₁ hup hc =>
    simp [hc.botWord_eq, hc.topWord_eq, crossing_botWord, crossing_topWord]
  | max r hr => simp [hr.botWord_eq, hr.topWord_eq, cap_botWord, cap_topWord]
  | min r hr => simp [hr.botWord_eq, hr.topWord_eq, cup_botWord, cup_topWord]

/-! ### The classes of elementary tangles -/

/-- The six models with one arc: the strand, the cap and the cup, each with its two
directions. -/
noncomputable def oneArcModel (kind : Fin 3) (b : Bool) : TangleB 1 0 :=
  ![strands [b], cap b, cup b] kind

/-- An elementary tangle with one arc is equivalent to exactly one of the six models `id`, `id*`,
the two caps and the two cups. -/
theorem existsUnique_oneArcModel {T : TangleB 1 0} (h : IsElementary oriented T) :
    ∃! p : Fin 3 × Bool, T.IsotopicB (oneArcModel p.1 p.2) := by
  have key : ∀ p q : Fin 3 × Bool, T.IsotopicB (oneArcModel p.1 p.2) →
      T.IsotopicB (oneArcModel q.1 q.2) → p = q := by
    rintro ⟨k, b⟩ ⟨k', b'⟩ hp hq
    have ht := hp.topWord_eq.symm.trans hq.topWord_eq
    have hb := hp.botWord_eq.symm.trans hq.botWord_eq
    fin_cases k <;> fin_cases k' <;> cases b <;> cases b' <;>
      simp [oneArcModel, strands_topWord, strands_botWord, cap_topWord, cap_botWord,
        cup_topWord, cup_botWord] at ht hb ⊢
  cases h with
  | strand d hd => exact ⟨(0, d), hd, fun q hq => key q (0, d) hq hd⟩
  | max r hr => exact ⟨(1, r), hr, fun q hq => key q (1, r) hq hr⟩
  | min r hr => exact ⟨(2, r), hr, fun q hq => key q (2, r) hq hr⟩

/-- An elementary oriented tangle with two arcs is equivalent to exactly one of `X₊` and `X₋`,
with both strands directed upwards. -/
theorem existsUnique_crossing {T : TangleB 2 0} (h : IsElementary true T) :
    ∃! pos : Bool, T.IsotopicB (crossing pos true true) := by
  cases h with
  | cross pos u₀ u₁ hup hc =>
    obtain ⟨rfl, rfl⟩ := hup rfl
    refine ⟨pos, hc, fun pos' hc' => ?_⟩
    exact (crossing_eq_of_freeEndIsotopic (hc'.symm.trans hc).freeEndIsotopic).1

/-- `X₊` and `X₋` are two different elementary tangles. -/
theorem crossing_pos_not_isotopicB_neg :
    IsElementary true (crossing true true true) ∧ IsElementary true (crossing false true true) ∧
      ¬ (crossing true true true).IsotopicB (crossing false true true) :=
  ⟨crossing_isElementary true true, crossing_isElementary true false, fun h =>
    absurd (crossing_eq_of_freeEndIsotopic h.freeEndIsotopic).1 (by decide)⟩

/-! ### Tensor products of elementary tangles -/

/-- The generator `σ₂` of the braid group on three strands is `id ⊗ X₊`, a tensor product of
two elementary tangles which is not elementary. It is drawn in a box of width `3`: the first
strand stands at `x = 1/2`, the second runs from `x = 3/2` to `x = 5/2` over the third, on the
side of the viewer, and the third runs back from `x = 5/2` to `x = 3/2`. -/
theorem exists_isTensor_strand_crossing :
    ∃ A : TangleB 3 0, (strands [false]).IsTensor (crossing true true true) A ∧
      IsElementary true (strands [false]) ∧ IsElementary true (crossing true true true) ∧
      (∀ t, A.arc 0 t = (1 / 2, 0, t)) ∧
      (A.arc 1 0 = (3 / 2, 0, 0) ∧ A.arc 1 (1 / 2) = (2, -1 / 4, 1 / 2) ∧
        A.arc 1 1 = (5 / 2, 0, 1)) ∧
      (A.arc 2 0 = (5 / 2, 0, 0) ∧ A.arc 2 (1 / 2) = (2, 1 / 4, 1 / 2) ∧
        A.arc 2 1 = (3 / 2, 0, 1)) ∧
      ¬ IsElementary true A := by
  have hh : (strands [false]).height = (crossing true true true).height := rfl
  refine ⟨tensor (strands [false]) (crossing true true true) hh, isTensor_tensor _ _ hh,
    strand_isElementary true false, crossing_isElementary true true, ?_, ?_, ?_, fun h => ?_⟩
  · intro t
    show (tensor _ _ hh).arc (Fin.castAdd 2 (0 : Fin 1)) t = _
    rw [tensor_arc_castAdd]
    simp [strands, Curve.strand]
  · show (tensor _ _ hh).arc (Fin.natAdd [false].length (0 : Fin 2)) 0 = _ ∧
      (tensor _ _ hh).arc (Fin.natAdd [false].length (0 : Fin 2)) (1 / 2) = _ ∧
      (tensor _ _ hh).arc (Fin.natAdd [false].length (0 : Fin 2)) 1 = _
    rw [tensor_arc_natAdd]
    simp only [crossing, strands, Curve.directed, Matrix.cons_val_zero, if_true,
      Curve.crossArc_zero, Curve.crossArc_half, Curve.crossArc_one]
    norm_num [crossSign]
  · show (tensor _ _ hh).arc (Fin.natAdd [false].length (1 : Fin 2)) 0 = _ ∧
      (tensor _ _ hh).arc (Fin.natAdd [false].length (1 : Fin 2)) (1 / 2) = _ ∧
      (tensor _ _ hh).arc (Fin.natAdd [false].length (1 : Fin 2)) 1 = _
    rw [tensor_arc_natAdd]
    simp only [crossing, strands, Curve.directed, Matrix.cons_val_one, Matrix.cons_val_zero,
      if_true, Curve.crossArc_zero, Curve.crossArc_half, Curve.crossArc_one]
    norm_num [crossSign]
  · have := (arcs_of_isElementary h).2
    omega

end TangleB.IsElementarySanity
