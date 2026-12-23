/-
Tests of the oriented tangles between standard end points, of their isotopy, of the reversal of
components and of isotopy without orientation.
-/
import Canon.Published3.Tangle.Oriented
import Canon.Lemmas.Tangle.EvenExamples
import Canon.Lemmas.Tangle.CircleExamples
import Canon.Lemmas.Tangle.CircleShift
import Canon.Tangle.Isotopy.Sanity

/-!
# Tests for oriented tangles between standard end points

* Examples: vertical strands with any directions, an arch on the bottom line, an arch on the top
  line, the two crossings, links.  A tangle with an odd number of end points does not exist.
* The `n + m` standard points are the ends of the arcs, one end each, so that the words of signs
  have `n` and `m` letters.
* Isotopic tangles join the same end points in the same direction; in boxes of one width, isotopy is
  isotopy with fixed end points.  The crossing is not isotopic to two strands, nor the Hopf link to
  two unlinked circles.
* The reversed components are run backwards, the image stays, and the signs at the ends of reversed
  arcs change.
* Without orientation a strand directed upwards is isotopic to one directed downwards; the relation
  is an equivalence relation, and it is isotopy to a tangle with the same image.
-/

namespace Published3

namespace OrientedTangle

open Set

variable {n m : ℕ}

/-! ### Examples -/

/-- Example.  For every sequence of `n` directions there is an `(n, n)`-tangle of `n` vertical
strands over the points `1, …, n`, the `i`-th run downwards when `d i` is true and upwards
otherwise. -/
theorem exists_strands (d : Fin n → Bool) :
    ∃ (T : OrientedTangle n n) (S : TangleB n 0), T.toSigma = ⟨n, 0, S⟩ ∧
      (∀ i t, S.arc i t = (((i : ℕ) : ℝ) + 1, 0, if d i then 1 - t else t)) ∧
      S.botWord = List.ofFn d ∧ S.topWord = List.ofFn d := by
  have hmono : StrictMono ((fun i : Fin n => ((i : ℕ) : ℝ) + 1) ∘ Equiv.refl (Fin n)) :=
    fun i j h => by simpa using h
  let S : TangleB n 0 := TangleB.signedStrands ((n : ℝ) + 1) 1 (by positivity) one_pos
    (fun i : Fin n => ((i : ℕ) : ℝ) + 1) d (TangleB.integerStrands_pos_injective n)
    (TangleB.integerStrands_pos_mem n)
  refine ⟨⟨n, 0, S, rfl, ?_⟩, S, rfl, fun i t => ?_, TangleB.faceWord_signedStrands false _ hmono,
    TangleB.faceWord_signedStrands true _ hmono⟩
  · exact (TangleB.range_endPoint_eq_iff (TangleB.range_endPoint_of_strands fun i => rfl) n n).2
      ⟨TangleB.range_integerStrands_pos n, TangleB.range_integerStrands_pos n⟩
  · show TangleB.Curve.strand _ 1 (d i) t = _
    cases d i <;> simp [TangleB.Curve.strand]

/-- Example.  An arc from `(1, 0, 0)` to `(2, 0, 0)` is a `(2, 0)`-tangle: the first index counts
the end points in the bottom plane. -/
theorem exists_arch_bottom :
    ∃ (T : OrientedTangle 2 0) (S : TangleB 1 0), T.toSigma = ⟨1, 0, S⟩ ∧ S.arc 0 0 = (1, 0, 0) ∧
      S.arc 0 1 = (2, 0, 0) := by
  have hr : range (TangleB.bendTangle 3 1 false one_pos (by norm_num)).endPoint =
      TangleB.pointsOver {1, 2} 0 ∪ TangleB.pointsOver ∅ 1 := by
    rw [TangleB.range_endPoint_bendTangle_false, one_add_one_eq_two]
  refine ⟨⟨1, 0, TangleB.bendTangle 3 1 false one_pos (by norm_num), rfl, ?_⟩,
    TangleB.bendTangle 3 1 false one_pos (by norm_num), rfl,
    (TangleB.bendTangle_arc_ends 0).1, ?_⟩
  · exact (TangleB.range_endPoint_eq_iff hr 2 0).2
      ⟨((TangleB.natCast_image_Icc_eq_pair_iff _).2 rfl).symm,
        ((TangleB.natCast_image_Icc_eq_empty_iff _).2 rfl).symm⟩
  · rw [(TangleB.bendTangle_arc_ends 0).2, one_add_one_eq_two]
    rfl

/-- Example.  An arc from `(1, 0, 1)` to `(2, 0, 1)` is a `(0, 2)`-tangle. -/
theorem exists_arch_top :
    ∃ (T : OrientedTangle 0 2) (S : TangleB 1 0), T.toSigma = ⟨1, 0, S⟩ ∧ S.arc 0 0 = (1, 0, 1) ∧
      S.arc 0 1 = (2, 0, 1) := by
  have hr : range (TangleB.bendTangle 3 1 true one_pos (by norm_num)).endPoint =
      TangleB.pointsOver ∅ 0 ∪ TangleB.pointsOver {1, 2} 1 := by
    rw [TangleB.range_endPoint_bendTangle_true, one_add_one_eq_two]
  refine ⟨⟨1, 0, TangleB.bendTangle 3 1 true one_pos (by norm_num), rfl, ?_⟩,
    TangleB.bendTangle 3 1 true one_pos (by norm_num), rfl,
    (TangleB.bendTangle_arc_ends 0).1, ?_⟩
  · exact (TangleB.range_endPoint_eq_iff hr 0 2).2
      ⟨((TangleB.natCast_image_Icc_eq_empty_iff _).2 rfl).symm,
        ((TangleB.natCast_image_Icc_eq_pair_iff _).2 rfl).symm⟩
  · rw [(TangleB.bendTangle_arc_ends 0).2, one_add_one_eq_two]
    rfl

/-- Example.  The two crossings are `(2, 2)`-tangles: two arcs directed upwards that exchange the
points `1` and `2`; arc `0` passes arc `1` on the side of negative `y` for `front = true` and on the
other side for `front = false`. -/
theorem exists_crossing (front : Bool) :
    ∃ (T : OrientedTangle 2 2) (S : TangleB 2 0), T.toSigma = ⟨2, 0, S⟩ ∧
      S.arc 0 0 = (1, 0, 0) ∧ S.arc 0 1 = (2, 0, 1) ∧ S.arc 1 0 = (2, 0, 0) ∧
      S.arc 1 1 = (1, 0, 1) ∧ (S.arc 0 (1 / 2)).1 = (S.arc 1 (1 / 2)).1 ∧
      (S.arc 0 (1 / 2)).2.2 = (S.arc 1 (1 / 2)).2.2 ∧
      ((S.arc 0 (1 / 2)).2.1 < (S.arc 1 (1 / 2)).2.1 ↔ front = true) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := TangleB.integerCrossing_arc front
  refine ⟨⟨2, 0, TangleB.integerCrossing front, rfl, ?_⟩, _, rfl, h1, h2, h3, h4, ?_, ?_, ?_⟩
  · exact (TangleB.range_endPoint_eq_iff (TangleB.range_endPoint_integerCrossing front) 2 2).2
      ⟨((TangleB.natCast_image_Icc_eq_pair_iff _).2 rfl).symm,
        ((TangleB.natCast_image_Icc_eq_pair_iff _).2 rfl).symm⟩
  · rw [h5, h6]
  · rw [h5, h6]
  · rw [h5, h6]
    cases front <;> norm_num [TangleB.crossSign]

/-- Example.  A link in the slab is a `(0, 0)`-tangle: so is every family of closed curves in a box
of height `1`. -/
theorem exists_of_closed {c : ℕ} (S : TangleB 0 c) (hS : S.height = 1) :
    ∃ T : OrientedTangle 0 0, T.toSigma = ⟨0, c, S⟩ := by
  refine ⟨⟨0, c, S, hS, ?_⟩, rfl⟩
  rw [TangleB.range_endPoint_zero]
  simp

/-! ### End points -/

/-- The tangle in a box has height `1` and ends in the standard points. -/
theorem height_eq_and_range_endPoint {a c : ℕ} {T : OrientedTangle n m} {S : TangleB a c}
    (h : T.toSigma = ⟨a, c, S⟩) : S.height = 1 ∧ Set.range S.endPoint =
      (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Set.Icc 1 n ∪
        (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Set.Icc 1 m := by
  obtain ⟨a', c', S', h1, h2⟩ := T
  cases h
  exact ⟨h1, h2⟩

/-- The tangle in a box determines the oriented tangle. -/
theorem toSigma_injective : Function.Injective (toSigma (n := n) (m := m)) := by
  rintro ⟨a, c, S, h, h'⟩ ⟨a', c', S', h₁, h₁'⟩ e
  cases e
  rfl

/-- An `(n, m)`-tangle has `(n + m) / 2` arcs. -/
theorem two_mul_arcs (T : OrientedTangle n m) : 2 * T.arcs = n + m :=
  TangleB.two_mul_arcs_eq_of_range_endPoint T.tangle T.range_endPoint

/-- Counterexample.  There is no tangle with an odd number of end points, for instance no tangle
with one end point in the bottom plane and none in the top plane. -/
theorem isEmpty_of_odd (h : Odd (n + m)) : IsEmpty (OrientedTangle n m) := by
  refine ⟨fun T => ?_⟩
  have h2 := T.two_mul_arcs
  obtain ⟨k, hk⟩ := h
  omega

/-- Each of the points `(1, 0, 0), …, (n, 0, 0)` and `(1, 0, 1), …, (m, 0, 1)` is the end point of
exactly one end of one arc. -/
theorem existsUnique_endPoint (T : OrientedTangle n m) :
    (∀ k ∈ Icc 1 n, ∃! e, T.tangle.endPoint e = ((k : ℝ), 0, 0)) ∧
      ∀ k ∈ Icc 1 m, ∃! e, T.tangle.endPoint e = ((k : ℝ), 0, 1) := by
  have key : ∀ q ∈ range T.tangle.endPoint, ∃! e, T.tangle.endPoint e = q := by
    rintro _ ⟨e, rfl⟩
    exact ⟨e, rfl, fun e' he' => T.tangle.endPoint_injective he'⟩
  rw [T.range_endPoint] at key
  exact ⟨fun k hk => key _ (Or.inl ⟨k, hk, rfl⟩), fun k hk => key _ (Or.inr ⟨k, hk, rfl⟩)⟩

/-- The word of signs of the bottom line has `n` letters, and that of the top line has `m`. -/
theorem length_words (T : OrientedTangle n m) :
    T.tangle.botWord.length = n ∧ T.tangle.topWord.length = m :=
  TangleB.length_words_of_range_endPoint T.tangle T.height_eq T.range_endPoint

/-! ### Isotopy -/

/-- For tangles given with their components, isotopy is the isotopy of tangles in a box. -/
theorem isotopySetoid_iff {a c : ℕ} {T T' : OrientedTangle n m} {S S' : TangleB a c}
    (h : T.toSigma = ⟨a, c, S⟩) (h' : T'.toSigma = ⟨a, c, S'⟩) :
    (isotopySetoid n m).r T T' ↔ S.IsotopicB S' := by
  refine ⟨?_, fun hi => ⟨a, c, S, S', h, h', hi⟩⟩
  rintro ⟨a₁, c₁, S₁, S₁', h₁, h₁', hi⟩
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.1 (h.symm.trans h₁)
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h₂)
  obtain rfl := eq_of_heq h₂
  obtain ⟨-, h₃⟩ := Sigma.mk.inj_iff.1 (h'.symm.trans h₁')
  obtain ⟨-, h₃⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h₃)
  obtain rfl := eq_of_heq h₃
  exact hi

/-- Isotopic tangles have the same numbers of arcs and of closed components. -/
theorem components_eq_of_isotopic {T T' : OrientedTangle n m} (h : (isotopySetoid n m).r T T') :
    T.arcs = T'.arcs ∧ T.circles = T'.circles := by
  obtain ⟨a, c, S, S', h₁, h₂, -⟩ := h
  cases T
  cases T'
  cases h₁
  cases h₂
  exact ⟨rfl, rfl⟩

/-- Isotopic tangles have the same signs at their end points. -/
theorem words_eq_of_isotopic {T T' : OrientedTangle n m} (h : (isotopySetoid n m).r T T') :
    T.tangle.botWord = T'.tangle.botWord ∧ T.tangle.topWord = T'.tangle.topWord := by
  obtain ⟨a, c, S, S', h₁, h₂, hi⟩ := h
  cases T
  cases T'
  cases h₁
  cases h₂
  exact ⟨hi.botWord_eq, hi.topWord_eq⟩

/-- Isotopic tangles join the same end points in the same direction, and the rescaling of the box
that precedes the isotopy moves no end point. -/
theorem exists_rescaling_of_isotopic {a c : ℕ} {T T' : OrientedTangle n m} {S S' : TangleB a c}
    (h : T.toSigma = ⟨a, c, S⟩) (h' : T'.toSigma = ⟨a, c, S'⟩) (hi : (isotopySetoid n m).r T T') :
    ∃ (S₁ : TangleB a c) (f g : ℝ → ℝ), S.IsRescalingVia S₁ f g ∧ S₁.FixedEndIsotopic S' ∧
      (∀ e, S₁.endPoint e = S.endPoint e) ∧
      ∃ σ : Equiv.Perm (Fin a), ∀ e : Fin a × Bool, S'.endPoint (σ e.1, e.2) = S.endPoint e := by
  have hr : range S.endPoint = range S'.endPoint :=
    (height_eq_and_range_endPoint h).2.trans (height_eq_and_range_endPoint h').2.symm
  have hh : S.height = S'.height :=
    (height_eq_and_range_endPoint h).1.trans (height_eq_and_range_endPoint h').1.symm
  obtain ⟨S₁, ⟨f, g, hvia⟩, hfix⟩ := ((isotopySetoid_iff h h').1 hi).exists_rescaling
  obtain ⟨σ, hσ⟩ := hfix.exists_perm_endPoint
  have hend : ∀ e : Fin a × Bool,
      S₁.endPoint e = (f (S.endPoint e).1, (S.endPoint e).2.1, g (S.endPoint e).2.2) :=
    fun e => hvia.arc_eq e.1 _
  -- the end points of the rescaled tangle are those of `S`, in some order
  have hmem : ∀ e, ∃ e', S.endPoint e' = S₁.endPoint e := fun e => by
    have : S₁.endPoint e ∈ range S'.endPoint := ⟨_, hσ e⟩
    rwa [← hr] at this
  choose π hπ using hmem
  have hinj : Function.Injective π := fun e e' hee => by
    refine S₁.endPoint_injective ?_
    rw [← hπ, ← hπ, hee]
  have hfp : ∀ e, f (S.endPoint e).1 = (S.endPoint e).1 :=
    hvia.diffeo_fst.strictMono.apply_eq_of_forall_apply_eq_perm
      (p := fun e => (S.endPoint e).1)
      (σ := Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj)) fun e => by
        have := congrArg Prod.fst (hπ e)
        rw [hend e] at this
        exact this.symm
  have hgp : ∀ e, g (S.endPoint e).2.2 = (S.endPoint e).2.2 := by
    intro e
    have hz : (S.endPoint e).2.2 = 0 ∨ (S.endPoint e).2.2 = S.height := by
      obtain ⟨i, b⟩ := e
      cases b
      · exact (S.arc_zero_mem i).2.2.2
      · exact (S.arc_one_mem i).2.2.2
    rcases hz with hz | hz
    · rw [hz, hvia.snd_zero]
    · rw [hz, hvia.snd_height, hfix.height_eq, hh]
  have hfixed : ∀ e, S₁.endPoint e = S.endPoint e := fun e => by rw [hend e, hfp e, hgp e]
  exact ⟨S₁, f, g, hvia, hfix, hfixed, σ, fun e => (hσ e).trans (hfixed e)⟩

/-- In boxes of the same width, isotopy of `(n, m)`-tangles is isotopy with fixed end points. -/
theorem isotopic_iff_fixedEndIsotopic {a c : ℕ} {T T' : OrientedTangle n m} {S S' : TangleB a c}
    (h : T.toSigma = ⟨a, c, S⟩) (h' : T'.toSigma = ⟨a, c, S'⟩) (hw : S.width = S'.width) :
    (isotopySetoid n m).r T T' ↔ S.FixedEndIsotopic S' := by
  refine ⟨fun hi => ?_, fun hi => (isotopySetoid_iff h h').2 hi.isotopic⟩
  obtain ⟨S₁, f, g, hvia, hfix, hends, -⟩ := exists_rescaling_of_isotopic h h' hi
  have hh : S.height = S'.height :=
    (height_eq_and_range_endPoint h).1.trans (height_eq_and_range_endPoint h').1.symm
  exact (hvia.fixedEndIsotopic (hfix.width_eq.trans hw.symm) (hfix.height_eq.trans hh.symm)
    fun i => ⟨hends (i, false), hends (i, true)⟩).trans hfix

/-- The width of the box is immaterial: tangles with the same curves in boxes of any widths are
isotopic. -/
theorem isotopic_of_eqOn {a c : ℕ} {T T' : OrientedTangle n m} {S S' : TangleB a c}
    (h : T.toSigma = ⟨a, c, S⟩) (h' : T'.toSigma = ⟨a, c, S'⟩)
    (harc : ∀ i, EqOn (S.arc i) (S'.arc i) (Icc 0 1))
    (hcircle : ∀ j t, S.circle j t = S'.circle j t) : (isotopySetoid n m).r T T' := by
  have key : ∀ {U U' : TangleB a c}, U.height = U'.height → U.width ≤ U'.width →
      (∀ i, EqOn (U.arc i) (U'.arc i) (Icc 0 1)) → (∀ j t, U.circle j t = U'.circle j t) →
      U.IsotopicB U' := by
    intro U U' hh hw ha hc
    obtain ⟨δ, hδ, hδw, hm⟩ := U.exists_margin
    obtain ⟨f, hf, hfa, hfb⟩ := TangleB.IsIncrDiffeo.exists_glue TangleB.isIncrDiffeo_id
      (TangleB.isIncrDiffeo_add_const (U'.width - U.width)) (a := U.width - δ)
      (b := U.width - δ / 2) (by linarith)
      (show U.width - δ < U.width - δ / 2 + (U'.width - U.width) by linarith)
    have hf0 : f 0 = 0 := hfa 0 (by linarith)
    have hfw : f U.width = U'.width := by
      rw [hfb _ (by linarith)]
      ring
    have hfix : ∀ p ∈ U.carrier, (f p.1, p.2.1, p.2.2) = p := fun p hp => by
      rw [hfa _ (hm p hp).2]
    refine (TangleB.IsRescaling.isotopic ⟨f, _, U.isRescalingVia_rescale hf
      TangleB.isIncrDiffeo_id hf0 rfl⟩).trans (TangleB.isReparam_of_eqOn
        (T := U.rescale f (fun t => t) hf TangleB.isIncrDiffeo_id hf0 rfl) hfw hh
        (fun i t ht => ?_) fun j t => ?_).fixedEndIsotopic.isotopic
    · exact (ha i ht).symm.trans (hfix _ (Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩))).symm
    · exact (hc j t).symm.trans (hfix _ (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩))).symm
  have hh : S.height = S'.height :=
    (height_eq_and_range_endPoint h).1.trans (height_eq_and_range_endPoint h').1.symm
  refine (isotopySetoid_iff h h').2 ?_
  rcases le_total S.width S'.width with hw | hw
  · exact key hh hw harc hcircle
  · exact (key hh.symm hw (fun i => (harc i).symm) fun j t => (hcircle j t).symm).symm

/-- A strand directed upwards is not isotopic to a strand directed downwards. -/
theorem not_isotopic_of_directions {T T' : OrientedTangle 1 1} {S S' : TangleB 1 0}
    (h : T.toSigma = ⟨1, 0, S⟩) (h' : T'.toSigma = ⟨1, 0, S'⟩) (hS : ∀ t, S.arc 0 t = (1, 0, t))
    (hS' : ∀ t, S'.arc 0 t = (1, 0, 1 - t)) : ¬ (isotopySetoid 1 1).r T T' := by
  intro hi
  obtain ⟨-, -, -, -, -, -, σ, hσ⟩ := exists_rescaling_of_isotopic h h' hi
  have h0 := hσ (0, false)
  rw [Subsingleton.elim (σ 0) 0] at h0
  simp only [TangleB.endPoint, hS, hS'] at h0
  simp at h0

/-- A crossing is not isotopic to two strands that join the same points straight: an arc from the
point `1` below to the point `2` above is not isotopic to one from `1` to `1`. -/
theorem not_isotopic_of_ends {T T' : OrientedTangle 2 2} {S S' : TangleB 2 0}
    (h : T.toSigma = ⟨2, 0, S⟩) (h' : T'.toSigma = ⟨2, 0, S'⟩) (h0 : S.arc 0 0 = (1, 0, 0))
    (h1 : S.arc 0 1 = (2, 0, 1)) (hS' : ∀ i t, S'.arc i t = (((i : ℕ) : ℝ) + 1, 0, t)) :
    ¬ (isotopySetoid 2 2).r T T' := by
  intro hi
  obtain ⟨-, -, -, -, -, -, σ, hσ⟩ := exists_rescaling_of_isotopic h h' hi
  have e0 := hσ (0, false)
  have e1 := hσ (0, true)
  simp only [TangleB.endPoint, hS', Bool.false_eq_true, if_false, if_true, h0, h1] at e0 e1
  have a0 := congrArg Prod.fst e0
  have a1 := congrArg Prod.fst e1
  simp only at a0 a1
  rw [a0] at a1
  norm_num at a1

/-- The Hopf link, a horizontal circle and a circle in the plane `y = 0` through its centre, both
flattened to the height `1`, is not isotopic to two such circles lying side by side, not even
without orientation. -/
theorem exists_not_isotopic_hopf :
    ∃ (T T' : OrientedTangle 0 0) (S S' : TangleB 0 2),
      T.toSigma = ⟨0, 2, S⟩ ∧ T'.toSigma = ⟨0, 2, S'⟩ ∧
      (∀ t, S.circle 0 t =
        (1 + 1 / 2 * Real.cos (2 * Real.pi * t), 1 / 2 * Real.sin (2 * Real.pi * t), 1 / 2)) ∧
      (∀ t, S.circle 1 t = (3 / 2 + 1 / 2 * Real.cos (2 * Real.pi * t), 0,
        1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * t))) ∧
      (∀ t, S'.circle 0 t =
        (1 + 1 / 4 * Real.cos (2 * Real.pi * t), 1 / 4 * Real.sin (2 * Real.pi * t), 1 / 2)) ∧
      (∀ t, S'.circle 1 t =
        (2 + 1 / 4 * Real.cos (2 * Real.pi * t), 1 / 4 * Real.sin (2 * Real.pi * t), 1 / 2)) ∧
      ¬ (isotopySetoid 0 0).r T T' := by
  have hg : TangleB.IsIncrDiffeo fun z : ℝ => 1 / 2 * z :=
    ⟨contDiff_const.mul contDiff_id, fun t => by simp, fun y => ⟨2 * y, by ring⟩⟩
  obtain ⟨-, hh, -, hh', h1, h2, h3, h4, -, hi, -⟩ :=
    TangleB.not_freeEndIsotopic_hopfCircles_splitCircles
  have e : ∀ T : TangleB 0 2, T.IsotopicB
      (T.rescale (fun x => x) (fun z => 1 / 2 * z) TangleB.isIncrDiffeo_id hg rfl (mul_zero _)) :=
    fun T => TangleB.IsRescaling.isotopic ⟨_, _, T.isRescalingVia_rescale _ _ _ _⟩
  obtain ⟨T, hT⟩ := exists_of_closed (TangleB.hopfCircles.rescale (fun x => x)
    (fun z => 1 / 2 * z) TangleB.isIncrDiffeo_id hg rfl (mul_zero _))
    (by show 1 / 2 * TangleB.hopfCircles.height = 1; rw [hh]; norm_num)
  obtain ⟨T', hT'⟩ := exists_of_closed (TangleB.splitCircles.rescale (fun x => x)
    (fun z => 1 / 2 * z) TangleB.isIncrDiffeo_id hg rfl (mul_zero _))
    (by show 1 / 2 * TangleB.splitCircles.height = 1; rw [hh']; norm_num)
  refine ⟨T, T', _, _, hT, hT', fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun h => ?_⟩
  · show ((TangleB.hopfCircles.circle 0 t).1, (TangleB.hopfCircles.circle 0 t).2.1,
      1 / 2 * (TangleB.hopfCircles.circle 0 t).2.2) = _
    rw [h1]
    norm_num
  · show ((TangleB.hopfCircles.circle 1 t).1, (TangleB.hopfCircles.circle 1 t).2.1,
      1 / 2 * (TangleB.hopfCircles.circle 1 t).2.2) = _
    rw [h2]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ring
  · show ((TangleB.splitCircles.circle 0 t).1, (TangleB.splitCircles.circle 0 t).2.1,
      1 / 2 * (TangleB.splitCircles.circle 0 t).2.2) = _
    rw [h3]
    norm_num
  · show ((TangleB.splitCircles.circle 1 t).1, (TangleB.splitCircles.circle 1 t).2.1,
      1 / 2 * (TangleB.splitCircles.circle 1 t).2.2) = _
    rw [h4]
    norm_num
  · exact hi (((e _).trans ((isotopySetoid_iff hT hT').1 h)).trans (e _).symm)

/-! ### Reversal of components -/

/-- The reversed arcs and closed components are run backwards, the others are unchanged. -/
theorem reverseComponents_apply (T : OrientedTangle n m) (s : Fin T.arcs → Bool)
    (r : Fin T.circles → Bool) :
    ∃ S : TangleB T.arcs T.circles, (T.reverseComponents s r).toSigma = ⟨T.arcs, T.circles, S⟩ ∧
      (∀ i t, S.arc i t = if s i then T.tangle.arc i (1 - t) else T.tangle.arc i t) ∧
      ∀ j t, S.circle j t = if r j then T.tangle.circle j (-t) else T.tangle.circle j t := by
  refine ⟨T.tangle.reverse s r, rfl, fun i t => ?_, fun j t => ?_⟩
  · rw [TangleB.reverse_arc]
    cases s i <;> rfl
  · rw [TangleB.reverse_circle]
    cases r j <;> rfl

/-- The points of the tangle, and so its underlying unoriented tangle, do not change. -/
theorem carrier_reverseComponents (T : OrientedTangle n m) (s : Fin T.arcs → Bool)
    (r : Fin T.circles → Bool) : (T.reverseComponents s r).tangle.carrier = T.tangle.carrier :=
  TangleB.carrier_reverse _ s r

/-- Reversing no component changes nothing, and reversing the same components twice gives the
tangle back. -/
theorem reverseComponents_reverseComponents (T : OrientedTangle n m) (s : Fin T.arcs → Bool)
    (r : Fin T.circles → Bool) :
    T.reverseComponents (fun _ => false) (fun _ => false) = T ∧
      (T.reverseComponents s r).reverseComponents s r = T := by
  constructor
  · refine toSigma_injective ?_
    show (⟨_, _, T.tangle.reverse _ _⟩ : Σ a c : ℕ, TangleB a c) = ⟨_, _, T.tangle⟩
    rw [TangleB.reverse_false]
  · refine toSigma_injective ?_
    show (⟨_, _, (T.tangle.reverse s r).reverse s r⟩ : Σ a c : ℕ, TangleB a c) = ⟨_, _, T.tangle⟩
    rw [TangleB.reverse_reverse]

/-- Reversing all arcs changes all signs at the end points. -/
theorem words_reverseComponents (T : OrientedTangle n m) (r : Fin T.circles → Bool) :
    (T.reverseComponents (fun _ => true) r).tangle.botWord = T.tangle.botWord.map (!·) ∧
      (T.reverseComponents (fun _ => true) r).tangle.topWord = T.tangle.topWord.map (!·) := by
  have h : ∀ i, (T.tangle.reverse (fun _ => true) r).arc i 0 = T.tangle.arc i 1 ∧
      (T.tangle.reverse (fun _ => true) r).arc i 1 = T.tangle.arc i 0 := fun i => by
    rw [TangleB.reverse_arc, TangleB.reverse_arc]
    simp [TangleB.revParam]
  exact ⟨TangleB.faceWord_of_reversed h false, TangleB.faceWord_of_reversed h true⟩

/-! ### Isotopy without orientation -/

/-- A strand directed upwards and a strand directed downwards are isotopic without orientation;
with orientation they are not (`not_isotopic_of_directions`). -/
theorem isotopicUnoriented_of_directions {T T' : OrientedTangle 1 1} {S S' : TangleB 1 0}
    (h : T.toSigma = ⟨1, 0, S⟩) (h' : T'.toSigma = ⟨1, 0, S'⟩) (hS : ∀ t, S.arc 0 t = (1, 0, t))
    (hS' : ∀ t, S'.arc 0 t = (1, 0, 1 - t)) (hw : S.width = S'.width) :
    T.IsotopicUnoriented T' := by
  have hh : S.height = S'.height :=
    (height_eq_and_range_endPoint h).1.trans (height_eq_and_range_endPoint h').1.symm
  obtain ⟨_, _, U, _, _⟩ := T
  cases h
  refine ⟨fun _ => true, fun _ => true, (isotopic_iff_fixedEndIsotopic
    (S := U.reverse (fun _ => true) fun _ => true) rfl h' hw).2 ?_⟩
  refine (TangleB.isReparam_of_eqOn (T := U.reverse (fun _ => true) fun _ => true) hw hh
    (fun i t _ => ?_) (fun j => j.elim0)).fixedEndIsotopic
  rw [Subsingleton.elim i 0, TangleB.reverse_arc, hS']
  exact (hS (1 - t)).symm

/-- Tangles that are isotopic are isotopic without orientation. -/
theorem isotopicUnoriented_of_isotopic {T T' : OrientedTangle n m}
    (h : (isotopySetoid n m).r T T') : T.IsotopicUnoriented T' :=
  ⟨fun _ => false, fun _ => false, by
    rw [(reverseComponents_reverseComponents T (fun _ => false) fun _ => false).1]
    exact h⟩

/-- Reversing components does not change the tangle without orientation. -/
theorem isotopicUnoriented_reverseComponents (T : OrientedTangle n m) (s : Fin T.arcs → Bool)
    (r : Fin T.circles → Bool) : T.IsotopicUnoriented (T.reverseComponents s r) :=
  ⟨s, r, (isotopySetoid n m).iseqv.refl _⟩

/-- An isotopy can be run with any components reversed. -/
theorem exists_isotopic_reverseComponents {T T' : OrientedTangle n m}
    (h : (isotopySetoid n m).r T T') (s : Fin T.arcs → Bool) (r : Fin T.circles → Bool) :
    ∃ (s' : Fin T'.arcs → Bool) (r' : Fin T'.circles → Bool),
      (isotopySetoid n m).r (T.reverseComponents s r) (T'.reverseComponents s' r') := by
  obtain ⟨a, c, _, _, h₁, h₂, hi⟩ := h
  obtain ⟨_, _, S, _, _⟩ := T
  cases T'
  cases h₁
  cases h₂
  obtain ⟨S₁, ⟨f, g, hvia⟩, hfix⟩ := hi.exists_rescaling
  obtain ⟨s', r', h'⟩ := hfix.exists_reverse s r
  have hvia' : (S.reverse s r).IsRescalingVia (S₁.reverse s r) f g :=
    TangleB.IsRescalingVia.of_forall hvia.diffeo_fst hvia.diffeo_snd hvia.fst_zero hvia.fst_width
      hvia.snd_zero hvia.snd_height (fun i _ => hvia.arc_eq i _) fun j _ => hvia.circle_eq j _
  exact ⟨s', r', _, _, _, _, rfl, rfl, TangleB.IsotopicB.of_rescaling ⟨f, g, hvia'⟩ h'⟩

/-- Reversing some components and then some others is one reversal. -/
theorem reverseComponents_xor (T : OrientedTangle n m) (s s' : Fin T.arcs → Bool)
    (r r' : Fin T.circles → Bool) :
    (T.reverseComponents s r).reverseComponents s' r' =
      T.reverseComponents (fun i => s i ^^ s' i) fun j => r j ^^ r' j := by
  have e : (T.tangle.reverse s r).reverse s' r' =
      T.tangle.reverse (fun i => s i ^^ s' i) fun j => r j ^^ r' j := by
    refine TangleB.ext_of rfl rfl (fun i t => ?_) fun j t => ?_
    · rw [TangleB.reverse_arc, TangleB.reverse_arc, TangleB.reverse_arc]
      cases s i <;> cases s' i <;> simp [TangleB.revParam]
    · rw [TangleB.reverse_circle, TangleB.reverse_circle, TangleB.reverse_circle]
      cases r j <;> cases r' j <;> simp [TangleB.negParam]
  refine toSigma_injective ?_
  show (⟨_, _, (T.tangle.reverse s r).reverse s' r'⟩ : Σ a c : ℕ, TangleB a c) =
    ⟨_, _, T.tangle.reverse _ _⟩
  rw [e]

/-- Isotopy without orientation is an equivalence relation. -/
theorem equivalence_isotopicUnoriented :
    Equivalence (IsotopicUnoriented (n := n) (m := m)) := by
  refine ⟨fun T => isotopicUnoriented_of_isotopic ((isotopySetoid n m).iseqv.refl T), ?_, ?_⟩
  · rintro T T' ⟨s, r, h⟩
    obtain ⟨s', r', h'⟩ := exists_isotopic_reverseComponents h s r
    rw [(reverseComponents_reverseComponents T s r).2] at h'
    exact ⟨s', r', (isotopySetoid n m).iseqv.symm h'⟩
  · rintro T T' T'' ⟨s, r, h⟩ ⟨s₁, r₁, h₁⟩
    obtain ⟨s', r', h'⟩ :=
      exists_isotopic_reverseComponents ((isotopySetoid n m).iseqv.symm h) s₁ r₁
    refine ⟨fun i => s i ^^ s' i, fun j => r j ^^ r' j, ?_⟩
    rw [← reverseComponents_xor T s s' r r']
    exact (isotopySetoid n m).iseqv.trans ((isotopySetoid n m).iseqv.symm h') h₁

/-- Two tangles are isotopic without orientation exactly when the first is isotopic to a tangle with
the same points as the second in the same box: the unoriented tangle is the image. -/
theorem isotopicUnoriented_iff_carrier {T T' : OrientedTangle n m} :
    T.IsotopicUnoriented T' ↔ ∃ T₁ : OrientedTangle n m, (isotopySetoid n m).r T T₁ ∧
      T₁.arcs = T'.arcs ∧ T₁.circles = T'.circles ∧ T₁.tangle.width = T'.tangle.width ∧
        T₁.tangle.carrier = T'.tangle.carrier := by
  constructor
  · rintro ⟨s, r, h⟩
    obtain ⟨s', r', h₂⟩ := exists_isotopic_reverseComponents h s r
    rw [(reverseComponents_reverseComponents T s r).2] at h₂
    exact ⟨_, h₂, rfl, rfl, rfl, TangleB.carrier_reverse T'.tangle s' r'⟩
  · rintro ⟨T₁, hi, ha, hc, hw, hcar⟩
    obtain ⟨a', c', S', hS', hS''⟩ := T'
    obtain ⟨a, c, S₁, hS₁, hS₁'⟩ := T₁
    dsimp only at ha hc hw hcar
    subst ha hc
    obtain ⟨s, r, hr⟩ :=
      TangleB.exists_isReparam_reverse_of_carrier_eq hw (hS₁.trans hS'.symm) hcar
    obtain ⟨s', r', h₃⟩ :=
      exists_isotopic_reverseComponents ((isotopySetoid n m).iseqv.symm hi) s r
    exact ⟨s', r', (isotopySetoid n m).iseqv.trans ((isotopySetoid n m).iseqv.symm h₃)
      ⟨_, _, _, _, rfl, rfl, hr.fixedEndIsotopic.isotopic⟩⟩

end OrientedTangle

end Published3
