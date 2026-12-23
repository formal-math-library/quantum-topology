import Canon.WFoam.ChordSpace
import Canon.WFoam.ChordRelation.Sanity
import Canon.Lemmas.WFoam.ChordRel.LoopEnds
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tests for the spaces of chord diagrams

4T and VI hold in the spaces. The strand in degree one has dimension one, and in degree two it has
dimension two, two crossed chords differing from two chords side by side. The strand with a chord lies neither in the
space of the strand without chords nor in that of the bubble with one chord. With a closed component
beside the strand the dimension in degree one is three, and the noose, with one end, has chord
diagrams too.
-/

namespace WFoamB

namespace ChordSpaceSanity

open Diagram SKTG ChordSpace ChordRel ChordRelationSanity

variable (K : Type*) [Field K]

/-- The kind of the bare strand. -/
def strandKind : sKTGSig.Kind :=
  (ofDiagram (Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [] [] : Diagram Bool)
    (by decide)).1

/-- The strand with one chord. -/
def oneChord : Diagram Unit :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 0], End.tangle 1)] [] [()]

/-- The kind of the bare bubble. -/
def bubbleKind : sKTGSig.Kind :=
  (ofDiagram (Diagram.mk 2 [false, true] 0 [(End.tangle 0, [], End.leg 0 0),
    (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1),
    (End.leg 1 0, [], End.tangle 1)] [] [] : Diagram Bool) (by decide)).1

/-- A chord diagram with the bare graph of a plane diagram lies on the skeleton of the latter. -/
theorem isOn_kind {d : Diagram Unit} (hd : IsChordDiagram d) {e : Diagram Bool}
    (he : IsDiagram e) (h : (d.skeleton : Diagram Unit) = e.skeleton) :
    ChordSpace.IsOn (ofDiagram e he).1 d := by
  refine ⟨hd, ?_⟩
  show _ = Quot.mk _ (e.proper.skeleton : Diagram Unit)
  rw [proper_eq he.1, h]

/-- In the spaces 4T and VI hold: on the bubble a chord end below the lower vertex is the sum of
this end on the two edges above it, and a chord end may pass an end of another chord at the
price of its passing the other end of that chord. -/
theorem space_relations :
    ChordSpace.of K (cbubble [Mark.over 0, Mark.under 0] [] [] [] 1) =
        ChordSpace.of K (cbubble [Mark.over 0] [Mark.under 0] [] [] 1) +
          ChordSpace.of K (cbubble [Mark.over 0] [] [Mark.under 0] [] 1) ∧
      ChordSpace.of K (cbubble [Mark.over 0] [Mark.under 0, Mark.over 1] [Mark.under 1] [] 2) -
          ChordSpace.of K (cbubble [Mark.over 0] [Mark.over 1, Mark.under 0] [Mark.under 1] [] 2) +
          (ChordSpace.of K
              (cbubble [Mark.over 0] [Mark.over 1] [Mark.under 0, Mark.under 1] [] 2) -
            ChordSpace.of K
              (cbubble [Mark.over 0] [Mark.over 1] [Mark.under 1, Mark.under 0] [] 2)) = 0 ∧
      ChordSpace.of K (cbubble [Mark.over 0] [Mark.under 0] [] [] 1) ∈
        ChordSpace K bubbleKind 1 ∧
      ChordSpace.of K (cbubble [Mark.over 0] [Mark.over 1] [Mark.under 0, Mark.under 1] [] 2) ∈
        ChordSpace K bubbleKind 2 := by
  have e : ∀ (d : Diagram Unit) (h : IsChordDiagram d),
      ChordSpace.of K d = ChordSpace.mk K (Finsupp.single ⟨d, h⟩ 1) := fun d h => by
    rw [ChordSpace.of, chordSum_singleton ⟨d, h⟩]
  refine ⟨?_, ?_,
    Submodule.subset_span ⟨_, isOn_kind (by decide) _ (by decide), rfl, rfl⟩,
    Submodule.subset_span ⟨_, isOn_kind (by decide) _ (by decide), rfl, rfl⟩⟩
  · have h := (Submodule.Quotient.mk_eq_zero _).2 (vi_bubble K)
    rw [e _ (by decide), e _ (by decide), e _ (by decide), ← sub_eq_zero, ← sub_sub, ← map_sub,
      ← map_sub]
    exact h
  · have h := (Submodule.Quotient.mk_eq_zero _).2 (fourT_bubble K)
    rw [e _ (by decide), e _ (by decide), e _ (by decide), e _ (by decide), ← map_sub, ← map_sub,
      ← map_add]
    exact h

/-- The graph underneath a skeleton: the signs of its vertices, the number of its ends and of its
closed components, and the pairs of ends of its edges with their directions. -/
def skeletonShape : SKTG.Skeleton → List Bool × ℕ × ℕ × Multiset (End × End) :=
  Quot.lift (fun g : Diagram Unit =>
      (g.vertices, g.ends, g.loops.length, (g.strands.map fun s => (s.1, s.2.2) : Multiset _)))
    fun _ _ h => by
      refine Prod.ext h.2.2.1.symm (Prod.ext h.2.1.symm (Prod.ext ?_ ?_))
      · have e := congrArg List.length ((relisted_iff _ _).1 h.2).2.2.2.2.2
        simpa using e.symm
      · exact Multiset.coe_eq_coe.2 (h.2.2.2.2.2.1.map _).symm

/-- A chord diagram with one chord on the skeleton of the strand is the strand with the chord, in
one of the two orders of its ends. -/
theorem strand_one_chord {d : Diagram Unit} (hd : ChordSpace.IsOn strandKind d)
    (hc : d.chords.length = 1) :
    d = cstrand [Mark.over 0, Mark.under 0] 1 ∨ d = cstrand [Mark.under 0, Mark.over 0] 1 := by
  obtain ⟨hd, hs⟩ := hd
  have h := congrArg skeletonShape hs
  change (d.vertices, d.ends, (d.skeleton : Diagram Unit).loops.length,
    (((d.skeleton : Diagram Unit).strands.map fun s => (s.1, s.2.2)) : Multiset (End × End))) =
      ([], 2, 0, ([(End.tangle 0, End.tangle 1)] : Multiset (End × End))) at h
  simp only [Diagram.skeleton, loops_mk, strands_mk, List.length_map, List.map_map,
    Prod.mk.injEq] at h
  obtain ⟨hv, he, hl, hm⟩ := h
  have hl' : d.loops = [] := List.length_eq_zero_iff.1 hl
  have hst := List.perm_singleton.1 (Multiset.coe_eq_coe.1 hm)
  obtain ⟨⟨x, w, y⟩, hs1, hxy⟩ := List.map_eq_singleton_iff.1 hst
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hxy
  have hmarks : d.marks = w := by
    unfold Diagram.marks Diagram.words
    rw [hs1, hl']
    simp
  have hw : w.Perm [Mark.over 0, Mark.under 0] := by
    have h := hd.1.2
    have hnw : w.filter (fun z => z ≠ Mark.wen) = w :=
      List.filter_eq_self.2 fun z hz => decide_eq_true fun h => hd.2.2.1 (hmarks ▸ (h ▸ hz))
    rw [hmarks, hnw, hc] at h
    exact h
  have hcs : d.chords = [()] := eq_of_length_eq_unit (by rw [hc]; rfl)
  have hd' : d = Diagram.mk d.ends d.vertices d.caps d.strands d.loops d.chords := rfl
  rw [hd', he, hv, hd.2.1, hs1, hl', hcs]
  rcases List.mem_cons.1 (List.mem_permutations'.2 hw) with rfl | h2
  · exact Or.inl rfl
  · rcases List.mem_cons.1 h2 with rfl | h3
    · exact Or.inr rfl
    · simp at h3

/-- The map that counts the chord diagrams with one chord and no vertex respects the relations. -/
theorem respects_one_chord :
    Respects K fun e : Diagram Unit =>
      if e.vertices = [] ∧ e.chords.length = 1 then (1 : K) else 0 :=
  ⟨fun e e' _ _ _ hr => by simp only [hr.length_chords, hr.sameShape.2.1],
    fun e a b _ _ ha hb hab => evalTerms_eq_zero_of_forall fun t ht => if_neg fun h' => by
      rw [chords_of_mem_fourTTerms ht] at h'
      omega,
    fun e v m _ _ hve _ => evalTerms_eq_zero_of_forall fun t ht => if_neg fun h' => by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
      have e0 : e.vertices = [] := h'.1
      simp [e0] at hve⟩

/-- The space of the strand in degree one is the line of the single chord: it is one-dimensional,
the graphs being framed. -/
theorem space_strand_one :
    ChordSpace K strandKind 1 =
        Submodule.span K {ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1)} ∧
      ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1) ≠ 0 ∧
      Module.finrank K (ChordSpace K strandKind 1) = 1 := by
  have hne : ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1) ≠ 0 :=
    cls_ne_zero_of_one_chord (by decide) rfl rfl
  have h : ChordSpace K strandKind 1 =
      Submodule.span K {ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1)} := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨d, hd, hm, rfl⟩
      refine Submodule.mem_span_singleton.2 ⟨1, ?_⟩
      rw [one_smul]
      rcases strand_one_chord hd hm with rfl | rfl
      · rfl
      · exact (respects_cls K).rewrite _ _ trivial (by decide) (by decide)
          (Or.inr (Or.inr ⟨0, by decide⟩))
    · rintro _ rfl
      exact Submodule.subset_span ⟨_, isOn_kind (by decide) _ (by decide), rfl, rfl⟩
  refine ⟨h, hne, ?_⟩
  rw [h]
  exact finrank_span_singleton hne

/-- Two crossed chords and two chords side by side are different elements of the space of the
strand in degree two. -/
theorem space_strand_two :
    ChordSpace.of K (cstrand [Mark.over 0, Mark.over 1, Mark.under 0, Mark.under 1] 2) ∈
        ChordSpace K strandKind 2 ∧
      ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0, Mark.over 1, Mark.under 1] 2) ∈
        ChordSpace K strandKind 2 ∧
      ChordSpace.of K (cstrand [Mark.over 0, Mark.over 1, Mark.under 0, Mark.under 1] 2) ≠
        ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0, Mark.over 1, Mark.under 1] 2) := by
  refine ⟨Submodule.subset_span ⟨_, isOn_kind (by decide) _ (by decide), rfl, rfl⟩,
    Submodule.subset_span ⟨_, isOn_kind (by decide) _ (by decide), rfl, rfl⟩, fun h => ?_⟩
  refine crossed_sub_not_mem K ((Submodule.Quotient.eq _).1 ?_)
  rw [ChordSpace.of, ChordSpace.of] at h
  have h₁ : IsChordDiagram
      (cstrand [Mark.over 0, Mark.over 1, Mark.under 0, Mark.under 1] 2) := by decide
  have h₂ : IsChordDiagram
      (cstrand [Mark.over 0, Mark.under 0, Mark.over 1, Mark.under 1] 2) := by decide
  rw [chordSum_singleton ⟨_, h₁⟩, chordSum_singleton ⟨_, h₂⟩] at h
  exact h

/-- The word of two crossed chords, of two chords side by side, of two nested chords. -/
def pairWords : List (List Mark) :=
  [[Mark.over 0, Mark.over 1, Mark.under 0, Mark.under 1],
    [Mark.over 0, Mark.under 0, Mark.over 1, Mark.under 1],
    [Mark.over 0, Mark.over 1, Mark.under 1, Mark.under 0]]

/-- A relabelling of two chords: exchange their numbers, or the two ends of one of them. -/
def relabel : Fin 3 → Mark → Mark
  | 0 => Mark.map fun c => if c = 0 then 1 else 0
  | 1 => fun z => if z = Mark.over 0 then Mark.under 0 else if z = Mark.under 0 then Mark.over 0 else z
  | 2 => fun z => if z = Mark.over 1 then Mark.under 1 else if z = Mark.under 1 then Mark.over 1 else z

/-- Two chords on the strand are not changed by relabelling them. -/
theorem of_relabel {w : List Mark} (hw : w ∈ twoChordMarks.permutations') (i : Fin 3) :
    w.map (relabel i) ∈ twoChordMarks.permutations' ∧
      ChordSpace.of K (cstrand (w.map (relabel i)) 2) = ChordSpace.of K (cstrand w 2) := by
  have key : ∀ w ∈ twoChordMarks.permutations', ∀ i : Fin 3,
      w.map (relabel i) ∈ twoChordMarks.permutations' ∧ IsChordDiagram (cstrand w 2) := by
    decide +kernel
  have h := (key w hw i).1
  refine ⟨h, ((respects_cls K).rewrite _ _ trivial (key w hw i).2 (key _ h i).2 ?_).symm⟩
  match i with
  | 0 => exact Or.inr (Or.inl ⟨fun c => if c = 0 then 1 else 0, rfl⟩)
  | 1 => exact Or.inr (Or.inr ⟨0, rfl⟩)
  | 2 => exact Or.inr (Or.inr ⟨1, rfl⟩)

/-- Up to relabelling, two chords on the strand are crossed, side by side or nested. -/
theorem of_two_chords {w : List Mark} (hw : w ∈ twoChordMarks.permutations') :
    ∃ w' ∈ pairWords, ChordSpace.of K (cstrand w' 2) = ChordSpace.of K (cstrand w 2) := by
  have key : ∀ w ∈ twoChordMarks.permutations', ∃ l ∈ [([] : List (Fin 3)), [0], [1], [2],
      [0, 1], [0, 2], [1, 2], [0, 1, 2]], (l.foldl (fun w i => w.map (relabel i)) w) ∈ pairWords := by
    decide +kernel
  obtain ⟨l, -, hl⟩ := key w hw
  refine ⟨_, hl, ?_⟩
  clear hl key
  induction l generalizing w with
  | nil => rfl
  | cons i l ih => exact (ih (of_relabel K hw i).1).trans (of_relabel K hw i).2

/-- Value. The space of the strand in degree two has dimension two: relabelled and reversed
chords are identified and 4T makes nested chords equal to chords side by side, while crossed
chords stay independent of these. -/
theorem space_strand_two_finrank : Module.finrank K (ChordSpace K strandKind 2) = 2 := by
  have e : ∀ (d : Diagram Unit) (h : IsChordDiagram d),
      ChordSpace.of K d = ChordSpace.mk K (Finsupp.single ⟨d, h⟩ 1) := fun d h => by
    rw [ChordSpace.of, chordSum_singleton ⟨d, h⟩]
  let c := ChordSpace.of K (cstrand [Mark.over 0, Mark.over 1, Mark.under 0, Mark.under 1] 2)
  let s := ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0, Mark.over 1, Mark.under 1] 2)
  have hn : ChordSpace.of K (cstrand [Mark.over 0, Mark.over 1, Mark.under 1, Mark.under 0] 2) =
      s := by
    have h := (respects_cls K).fourT
      (cstrand [Mark.over 0, Mark.under 0, Mark.over 1, Mark.under 1] 2) 0 1 trivial (by decide)
      (by decide) (by decide) (by decide)
    have t : ArrowRel.fourTTerms
        (cstrand [Mark.over 0, Mark.under 0, Mark.over 1, Mark.under 1] 2) 0 1 =
      [(1, cstrand [Mark.over 0, Mark.under 0, Mark.over 1, Mark.under 1] 2),
        ((-1), cstrand [Mark.over 0, Mark.over 1, Mark.under 0, Mark.under 1] 2),
        (1, cstrand [Mark.over 0, Mark.over 1, Mark.under 0, Mark.under 1] 2),
        ((-1), cstrand [Mark.over 0, Mark.over 1, Mark.under 1, Mark.under 0] 2)] := by
      decide +kernel
    rw [t] at h
    simp only [evalTerms_cons, evalTerms_nil, add_zero, Int.cast_one, Int.cast_neg, one_smul,
      neg_smul, ← sub_eq_add_neg] at h
    rw [add_sub, neg_add_cancel, zero_sub, ← sub_eq_add_neg] at h
    exact (sub_eq_zero.1 h).symm
  have hspace : ChordSpace K strandKind 2 = Submodule.span K {c, s} := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨d, ⟨hd, hs⟩, hm, rfl⟩
      have h := congrArg skeletonShape hs
      change (d.vertices, d.ends, (d.skeleton : Diagram Unit).loops.length,
        (((d.skeleton : Diagram Unit).strands.map fun s => (s.1, s.2.2)) : Multiset (End × End))) =
          ([], 2, 0, ([(End.tangle 0, End.tangle 1)] : Multiset (End × End))) at h
      simp only [Diagram.skeleton, loops_mk, strands_mk, List.length_map, List.map_map,
        Prod.mk.injEq] at h
      obtain ⟨hv, he, hl, hst⟩ := h
      obtain ⟨w, hw, p, hp, rfl⟩ :=
        strand_two_chords hd hv (List.length_eq_zero_iff.1 hl) he hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · obtain ⟨w', hw', hwe⟩ := of_two_chords K hw
        show ChordSpace.of K (cstrand w 2) ∈ _
        rw [← hwe]
        simp only [pairWords, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl
        · exact Submodule.subset_span (Or.inl rfl)
        · exact Submodule.subset_span (Or.inr rfl)
        · rw [hn]
          exact Submodule.subset_span (Or.inr rfl)
      · have h := List.perm_singleton.1 (Multiset.coe_eq_coe.1 hst)
        simp only [strands_mk, List.map_cons, List.map_nil, Function.comp_apply, List.cons.injEq,
          Prod.mk.injEq, and_true] at h
        exact absurd h.1 (by decide)
    · rintro _ (rfl | rfl)
      · exact (space_strand_two K).1
      · exact (space_strand_two K).2.1
  have hli : LinearIndependent K ![c, s] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hc : IsChordDiagram
      (cstrand [Mark.over 0, Mark.over 1, Mark.under 0, Mark.under 1] 2) := by decide
    have hs : IsChordDiagram
      (cstrand [Mark.over 0, Mark.under 0, Mark.over 1, Mark.under 1] 2) := by decide
    have hmem : a • Finsupp.single (⟨_, hc⟩ : Diag) (1 : K) + b • Finsupp.single ⟨_, hs⟩ 1 ∈
        ChordRel K := by
      refine (Submodule.Quotient.mk_eq_zero _).1 ?_
      rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]
      simp only [c, s, e _ hc, e _ hs] at hab
      exact hab
    -- the number of diagrams with two chords and no vertex
    have hb : a + b = 0 := by
      by_contra hne
      refine not_mem_of_indicator K (fun d => d.vertices = [] ∧ d.chords.length = 2)
        (fun d d' h => ?_) (fun d a b ha hb hab => ?_) (fun d v m hv _ => ?_) ?_ hmem
      · rcases h with h | ⟨σ, h⟩ | ⟨c, h⟩
        · rw [h.2.1, h.2.2.2.1]
        · rw [h]; rfl
        · rw [h]; rfl
      · by_cases hP : d.1.vertices = [] ∧ d.1.chords.length = 2
        · have hall : ∀ t ∈ ArrowRel.fourTTerms d.1 a b,
              IsChordDiagram t.2 ∧ t.2.vertices = [] ∧ t.2.chords.length = 2 := fun t ht => by
            obtain ⟨ht', hsh⟩ := of_mem_fourTTerms d.2 ha hb hab ht
            exact ⟨ht', hsh.2.1.trans hP.1, by rw [chords_of_mem_fourTTerms ht]; exact hP.2⟩
          rw [List.map_congr_left fun t ht => if_pos (hall t ht)]
          rfl
        · refine indicator_eq_zero (fun d => d.vertices = [] ∧ d.chords.length = 2) _
            fun t ht h => hP ?_
          rw [chords_of_mem_fourTTerms ht] at h
          simp only [ArrowRel.fourTTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> exact h
      · refine indicator_eq_zero (fun d => d.vertices = [] ∧ d.chords.length = 2) _
          fun t ht h => ?_
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
        have e : d.1.vertices = [] := h.1
        simp [e] at hv
      · simpa [cstrand] using hne
    -- the crossed diagrams alone
    have ha : a = 0 := by
      by_contra hne
      refine crossed_sub_not_mem K ?_
      have h := Submodule.smul_mem (ChordRel K) a⁻¹ hmem
      rw [eq_neg_of_add_eq_zero_right hb, smul_add, smul_smul, smul_smul, mul_neg,
        inv_mul_cancel₀ hne, one_smul, neg_smul, one_smul, ← sub_eq_add_neg] at h
      exact h
    exact ⟨ha, by rwa [ha, zero_add] at hb⟩
  have := finrank_span_eq_card hli
  rw [Matrix.range_cons_cons_empty] at this
  rw [hspace, this]
  rfl

/-- The strand with one chord lies neither in the space of the strand without chords nor in the
space of the bubble with one chord. -/
theorem space_separates :
    ChordSpace.of K oneChord ∉ ChordSpace K strandKind 0 ∧
      ChordSpace.of K oneChord ∉ ChordSpace K bubbleKind 1 := by
  have hF := respects_one_chord K
  let φ : ChordSpace.Raw K →ₗ[K] K := (ChordRel K).liftQ
    (Finsupp.linearCombination K fun e : Diag =>
      if e.1.vertices = [] ∧ e.1.chords.length = 1 then (1 : K) else 0)
    (fun r hr => LinearMap.mem_ker.2 (hF.map_eq_zero _ (fun _ => rfl) hr))
  have hφ : ∀ d, IsChordDiagram d →
      φ (ChordSpace.of K d) = if d.vertices = [] ∧ d.chords.length = 1 then 1 else 0 := fun d hd => by
    rw [ChordSpace.of, chordSum_singleton ⟨d, hd⟩]
    show Finsupp.linearCombination K _ (Finsupp.single _ 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have h1 : φ (ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1)) = 1 := by
    rw [hφ _ (by decide)]
    exact if_pos ⟨rfl, rfl⟩
  have key : ∀ s m, (∀ d, ChordSpace.IsOn s d → d.chords.length = m →
      ¬(d.vertices = [] ∧ d.chords.length = 1)) →
      ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1) ∉ ChordSpace K s m := by
    intro s m hsm hmem
    have hk : ChordSpace K s m ≤ LinearMap.ker φ := Submodule.span_le.2 <| by
      rintro _ ⟨d, hd, hm, rfl⟩
      exact LinearMap.mem_ker.2 ((hφ d hd.1).trans (if_neg (hsm d hd hm)))
    exact one_ne_zero (h1.symm.trans (LinearMap.mem_ker.1 (hk hmem)))
  refine ⟨key _ _ fun d _ hm h => ?_, key _ _ fun d hd _ h => ?_⟩
  · omega
  · have e := congrArg (fun x => (skeletonShape x).1) hd.2
    change d.vertices = [false, true] at e
    rw [h.1] at e
    simp at e

/-- The kind of the bare strand with a closed component beside it. -/
def linkedKind : sKTGSig.Kind :=
  (ofDiagram (Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [[]] [] : Diagram Bool)
    (by decide)).1

/-- Value. Chords may end on closed components: on the strand with a closed component beside it
there are three independent chords, with both ends on the strand, with one end on each, and with
both ends on the component. -/
theorem space_linked :
    ChordSpace.of K (linked [Mark.over 0] [Mark.under 0]) ∈ ChordSpace K linkedKind 1 ∧
      Module.finrank K (ChordSpace K linkedKind 1) = 3 := by
  have hmem : ∀ i, cls K (linkedChord i) ∈ ChordSpace K linkedKind 1 := fun i =>
    Submodule.subset_span ⟨_, isOn_kind (linkedChord_spec i).1 _ (by revert i; decide),
      (linkedChord_spec i).2.2.1, rfl⟩
  refine ⟨hmem 1, ?_⟩
  have h : ChordSpace K linkedKind 1 =
      Submodule.span K (Set.range fun i => cls K (linkedChord i)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨d, ⟨hd, hs⟩, hc, rfl⟩
      have h := congrArg skeletonShape hs
      change (d.vertices, d.ends, (d.skeleton : Diagram Unit).loops.length,
        (((d.skeleton : Diagram Unit).strands.map fun s => (s.1, s.2.2)) : Multiset (End × End))) =
          ([], 2, 1, ([(End.tangle 0, End.tangle 1)] : Multiset (End × End))) at h
      simp only [Diagram.skeleton, loops_mk, strands_mk, List.length_map, List.map_map,
        Prod.mk.injEq] at h
      obtain ⟨hv, he, hl, hm⟩ := h
      obtain ⟨i, hi⟩ := exists_cls_linkedChord K hd hc he hv hl
        (List.perm_singleton.1 (Multiset.coe_eq_coe.1 hm))
      exact Submodule.subset_span ⟨i, hi⟩
    · rintro _ ⟨i, rfl⟩
      exact hmem i
  rw [h, finrank_span_eq_card (linearIndependent_linkedChord K)]
  rfl

/-- Skeleta with one end have chord diagrams too: the class of the noose without chords is not
zero in degree zero. -/
theorem space_noose :
    ChordSpace.of K cnoose ∈ ChordSpace K sKTG.noose.1 0 ∧ ChordSpace.of K cnoose ≠ 0 :=
  ⟨Submodule.subset_span ⟨_, isOn_kind (by decide) _ (by decide), rfl, rfl⟩,
    cls_ne_zero_of_no_chord (by decide) rfl⟩

end ChordSpaceSanity

end WFoamB
