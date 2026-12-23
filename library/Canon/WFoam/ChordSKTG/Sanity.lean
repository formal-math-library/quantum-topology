import Canon.WFoam.ChordSKTG
import Canon.Lemmas.WFoam.ChordHomogeneous
import Canon.Lemmas.WFoam.SKTG.StrandBubbleAgree

/-!
# Tests for the chord diagrams of signed knotted trivalent graphs

The space of a skeleton and a degree is exactly the set of classes of the combinations of the
chord diagrams on this skeleton with this number of chords: it contains their classes, it is
not zero, and a chord diagram with another number of chords or on another skeleton lies
outside it. The operations are computed on elements of the spaces. A homomorphic expansion
takes the value of the bare skeleton in degree zero and sees the framing in degree one, so the
zero family is none; being homomorphic it takes the value `1` on the strand in all degrees.
-/

namespace WFoamB

namespace ChordSKTGSanity

open Diagram SKTG ChordRel

/-! ### Examples -/

/-- The bare strand, as a plane diagram. -/
def strand : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [] []

/-- A strand with one crossing with itself, of sign `s`, passing as in `w`. -/
def kink (w : List Mark) (s : Bool) : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, w, End.tangle 1)] [] [s]

/-- A strand and a circle that are linked once, the signs of the two crossings being `a` and
`b`. -/
def hopf (a b : Bool) : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 1], End.tangle 1)]
    [[Mark.under 0, Mark.over 1]] [a, b]

/-- The bare bubble, with a negative vertex below and a positive one above. -/
def bubble : Diagram Bool :=
  Diagram.mk 2 [false, true] 0 [(End.tangle 0, [], End.leg 0 0), (End.leg 0 1, [], End.leg 1 2),
    (End.leg 0 2, [], End.leg 1 1), (End.leg 1 0, [], End.tangle 1)] [] []

/-- The knotted graph of the bare strand. -/
def strandGraph : Σ β : sKTGSig.Kind, sKTG.Obj β :=
  ofDiagram strand (by decide)

/-- The knotted graph of the bare bubble. -/
def bubbleGraph : Σ β : sKTGSig.Kind, sKTG.Obj β :=
  ofDiagram bubble (by decide)

/-- A strand with the word `w` of chord ends, for `n` chords. -/
def cstrand (w : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 2 [] 0 [(End.tangle 0, w, End.tangle 1)] [] (List.replicate n ())

/-- A strand and a circle with the words `w` and `u` of chord ends, for `n` chords. -/
def ccircle (w u : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 2 [] 0 [(End.tangle 0, w, End.tangle 1)] [u] (List.replicate n ())

/-- The bubble with chord ends on its four edges, for `n` chords. -/
def cbubble (w₀ w₁ w₂ w₃ : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 2 [false, true] 0 [(End.tangle 0, w₀, End.leg 0 0), (End.leg 0 1, w₁, End.leg 1 2),
    (End.leg 0 2, w₂, End.leg 1 1), (End.leg 1 0, w₃, End.tangle 1)] [] (List.replicate n ())

/-- Two bubbles one above the other, with the words `w₀` on the lowest edge and `w₃` on the
edge between the bubbles, for `n` chords. -/
def ctwoBubbles (w₀ w₃ : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 2 [false, true, false, true] 0 [(End.tangle 0, w₀, End.leg 0 0),
    (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1),
    (End.leg 1 0, w₃, End.leg 2 0), (End.leg 2 1, [], End.leg 3 2),
    (End.leg 2 2, [], End.leg 3 1), (End.leg 3 0, [], End.tangle 1)] [] (List.replicate n ())

/-- The operation symbol of an operation with two inputs on the kinds of two graphs that fit
it. -/
def binOp (j : Op₂) (x y : Σ β : sKTGSig.Kind, sKTG.Obj β) (h : Applies j x.1 y.1) : sKTGSig.Op :=
  Sum.inr ⟨(j, x.1, y.1), h⟩

/-- The operation with two inputs applies to the skeleta of two diagrams whose skeleta fit
it. -/
theorem applies_of_fits {j : Op₂} {d e : Diagram Bool} (hd : IsDiagram d) (he : IsDiagram e)
    (h : Fits j (d.skeleton : Diagram Unit) (e.skeleton : Diagram Unit)) :
    Applies j (ofDiagram d hd).1 (ofDiagram e he).1 :=
  ⟨d.skeleton, e.skeleton, SKTG.isGraph_skeleton hd.1, SKTG.isGraph_skeleton he.1, h,
    (congrArg (fun x => Quot.mk _ x.skeleton) (proper_eq hd.1)).symm,
    (congrArg (fun x => Quot.mk _ x.skeleton) (proper_eq he.1)).symm⟩

/-- The noose can be stuck onto the bare strand, and two nooses can be united. -/
theorem applies_noose :
    Applies (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), true))) strandGraph.1 sKTG.noose.1 ∧
    Applies (Sum.inr (Sum.inl ())) sKTG.noose.1 sKTG.noose.1 :=
  ⟨applies_of_fits (by decide) (by decide)
      (show ((strand.skeleton : Diagram Unit).strandAt (End.tangle 0)).isSome ∧
        ((nooseDiagram : Diagram Bool).skeleton : Diagram Unit).ends = 1 by decide),
    applies_of_fits (by decide) (by decide)
      (show ((nooseDiagram : Diagram Bool).skeleton : Diagram Unit).ends = 1 ∧
        ((nooseDiagram : Diagram Bool).skeleton : Diagram Unit).ends = 1 by decide)⟩

/-- The signs of the vertices of a skeleton. -/
def vertexSigns : SKTG.Skeleton → List Bool :=
  Quot.lift (fun g : Diagram Unit => g.vertices) fun _ _ h => h.2.2.1.symm

/-! ### The spaces -/

section Spaces

variable (K : Type*) [Field K]

/-- A chord diagram whose bare graph is that of a plane diagram lies on the skeleton of that
diagram. -/
theorem isOn_ofDiagram {d : Diagram Unit} (hd : IsChordDiagram d) {e : Diagram Bool}
    (he : IsDiagram e) (h : (d.skeleton : Diagram Unit) = e.skeleton) :
    ChordSpace.IsOn (ofDiagram e he).1 d := by
  refine ⟨hd, ?_⟩
  show _ = Quot.mk _ (e.proper.skeleton : Diagram Unit)
  rw [proper_eq he.1, h]

/-- The classes of chord diagrams lie in the spaces of their skeleta and numbers of chords:
the strand with a chord, the strand with two crossed chords, the bubble with a chord between
its two edges, the noose and the right associator without chords. -/
theorem mem_chordSpace_examples :
    ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1) ∈
      ChordSpace K strandGraph.1 1 ∧
    ChordSpace.of K (cstrand [Mark.over 0, Mark.over 1, Mark.under 0, Mark.under 1] 2) ∈
      ChordSpace K strandGraph.1 2 ∧
    ChordSpace.of K (cbubble [] [Mark.over 0] [Mark.under 0] [] 1) ∈
      ChordSpace K bubbleGraph.1 1 ∧
    ChordSpace.of K (nooseDiagram : Diagram Unit) ∈ ChordSpace K sKTG.noose.1 0 ∧
    ChordSpace.of K (associatorDiagram : Diagram Unit) ∈
      ChordSpace K sKTG.rightAssociator.1 0 :=
  ⟨Submodule.subset_span ⟨_, isOn_ofDiagram (by decide) (by decide) (by decide), rfl, rfl⟩,
    Submodule.subset_span ⟨_, isOn_ofDiagram (by decide) (by decide) (by decide), rfl, rfl⟩,
    Submodule.subset_span ⟨_, isOn_ofDiagram (by decide) (by decide) (by decide), rfl, rfl⟩,
    Submodule.subset_span
      ⟨_, isOn_ofDiagram (by decide) isDiagram_nooseDiagram (by decide), rfl, rfl⟩,
    Submodule.subset_span
      ⟨_, isOn_ofDiagram (by decide) isDiagram_associatorDiagram (by decide), rfl, rfl⟩⟩

/-- The space of a skeleton and a degree consists of the classes of the combinations of the
chord diagrams on that skeleton with that number of chords. -/
theorem mem_chordSpace_iff (s : sKTGSig.Kind) (m : ℕ) (x : ChordSpace.Raw K) :
    x ∈ ChordSpace K s m ↔ ∃ c : Diag →₀ K,
      (∀ d ∈ c.support, (Quot.mk _ (d.1.skeleton : Diagram Unit) : SKTG.Skeleton) = s.1 ∧
        d.1.chords.length = m) ∧ ChordSpace.mk K c = x := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d, ⟨hd, hs⟩, hm, rfl⟩ := hx
      refine ⟨Finsupp.single ⟨d, hd⟩ 1, fun e he => ?_, ?_⟩
      · rw [Finsupp.mem_support_iff, Finsupp.single_apply] at he
        split_ifs at he with h
        · exact h ▸ ⟨hs, hm⟩
        · exact absurd rfl he
      · rw [ChordSpace.of, chordSum_singleton (K := K) ⟨d, hd⟩]
    | zero => exact ⟨0, by simp, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      refine ⟨a + b, fun d hd => ?_, map_add _ _ _⟩
      classical
      exact (Finset.mem_union.1 (Finsupp.support_add hd)).elim (ha d) (hb d)
    | smul r x _ hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨r • a, fun d hd => ha d (Finsupp.support_smul hd), map_smul _ _ _⟩
  · rintro ⟨c, hc, rfl⟩
    rw [← Finsupp.sum_single c, map_finsuppSum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have e : ChordSpace.mk K (Finsupp.single d (c d)) = c d • ChordSpace.of K d.1 := by
      rw [ChordSpace.of, chordSum_singleton, ← map_smul, Finsupp.smul_single, smul_eq_mul,
        mul_one]
    show ChordSpace.mk K (Finsupp.single d (c d)) ∈ _
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d.1, ⟨d.2, (hc d hd).1⟩, (hc d hd).2, rfl⟩)

/-- The relations vanish on the classes, inside the space of the bubble. A chord end next to
the lower vertex on the edge below it equals the sum of its two places above the vertex (VI),
and a chord end that passes an end of another chord on one of the upper edges is cancelled by
its passing the other end (4T). -/
theorem relations_vanish :
    ChordSpace.of K (cbubble [Mark.over 0, Mark.under 0] [] [] [] 1) =
        ChordSpace.of K (cbubble [Mark.over 0] [Mark.under 0] [] [] 1) +
          ChordSpace.of K (cbubble [Mark.over 0] [] [Mark.under 0] [] 1) ∧
      ChordSpace.of K (cbubble [Mark.over 0] [Mark.under 0, Mark.over 1] [Mark.under 1] [] 2) -
          ChordSpace.of K (cbubble [Mark.over 0] [Mark.over 1, Mark.under 0] [Mark.under 1] [] 2) +
          (ChordSpace.of K (cbubble [Mark.over 0] [Mark.over 1] [Mark.under 0, Mark.under 1] [] 2) -
          ChordSpace.of K
            (cbubble [Mark.over 0] [Mark.over 1] [Mark.under 1, Mark.under 0] [] 2)) = 0 ∧
      ChordSpace.of K (cbubble [Mark.over 0] [Mark.under 0] [] [] 1) ∈
        ChordSpace K bubbleGraph.1 1 ∧
      ChordSpace.of K (cbubble [Mark.over 0] [Mark.over 1] [Mark.under 0, Mark.under 1] [] 2) ∈
        ChordSpace K bubbleGraph.1 2 := by
  have hvi : ChordSpace.mk K (chordSum K (ArrowRel.viTerms
      (cbubble [Mark.over 0, Mark.under 0] [] [] [] 1) 0 (Mark.under 0))) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr
      ⟨⟨cbubble [Mark.over 0, Mark.under 0] [] [] [] 1, by decide⟩, 0, Mark.under 0,
        by decide, by decide, rfl⟩))
  have h4 : ChordSpace.mk K (chordSum K (ArrowRel.fourTTerms
      (cbubble [Mark.over 0] [Mark.under 0, Mark.over 1] [Mark.under 1] [] 2) 0 1)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inl (Or.inr
      ⟨⟨cbubble [Mark.over 0] [Mark.under 0, Mark.over 1] [Mark.under 1] [] 2, by decide⟩, 0, 1,
        by decide, by decide, by decide, rfl⟩)))
  rw [show ArrowRel.viTerms (cbubble [Mark.over 0, Mark.under 0] [] [] [] 1) 0 (Mark.under 0) =
      [(1, cbubble [Mark.over 0, Mark.under 0] [] [] [] 1),
        (-1, cbubble [Mark.over 0] [Mark.under 0] [] [] 1),
        (-1, cbubble [Mark.over 0] [] [Mark.under 0] [] 1)] by decide] at hvi
  rw [show ArrowRel.fourTTerms
      (cbubble [Mark.over 0] [Mark.under 0, Mark.over 1] [Mark.under 1] [] 2) 0 1 =
      [(1, cbubble [Mark.over 0] [Mark.under 0, Mark.over 1] [Mark.under 1] [] 2),
        (-1, cbubble [Mark.over 0] [Mark.over 1, Mark.under 0] [Mark.under 1] [] 2),
        (1, cbubble [Mark.over 0] [Mark.over 1] [Mark.under 0, Mark.under 1] [] 2),
        (-1, cbubble [Mark.over 0] [Mark.over 1] [Mark.under 1, Mark.under 0] [] 2)]
      by decide] at h4
  change Submodule.Quotient.mk _ = (0 : Classes K) at hvi h4
  rw [mk_chordSum] at hvi h4
  simp only [evalTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Int.cast_one, one_smul, Int.cast_neg, neg_smul] at hvi h4
  refine ⟨?_, ?_,
    Submodule.subset_span ⟨_, isOn_ofDiagram (by decide) (by decide) (by decide), rfl, rfl⟩,
    Submodule.subset_span ⟨_, isOn_ofDiagram (by decide) (by decide) (by decide), rfl, rfl⟩⟩
  · rw [← sub_eq_zero, ← sub_sub, sub_eq_add_neg, sub_eq_add_neg, add_assoc]
    exact hvi
  · rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
    exact h4

/-- A combination whose class lies in two spaces of different skeleta or degrees has class
zero: the relations do not mix skeleta or numbers of chords. -/
theorem chordSpace_inf_eq_bot {s t : sKTGSig.Kind} {m n : ℕ} (h : ¬(s.1 = t.1 ∧ m = n)) :
    ChordSpace K s m ⊓ ChordSpace K t n = ⊥ := by
  classical
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := (mem_chordSpace_iff K s m x).1 hx.1
  obtain ⟨b, hb, hab⟩ := (mem_chordSpace_iff K t n _).1 hx.2
  let T : Diag → Classes K := fun d =>
    if (Quot.mk _ (d.1.skeleton : Diagram Unit) : SKTG.Skeleton) = s.1 ∧ d.1.chords.length = m
      then cls K d.1 else 0
  have hrel : a - b ∈ ChordRel K :=
    (Submodule.Quotient.eq _).1 hab.symm
  have h0 := ((respects_cls K).component s.1 m).map_eq_zero T (fun _ => rfl) hrel
  have hA : Finsupp.linearCombination K T a = ChordSpace.mk K a := by
    conv_rhs => rw [← Finsupp.sum_single a, map_finsuppSum]
    rw [Finsupp.linearCombination_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [T, if_pos (ha d hd), cls_val]
    show _ • ChordSpace.mk K (Finsupp.single d 1) = _
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hB : Finsupp.linearCombination K T b = 0 := by
    rw [Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun d hd => ?_
    simp only [T]
    rw [if_neg fun e => h ⟨e.1.symm.trans (hb d hd).1, e.2.symm.trans (hb d hd).2⟩, smul_zero]
  rw [map_sub, hA, hB, sub_zero] at h0
  exact h0

/-- The class of a chord diagram without chords is not zero. -/
theorem of_skeleton_ne_zero {d : Diagram Unit} (hd : IsChordDiagram d)
    (h : d.chords.length = 0) : ChordSpace.of K d ≠ 0 :=
  cls_ne_zero_of_no_chord hd h

/-- Every kind of knotted graphs has a space of degree zero that is not zero. -/
theorem chordSpace_zero_ne_bot (s : sKTGSig.Kind) : ChordSpace K s 0 ≠ ⊥ := by
  obtain ⟨g, hg, hs⟩ := exists_on_kind s
  have hg' := isChordDiagram_skeleton hg
  have hon : ChordSpace.IsOn s (g.skeleton : Diagram Unit) :=
    ⟨hg', by rw [(SKTG.isGraph_skeleton hg.1).skeleton_eq]; exact hs⟩
  intro h
  refine of_skeleton_ne_zero K hg' rfl ((Submodule.mem_bot K).1 (h ▸ ?_))
  exact Submodule.subset_span ⟨_, hon, rfl, rfl⟩

/-- The class of a chord with neighbouring ends on the strand is not zero: there is no
one-term relation. -/
theorem of_chord_ne_zero :
    ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1) ≠ 0 :=
  cls_ne_zero_of_one_chord (by decide) rfl rfl

/-- The strand with one chord is neither in the space of the strand without chords nor in the
space of the bubble with one chord, and the bare bubble is not in the space of the strand. -/
theorem not_mem_chordSpace :
    ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1) ∉
      ChordSpace K strandGraph.1 0 ∧
    ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1) ∉
      ChordSpace K bubbleGraph.1 1 ∧
    ChordSpace.of K (cbubble [] [] [] [] 0) ∉ ChordSpace K strandGraph.1 0 := by
  have hne : strandGraph.1.1 ≠ bubbleGraph.1.1 := fun h => by
    have e := congrArg vertexSigns h
    exact absurd e (by decide)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · refine of_chord_ne_zero K ((Submodule.mem_bot K).1 ?_)
    rw [← chordSpace_inf_eq_bot K (s := strandGraph.1) (t := strandGraph.1)
      (m := 1) (n := 0) (fun e => absurd e.2 (by decide))]
    exact ⟨(mem_chordSpace_examples K).1, h⟩
  · refine of_chord_ne_zero K ((Submodule.mem_bot K).1 ?_)
    rw [← chordSpace_inf_eq_bot K (s := strandGraph.1) (t := bubbleGraph.1)
      (m := 1) (n := 1) (fun e => hne e.1)]
    exact ⟨(mem_chordSpace_examples K).1, h⟩
  · refine of_skeleton_ne_zero K (d := cbubble [] [] [] [] 0) (by decide) rfl
      ((Submodule.mem_bot K).1 ?_)
    rw [← chordSpace_inf_eq_bot K (s := bubbleGraph.1) (t := strandGraph.1)
      (m := 0) (n := 0) (fun e => hne e.1.symm)]
    exact ⟨Submodule.subset_span
      ⟨_, isOn_ofDiagram (by decide) (by decide) (by decide), rfl, rfl⟩, h⟩

end Spaces

/-! ### The operations -/

section Structure

variable (K : Type*) [Field K]

/-- One object as the input of an operation with one input, in a structure with the
signature of the knotted graphs. -/
def one {O : AlgStructure sKTGSig} {β : sKTGSig.Kind} (x : O.Obj β) :
    ∀ i : Fin [β].length, O.Obj ([β].get i)
  | ⟨0, _⟩ => x

/-- Two objects as the inputs of an operation with two inputs, in a structure with the
signature of the knotted graphs. -/
def two {O : AlgStructure sKTGSig} {β₁ β₂ : sKTGSig.Kind} (x : O.Obj β₁) (y : O.Obj β₂) :
    ∀ i : Fin [β₁, β₂].length, O.Obj ([β₁, β₂].get i)
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

/-- An operation with two inputs gives, in degree `m`, the sum over the ways to write `m` as a
sum of two degrees of the operation on the terms of these degrees; one with one input acts on
each term. -/
theorem au_values (i : Op₁) (β : sKTGSig.Kind) (x : (Au K).Obj β)
    (j : {j : Op₂ × SKTG.Kind × SKTG.Kind // Applies j.1 j.2.1 j.2.2})
    (y : (Au K).Obj j.1.2.1) (z : (Au K).Obj j.1.2.2) (m : ℕ) :
    (Au K).Obj β = (∀ m, ChordSpace K β m) ∧
    ((Au K).op (Sum.inl (i, β)) (one x) m).1 = ChordSpace.aux K i (x m).1 ∧
    ((Au K).op (Sum.inr j) (two y z) m).1 =
      ∑ t ∈ Finset.HasAntidiagonal.antidiagonal m, ChordSpace.bin K j.1.1 (y t.1).1 (z t.2).1 :=
  ⟨rfl, rfl, rfl⟩

/-- The class of the list of one diagram is its class. -/
theorem mk_chordSum_one (d : Diagram Unit) :
    ChordSpace.mk K (chordSum K [(1, d)]) = ChordSpace.of K d :=
  rfl

/-- The class of a list of terms is the sum of their classes with their signs. -/
theorem mk_chordSum_eq (ts : List (ℤ × Diagram Unit)) :
    ChordSpace.mk K (chordSum K ts) = evalTerms K (ChordSpace.of K) ts :=
  mk_chordSum ts

/-- The switch of an edge with one chord end changes the sign and that of an edge with both
ends of a chord does not; the unzip of an edge with one chord end gives the sum of the two
lifts. -/
theorem aux_values :
    ChordSpace.aux K (Sum.inl (Sum.inl (End.leg 0 1)))
        (ChordSpace.of K (cbubble [] [Mark.over 0] [Mark.under 0] [] 1)) =
      -ChordSpace.of K (Diagram.mk 2 [true, false] 0 [(End.tangle 0, [], End.leg 0 0),
        (End.leg 1 2, [Mark.over 0], End.leg 0 1), (End.leg 0 2, [Mark.under 0], End.leg 1 1),
        (End.leg 1 0, [], End.tangle 1)] [] [()]) ∧
    ChordSpace.aux K (Sum.inl (Sum.inl (End.tangle 0)))
        (ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1)) =
      ChordSpace.of K (Diagram.mk 2 [] 0 [(End.tangle 1, [Mark.under 0, Mark.over 0],
        End.tangle 0)] [] [()]) ∧
    ChordSpace.aux K (Sum.inl (Sum.inr 0))
        (ChordSpace.of K (ccircle [Mark.over 0] [Mark.under 0] 1)) =
      -ChordSpace.of K (ccircle [Mark.over 0] [Mark.under 0] 1) ∧
    ChordSpace.aux K (Sum.inr (End.leg 1 0))
        (ChordSpace.of K (ctwoBubbles [Mark.over 0] [Mark.under 0] 1)) =
      ChordSpace.of K (Diagram.mk 2 [false, true] 0 [(End.leg 0 1, [], End.leg 1 2),
          (End.leg 0 2, [Mark.under 0], End.leg 1 1),
          (End.tangle 0, [Mark.over 0], End.leg 0 0), (End.leg 1 0, [], End.tangle 1)] []
          [()]) +
        ChordSpace.of K (Diagram.mk 2 [false, true] 0
          [(End.leg 0 1, [Mark.under 0], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1),
          (End.tangle 0, [Mark.over 0], End.leg 0 0), (End.leg 1 0, [], End.tangle 1)] []
          [()]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [ChordSpace.aux_of K _ (by decide), mk_chordSum_eq]
  · rw [show ChordSpace.chordUnary (Sum.inl (Sum.inl (End.leg 0 1)))
        (cbubble [] [Mark.over 0] [Mark.under 0] [] 1) =
      [(-1, Diagram.mk 2 [true, false] 0 [(End.tangle 0, [], End.leg 0 0),
        (End.leg 1 2, [Mark.over 0], End.leg 0 1), (End.leg 0 2, [Mark.under 0], End.leg 1 1),
        (End.leg 1 0, [], End.tangle 1)] [] [()])] by decide]
    simp
  · rw [show ChordSpace.chordUnary (Sum.inl (Sum.inl (End.tangle 0)))
        (cstrand [Mark.over 0, Mark.under 0] 1) =
      [(1, Diagram.mk 2 [] 0 [(End.tangle 1, [Mark.under 0, Mark.over 0], End.tangle 0)] []
        [()])] by decide]
    simp
  · rw [show ChordSpace.chordUnary (Sum.inl (Sum.inr 0))
        (ccircle [Mark.over 0] [Mark.under 0] 1) =
      [(-1, ccircle [Mark.over 0] [Mark.under 0] 1)] by decide]
    simp
  · rw [show ChordSpace.chordUnary (Sum.inr (End.leg 1 0))
        (ctwoBubbles [Mark.over 0] [Mark.under 0] 1) =
      [(1, Diagram.mk 2 [false, true] 0 [(End.leg 0 1, [], End.leg 1 2),
          (End.leg 0 2, [Mark.under 0], End.leg 1 1), (End.tangle 0, [Mark.over 0], End.leg 0 0),
          (End.leg 1 0, [], End.tangle 1)] [] [()]),
        (1, Diagram.mk 2 [false, true] 0 [(End.leg 0 1, [Mark.under 0], End.leg 1 2),
          (End.leg 0 2, [], End.leg 1 1), (End.tangle 0, [Mark.over 0], End.leg 0 0),
          (End.leg 1 0, [], End.tangle 1)] [] [()])] by decide]
    simp

/-- The element of the strand that is the class of one chord in degree one. -/
noncomputable def strandChord : (Au K).Obj strandGraph.1 := fun m =>
  if h : m = 1 then
    ⟨ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1),
      h ▸ (mem_chordSpace_examples K).1⟩
  else 0

/-- The element of the noose that is the class of the bare noose in degree zero. -/
noncomputable def bareNoose : (Au K).Obj sKTG.noose.1 := fun m =>
  if h : m = 0 then
    ⟨ChordSpace.of K (nooseDiagram : Diagram Unit), h ▸ (mem_chordSpace_examples K).2.2.2.1⟩
  else 0

/-- The operations of the structure on elements: the switch of the strand with one chord is
the reversed strand with the chord; the noose stuck onto the strand with one chord has its
only term in degree one, the strand with the chord and the noose stuck on at a new positive
vertex; the disjoint union of two bare nooses is in degree zero. -/
theorem au_examples :
    ((Au K).op (Sum.inl (Sum.inl (Sum.inl (End.tangle 0)), strandGraph.1))
        (one (strandChord K)) 1).1 =
      ChordSpace.of K (Diagram.mk 2 [] 0 [(End.tangle 1, [Mark.under 0, Mark.over 0],
        End.tangle 0)] [] [()]) ∧
    ((Au K).op (binOp _ strandGraph sKTG.noose
        applies_noose.1) (two (strandChord K) (bareNoose K)) 1).1 =
      ChordSpace.of K (Diagram.mk 2 [false, true] 0 [(End.tangle 0, [], End.leg 1 1),
        (End.leg 1 0, [Mark.over 0, Mark.under 0], End.tangle 1),
        (End.leg 0 0, [], End.leg 1 2), (End.leg 0 1, [], End.leg 0 2)] [] [()]) ∧
    ((Au K).op (binOp _ strandGraph sKTG.noose
        applies_noose.1) (two (strandChord K) (bareNoose K)) 0).1 = 0 ∧
    ((Au K).op (binOp _ sKTG.noose sKTG.noose
        applies_noose.2) (two (bareNoose K) (bareNoose K)) 0).1 =
      ChordSpace.of K (juxt nooseDiagram nooseDiagram) := by
  have s1 : (strandChord K 1).1 = ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1) := by
    simp [strandChord]
  have s0 : (strandChord K 0).1 = 0 := by simp [strandChord]
  have n1 : (bareNoose K 1).1 = 0 := by simp [bareNoose]
  have n0 : (bareNoose K 0).1 = ChordSpace.of K (nooseDiagram : Diagram Unit) := by
    simp [bareNoose]
  have e1 : Finset.HasAntidiagonal.antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ChordSpace.aux K _ (strandChord K 1).1 = _
    rw [s1]
    exact (aux_values K).2.1
  · show ∑ t ∈ Finset.HasAntidiagonal.antidiagonal 1,
      ChordSpace.bin K _ (strandChord K t.1).1 (bareNoose K t.2).1 = _
    rw [e1, Finset.sum_pair (by decide)]
    dsimp only
    rw [s0, n0, s1, map_zero, LinearMap.zero_apply, zero_add,
      ChordSpace.bin_of K _ (by decide) (by decide)]
    exact congrArg (fun ts => ChordSpace.mk K (chordSum K ts))
      (by decide)
  · show ∑ t ∈ Finset.HasAntidiagonal.antidiagonal 0,
      ChordSpace.bin K _ (strandChord K t.1).1 (bareNoose K t.2).1 = _
    simp [s0]
  · show ∑ t ∈ Finset.HasAntidiagonal.antidiagonal 0,
      ChordSpace.bin K _ (bareNoose K t.1).1 (bareNoose K t.2).1 = _
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    dsimp only
    rw [n0, ChordSpace.bin_of K _ (by decide) (by decide)]
    exact congrArg (fun ts => ChordSpace.mk K (chordSum K ts))
      (by decide)

/-- The class of the bare strand is of degree zero on the strand. -/
theorem mem_bareStrand : ChordSpace.of K (cstrand [] 0) ∈ ChordSpace K strandGraph.1 0 :=
  Submodule.subset_span ⟨_, isOn_ofDiagram (by decide) (by decide) (by decide), rfl, rfl⟩

/-- The sequence on the strand with the bare strand in degree zero and one chord in degree
one. -/
noncomputable def strandSeries : (Au K).Obj strandGraph.1 := fun m =>
  if h : m = 0 then
    ⟨ChordSpace.of K (cstrand [] 0), h ▸ mem_bareStrand K⟩
  else strandChord K m

/-- The strand can be inserted into the strand. -/
theorem applies_strand :
    Applies (Sum.inl (Sum.inl (End.tangle 0))) strandGraph.1 strandGraph.1 :=
  applies_of_fits (by decide) (by decide)
    (show ((strand.skeleton : Diagram Unit).strandAt (End.tangle 0)).isSome ∧
      Insertable (strand.skeleton : Diagram Unit) by decide)

/-- The degrees of the two inputs add up. When the sequence of the bare strand plus one chord
is inserted into itself, the degree one collects the chord of either factor, so it is twice
one chord, and the degree two is the product of the two chords. -/
theorem au_convolution :
    ((Au K).op (binOp _ strandGraph strandGraph applies_strand)
        (two (strandSeries K) (strandSeries K)) 0).1 = ChordSpace.of K (cstrand [] 0) ∧
    ((Au K).op (binOp _ strandGraph strandGraph applies_strand)
        (two (strandSeries K) (strandSeries K)) 1).1 =
      ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1) +
        ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1) ∧
    ((Au K).op (binOp _ strandGraph strandGraph applies_strand)
        (two (strandSeries K) (strandSeries K)) 2).1 =
      ChordSpace.of K (cstrand [Mark.over 1, Mark.under 1, Mark.over 0, Mark.under 0] 2) := by
  have x0 : (strandSeries K 0).1 = ChordSpace.of K (cstrand [] 0) := by simp [strandSeries]
  have x1 : (strandSeries K 1).1 = ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1) := by
    simp [strandSeries, strandChord]
  have x2 : (strandSeries K 2).1 = 0 := by simp [strandSeries, strandChord]
  refine ⟨?_, ?_, ?_⟩
  · show ∑ t ∈ Finset.HasAntidiagonal.antidiagonal 0,
      ChordSpace.bin K _ (strandSeries K t.1).1 (strandSeries K t.2).1 = _
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    dsimp only
    rw [x0, ChordSpace.bin_of K _ (by decide) (by decide)]
    exact congrArg (fun ts => ChordSpace.mk K (chordSum K ts)) (by decide)
  · show ∑ t ∈ Finset.HasAntidiagonal.antidiagonal 1,
      ChordSpace.bin K _ (strandSeries K t.1).1 (strandSeries K t.2).1 = _
    rw [show Finset.HasAntidiagonal.antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} by decide,
      Finset.sum_pair (by decide)]
    dsimp only
    rw [x0, x1, ChordSpace.bin_of K _ (by decide) (by decide),
      ChordSpace.bin_of K _ (by decide) (by decide)]
    exact congrArg₂ (fun ts us => ChordSpace.mk K (chordSum K ts) + ChordSpace.mk K (chordSum K us))
      (by decide) (by decide)
  · show ∑ t ∈ Finset.HasAntidiagonal.antidiagonal 2,
      ChordSpace.bin K _ (strandSeries K t.1).1 (strandSeries K t.2).1 = _
    rw [show Finset.HasAntidiagonal.antidiagonal 2 = {((0 : ℕ), (2 : ℕ)), (1, 1), (2, 0)} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    dsimp only
    rw [x0, x1, x2, map_zero, map_zero, LinearMap.zero_apply, add_zero, zero_add,
      ChordSpace.bin_of K _ (by decide) (by decide)]
    exact congrArg (fun ts => ChordSpace.mk K (chordSum K ts)) (by decide)

/-- A strand and a circle, without crossings, as a knotted graph. -/
def circleGraph : Σ β : sKTGSig.Kind, sKTG.Obj β :=
  ofDiagram (Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [[]] [] : Diagram Bool)
    (by decide)

/-- The class of the chord between the strand and the circle is of degree one on their skeleton. -/
theorem mem_linked :
    ChordSpace.of K (ccircle [Mark.over 0] [Mark.under 0] 1) ∈ ChordSpace K circleGraph.1 1 :=
  Submodule.subset_span ⟨_, isOn_ofDiagram (by decide) (by decide) (by decide), rfl, rfl⟩

/-- The sequence that is the chord between the strand and the circle in degree one. -/
noncomputable def linkedChord : (Au K).Obj circleGraph.1 := fun m =>
  if h : m = 1 then
    ⟨ChordSpace.of K (ccircle [Mark.over 0] [Mark.under 0] 1), h ▸ mem_linked K⟩
  else 0

/-- An orientation switch gives the sign `-` for a single chord end, and the sign is seen: the
switched strand or circle with one end of the chord on it is minus the reversed diagram, whose
class is not zero. -/
theorem au_switch_sign [CharZero K] :
    (((Au K).op (Sum.inl (Sum.inl (Sum.inr 0), circleGraph.1)) (one (linkedChord K)) 1).1 =
        -ChordSpace.of K (ccircle [Mark.over 0] [Mark.under 0] 1) ∧
      ((Au K).op (Sum.inl (Sum.inl (Sum.inr 0), circleGraph.1)) (one (linkedChord K)) 1).1 ≠
        ChordSpace.of K (ccircle [Mark.over 0] [Mark.under 0] 1)) ∧
    ((Au K).op (Sum.inl (Sum.inl (Sum.inl (End.tangle 0)), circleGraph.1))
        (one (linkedChord K)) 1).1 =
      -ChordSpace.of K (Diagram.mk 2 [] 0 [(End.tangle 1, [Mark.over 0], End.tangle 0)]
        [[Mark.under 0]] [()]) ∧
    ChordSpace.of K (Diagram.mk 2 [] 0 [(End.tangle 1, [Mark.over 0], End.tangle 0)]
        [[Mark.under 0]] [()]) ≠ 0 := by
  have x1 : (linkedChord K 1).1 = ChordSpace.of K (ccircle [Mark.over 0] [Mark.under 0] 1) := by
    simp [linkedChord]
  have h1 : ((Au K).op (Sum.inl (Sum.inl (Sum.inr 0), circleGraph.1))
      (one (linkedChord K)) 1).1 =
      -ChordSpace.of K (ccircle [Mark.over 0] [Mark.under 0] 1) := by
    show ChordSpace.aux K _ (linkedChord K 1).1 = _
    rw [x1]
    exact (aux_values K).2.2.1
  refine ⟨⟨h1, fun h => ?_⟩, ?_, cls_ne_zero_of_one_chord (by decide) rfl rfl⟩
  · rw [h1] at h
    have h2 : (2 : K) • ChordSpace.of K (ccircle [Mark.over 0] [Mark.under 0] 1) = 0 := by
      rw [two_smul]
      conv_lhs => arg 1; rw [← h]
      exact neg_add_cancel _
    exact cls_ne_zero_of_one_chord (by decide) rfl rfl
      ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  · show ChordSpace.aux K _ (linkedChord K 1).1 = _
    rw [x1, ChordSpace.aux_of K _ (by decide), mk_chordSum_eq,
      show ChordSpace.chordUnary (Sum.inl (Sum.inl (End.tangle 0)))
          (ccircle [Mark.over 0] [Mark.under 0] 1) =
        [(-1, Diagram.mk 2 [] 0 [(End.tangle 1, [Mark.over 0], End.tangle 0)] [[Mark.under 0]]
          [()])] by decide]
    simp

/-- An operation with one input that does not apply changes nothing. On the strand with a chord
these are the switch and the unzip of an edge at a vertex, which it does not have, the switch of a
closed component and the unzip of the strand. -/
theorem au_not_applicable :
    ∀ i ∈ ([Sum.inl (Sum.inl (End.leg 0 0)), Sum.inl (Sum.inr 0), Sum.inr (End.leg 0 0),
        Sum.inr (End.tangle 0)] : List Op₁),
      ((Au K).op (Sum.inl (i, strandGraph.1)) (one (strandChord K)) 1).1 = (strandChord K 1).1 ∧
        (strandChord K 1).1 ≠ 0 := by
  intro i hi
  have x1 : (strandChord K 1).1 = ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1) := by
    simp [strandChord]
  refine ⟨?_, x1 ▸ of_chord_ne_zero K⟩
  show ChordSpace.aux K i (strandChord K 1).1 = _
  rw [x1, ChordSpace.aux_of K _ (by decide), ← mk_chordSum_one]
  refine congrArg (fun ts => ChordSpace.mk K (chordSum K ts)) ?_
  revert i
  decide

/-- The strand can be inserted into the circle of the strand and the circle, and the noose can be
stuck onto that circle at a negative vertex. -/
theorem applies_circle :
    Applies (Sum.inl (Sum.inr 0)) circleGraph.1 strandGraph.1 ∧
    Applies (Sum.inr (Sum.inr (Sum.inr 0, false))) circleGraph.1 sKTG.noose.1 :=
  ⟨applies_of_fits (by decide) (by decide) (by decide),
    applies_of_fits (by decide) (by decide) (by decide)⟩

/-- The operations on a closed component, here the circle that a chord joins to the strand. When
the strand with its chord is inserted into the circle, that chord lies on the circle; when the noose
is stuck onto the circle at a negative vertex, the circle becomes an edge from the new vertex to
itself. -/
theorem au_circle :
    ((Au K).op (binOp _ circleGraph strandGraph applies_circle.1)
        (two (linkedChord K) (strandSeries K)) 2).1 =
      ChordSpace.of K (ccircle [Mark.over 0] [Mark.under 0, Mark.over 1, Mark.under 1] 2) ∧
    ((Au K).op (binOp _ circleGraph sKTG.noose applies_circle.2)
        (two (linkedChord K) (bareNoose K)) 1).1 =
      ChordSpace.of K (Diagram.mk 2 [false, false] 0 [(End.leg 1 2, [Mark.under 0], End.leg 1 0),
        (End.tangle 0, [Mark.over 0], End.tangle 1), (End.leg 0 0, [], End.leg 1 1),
        (End.leg 0 1, [], End.leg 0 2)] [] [()]) := by
  have l0 : (linkedChord K 0).1 = 0 := by simp [linkedChord]
  have l1 : (linkedChord K 1).1 = ChordSpace.of K (ccircle [Mark.over 0] [Mark.under 0] 1) := by
    simp [linkedChord]
  have l2 : (linkedChord K 2).1 = 0 := by simp [linkedChord]
  have s1 : (strandSeries K 1).1 = ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1) := by
    simp [strandSeries, strandChord]
  have n0 : (bareNoose K 0).1 = ChordSpace.of K (nooseDiagram : Diagram Unit) := by
    simp [bareNoose]
  refine ⟨?_, ?_⟩
  · show ∑ t ∈ Finset.HasAntidiagonal.antidiagonal 2,
      ChordSpace.bin K _ (linkedChord K t.1).1 (strandSeries K t.2).1 = _
    rw [show Finset.HasAntidiagonal.antidiagonal 2 = {((0 : ℕ), (2 : ℕ)), (1, 1), (2, 0)} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    dsimp only
    rw [l0, l1, l2, s1, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, add_zero, zero_add,
      ChordSpace.bin_of K _ (by decide) (by decide)]
    exact congrArg (fun ts => ChordSpace.mk K (chordSum K ts)) (by decide)
  · show ∑ t ∈ Finset.HasAntidiagonal.antidiagonal 1,
      ChordSpace.bin K _ (linkedChord K t.1).1 (bareNoose K t.2).1 = _
    rw [show Finset.HasAntidiagonal.antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} by decide,
      Finset.sum_pair (by decide)]
    dsimp only
    rw [l0, l1, n0, map_zero, LinearMap.zero_apply, zero_add,
      ChordSpace.bin_of K _ (by decide) (by decide)]
    exact congrArg (fun ts => ChordSpace.mk K (chordSum K ts)) (by decide)

/-- Two chords side by side on the strand are not zero. -/
theorem of_two_chords_ne_zero :
    ChordSpace.of K (cstrand [Mark.over 1, Mark.under 1, Mark.over 0, Mark.under 0] 2) ≠ 0 := by
  have hF : Respects K fun e : Diagram Unit =>
      if e.vertices = [] ∧ e.chords.length = 2 then (1 : K) else 0 :=
    ⟨fun e e' _ _ _ hr => by simp only [hr.length_chords, hr.sameShape.2.1],
      fun e a b _ he ha hb hab => by
        simp only [evalTerms, ArrowRel.fourTTerms, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero]
        show (if e.vertices = [] ∧ e.chords.length = 2 then (1 : K) else 0) +
          (-(if e.vertices = [] ∧ e.chords.length = 2 then (1 : K) else 0) +
            ((if e.vertices = [] ∧ e.chords.length = 2 then (1 : K) else 0) +
              -(if e.vertices = [] ∧ e.chords.length = 2 then (1 : K) else 0))) = 0
        abel,
      fun e v m _ _ hve _ => evalTerms_eq_zero_of_forall fun t ht => if_neg fun h' => by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
        have e0 : e.vertices = [] := h'.1
        simp [e0] at hve⟩
  intro h0
  have hd : IsChordDiagram
      (cstrand [Mark.over 1, Mark.under 1, Mark.over 0, Mark.under 0] 2) := by decide
  rw [ChordSpace.of, chordSum_singleton ⟨_, hd⟩] at h0
  have := hF.map_eq_zero
    (fun e : Diag => if e.1.vertices = [] ∧ e.1.chords.length = 2 then (1 : K) else 0)
    (fun _ => rfl) ((Submodule.Quotient.mk_eq_zero _).1 h0)
  rw [Finsupp.linearCombination_single, if_pos ⟨rfl, rfl⟩, smul_eq_mul, mul_one] at this
  exact one_ne_zero this

/-- An edge between two vertices, with the word `w` of chord ends, whose unzip leaves a strand
and a circle. -/
def chandle (w : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 2 [false, true] 0 [(End.tangle 0, [], End.leg 0 2), (End.leg 1 2, [], End.leg 0 1),
    (End.leg 0 0, w, End.leg 1 0), (End.leg 1 1, [], End.tangle 1)] [] (List.replicate n ())

/-- The knotted graph of the bare edge between two vertices that unzips to a strand and a
circle. -/
def handleGraph : Σ β : sKTGSig.Kind, sKTG.Obj β :=
  ofDiagram (Diagram.mk 2 [false, true] 0 [(End.tangle 0, [], End.leg 0 2),
    (End.leg 1 2, [], End.leg 0 1), (End.leg 0 0, [], End.leg 1 0),
    (End.leg 1 1, [], End.tangle 1)] [] [] : Diagram Bool) (by decide)

/-- The chord on the edge to be unzipped is of degree one on its skeleton. -/
theorem mem_handle :
    ChordSpace.of K (chandle [Mark.over 0, Mark.under 0] 1) ∈ ChordSpace K handleGraph.1 1 :=
  Submodule.subset_span ⟨_, isOn_ofDiagram (by decide) (by decide) (by decide), rfl, rfl⟩

/-- The sequence that is, in degree one, the chord on the edge to be unzipped. -/
noncomputable def handleChord : (Au K).Obj handleGraph.1 := fun m =>
  if h : m = 1 then
    ⟨ChordSpace.of K (chandle [Mark.over 0, Mark.under 0] 1), h ▸ mem_handle K⟩
  else 0

/-- The map that counts the diagrams with one chord and no vertex, on the classes. -/
noncomputable def countOne : ChordSpace.Raw K →ₗ[K] K :=
  (ChordRel K).liftQ
    (Finsupp.linearCombination K fun e : Diag =>
      if e.1.vertices = [] ∧ e.1.chords.length = 1 then (1 : K) else 0)
    fun r hr => LinearMap.mem_ker.2 <| Respects.map_eq_zero
      (F := fun e : Diagram Unit => if e.vertices = [] ∧ e.chords.length = 1 then (1 : K) else 0)
      ⟨fun e e' _ _ _ hr => by simp only [hr.length_chords, hr.sameShape.2.1],
        fun e a b _ _ ha hb hab => evalTerms_eq_zero_of_forall fun t ht => if_neg fun h' => by
          rw [chords_of_mem_fourTTerms ht] at h'
          omega,
        fun e v m _ _ hve _ => evalTerms_eq_zero_of_forall fun t ht => if_neg fun h' => by
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
          have e0 : e.vertices = [] := h'.1
          simp [e0] at hve⟩ _ (fun _ => rfl) hr

/-- A strand and a circle with one chord count once. -/
theorem countOne_ccircle {w u : List Mark} (h : IsChordDiagram (ccircle w u 1)) :
    countOne K (ChordSpace.of K (ccircle w u 1)) = 1 := by
  rw [ChordSpace.of, chordSum_singleton ⟨_, h⟩]
  show Finsupp.linearCombination K _ (Finsupp.single _ 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
  exact if_pos ⟨rfl, rfl⟩

/-- Each chord end on an unzipped edge chooses between the two daughters: a chord on the edge
that unzips to a strand and a circle becomes the four diagrams with its ends on either of them,
and their sum is not zero. -/
theorem au_unzip_chord [CharZero K] :
    ((Au K).op (Sum.inl (Sum.inr (End.leg 0 0), handleGraph.1)) (one (handleChord K)) 1).1 =
      ChordSpace.of K (ccircle [] [Mark.over 0, Mark.under 0] 1) +
        (ChordSpace.of K (ccircle [Mark.over 0] [Mark.under 0] 1) +
          (ChordSpace.of K (ccircle [Mark.under 0] [Mark.over 0] 1) +
            ChordSpace.of K (ccircle [Mark.over 0, Mark.under 0] [] 1))) ∧
    ((Au K).op (Sum.inl (Sum.inr (End.leg 0 0), handleGraph.1)) (one (handleChord K)) 1).1 ≠
      0 := by
  have x1 : (handleChord K 1).1 = ChordSpace.of K (chandle [Mark.over 0, Mark.under 0] 1) := by
    simp [handleChord]
  have h1 : ((Au K).op (Sum.inl (Sum.inr (End.leg 0 0), handleGraph.1))
      (one (handleChord K)) 1).1 =
      ChordSpace.of K (ccircle [] [Mark.over 0, Mark.under 0] 1) +
        (ChordSpace.of K (ccircle [Mark.over 0] [Mark.under 0] 1) +
          (ChordSpace.of K (ccircle [Mark.under 0] [Mark.over 0] 1) +
            ChordSpace.of K (ccircle [Mark.over 0, Mark.under 0] [] 1))) := by
    show ChordSpace.aux K _ (handleChord K 1).1 = _
    rw [x1, ChordSpace.aux_of K _ (by decide), mk_chordSum_eq,
      show ChordSpace.chordUnary (Sum.inr (End.leg 0 0))
          (chandle [Mark.over 0, Mark.under 0] 1) =
        [(1, ccircle [] [Mark.over 0, Mark.under 0] 1),
          (1, ccircle [Mark.over 0] [Mark.under 0] 1),
          (1, ccircle [Mark.under 0] [Mark.over 0] 1),
          (1, ccircle [Mark.over 0, Mark.under 0] [] 1)] by decide]
    simp
  refine ⟨h1, fun h0 => ?_⟩
  have h := congrArg (countOne K) (h1.symm.trans h0)
  simp only [map_add, map_zero, countOne_ccircle K (by decide : IsChordDiagram
      (ccircle [] [Mark.over 0, Mark.under 0] 1)),
    countOne_ccircle K (by decide : IsChordDiagram (ccircle [Mark.over 0] [Mark.under 0] 1)),
    countOne_ccircle K (by decide : IsChordDiagram (ccircle [Mark.under 0] [Mark.over 0] 1)),
    countOne_ccircle K (by decide : IsChordDiagram
      (ccircle [Mark.over 0, Mark.under 0] [] 1))] at h
  norm_num at h

/-- Two bare bubbles one above the other, as a plane diagram. -/
def twoBubbles : Diagram Bool :=
  Diagram.mk 2 [false, true, false, true] 0 [(End.tangle 0, [], End.leg 0 0),
    (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1),
    (End.leg 1 0, [], End.leg 2 0), (End.leg 2 1, [], End.leg 3 2),
    (End.leg 2 2, [], End.leg 3 1), (End.leg 3 0, [], End.tangle 1)] [] []

/-- The knotted graph of two bare bubbles one above the other. -/
def twoBubblesGraph : Σ β : sKTGSig.Kind, sKTG.Obj β :=
  ofDiagram twoBubbles (by decide)

/-- The classes of the two bubbles without chords and with two chords from the lowest edge to the
edge between the bubbles lie in the spaces of the two bubbles. -/
theorem mem_twoBubbles :
    ChordSpace.of K (ctwoBubbles [] [] 0) ∈ ChordSpace K twoBubblesGraph.1 0 ∧
    ChordSpace.of K (ctwoBubbles [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2) ∈
      ChordSpace K twoBubblesGraph.1 2 :=
  ⟨Submodule.subset_span ⟨_, isOn_ofDiagram (by decide) (by decide) (by decide), rfl, rfl⟩,
    Submodule.subset_span ⟨_, isOn_ofDiagram (by decide) (by decide) (by decide), rfl, rfl⟩⟩

/-- The sequence on two bubbles with the bare graph in degree zero and, in degree two, two
chords from the lowest edge to the edge between the bubbles. -/
noncomputable def twoBubblesSeries : (Au K).Obj twoBubblesGraph.1 := fun m =>
  if h : m = 0 then
    ⟨ChordSpace.of K (ctwoBubbles [] [] 0), h ▸ (mem_twoBubbles K).1⟩
  else if h : m = 2 then
    ⟨ChordSpace.of K (ctwoBubbles [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2),
      h ▸ (mem_twoBubbles K).2⟩
  else 0

/-- The unzipped bubble: two edges from the lower to the upper vertex, with the words `a` and
`b`, and the word `c` below. -/
def cunzipped (a b c : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 2 [false, true] 0 [(End.leg 0 1, a, End.leg 1 2), (End.leg 0 2, b, End.leg 1 1),
    (End.tangle 0, c, End.leg 0 0), (End.leg 1 0, [], End.tangle 1)] [] (List.replicate n ())

/-- The unzip in the structure: the bare graph goes to the bare unzipped graph, with coefficient
one, and two chord ends on the edge go to the sum of the four ways to put them on its two
copies, the order of two ends on one copy kept. -/
theorem au_unzip :
    ((Au K).op (Sum.inl (Sum.inr (End.leg 1 0), twoBubblesGraph.1))
        (one (twoBubblesSeries K)) 0).1 = ChordSpace.of K (cunzipped [] [] [] 0) ∧
    ((Au K).op (Sum.inl (Sum.inr (End.leg 1 0), twoBubblesGraph.1))
        (one (twoBubblesSeries K)) 2).1 =
      ChordSpace.of K (cunzipped [] [Mark.under 0, Mark.under 1] [Mark.over 0, Mark.over 1] 2) +
        (ChordSpace.of K (cunzipped [Mark.under 0] [Mark.under 1] [Mark.over 0, Mark.over 1] 2) +
        (ChordSpace.of K (cunzipped [Mark.under 1] [Mark.under 0] [Mark.over 0, Mark.over 1] 2) +
        ChordSpace.of K
          (cunzipped [Mark.under 0, Mark.under 1] [] [Mark.over 0, Mark.over 1] 2))) := by
  have x0 : (twoBubblesSeries K 0).1 = ChordSpace.of K (ctwoBubbles [] [] 0) := by
    simp [twoBubblesSeries]
  have x2 : (twoBubblesSeries K 2).1 = ChordSpace.of K
      (ctwoBubbles [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2) := by
    simp [twoBubblesSeries]
  refine ⟨?_, ?_⟩
  · show ChordSpace.aux K _ (twoBubblesSeries K 0).1 = _
    rw [x0, ChordSpace.aux_of K _ (by decide), mk_chordSum_eq,
      show ChordSpace.chordUnary (Sum.inr (End.leg 1 0)) (ctwoBubbles [] [] 0) =
        [(1, cunzipped [] [] [] 0)] by decide]
    simp
  · show ChordSpace.aux K _ (twoBubblesSeries K 2).1 = _
    rw [x2, ChordSpace.aux_of K _ (by decide), mk_chordSum_eq,
      show ChordSpace.chordUnary (Sum.inr (End.leg 1 0))
          (ctwoBubbles [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2) =
        [(1, cunzipped [] [Mark.under 0, Mark.under 1] [Mark.over 0, Mark.over 1] 2),
          (1, cunzipped [Mark.under 0] [Mark.under 1] [Mark.over 0, Mark.over 1] 2),
          (1, cunzipped [Mark.under 1] [Mark.under 0] [Mark.over 0, Mark.over 1] 2),
          (1, cunzipped [Mark.under 0, Mark.under 1] [] [Mark.over 0, Mark.over 1] 2)] by decide]
    simp

/-- A homomorphic expansion commutes with the operations: its value on the result of an
operation with one input is the operation on chord diagrams applied to each term of its
value, and its value on the result of an operation with two inputs is, in degree `m`, the sum
over `p + q = m` of the operation on the terms of degrees `p` and `q` of its values. -/
theorem expansion_hom {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    (hZ : IsHomomorphicExpansionU K Z) (i : Op₁) (β : sKTGSig.Kind) (x : sKTG.Obj β)
    (j : {j : Op₂ × SKTG.Kind × SKTG.Kind // Applies j.1 j.2.1 j.2.2})
    (y : sKTG.Obj j.1.2.1) (z : sKTG.Obj j.1.2.2) (m : ℕ) :
    (Z _ (sKTG.op (Sum.inl (i, β)) (one x)) m).1 = ChordSpace.aux K i (Z β x m).1 ∧
    (Z _ (sKTG.op (Sum.inr j) (two y z)) m).1 =
      ∑ t ∈ Finset.HasAntidiagonal.antidiagonal m, ChordSpace.bin K j.1.1 (Z _ y t.1).1 (Z _ z t.2).1 :=
  ⟨congrArg Subtype.val (congrFun (hZ.2 (Sum.inl (i, β)) (one x)) m),
    congrArg Subtype.val (congrFun (hZ.2 (Sum.inr j) (two y z)) m)⟩

end Structure

/-! ### Expansions -/

section Expansion

open IsHomomorphicExpansionU

variable (K : Type*) [Field K]

/-- The value of a homomorphic expansion on the combination of graphs that a diagram with `m`
double points stands for has, in degree `m`, the class of the chord diagram of the double
points. -/
theorem expansion_resolution {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    (hZ : IsHomomorphicExpansionU K Z) (m : ℕ) (α : sKTGSig.Kind) (g : Singular m α.1) :
    ((resolution K m α.1 g).sum fun a c => c • (Z α a m).1) =
      ChordSpace.of K (chords g.1.1 g.1.2) := by
  have h : (AlgStructure.extend sKTG K Z α (resolution K m α.1 g) m).1 =
      ChordSpace.of K (chords g.1.1 g.1.2) := by
    obtain ⟨π, hgen, hπ⟩ := hZ.1
    obtain ⟨h2, hgπ⟩ := hgen m α g
    exact congrArg Subtype.val ((hπ.2 m α ⟨_, h2⟩).2 _ hgπ)
  rw [← h]
  unfold AlgStructure.extend
  simp only [Finsupp.sum]
  exact (Submodule.coe_sum (ChordSpace K α m)
    (fun a => (resolution K m α.1 g) a • Z α a m) (resolution K m α.1 g).support).symm

/-- The projection of a homomorphic expansion is bijective, and it is the only one with its
values on the combinations of chord diagrams of double points. -/
theorem expansion_projection {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    (hZ : IsHomomorphicExpansionU K Z) :
    ∃ π : ∀ m α, ChordSpace K α m →ₗ[K] sKTG.GradPiece K m α,
      (∀ m α, Function.Bijective (π m α)) ∧
      ∀ π' : ∀ m α, ChordSpace K α m →ₗ[K] sKTG.GradPiece K m α,
        (∀ m α (g : Singular m α.1), π' m α (symbol K m α g) = π m α (symbol K m α g)) →
        ∀ m α, ∀ x ∈ Submodule.span K (Set.range (symbol K m α)), π' m α x = π m α x := by
  obtain ⟨π, -, hπ⟩ := hZ.1
  refine ⟨π, fun m α => ⟨fun a b h => ?_, hπ.1 m α⟩, fun π' h m α x hx =>
    LinearMap.eqOn_span (by rintro _ ⟨g, rfl⟩; exact h m α g) hx⟩
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (π m α a)
  exact ((hπ.2 m α f).2 a hf.symm).symm.trans ((hπ.2 m α f).2 b (h.symm.trans hf.symm))

/-- The projection is determined by the expansion: two projections for which one family `Z` is
an expansion with values in chord diagrams are equal, both being inverse to the leading terms
of `Z`. -/
theorem projection_eq_of_isAExpansion
    {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    {π π' : ∀ m α, ChordSpace K α m →ₗ[K] sKTG.GradPiece K m α}
    (h : AlgStructure.IsAExpansion sKTG K π Z) (h' : AlgStructure.IsAExpansion sKTG K π' Z) :
    π = π' := by
  refine funext fun m => funext fun α => LinearMap.ext fun a => ?_
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (π m α a)
  obtain ⟨b, hb⟩ := h'.1 m α (π m α a)
  have e : a = b := ((h.2 m α f).2 a hf.symm).symm.trans ((h'.2 m α f).2 b (hb.trans hf.symm))
  rw [← hb, e]

/-- A plane diagram, none of whose crossings is a double point, as a diagram with no double
points on its own skeleton, when switching crossings does not change it. -/
def noDoublePoint (e : Diagram Bool) (he : IsDiagram e) (h : ∀ T, resolve e T = e) :
    Singular 0 (ofDiagram e he).1.1 :=
  ⟨(e, ∅), he.1, Finset.empty_subset _, rfl, fun T => by
    rw [h T]
    exact ⟨(ofDiagram e he).2.2.1, (ofDiagram e he).2.2.2⟩⟩

/-- The term of degree zero of the value of a homomorphic expansion on the knotted graph of
a plane diagram without crossings is the class of the chord diagram without chords on it. -/
theorem expansion_degree_zero {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    (hZ : IsHomomorphicExpansionU K Z) (e : Diagram Bool) (he : IsDiagram e)
    (h : ∀ T, resolve e T = e) :
    (Z (ofDiagram e he).1 (ofDiagram e he).2 0).1 = ChordSpace.of K (chords e ∅) := by
  have key := expansion_resolution K hZ 0 (ofDiagram e he).1 (noDoublePoint e he h)
  have hr : resolution K 0 (ofDiagram e he).1.1 (noDoublePoint e he h) =
      Finsupp.single (ofDiagram e he).2 1 := by
    unfold resolution
    have hp : (noDoublePoint e he h).1.2.powerset = {∅} := Finset.powerset_empty
    rw [hp, Finset.sum_singleton]
    have h1 : (∏ c ∈ (noDoublePoint e he h).1.2,
        if sgn (resolve (noDoublePoint e he h).1.1 ∅) c then (1 : K) else -1) = 1 :=
      Finset.prod_empty
    rw [h1]
    exact congrArg (fun x => Finsupp.single x (1 : K)) (Subtype.ext (congrArg (Quot.mk _) (h ∅)))
  have e2 : ((Finsupp.single (ofDiagram e he).2 (1 : K)).sum fun a c =>
      c • (Z (ofDiagram e he).1 a 0).1) = (Z (ofDiagram e he).1 (ofDiagram e he).2 0).1 :=
    (Finsupp.sum_single_index (h := fun a c => c • (Z (ofDiagram e he).1 a 0).1)
      (zero_smul K _)).trans (one_smul K _)
  exact e2.symm.trans ((congrArg (fun f => f.sum fun a c => c • (Z (ofDiagram e he).1 a 0).1)
    hr).symm.trans key)

/-- The terms of degree zero of the values of a homomorphic expansion on the noose and on
the right associator are the classes of their skeleta without chords. -/
theorem expansion_generators_zero {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    (hZ : IsHomomorphicExpansionU K Z) :
    (Z sKTG.noose.1 sKTG.noose.2 0).1 = ChordSpace.of K nooseDiagram ∧
    (Z sKTG.rightAssociator.1 sKTG.rightAssociator.2 0).1 =
      ChordSpace.of K associatorDiagram := by
  have c1 : chords (nooseDiagram : Diagram Bool) ∅ = nooseDiagram := by decide
  have c2 : chords (associatorDiagram : Diagram Bool) ∅ = associatorDiagram := by decide
  have h1 := expansion_degree_zero K hZ nooseDiagram isDiagram_nooseDiagram (fun _ => rfl)
  have h2 := expansion_degree_zero K hZ associatorDiagram isDiagram_associatorDiagram
    (fun _ => rfl)
  rw [c1] at h1
  rw [c2] at h2
  exact ⟨h1, h2⟩

/-- The terms of degree zero of the values of a homomorphic expansion on the bare strand and
on the bare bubble are their skeleta without chords: the degree zero term of the value `1`. -/
theorem expansion_strand_bubble_zero
    {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    (hZ : IsHomomorphicExpansionU K Z) :
    (Z strandGraph.1 strandGraph.2 0).1 = ChordSpace.of K (cstrand [] 0) ∧
    (Z bubbleGraph.1 bubbleGraph.2 0).1 = ChordSpace.of K (cbubble [] [] [] [] 0) := by
  have h1 := expansion_degree_zero K hZ strand (by decide) (fun _ => rfl)
  have h2 := expansion_degree_zero K hZ bubble (by decide) (fun _ => rfl)
  rw [show chords strand ∅ = cstrand [] 0 by decide] at h1
  rw [show chords bubble ∅ = cbubble [] [] [] [] 0 by decide] at h2
  exact ⟨h1, h2⟩

/-- A homomorphic expansion has the value `1` on the bare strand in every degree: the strand is
its own insertion into itself, so its value is idempotent and starts with `1`. -/
theorem expansion_strand [CharZero K]
    {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    (hZ : IsHomomorphicExpansionU K Z) (m : ℕ) :
    (Z strandGraph.1 strandGraph.2 m).1 = if m = 0 then ChordSpace.of K (cstrand [] 0) else 0 :=
  SKTG.apply_strandDiagram hZ m

/-- A homomorphic expansion has the value `1` on the bare bubble: the bubble is two bubbles
joined and unzipped, so its series on the two middle edges, read through `α`, is idempotent and
starts with `1`. -/
theorem expansion_bubble [CharZero K]
    {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    (hZ : IsHomomorphicExpansionU K Z) (m : ℕ) :
    ∃ x : StrandDiagram 2 →₀ K,
      (Z (ofDiagram _ SKTG.isDiagram_bubbleDiagram).1
          (ofDiagram _ SKTG.isDiagram_bubbleDiagram).2 m).1 =
        ChordSpace.fillChord K (SKTG.middleFrame 1 2) x ∧
      ChordSpace.sumDirs K x = if m = 0 then 1 else 0 := by
  obtain ⟨x, h1, h2⟩ := SKTG.isDrawn_bubbleDiagram hZ _
    (ofDiagram _ SKTG.isDiagram_bubbleDiagram).2 rfl m
  refine ⟨x, h1, h2.trans ?_⟩
  rw [GradedCompletion.component_one]

/-- The family of zero sequences is no homomorphic expansion. -/
theorem zero_not_expansion :
    ¬IsHomomorphicExpansionU K (fun _ _ _ => 0) := by
  intro h
  have h0 := (expansion_generators_zero K h).1
  exact of_skeleton_ne_zero K (d := (nooseDiagram : Diagram Unit)) (by decide) rfl h0.symm

/-- The chord diagram of a set of double points: every double point becomes a chord that
joins its two passages, and the other crossings are removed. For the strand and the circle
that are linked once: the second crossing alone, no crossing, and both crossings. -/
theorem chords_values :
    chords (hopf true true) {1} =
      Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.under 0], End.tangle 1)] [[Mark.over 0]] [()] ∧
    chords (hopf true true) ∅ =
      Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [[]] [] ∧
    chords (hopf true true) {0, 1} =
      Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 1], End.tangle 1)]
        [[Mark.under 0, Mark.over 1]] [(), ()] := by
  decide

/-- Switching the second crossing of the strand and the circle that are linked once
exchanges its two passages and changes its sign: the strand then passes twice over the
circle. -/
theorem resolve_values :
    resolve (hopf true true) {1} =
      Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.over 1], End.tangle 1)]
        [[Mark.under 0, Mark.under 1]] [true, false] ∧
    resolve (hopf true true) ∅ = hopf true true := by
  decide

/-- Switching the crossing of the positive kink gives the negative kink with its passages in
the other order, and switching no crossing gives the kink back. -/
theorem resolve_kink (T : Finset ℕ) :
    resolve (kink [Mark.over 0, Mark.under 0] true) T =
      if 0 ∈ T then kink [Mark.under 0, Mark.over 0] false
      else kink [Mark.over 0, Mark.under 0] true := by
  have e : resolve (kink [Mark.over 0, Mark.under 0] true) T =
      Diagram.mk 2 [] 0 [(End.tangle 0, [if 0 ∈ T then Mark.under 0 else Mark.over 0,
        if 0 ∈ T then Mark.over 0 else Mark.under 0], End.tangle 1)] []
        [if 0 ∈ T then !true else true] := rfl
  rw [e]
  split_ifs <;> rfl

/-- The knotted graph of a plane diagram whose skeleton is the bare strand, as an object on
the skeleton of the strand. -/
def onStrand (d : Diagram Bool) (hd : IsDiagram d)
    (h : (d.skeleton : Diagram Unit) = strand.skeleton) :
    sKTG.Obj strandGraph.1 :=
  ⟨Quot.mk _ d, ⟨d, hd, rfl⟩, by
    show Quot.mk _ (d.proper.skeleton : Diagram Unit) =
      Quot.mk _ (strand.proper.skeleton : Diagram Unit)
    rw [proper_eq hd.1, proper_eq (by decide), h]⟩

/-- The positive kink with its crossing as a double point, on the skeleton of the strand. -/
def kinkDoublePoint : Singular 1 strandGraph.1.1 :=
  ⟨(kink [Mark.over 0, Mark.under 0] true, {0}), by decide, by decide, rfl, fun T => by
    rw [resolve_kink]
    split_ifs
    · exact ⟨(onStrand _ (by decide) (by decide)).2.1, (onStrand _ (by decide) (by decide)).2.2⟩
    · exact ⟨(onStrand _ (by decide) (by decide)).2.1, (onStrand _ (by decide) (by decide)).2.2⟩⟩

/-- A double point is a positive crossing minus a negative crossing: the kink with its
crossing as a double point stands for the positive kink minus the negative kink. -/
theorem resolution_kink :
    resolution K 1 strandGraph.1.1 kinkDoublePoint =
      Finsupp.single (onStrand (kink [Mark.over 0, Mark.under 0] true) (by decide)
        (by decide)) 1 +
      Finsupp.single (onStrand (kink [Mark.under 0, Mark.over 0] false) (by decide)
        (by decide)) (-1) := by
  unfold resolution
  have hp : kinkDoublePoint.1.2.powerset = {∅, {0}} := by decide
  rw [hp, Finset.sum_insert (by decide), Finset.sum_singleton]
  have p1 : (∏ c ∈ kinkDoublePoint.1.2,
      if sgn (resolve kinkDoublePoint.1.1 ∅) c then (1 : K) else -1) = 1 :=
    (Finset.prod_singleton _ _).trans (if_pos (by decide))
  have p2 : (∏ c ∈ kinkDoublePoint.1.2,
      if sgn (resolve kinkDoublePoint.1.1 {0}) c then (1 : K) else -1) = -1 :=
    (Finset.prod_singleton _ _).trans (if_neg (by decide))
  rw [p1, p2]
  exact congrArg₂ (fun x y => Finsupp.single x (1 : K) + Finsupp.single y (-1))
    (Subtype.ext (congrArg (Quot.mk _) (by decide)))
    (Subtype.ext (congrArg (Quot.mk _) (by decide)))

/-- Switching the crossings in `U` and then those in `T` switches the crossings that lie in just
one of the two sets. -/
theorem resolve_resolve (d : Diagram Bool) (U T : Finset ℕ) :
    resolve (resolve d U) T = resolve d (symmDiff U T) := by
  have hf : flipMark T ∘ flipMark U = flipMark (symmDiff U T) := funext fun x => by
    rcases ArrowFlow.mark_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · show flipMark T (if c ∈ U then Mark.under c else Mark.over c) =
        if c ∈ symmDiff U T then Mark.under c else Mark.over c
      by_cases h1 : c ∈ U <;> by_cases h2 : c ∈ T <;>
        simp [Finset.mem_symmDiff, h1, h2] <;> simp [flipMark, h2]
    · show flipMark T (if c ∈ U then Mark.over c else Mark.under c) =
        if c ∈ symmDiff U T then Mark.over c else Mark.under c
      by_cases h1 : c ∈ U <;> by_cases h2 : c ∈ T <;>
        simp [Finset.mem_symmDiff, h1, h2] <;> simp [flipMark, h2]
    · rfl
  have hc : ((d.chords.zipIdx.map fun a => if a.2 ∈ U then !a.1 else a.1).zipIdx.map
      fun a => if a.2 ∈ T then !a.1 else a.1) =
      d.chords.zipIdx.map fun a => if a.2 ∈ symmDiff U T then !a.1 else a.1 := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    by_cases hU : i ∈ U <;> by_cases hT : i ∈ T <;> simp [Finset.mem_symmDiff, hU, hT]
  show Diagram.mk d.ends d.vertices d.caps
      ((d.strands.map fun s => (s.1, s.2.1.map (flipMark U), s.2.2)).map fun s =>
        (s.1, s.2.1.map (flipMark T), s.2.2))
      ((d.loops.map fun w => w.map (flipMark U)).map fun w => w.map (flipMark T)) _ =
    Diagram.mk d.ends d.vertices d.caps
      (d.strands.map fun s => (s.1, s.2.1.map (flipMark (symmDiff U T)), s.2.2))
      (d.loops.map fun w => w.map (flipMark (symmDiff U T))) _
  congr 1
  · simp [← hf]
  · simp [← hf]

/-- It does not matter with which signs the double points are drawn: when some of them are switched,
the diagram stands for the same combination of graphs. -/
theorem resolution_switch {m : ℕ} {α : SKTG.Skeleton} (g g' : Singular m α)
    {U : Finset ℕ} (hU : U ⊆ g.1.2) (h : g'.1 = (resolve g.1.1 U, g.1.2)) :
    resolution K m α g' = resolution K m α g := by
  obtain ⟨⟨d, S⟩, hg⟩ := g
  obtain ⟨⟨d', S'⟩, hg'⟩ := g'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  have hm : ∀ T ∈ S'.powerset, symmDiff U T ∈ S'.powerset := fun T hT =>
    Finset.mem_powerset.2 (symmDiff_le_sup.trans (sup_le hU (Finset.mem_powerset.1 hT)))
  refine Finset.sum_bij' (fun T _ => symmDiff U T) (fun T _ => symmDiff U T) hm hm
    (fun T _ => symmDiff_symmDiff_cancel_left U T) (fun T _ => symmDiff_symmDiff_cancel_left U T)
    fun T _ => ?_
  simp only [resolve_resolve]

/-- The element of a double point: the kink with its crossing as a double point stands for the
strand with one chord with neighbouring ends. -/
theorem symbol_kink :
    (symbol K 1 strandGraph.1 kinkDoublePoint).1 =
      ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1) :=
  congrArg (ChordSpace.of K) (show chords kinkDoublePoint.1.1 kinkDoublePoint.1.2 = _ by decide)

/-- A homomorphic expansion sees the framing in degree one: the difference of the terms of
degree one of its values on the positive kink and on the negative kink is the class of the
chord diagram with one chord on the strand. -/
theorem expansion_kink {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    (hZ : IsHomomorphicExpansionU K Z) :
    (Z _ (onStrand (kink [Mark.over 0, Mark.under 0] true) (by decide)
        (by decide)) 1).1 -
      (Z _ (onStrand (kink [Mark.under 0, Mark.over 0] false) (by decide)
        (by decide)) 1).1 =
    ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1) := by
  have c1 : chords kinkDoublePoint.1.1 kinkDoublePoint.1.2 =
      cstrand [Mark.over 0, Mark.under 0] 1 := by decide
  have key := expansion_resolution K hZ 1 strandGraph.1 kinkDoublePoint
  have hr := resolution_kink K
  have e2 : ((Finsupp.single (onStrand (kink [Mark.over 0, Mark.under 0] true)
        (by decide) (by decide)) (1 : K) +
      Finsupp.single (onStrand (kink [Mark.under 0, Mark.over 0] false) (by decide)
        (by decide)) (-1)).sum fun a c => c • (Z strandGraph.1 a 1).1) =
      (Z _ (onStrand (kink [Mark.over 0, Mark.under 0] true) (by decide)
        (by decide)) 1).1 -
      (Z _ (onStrand (kink [Mark.under 0, Mark.over 0] false) (by decide)
        (by decide)) 1).1 := by
    rw [Finsupp.sum_add_index' (h := fun a c => c • (Z strandGraph.1 a 1).1)
      (fun _ => zero_smul K _) (fun _ _ _ => add_smul _ _ _),
      Finsupp.sum_single_index (h := fun a c => c • (Z strandGraph.1 a 1).1)
        (zero_smul K _),
      Finsupp.sum_single_index (h := fun a c => c • (Z strandGraph.1 a 1).1)
        (zero_smul K _), one_smul, neg_one_smul, sub_eq_add_neg]
  rw [← c1]
  exact e2.symm.trans ((congrArg (fun f => f.sum fun a c =>
    c • (Z strandGraph.1 a 1).1) hr).symm.trans key)

end Expansion

end ChordSKTGSanity

end WFoamB
