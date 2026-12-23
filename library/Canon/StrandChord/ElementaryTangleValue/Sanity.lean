/-
Tests for the values of the invariant of Le, Murakami and Ohtsuki on elementary tangle diagrams.
-/
import Canon.StrandChord.ElementaryTangleValue
import Canon.Lemmas.StrandChord.CrossingBraid
import Canon.Lemmas.StrandChord.CrossingLowDegree
import Canon.Lemmas.StrandChord.ElementaryTangle
import Canon.Lemmas.StrandChord.GlueSupport
import Canon.Tangle.ElementaryDiagram
import Canon.Tangle.ElementaryDiagram.Sanity
import Canon.Lemmas.Tangle.ElementaryDiagram

/-!
# Tests for the elements `Z(T)` of the elementary tangle diagrams

* The diagrams: on `n = m + 1` points there are `3 m 2 ^ (m + 1)` of them, for each pair of
  neighbours two crossings with `2 ^ n` orientations and a cup and a cap with `2 ^ (n - 1)`,
  and none on one point.  They are the kinds, the places and the orientations of the tangles in
  a strip that `TangleB.IsElementaryDiagram` singles out: each of them has a standard model
  among these tangles, with the orientation of each of its components, and each such tangle is
  a rescaling of the standard model of one of them.
* The orientation-reversal maps: in every degree they are the operation `S` of
  `StrandChord.signChange`; applied twice, such a map gives the identity; the product of those
  of a set of strands turns all these strands at once, and it is got by applying them one after
  another in any order.
* `Z(T)` for the orientation of Figure 2: the crossings give `x⁺` and `x⁻` above the crossing,
  whose two strands exchange their numbers; every value begins with `1`; the terms of degree one
  are `Ω / 2` and `-Ω / 2` for the crossings and `0` for a cup or a cap; for the first pair of
  points the cup and the cap give `1`.  The cup is `S_{C_{k+1}}(u_{k,n})`, and the cap
  `S_{C_k}(v_{k,n})`, with the two strands joined end to end.  On three points the cup and the
  cap of the last two points have the terms `(E₁ - E₂) / 24` and `(E₂ - E₁) / 24` of degree two,
  for two explicit diagrams on a strand and an arc whose classes differ; so these values are not
  `1` and differ from each other.
* `Z(T)` for any orientation: changing the orientation of one component `C` applies `S_C`; the
  values are the only ones with this property and the values of the diagrams of Figure 2.  A
  crossing with one of its two strands reversed has the term `-Ω / 2` of degree one, and with
  both reversed the term `Ω / 2`; the cup of the last two of three points, reversed, has
  explicit terms of degree two.
* The rule, one reversal after another: it gives the value of the diagram that the reversals
  lead to, so the value of every diagram from the diagram of Figure 2; the order of the
  reversals does not matter, and reversing a component twice gives the value back.
* Crossings on top of each other: the value of a braid diagram is the one that the braid group
  representation of the Knizhnik–Zamolodchikov associator gives to its braid, so it does not
  change under the second and the third Reidemeister moves.
-/

namespace StrandChord

namespace ElementaryTangleValueSanity

open _root_.StrandChord.Diagram LinesAlgebra CompletedChordAlgebra ElementaryTangle

variable {m : ℕ}

/-! ### The diagrams -/

/-- An elementary tangle diagram on `m + 1` points is a positive crossing, a negative crossing,
a cup or a cap, at one of the `m` pairs of neighbours, with a set of reversed components: any
set of the `m + 1` components of a crossing, or of the `m` components of a cup or a cap. -/
def equivSum : ElementaryTangle m ≃
    ((Fin m × Finset (Fin (m + 1))) ⊕ (Fin m × Finset (Fin (m + 1)))) ⊕
      ((Fin m × Finset (Fin m)) ⊕ (Fin m × Finset (Fin m))) where
  toFun
    | pos k rev => Sum.inl (Sum.inl (k, rev))
    | neg k rev => Sum.inl (Sum.inr (k, rev))
    | cup k rev => Sum.inr (Sum.inl (k, rev))
    | cap k rev => Sum.inr (Sum.inr (k, rev))
  invFun
    | Sum.inl (Sum.inl x) => pos x.1 x.2
    | Sum.inl (Sum.inr x) => neg x.1 x.2
    | Sum.inr (Sum.inl x) => cup x.1 x.2
    | Sum.inr (Sum.inr x) => cap x.1 x.2
  left_inv T := by cases T <;> rfl
  right_inv x := by rcases x with (x | x) | (x | x) <;> rfl

/-- There are `3 m 2 ^ (m + 1)` elementary tangle diagrams on `n = m + 1` points: for each of
the `m` pairs of neighbours, two crossings with `2 ^ n` orientations each and a cup and a cap
with `2 ^ (n - 1)` orientations each. -/
theorem card_elementaryTangle (m : ℕ) : Nat.card (ElementaryTangle m) = 3 * m * 2 ^ (m + 1) := by
  rw [Nat.card_congr equivSum, Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_prod,
    Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := Finset (Fin (m + 1))),
    Nat.card_eq_fintype_card (α := Finset (Fin m)), Fintype.card_finset, Fintype.card_finset,
    Fintype.card_fin, Fintype.card_fin]
  ring

/-- On one point there is no pair of neighbours and no elementary tangle diagram. -/
theorem isEmpty_elementaryTangle_zero : IsEmpty (ElementaryTangle 0) :=
  ⟨fun T => by cases T <;> exact Fin.elim0 ‹_›⟩

/-- The four diagrams of Figure 2 of a pair of neighbours are different. -/
theorem pos_ne_neg (k : Fin m) :
    pos k ∅ ≠ neg k ∅ ∧ pos k ∅ ≠ cup k ∅ ∧ pos k ∅ ≠ cap k ∅ ∧ neg k ∅ ≠ cup k ∅ ∧
      neg k ∅ ≠ cap k ∅ ∧ cup k ∅ ≠ cap k ∅ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun h => nomatch h

/-- The diagrams of different pairs of neighbours are different, and so are the diagrams of a
pair with different sets of reversed components: a diagram of Figure 2 and the same diagram
with a component reversed are two elementary tangle diagrams. -/
theorem pos_injective :
    Function.Injective (fun x : Fin m × Finset (Fin (m + 1)) => pos x.1 x.2) ∧
      Function.Injective (fun x : Fin m × Finset (Fin m) => cup x.1 x.2) :=
  ⟨fun _ _ h => Prod.ext (ElementaryTangle.pos.inj h).1 (ElementaryTangle.pos.inj h).2,
    fun _ _ h => Prod.ext (ElementaryTangle.cup.inj h).1 (ElementaryTangle.cup.inj h).2⟩

/-- A crossing among `n = m + 1` strands has `n` components, and a cup or a cap beside `n - 2`
strands has `n - 1`, whatever the orientation. -/
theorem components_eq (k : Fin m) (rev : Finset (Fin (m + 1))) (rev' : Finset (Fin m)) :
    (pos k rev).components = m + 1 ∧ (neg k rev).components = m + 1 ∧
      (cup k rev').components = m ∧ (cap k rev').components = m :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### The diagrams as tangles -/

/-- The word of the orientations of `n` components, from left to right: the letter of a
component is `true` when the component has the orientation of Figure 2 and `false` when it is
reversed. -/
def orientationWord {n : ℕ} (rev : Finset (Fin n)) : List Bool :=
  List.ofFn fun c : Fin n => decide (c ∉ rev)

/-- The tangle `D` is the standard model of the elementary tangle diagram `T`, with the
orientation of each component of `T`, as models are drawn for `TangleB.IsElementaryDiagram`:
on the left the straight strands of the first `k` components, then the crossing, the cup or the
cap, then the straight strands of the components that are left.  A straight strand points down,
the arc of a cup or a cap goes from its left end to its right end, and a strand of a crossing
goes down from its upper end, when the component is not reversed; a crossing strand has the
number of its lower end, and the crossing of two strands that point down is positive for `pos`
and negative for `neg`. -/
def IsPicture {a c : ℕ} (D : TangleB a c) : ElementaryTangle m → Prop
  | pos k rev => TangleB.IsBetweenStrands ((orientationWord rev).take k)
      (TangleB.crossing true (!(orientationWord rev).getD k true)
        (!(orientationWord rev).getD (k + 1) true)) ((orientationWord rev).drop (k + 2)) D
  | neg k rev => TangleB.IsBetweenStrands ((orientationWord rev).take k)
      (TangleB.crossing false (!(orientationWord rev).getD k true)
        (!(orientationWord rev).getD (k + 1) true)) ((orientationWord rev).drop (k + 2)) D
  | cup k rev => TangleB.IsBetweenStrands ((orientationWord rev).take k)
      (TangleB.cup ((orientationWord rev).getD k true)) ((orientationWord rev).drop (k + 1)) D
  | cap k rev => TangleB.IsBetweenStrands ((orientationWord rev).take k)
      (TangleB.cap ((orientationWord rev).getD k true)) ((orientationWord rev).drop (k + 1)) D

/-- The word of orientations has one letter for each component. -/
theorem length_orientationWord {n : ℕ} (rev : Finset (Fin n)) :
    (orientationWord rev).length = n :=
  List.length_ofFn

/-- Every word of orientations of `n` components is the word of one set of reversed
components: the sets of reversed components are all the orientations. -/
theorem existsUnique_orientationWord_eq {n : ℕ} (w : List Bool) (hw : w.length = n) :
    ∃! rev : Finset (Fin n), orientationWord rev = w := by
  refine ⟨Finset.univ.filter fun c : Fin n => w.getD c true = false, ?_, ?_⟩
  · apply List.ext_getElem
    · rw [length_orientationWord, hw]
    · intro i h1 h2
      simp only [orientationWord, List.getElem_ofFn, Finset.mem_filter, Finset.mem_univ, true_and,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
      cases w[i] <;> rfl
  · intro rev hrev
    subst hrev
    ext c
    have hc : (c : ℕ) < (orientationWord rev).length := by
      rw [length_orientationWord]
      exact c.2
    rw [Finset.mem_filter, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
    simp only [Finset.mem_univ, true_and, Option.getD_some, orientationWord, List.getElem_ofFn,
      decide_eq_false_iff_not, not_not]

/-- Every elementary tangle diagram, with its orientation, has a standard model among the
tangles in a strip. -/
theorem exists_isPicture (T : ElementaryTangle m) :
    ∃ (a c : ℕ) (D : TangleB a c), IsPicture D T := by
  cases T with
  | pos k rev =>
    obtain ⟨a, c, D, -, -, hw, hh, ho, -⟩ := TangleB.exists_between_strands
      ((orientationWord rev).take k) ((orientationWord rev).drop (k + 2))
      (TangleB.crossing true (!(orientationWord rev).getD k true)
        (!(orientationWord rev).getD (k + 1) true)) rfl
    exact ⟨a, c, D, hw, hh, ho⟩
  | neg k rev =>
    obtain ⟨a, c, D, -, -, hw, hh, ho, -⟩ := TangleB.exists_between_strands
      ((orientationWord rev).take k) ((orientationWord rev).drop (k + 2))
      (TangleB.crossing false (!(orientationWord rev).getD k true)
        (!(orientationWord rev).getD (k + 1) true)) rfl
    exact ⟨a, c, D, hw, hh, ho⟩
  | cup k rev =>
    obtain ⟨a, c, D, -, -, hw, hh, ho, -⟩ := TangleB.exists_between_strands
      ((orientationWord rev).take k) ((orientationWord rev).drop (k + 1))
      (TangleB.cup ((orientationWord rev).getD k true)) rfl
    exact ⟨a, c, D, hw, hh, ho⟩
  | cap k rev =>
    obtain ⟨a, c, D, -, -, hw, hh, ho, -⟩ := TangleB.exists_between_strands
      ((orientationWord rev).take k) ((orientationWord rev).drop (k + 1))
      (TangleB.cap ((orientationWord rev).getD k true)) rfl
    exact ⟨a, c, D, hw, hh, ho⟩

/-- The words `l`, `[x, y]` and `r` side by side, cut after `l` and after the two letters. -/
theorem take_append_pair (l r : List Bool) (x y : Bool) :
    (l ++ [x, y] ++ r).take l.length = l ∧ (l ++ [x, y] ++ r).getD l.length true = x ∧
      (l ++ [x, y] ++ r).getD (l.length + 1) true = y ∧
      (l ++ [x, y] ++ r).drop (l.length + 2) = r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp

/-- The words `l`, `[x]` and `r` side by side, cut after `l` and after the letter. -/
theorem take_append_singleton (l r : List Bool) (x : Bool) :
    (l ++ [x] ++ r).take l.length = l ∧ (l ++ [x] ++ r).getD l.length true = x ∧
      (l ++ [x] ++ r).drop (l.length + 1) = r := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
  · simp

/-- The standard pictures of the values of `ElementaryTangle` are the standard models of the
elementary tangle diagrams: every tangle that is an elementary tangle diagram in the sense of
`TangleB.IsElementaryDiagram` has, up to a rescaling and moves of the plane that keep the
horizontal lines, the picture of one of them, and every rescaled picture is an elementary tangle
diagram. -/
theorem exists_isPicture_and_isElementaryDiagram {a c : ℕ} (D : TangleB a c) :
    (TangleB.IsElementaryDiagram D → ∃ (m : ℕ) (T : ElementaryTangle m) (M M' : TangleB a c),
        IsPicture M T ∧ M.IsRescaling M' ∧ M'.DiagramEquivalent D) ∧
      ((∃ (m : ℕ) (T : ElementaryTangle m) (M : TangleB a c), M.IsRescaling D ∧ IsPicture M T) →
        TangleB.IsElementaryDiagram D) := by
  constructor
  · rintro ⟨⟨k, n, M, M', ⟨p, h⟩ | h | h, hM, he⟩, -⟩
    · obtain ⟨l, r, u₀, u₁, -, -, hb⟩ := h
      obtain ⟨h1, h2, h3, h4⟩ := take_append_pair l r (!u₀) (!u₁)
      have hj : l.length < l.length + 1 + r.length := by omega
      obtain ⟨rev, hrev, -⟩ := existsUnique_orientationWord_eq
        (n := l.length + 1 + r.length + 1) (l ++ [!u₀, !u₁] ++ r) (by simp; omega)
      cases p
      · refine ⟨_, neg ⟨l.length, hj⟩ rev, M, M', ?_, hM, he⟩
        show TangleB.IsBetweenStrands _ (TangleB.crossing false _ _) _ M
        rw [hrev, h1, h2, h3, h4, Bool.not_not, Bool.not_not]
        exact hb
      · refine ⟨_, pos ⟨l.length, hj⟩ rev, M, M', ?_, hM, he⟩
        show TangleB.IsBetweenStrands _ (TangleB.crossing true _ _) _ M
        rw [hrev, h1, h2, h3, h4, Bool.not_not, Bool.not_not]
        exact hb
    · obtain ⟨l, r, d, -, -, hb⟩ := h
      obtain ⟨h1, h2, h3⟩ := take_append_singleton l r d
      have hj : l.length < l.length + 1 + r.length := by omega
      obtain ⟨rev, hrev, -⟩ := existsUnique_orientationWord_eq
        (n := l.length + 1 + r.length) (l ++ [d] ++ r) (by simp; omega)
      refine ⟨_, cup ⟨l.length, hj⟩ rev, M, M', ?_, hM, he⟩
      show TangleB.IsBetweenStrands _ (TangleB.cup _) _ M
      rw [hrev, h1, h2, h3]
      exact hb
    · obtain ⟨l, r, d, -, -, hb⟩ := h
      obtain ⟨h1, h2, h3⟩ := take_append_singleton l r d
      have hj : l.length < l.length + 1 + r.length := by omega
      obtain ⟨rev, hrev, -⟩ := existsUnique_orientationWord_eq
        (n := l.length + 1 + r.length) (l ++ [d] ++ r) (by simp; omega)
      refine ⟨_, cap ⟨l.length, hj⟩ rev, M, M', ?_, hM, he⟩
      show TangleB.IsBetweenStrands _ (TangleB.cap _) _ M
      rw [hrev, h1, h2, h3]
      exact hb
  · rintro ⟨m, T, M, hM, h⟩
    cases T with
    | pos k rev =>
      have hk : (k : ℕ) < m := k.2
      exact TangleB.ElementaryDiagramSanity.isElementaryDiagram_of_model_rescaling
        (k := k + 1) (n := m + 1) hM (Or.inl ⟨true, _, _, _, _, by
        rw [List.length_take, length_orientationWord]; omega, by
        rw [List.length_take, List.length_drop, length_orientationWord]; omega, h⟩)
    | neg k rev =>
      have hk : (k : ℕ) < m := k.2
      exact TangleB.ElementaryDiagramSanity.isElementaryDiagram_of_model_rescaling
        (k := k + 1) (n := m + 1) hM (Or.inl ⟨false, _, _, _, _, by
        rw [List.length_take, length_orientationWord]; omega, by
        rw [List.length_take, List.length_drop, length_orientationWord]; omega, h⟩)
    | cup k rev =>
      have hk : (k : ℕ) < m := k.2
      exact TangleB.ElementaryDiagramSanity.isElementaryDiagram_of_model_rescaling
        (k := k + 1) (n := m + 1) hM (Or.inr (Or.inl ⟨_, _, _, by
        rw [List.length_take, length_orientationWord]; omega, by
        rw [List.length_take, List.length_drop, length_orientationWord]; omega, h⟩))
    | cap k rev =>
      have hk : (k : ℕ) < m := k.2
      exact TangleB.ElementaryDiagramSanity.isElementaryDiagram_of_model_rescaling
        (k := k + 1) (n := m + 1) hM (Or.inr (Or.inr ⟨_, _, _, by
        rw [List.length_take, length_orientationWord]; omega, by
        rw [List.length_take, List.length_drop, length_orientationWord]; omega, h⟩))

/-! ### The pieces of the arc -/

/-- The two strands of the pair become the two pieces of the arc, the component `k`: the strand
`k + 1` is the first piece and the strand `k` the second. -/
theorem arcPiece_pair (k : Fin m) :
    arcPiece k k.succ = (k, 0) ∧ arcPiece k k.castSucc = (k, 1) := by
  refine ⟨?_, ?_⟩
  · rw [arcPiece, Fin.predAbove_succ_self, if_neg (Fin.castSucc_lt_succ).ne']
  · rw [arcPiece, Fin.predAbove_castSucc_self, if_pos rfl]

/-- A strand on the left of the pair is the component of the same number, and a strand on the
right of the pair is the component of the number less by one; each is the only piece of its
component. -/
theorem arcPiece_of_lt (k : Fin m) (s : Fin (m + 1)) :
    (s < k.castSucc → ((arcPiece k s).1 : ℕ) = s ∧ (arcPiece k s).2 = 0) ∧
      (k.succ < s → ((arcPiece k s).1 : ℕ) = s - 1 ∧ (arcPiece k s).2 = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [arcPiece, if_neg h.ne, Fin.predAbove_of_le_castSucc k s h.le]
    exact ⟨rfl, rfl⟩
  · have h' : k.castSucc < s := Fin.castSucc_lt_succ.trans h
    rw [arcPiece, if_neg h'.ne', Fin.predAbove_of_castSucc_lt k s h']
    exact ⟨rfl, rfl⟩

/-- Different strands are different pieces. -/
theorem arcPiece_injective (k : Fin m) : Function.Injective (arcPiece k) := by
  intro s s' h
  have h1 : k.predAbove s = k.predAbove s' := congrArg Prod.fst h
  have h2 : (if s = k.castSucc then 1 else 0) = if s' = k.castSucc then 1 else 0 :=
    congrArg Prod.snd h
  by_cases hs : s = k.castSucc
  · by_cases hs' : s' = k.castSucc
    · rw [hs, hs']
    · rw [if_pos hs, if_neg hs'] at h2
      exact absurd h2 one_ne_zero
  · by_cases hs' : s' = k.castSucc
    · rw [if_neg hs, if_pos hs'] at h2
      exact absurd h2 zero_ne_one
    · rcases lt_or_gt_of_ne hs with hlt | hgt <;> rcases lt_or_gt_of_ne hs' with hlt' | hgt'
      · rw [Fin.predAbove_of_le_castSucc k s hlt.le, Fin.predAbove_of_le_castSucc k s' hlt'.le]
          at h1
        exact Fin.castPred_inj.mp h1
      · rw [Fin.predAbove_of_le_castSucc k s hlt.le, Fin.predAbove_of_castSucc_lt k s' hgt']
          at h1
        have e := congrArg Fin.val h1
        simp only [Fin.coe_castPred, Fin.val_pred] at e
        have a1 : (s : ℕ) < k := hlt
        have a2 : (k : ℕ) < s' := hgt'
        omega
      · rw [Fin.predAbove_of_castSucc_lt k s hgt, Fin.predAbove_of_le_castSucc k s' hlt'.le]
          at h1
        have e := congrArg Fin.val h1
        simp only [Fin.coe_castPred, Fin.val_pred] at e
        have a1 : (s' : ℕ) < k := hlt'
        have a2 : (k : ℕ) < s := hgt
        omega
      · rw [Fin.predAbove_of_castSucc_lt k s hgt, Fin.predAbove_of_castSucc_lt k s' hgt'] at h1
        exact Fin.pred_inj.mp h1

/-! ### The orientation-reversal maps -/

/-- Every strand is the only piece of itself: different strands are different pieces. -/
theorem injective_self (n : ℕ) : Function.Injective (fun c : Fin n => (c, 0)) :=
  fun _ _ h => (Prod.mk.inj h).1

/-- In every degree the orientation-reversal map of a strand is the operation `S` of
`StrandChord.signChange`. -/
theorem component_reverseStrand (n : ℕ) (c : Fin n) (d : ℕ)
    (x : CompletedChordAlgebra ℂ (Fin n)) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin n)) d (reverseStrand n c x) =
      signChange ℂ n c (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin n)) d x) :=
  GradedCompletion.component_mapL _ _ d x

/-- Reversing a strand twice changes nothing: `S_C(S_C(x)) = x`. -/
theorem reverseStrand_reverseStrand (n : ℕ) (c : Fin n) (x : CompletedChordAlgebra ℂ (Fin n)) :
    reverseStrand n c (reverseStrand n c x) = x := by
  rw [reverseStrand_eq_glue]
  exact (CompletedChordAlgebra.glue_glue ℂ (injective_self _) (injective_self _) _ _
    (q := fun s => (s, 0)) (injective_self _) (t := fun _ => false) (fun _ => rfl)
    (fun _ _ _ h => absurd h (lt_irrefl _)) (fun _ => (Bool.xor_self _).symm) x).trans
    (CompletedChordAlgebra.glue_self ℂ (fun _ => 0) x)

/-- The product of the orientation-reversal maps of the strands of a set turns all of them
upside down at once: each diagram gets the end points on these strands in the opposite order
and the sign `-1` to the number of these end points. -/
theorem reverseStrands_eq_glue {n : ℕ} (rev : Finset (Fin n))
    (x : CompletedChordAlgebra ℂ (Fin n)) :
    reverseStrands rev x = glue ℂ (fun c => (c, 0)) (fun c => decide (c ∈ rev)) x := by
  unfold reverseStrands
  induction rev using Finset.induction_on with
  | empty =>
    simp only [Finset.noncommProd_empty, Finset.notMem_empty, decide_false]
    exact (CompletedChordAlgebra.glue_self ℂ (fun _ => 0) x).symm
  | insert c s hc ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hc, Module.End.mul_apply, ih,
      reverseStrand_eq_glue]
    refine CompletedChordAlgebra.glue_glue ℂ (injective_self _) (injective_self _) _ _
      (injective_self _) (fun _ => rfl) (fun _ _ _ h => absurd h (lt_irrefl _)) (fun a => ?_) x
    by_cases ha : a = c
    · subst ha
      simp [hc]
    · simp [ha]

/-- The product over no strand is the identity. -/
theorem reverseStrands_empty {n : ℕ} (x : CompletedChordAlgebra ℂ (Fin n)) :
    reverseStrands ∅ x = x :=
  congrArg (fun f : Module.End ℂ (CompletedChordAlgebra ℂ (Fin n)) => f x)
    (Finset.noncommProd_empty _ _)

/-- Changing whether the strand `c` is in the set, whichever it was, composes the product with
the orientation-reversal map of `c`. -/
theorem reverseStrands_symmDiff_singleton {n : ℕ} (rev : Finset (Fin n)) (c : Fin n)
    (x : CompletedChordAlgebra ℂ (Fin n)) :
    reverseStrands (symmDiff rev {c}) x = reverseStrand n c (reverseStrands rev x) := by
  rw [reverseStrands_eq_glue, reverseStrands_eq_glue, reverseStrand_eq_glue]
  refine (CompletedChordAlgebra.glue_glue ℂ (injective_self _) (injective_self _) _ _
    (injective_self _) (fun _ => rfl) (fun _ _ _ h => absurd h (lt_irrefl _)) (fun a => ?_)
    _).symm
  by_cases ha : a = c
  · by_cases h : c ∈ rev <;> simp [Finset.mem_symmDiff, h, ha]
  · by_cases h : a ∈ rev <;> simp [Finset.mem_symmDiff, h, ha]

/-- One more strand in the set: the product is composed with its orientation-reversal map. -/
theorem reverseStrands_insert {n : ℕ} {rev : Finset (Fin n)} {c : Fin n} (hc : c ∉ rev)
    (x : CompletedChordAlgebra ℂ (Fin n)) :
    reverseStrands (insert c rev) x = reverseStrand n c (reverseStrands rev x) := by
  have h : insert c rev = symmDiff rev {c} := by
    ext a
    by_cases ha : a = c
    · simp [Finset.mem_symmDiff, ha, hc]
    · simp [Finset.mem_symmDiff, ha]
  rw [h]
  exact reverseStrands_symmDiff_singleton rev c x

/-- The set of the reversed components after the components of a list have changed their
orientation, one after another. -/
def flipped {n : ℕ} (rev : Finset (Fin n)) (l : List (Fin n)) : Finset (Fin n) :=
  l.foldl (fun s c => symmDiff s {c}) rev

/-- Reversing different components one after another, starting from a set that contains none of
them, reverses them all. -/
theorem flipped_of_nodup {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) (s : Finset (Fin n))
    (hs : ∀ c ∈ l, c ∉ s) : flipped s l = s ∪ l.toFinset := by
  unfold flipped
  induction l generalizing s with
  | nil => simp
  | cons c l ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldl_cons, ih hl.2]
    · ext a
      have hc : c ∉ s := hs c List.mem_cons_self
      by_cases ha : a = c
      · subst ha
        simp [Finset.mem_symmDiff, hc]
      · simp [Finset.mem_symmDiff, ha]
    · intro a ha
      have h1 : a ∉ s := hs a (List.mem_cons_of_mem _ ha)
      have h2 : a ≠ c := fun h => hl.1 (h ▸ ha)
      simp [Finset.mem_symmDiff, h1, h2]

/-- The orientation-reversal maps of the strands of a list, applied one after another after
the product over a set, give the product over the set that the list leads to. -/
theorem foldl_reverseStrand {n : ℕ} (l : List (Fin n)) (rev : Finset (Fin n))
    (x : CompletedChordAlgebra ℂ (Fin n)) :
    l.foldl (fun z c => reverseStrand n c z) (reverseStrands rev x) =
      reverseStrands (flipped rev l) x := by
  induction l generalizing rev with
  | nil => rfl
  | cons c l ih =>
    rw [List.foldl_cons, ← reverseStrands_symmDiff_singleton]
    exact ih (symmDiff rev {c})

/-! ### `Z(T)` for the orientation of Figure 2 -/

/-- Parts 1 and 2: the crossings give the elements `x⁺_{k,n}` and `x⁻_{k,n}` above the crossing,
whose strands `k` and `k + 1` are the components `k + 1` and `k`. -/
theorem value_pos (k : Fin m) :
    value (pos k ∅) = permute ℂ (Equiv.swap k.castSucc k.succ) (xPlus k) ∧
      value (neg k ∅) = permute ℂ (Equiv.swap k.castSucc k.succ) (xMinus k) :=
  ⟨reverseStrands_empty _, reverseStrands_empty _⟩

/-- Part 3, in one step: the cup gives `u_{k,n}` with its strand `k + 1`, turned upside down,
followed by its strand `k`, each diagram with the sign `-1` to the number of its end points on
the strand `k + 1`. -/
theorem value_cup (k : Fin m) :
    value (cup k ∅) = glue ℂ (arcPiece k) (fun s => decide (s = k.succ)) (uElement k) := by
  refine (reverseStrands_empty _).trans ?_
  rw [reverseStrand_eq_glue]
  exact CompletedChordAlgebra.glue_glue ℂ (injective_self _) (arcPiece_injective k) _ _
    (arcPiece_injective k) (fun _ => rfl) (fun _ _ _ h => Or.inl h)
    (fun _ => (Bool.xor_false _).symm) _

/-- Part 4, in one step: the cap gives `v_{k,n}` with its strand `k + 1` followed by its strand
`k`, turned upside down, each diagram with the sign `-1` to the number of its end points on the
strand `k`. -/
theorem value_cap (k : Fin m) :
    value (cap k ∅) = glue ℂ (arcPiece k) (fun s => decide (s = k.castSucc)) (vElement k) := by
  refine (reverseStrands_empty _).trans ?_
  rw [reverseStrand_eq_glue]
  exact CompletedChordAlgebra.glue_glue ℂ (injective_self _) (arcPiece_injective k) _ _
    (arcPiece_injective k) (fun _ => rfl) (fun _ _ _ h => Or.inl h)
    (fun _ => (Bool.xor_false _).symm) _

/-- Parts 3 and 4 in every degree: the cup gives `S_{C_{k+1}}(u_{k,n})` and the cap
`S_{C_k}(v_{k,n})`, for the operation `S` of `StrandChord.signChange`, with the strands joined
into the components and none of them turned any more. -/
theorem component_value_cup (k : Fin m) (d : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) d (value (cup k ∅)) =
        ChordAlgebra.glue ℂ (arcPiece k) (fun _ => false)
          (signChange ℂ (m + 1) k.succ
            (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) d
              (uElement k))) ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) d (value (cap k ∅)) =
        ChordAlgebra.glue ℂ (arcPiece k) (fun _ => false)
          (signChange ℂ (m + 1) k.castSucc
            (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) d
              (vElement k))) := by
  constructor
  · rw [show value (cup k ∅) = _ from reverseStrands_empty _]
    exact (component_glue ℂ _ _ d _).trans (congrArg _ (component_reverseStrand _ _ d _))
  · rw [show value (cap k ∅) = _ from reverseStrands_empty _]
    exact (component_glue ℂ _ _ d _).trans (congrArg _ (component_reverseStrand _ _ d _))

/-- Part 5: the value of a diagram is the product of the orientation-reversal maps of its
reversed components, applied to the value of the diagram of Figure 2. -/
theorem value_eq_reverseStrands (k : Fin m) :
    (∀ rev, value (pos k rev) = reverseStrands rev (value (pos k ∅))) ∧
      (∀ rev, value (neg k rev) = reverseStrands rev (value (neg k ∅))) ∧
      (∀ rev, value (cup k rev) = reverseStrands rev (value (cup k ∅))) ∧
      (∀ rev, value (cap k rev) = reverseStrands rev (value (cap k ∅))) :=
  ⟨fun rev => congrArg (reverseStrands rev) (reverseStrands_empty _).symm,
    fun rev => congrArg (reverseStrands rev) (reverseStrands_empty _).symm,
    fun rev => congrArg (reverseStrands rev) (reverseStrands_empty _).symm,
    fun rev => congrArg (reverseStrands rev) (reverseStrands_empty _).symm⟩

/-- Every value begins with `1`, the diagram without chords, whatever the orientation. -/
theorem component_zero_value (T : ElementaryTangle m) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin T.components)) 0 (value T) = 1 := by
  have key : ∀ {n : ℕ} (rev : Finset (Fin n)) (x : CompletedChordAlgebra ℂ (Fin n)),
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin n)) 0 x = 1 →
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin n)) 0
        (reverseStrands rev x) = 1 := by
    intro n rev x hx
    rw [reverseStrands_eq_glue, component_glue, hx]
    exact ChordAlgebra.glue_one (injective_self _) _
  cases T with
  | pos k rev => exact key rev _ (ComplementaryLemmas.Crossing.component_zero_permute k).1
  | neg k rev => exact key rev _ (ComplementaryLemmas.Crossing.component_zero_permute k).2
  | cup k rev =>
    rw [(value_eq_reverseStrands k).2.2.1 rev]
    refine key rev _ ?_
    rw [value_cup, component_glue, component_zero_uElement]
    exact ChordAlgebra.glue_one (arcPiece_injective k) _
  | cap k rev =>
    rw [(value_eq_reverseStrands k).2.2.2 rev]
    refine key rev _ ?_
    rw [value_cap, component_glue, component_zero_vElement]
    exact ChordAlgebra.glue_one (arcPiece_injective k) _

/-- The terms of degree one of the crossings: `Ω_{k,k+1} / 2` for the positive crossing and
`-Ω_{k,k+1} / 2` for the negative one, for the chord between the two strands that cross. -/
theorem component_one_value_pos (k : Fin m) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 1 (value (pos k ∅)) =
        (2⁻¹ : ℂ) • omega ℂ k.castSucc k.succ ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 1 (value (neg k ∅)) =
        -((2⁻¹ : ℂ) • omega ℂ k.castSucc k.succ) := by
  rw [(value_pos k).1, (value_pos k).2]
  exact ComplementaryLemmas.Crossing.component_one_permute k

/-- The values of the two crossings of a pair of strands are different. -/
theorem value_pos_ne_value_neg (k : Fin m) :
    @Ne (CompletedChordAlgebra ℂ (Fin (m + 1))) (value (pos k ∅)) (value (neg k ∅)) := by
  intro h
  have h1 := (component_one_value_pos k).1
  rw [h, (component_one_value_pos k).2] at h1
  have h2 : (2⁻¹ : ℂ) • omega ℂ k.castSucc k.succ = 0 := by
    have := congrArg (fun y => (2⁻¹ : ℂ) • y) (eq_neg_iff_add_eq_zero.mp h1.symm)
    simpa [← two_smul ℂ, smul_smul] using this
  rcases smul_eq_zero.mp h2 with h3 | h3
  · norm_num at h3
  · exact ChordAlgebra.of_ne_zero ℂ (ι := Fin (m + 1)) (chord k.castSucc k.succ) h3

/-- A cup and a cap have no term of degree one. -/
theorem component_one_value_cup (k : Fin m) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) 1 (value (cup k ∅)) = 0 ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) 1 (value (cap k ∅)) = 0 := by
  constructor
  · rw [value_cup, component_glue, component_one_uElement, map_zero]
  · rw [value_cap, component_glue, component_one_vElement, map_zero]

/-- For the first pair of points the cup and the cap give `1`: there `u = v = 1`. -/
theorem value_cup_zero :
    value (cup (0 : Fin (m + 1)) ∅) = 1 ∧ value (cap (0 : Fin (m + 1)) ∅) = 1 := by
  constructor
  · rw [value_cup, uElement_zero]
    exact CompletedChordAlgebra.glue_one (arcPiece_injective 0) _
  · rw [value_cap, vElement_zero]
    exact CompletedChordAlgebra.glue_one (arcPiece_injective 0) _

/-! ### Degree two on three points -/

/-- On three points the term of degree two of the cup of the last two points is
`(E₁ - E₂) / 24`: the term `-[Ω₁₂, Ω₂₃] / 24` of `u` with its strand `2` turned and followed by
its strand `1`. -/
theorem component_two_value_cup :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 2)) 2
        (value (cup (1 : Fin 2) ∅)) =
      (24⁻¹ : ℂ) • (ChordAlgebra.of ℂ (Fin 2) arcFirst - ChordAlgebra.of ℂ (Fin 2) arcAcross) := by
  rw [value_cup, component_glue, component_two_uElement_one, map_smul,
    ChordAlgebra.glue_of_mul_sub ℂ (arcPiece_injective 1),
    show Diagram.glue (arcPiece (1 : Fin 2)) (fun s => decide (s = (1 : Fin 2).succ))
      (chord (1 : Fin 3) 2 * chord 0 1) = arcAcross by decide,
    show Diagram.glue (arcPiece (1 : Fin 2)) (fun s => decide (s = (1 : Fin 2).succ))
      (chord (0 : Fin 3) 1 * chord 1 2) = arcFirst by decide,
    show Diagram.glueSign (fun s => decide (s = (1 : Fin 2).succ))
      (chord (1 : Fin 3) 2 * chord 0 1) = -1 by decide,
    show Diagram.glueSign (fun s => decide (s = (1 : Fin 2).succ))
      (chord (0 : Fin 3) 1 * chord 1 2) = -1 by decide]
  congr 1
  simp only [neg_smul, one_smul]
  abel

/-- On three points the term of degree two of the cap of the last two points is
`(E₂ - E₁) / 24`: the term `[Ω₁₂, Ω₂₃] / 24` of `v` with its strand `2` followed by its strand
`1`, turned. -/
theorem component_two_value_cap :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 2)) 2
        (value (cap (1 : Fin 2) ∅)) =
      (24⁻¹ : ℂ) • (ChordAlgebra.of ℂ (Fin 2) arcAcross - ChordAlgebra.of ℂ (Fin 2) arcFirst) := by
  rw [value_cap, component_glue, component_two_vElement_one, map_smul,
    ChordAlgebra.glue_of_mul_sub ℂ (arcPiece_injective 1),
    show Diagram.glue (arcPiece (1 : Fin 2)) (fun s => decide (s = (1 : Fin 2).castSucc))
      (chord (0 : Fin 3) 1 * chord 1 2) = arcAcross by decide,
    show Diagram.glue (arcPiece (1 : Fin 2)) (fun s => decide (s = (1 : Fin 2).castSucc))
      (chord (1 : Fin 3) 2 * chord 0 1) = arcFirst by decide,
    show Diagram.glueSign (fun s => decide (s = (1 : Fin 2).castSucc))
      (chord (0 : Fin 3) 1 * chord 1 2) = 1 by decide,
    show Diagram.glueSign (fun s => decide (s = (1 : Fin 2).castSucc))
      (chord (1 : Fin 3) 2 * chord 0 1) = 1 by decide]
  simp only [one_smul]

/-- The cup and the cap of the last two of three points do not give `1`, and their values are
different. -/
theorem value_cup_ne_one :
    @Ne (CompletedChordAlgebra ℂ (Fin 2)) (value (cup (1 : Fin 2) ∅)) 1 ∧
      @Ne (CompletedChordAlgebra ℂ (Fin 2)) (value (cap (1 : Fin 2) ∅)) 1 ∧
      @Ne (CompletedChordAlgebra ℂ (Fin 2)) (value (cup (1 : Fin 2) ∅))
        (value (cap (1 : Fin 2) ∅)) := by
  have key : ∀ c : ℂ, c ≠ 0 →
      c • (ChordAlgebra.of ℂ (Fin 2) arcFirst - ChordAlgebra.of ℂ (Fin 2) arcAcross) ≠ 0 :=
    fun c hc h => ChordAlgebra.of_arcFirst_ne_of_arcAcross
      (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hc))
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h2 := component_two_value_cup
    rw [h, GradedCompletion.component_one, if_neg (by norm_num)] at h2
    exact key _ (by norm_num) h2.symm
  · have h2 := component_two_value_cap
    rw [h, GradedCompletion.component_one, if_neg (by norm_num), ← neg_sub, smul_neg,
      zero_eq_neg] at h2
    exact key _ (by norm_num) h2
  · have h2 := component_two_value_cup
    rw [h, component_two_value_cap, ← neg_sub, smul_neg, neg_eq_iff_add_eq_zero,
      ← two_smul ℂ, smul_smul] at h2
    exact key _ (by norm_num) h2

/-! ### `Z(T)` for any orientation -/

/-- The rule `Z(T) = S_C(Z(T'))`: when the orientation of one component `C` of a diagram `T'` is
changed, whichever it was, the value changes by the orientation-reversal map of `C`. -/
theorem value_symmDiff_singleton (k : Fin m) :
    (∀ (rev : Finset (Fin (m + 1))) (c : Fin (m + 1)),
        value (pos k (symmDiff rev {c})) = reverseStrand (m + 1) c (value (pos k rev))) ∧
      (∀ (rev : Finset (Fin (m + 1))) (c : Fin (m + 1)),
        value (neg k (symmDiff rev {c})) = reverseStrand (m + 1) c (value (neg k rev))) ∧
      (∀ (rev : Finset (Fin m)) (c : Fin m),
        value (cup k (symmDiff rev {c})) = reverseStrand m c (value (cup k rev))) ∧
      (∀ (rev : Finset (Fin m)) (c : Fin m),
        value (cap k (symmDiff rev {c})) = reverseStrand m c (value (cap k rev))) :=
  ⟨fun rev c => reverseStrands_symmDiff_singleton rev c _,
    fun rev c => reverseStrands_symmDiff_singleton rev c _,
    fun rev c => reverseStrands_symmDiff_singleton rev c _,
    fun rev c => reverseStrands_symmDiff_singleton rev c _⟩

/-- The rule in every degree, for a crossing and the operation `S` of
`StrandChord.signChange`: reversing one more strand `C` applies `S_C` to every term. -/
theorem component_value_pos_insert (k : Fin m) {rev : Finset (Fin (m + 1))} {c : Fin (m + 1)}
    (hc : c ∉ rev) (d : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) d
        (value (pos k (insert c rev))) =
      signChange ℂ (m + 1) c
        (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) d
          (value (pos k rev))) :=
  (congrArg _ (reverseStrands_insert hc _)).trans (component_reverseStrand _ _ d _)

/-- The values are determined by the values of the diagrams of Figure 2 and the rule: an
assignment of elements to the elementary tangle diagrams that agrees with `Z` on the diagrams
of Figure 2 and changes by `S_C` whenever one more component `C` is reversed is `Z`. -/
theorem eq_value_of_rule
    (Z : (T : ElementaryTangle m) → CompletedChordAlgebra ℂ (Fin T.components))
    (h0 : ∀ k : Fin m, Z (pos k ∅) = value (pos k ∅) ∧ Z (neg k ∅) = value (neg k ∅) ∧
      Z (cup k ∅) = value (cup k ∅) ∧ Z (cap k ∅) = value (cap k ∅))
    (h1 : ∀ k : Fin m,
      (∀ (rev : Finset (Fin (m + 1))) (c : Fin (m + 1)), c ∉ rev →
        Z (pos k (insert c rev)) = reverseStrand (m + 1) c (Z (pos k rev))) ∧
      (∀ (rev : Finset (Fin (m + 1))) (c : Fin (m + 1)), c ∉ rev →
        Z (neg k (insert c rev)) = reverseStrand (m + 1) c (Z (neg k rev))) ∧
      (∀ (rev : Finset (Fin m)) (c : Fin m), c ∉ rev →
        Z (cup k (insert c rev)) = reverseStrand m c (Z (cup k rev))) ∧
      (∀ (rev : Finset (Fin m)) (c : Fin m), c ∉ rev →
        Z (cap k (insert c rev)) = reverseStrand m c (Z (cap k rev))))
    (T : ElementaryTangle m) : Z T = value T := by
  cases T with
  | pos k rev =>
    induction rev using Finset.induction_on with
    | empty => exact (h0 k).1
    | insert c s hc ih =>
      rw [(h1 k).1 s c hc, ih]
      exact (reverseStrands_insert hc _).symm
  | neg k rev =>
    induction rev using Finset.induction_on with
    | empty => exact (h0 k).2.1
    | insert c s hc ih =>
      rw [(h1 k).2.1 s c hc, ih]
      exact (reverseStrands_insert hc _).symm
  | cup k rev =>
    induction rev using Finset.induction_on with
    | empty => exact (h0 k).2.2.1
    | insert c s hc ih =>
      rw [(h1 k).2.2.1 s c hc, ih]
      exact (reverseStrands_insert hc _).symm
  | cap k rev =>
    induction rev using Finset.induction_on with
    | empty => exact (h0 k).2.2.2
    | insert c s hc ih =>
      rw [(h1 k).2.2.2 s c hc, ih]
      exact (reverseStrands_insert hc _).symm

/-! ### Reversed crossings and a reversed cup -/

/-- The positive crossing of two strands with one strand reversed, either of the two, has the
term `-Ω / 2` of degree one, and with both strands reversed the term `Ω / 2` again: each
reversed strand carries one end point of the chord. -/
theorem component_one_value_pos_reversed :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 2)) 1
          (value (pos (0 : Fin 1) {0})) = -((2⁻¹ : ℂ) • omega ℂ (0 : Fin 2) 1) ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 2)) 1
          (value (pos (0 : Fin 1) {1})) = -((2⁻¹ : ℂ) • omega ℂ (0 : Fin 2) 1) ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 2)) 1
          (value (pos (0 : Fin 1) {0, 1})) = (2⁻¹ : ℂ) • omega ℂ (0 : Fin 2) 1 := by
  have key : ∀ rev : Finset (Fin 2),
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 2)) 1
          (value (pos (0 : Fin 1) rev)) =
        (2⁻¹ : ℂ) • (Diagram.glueSign (fun c => decide (c ∈ rev)) (chord (0 : Fin 2) 1) •
          ChordAlgebra.of ℂ (Fin 2)
            (Diagram.glue (fun c => (c, 0)) (fun c => decide (c ∈ rev)) (chord (0 : Fin 2) 1))) :=
    fun rev => by
      show GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 2)) 1
        (reverseStrands rev (permute ℂ (Equiv.swap (0 : Fin 1).castSucc (0 : Fin 1).succ)
          (xPlus (0 : Fin 1)))) = _
      rw [reverseStrands_eq_glue, component_glue,
        (ComplementaryLemmas.Crossing.component_one_permute (0 : Fin 1)).1, map_smul,
        ChordAlgebra.glue_of ℂ (injective_self 2)]
      rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [key, show Diagram.glueSign (fun c => decide (c ∈ ({0} : Finset (Fin 2))))
        (chord (0 : Fin 2) 1) = -1 by decide,
      show Diagram.glue (fun c => (c, 0)) (fun c => decide (c ∈ ({0} : Finset (Fin 2))))
        (chord (0 : Fin 2) 1) = chord 0 1 by decide, omega]
    simp
  · rw [key, show Diagram.glueSign (fun c => decide (c ∈ ({1} : Finset (Fin 2))))
        (chord (0 : Fin 2) 1) = -1 by decide,
      show Diagram.glue (fun c => (c, 0)) (fun c => decide (c ∈ ({1} : Finset (Fin 2))))
        (chord (0 : Fin 2) 1) = chord 0 1 by decide, omega]
    simp
  · rw [key, show Diagram.glueSign (fun c => decide (c ∈ ({0, 1} : Finset (Fin 2))))
        (chord (0 : Fin 2) 1) = 1 by decide,
      show Diagram.glue (fun c => (c, 0)) (fun c => decide (c ∈ ({0, 1} : Finset (Fin 2))))
        (chord (0 : Fin 2) 1) = chord 0 1 by decide, omega]
    simp

/-- Reversing one strand of the positive crossing of two strands changes the value. -/
theorem value_pos_reversed_ne :
    @Ne (CompletedChordAlgebra ℂ (Fin 2)) (value (pos (0 : Fin 1) {0}))
      (value (pos (0 : Fin 1) ∅)) := by
  intro h
  have h1 := component_one_value_pos_reversed.1
  rw [h, (component_one_value_pos (0 : Fin 1)).1] at h1
  have h2 : (2⁻¹ : ℂ) • omega ℂ (0 : Fin 2) 1 = 0 := by
    have := congrArg (fun y => (2⁻¹ : ℂ) • y) (eq_neg_iff_add_eq_zero.mp h1)
    simpa [← two_smul ℂ, smul_smul] using this
  rcases smul_eq_zero.mp h2 with h3 | h3
  · norm_num at h3
  · exact ChordAlgebra.of_ne_zero ℂ (ι := Fin 2) (chord 0 1) h3

/-- On three points, the cup of the last two points with its arc reversed has the term
`(E₂ - E₁') / 24` of degree two, where `E₁'` is `E₁` with the arc reversed; each of the two
diagrams has three end points on the arc.  With the strand reversed instead, on which each
diagram has one end point, the term is `-(E₁ - E₂) / 24`. -/
theorem component_two_value_cup_reversed :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 2)) 2
          (value (cup (1 : Fin 2) {1})) =
        (24⁻¹ : ℂ) • (ChordAlgebra.of ℂ (Fin 2) arcAcross - ChordAlgebra.of ℂ (Fin 2) arcLast) ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 2)) 2
          (value (cup (1 : Fin 2) {0})) =
        -((24⁻¹ : ℂ) • (ChordAlgebra.of ℂ (Fin 2) arcFirst -
          ChordAlgebra.of ℂ (Fin 2) arcAcross)) := by
  have key : ∀ rev : Finset (Fin 2),
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 2)) 2
          (value (cup (1 : Fin 2) rev)) =
        (24⁻¹ : ℂ) • (Diagram.glueSign (fun c => decide (c ∈ rev)) arcFirst •
            ChordAlgebra.of ℂ (Fin 2)
              (Diagram.glue (fun c => (c, 0)) (fun c => decide (c ∈ rev)) arcFirst) -
          Diagram.glueSign (fun c => decide (c ∈ rev)) arcAcross •
            ChordAlgebra.of ℂ (Fin 2)
              (Diagram.glue (fun c => (c, 0)) (fun c => decide (c ∈ rev)) arcAcross)) :=
    fun rev => by
      have hz : ∀ z : CompletedChordAlgebra ℂ (Fin 2),
          GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 2)) 2 z =
            (24⁻¹ : ℂ) • (ChordAlgebra.of ℂ (Fin 2) arcFirst -
              ChordAlgebra.of ℂ (Fin 2) arcAcross) →
          GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 2)) 2
              (reverseStrands rev z) =
            (24⁻¹ : ℂ) • (Diagram.glueSign (fun c => decide (c ∈ rev)) arcFirst •
                ChordAlgebra.of ℂ (Fin 2)
                  (Diagram.glue (fun c => (c, 0)) (fun c => decide (c ∈ rev)) arcFirst) -
              Diagram.glueSign (fun c => decide (c ∈ rev)) arcAcross •
                ChordAlgebra.of ℂ (Fin 2)
                  (Diagram.glue (fun c => (c, 0)) (fun c => decide (c ∈ rev)) arcAcross)) :=
        fun z hz => by
          rw [reverseStrands_eq_glue, component_glue, hz, map_smul, map_sub,
            ChordAlgebra.glue_of ℂ (injective_self 2), ChordAlgebra.glue_of ℂ (injective_self 2)]
      rw [(value_eq_reverseStrands (1 : Fin 2)).2.2.1 rev]
      exact hz _ component_two_value_cup
  constructor
  · rw [key, show Diagram.glueSign (fun c => decide (c ∈ ({1} : Finset (Fin 2)))) arcFirst = -1
        by decide,
      show Diagram.glueSign (fun c => decide (c ∈ ({1} : Finset (Fin 2)))) arcAcross = -1
        by decide,
      show Diagram.glue (fun c => (c, 0)) (fun c => decide (c ∈ ({1} : Finset (Fin 2))))
        arcFirst = arcLast by decide,
      show Diagram.glue (fun c => (c, 0)) (fun c => decide (c ∈ ({1} : Finset (Fin 2))))
        arcAcross = arcAcross by decide]
    congr 1
    simp only [neg_smul, one_smul]
    abel
  · rw [key, show Diagram.glueSign (fun c => decide (c ∈ ({0} : Finset (Fin 2)))) arcFirst = -1
        by decide,
      show Diagram.glueSign (fun c => decide (c ∈ ({0} : Finset (Fin 2)))) arcAcross = -1
        by decide,
      show Diagram.glue (fun c => (c, 0)) (fun c => decide (c ∈ ({0} : Finset (Fin 2))))
        arcFirst = arcFirst by decide,
      show Diagram.glue (fun c => (c, 0)) (fun c => decide (c ∈ ({0} : Finset (Fin 2))))
        arcAcross = arcAcross by decide, ← smul_neg]
    congr 1
    simp only [neg_smul, one_smul]
    abel

/-! ### The rule, one reversal after another -/

/-- The rule gives the value of the diagram that the reversals lead to: the diagram in which
the orientation of a component has changed once for each time the component occurs in the
list. -/
theorem foldl_reverseStrand_value (k : Fin m) :
    (∀ (rev : Finset (Fin (m + 1))) (l : List (Fin (m + 1))),
        l.foldl (fun z c => reverseStrand (m + 1) c z) (value (pos k rev)) = value (pos k (flipped rev l))) ∧
      (∀ (rev : Finset (Fin (m + 1))) (l : List (Fin (m + 1))),
        l.foldl (fun z c => reverseStrand (m + 1) c z) (value (neg k rev)) = value (neg k (flipped rev l))) ∧
      (∀ (rev : Finset (Fin m)) (l : List (Fin m)),
        l.foldl (fun z c => reverseStrand m c z) (value (cup k rev)) = value (cup k (flipped rev l))) ∧
      (∀ (rev : Finset (Fin m)) (l : List (Fin m)),
        l.foldl (fun z c => reverseStrand m c z) (value (cap k rev)) = value (cap k (flipped rev l))) :=
  ⟨fun rev l => foldl_reverseStrand l rev _, fun rev l => foldl_reverseStrand l rev _,
    fun rev l => foldl_reverseStrand l rev _, fun rev l => foldl_reverseStrand l rev _⟩

/-- The value of a diagram `T` from the diagram `T₀` of Figure 2: when `T` is obtained from
`T₀` by reversing the different components `C_1, …, C_r` one after another, in any order, the
rule gives `Z(T) = S_{C_r}(⋯ S_{C_1}(Z(T₀)) ⋯)`. -/
theorem foldl_reverseStrand_figure (k : Fin m) :
    (∀ (rev : Finset (Fin (m + 1))) (l : List (Fin (m + 1))), l.Nodup →
        (∀ c, c ∈ l ↔ c ∈ rev) → l.foldl (fun z c => reverseStrand (m + 1) c z) (value (pos k ∅)) = value (pos k rev)) ∧
      (∀ (rev : Finset (Fin (m + 1))) (l : List (Fin (m + 1))), l.Nodup →
        (∀ c, c ∈ l ↔ c ∈ rev) → l.foldl (fun z c => reverseStrand (m + 1) c z) (value (neg k ∅)) = value (neg k rev)) ∧
      (∀ (rev : Finset (Fin m)) (l : List (Fin m)), l.Nodup →
        (∀ c, c ∈ l ↔ c ∈ rev) → l.foldl (fun z c => reverseStrand m c z) (value (cup k ∅)) = value (cup k rev)) ∧
      (∀ (rev : Finset (Fin m)) (l : List (Fin m)), l.Nodup →
        (∀ c, c ∈ l ↔ c ∈ rev) → l.foldl (fun z c => reverseStrand m c z) (value (cap k ∅)) = value (cap k rev)) := by
  have key : ∀ {n : ℕ} (rev : Finset (Fin n)) (l : List (Fin n)), l.Nodup →
      (∀ c, c ∈ l ↔ c ∈ rev) → flipped ∅ l = rev := by
    intro n rev l hl h
    rw [flipped_of_nodup l hl ∅ (fun _ _ => Finset.notMem_empty _), Finset.empty_union]
    ext c
    rw [List.mem_toFinset, h]
  obtain ⟨h1, h2, h3, h4⟩ := foldl_reverseStrand_value k
  exact ⟨fun rev l hl h => (h1 ∅ l).trans (by rw [key rev l hl h]),
    fun rev l hl h => (h2 ∅ l).trans (by rw [key rev l hl h]),
    fun rev l hl h => (h3 ∅ l).trans (by rw [key rev l hl h]),
    fun rev l hl h => (h4 ∅ l).trans (by rw [key rev l hl h])⟩

end ElementaryTangleValueSanity

end StrandChord

namespace ComplementaryLemmas

namespace ElementaryTangleValueSanity

open StrandChord StrandChord.Diagram StrandChord.CompletedChordAlgebra
open StrandChord.ElementaryTangle Braid

variable {m : ℕ}

/-! ### Crossings on top of each other -/

/-- The element of a crossing whose strands point down: of `X⁺_{k,n}` for `(k, true)` and of
`X⁻_{k,n}` for `(k, false)`. -/
noncomputable def crossingValue : Fin m × Bool → CompletedChordAlgebra ℂ (Fin (m + 1))
  | (k, true) => value (pos k ∅)
  | (k, false) => value (neg k ∅)

/-- The product `Z(T₁) × Z(T₂) × ⋯` for a braid diagram whose strands point down, given by its
crossings `T₁, T₂, …` from the top down.  The chords lie on the components of the diagram,
numbered by their lower ends: when a crossing of the strands `k` and `k + 1` is put below a
diagram, the two components that enter it exchange their numbers, and the chords of the crossing
come below those of the diagram. -/
noncomputable def braidValue (l : List (Fin m × Bool)) : CompletedChordAlgebra ℂ (Fin (m + 1)) :=
  l.foldl (fun z c => permute ℂ (Equiv.swap c.1.castSucc c.1.succ) z * crossingValue c) 1

/-- The braid of a crossing: an Artin generator or the inverse of one. -/
def crossingBraid : Fin m × Bool → BraidGroup (m + 1)
  | (k, true) => BraidGroup.σ k
  | (k, false) => (BraidGroup.σ k)⁻¹

/-- The value of a braid diagram is what the braid group representation of the
Knizhnik–Zamolodchikov associator gives to its braid, the product of the braids of its
crossings. -/
theorem braidValue_eq_lowerElement (l : List (Fin m × Bool)) :
    braidValue l = Crossing.lowerElement
      (braidRep Crossing.isAssociator_kz (m + 1) (l.map crossingBraid).prod) := by
  have step : ∀ (c : Fin m × Bool) (g : BraidGroup (m + 1)),
      permute ℂ (Equiv.swap c.1.castSucc c.1.succ)
          (Crossing.lowerElement (braidRep Crossing.isAssociator_kz (m + 1) g)) *
        crossingValue c =
      Crossing.lowerElement (braidRep Crossing.isAssociator_kz (m + 1) (g * crossingBraid c)) := by
    rintro ⟨k, _ | _⟩ g
    · rw [crossingBraid, map_mul, Crossing.lowerElement_mul, (Crossing.braidRep_σ_inv k).2,
        Equiv.swap_inv, (Crossing.lowerElement_σ k).2]
      exact congrArg _ (StrandChord.ElementaryTangleValueSanity.value_pos k).2
    · rw [crossingBraid, map_mul, Crossing.lowerElement_mul, (Crossing.braidRep_σ k).2,
        Equiv.swap_inv, (Crossing.lowerElement_σ k).1]
      exact congrArg _ (StrandChord.ElementaryTangleValueSanity.value_pos k).1
  have key : ∀ (l : List (Fin m × Bool)) (g : BraidGroup (m + 1)),
      l.foldl (fun z c => permute ℂ (Equiv.swap c.1.castSucc c.1.succ) z * crossingValue c)
        (Crossing.lowerElement (braidRep Crossing.isAssociator_kz (m + 1) g)) =
      Crossing.lowerElement
        (braidRep Crossing.isAssociator_kz (m + 1) (g * (l.map crossingBraid).prod)) := by
    intro l
    induction l with
    | nil => intro g; rw [List.map_nil, List.prod_nil, mul_one]; rfl
    | cons c l ih =>
      intro g
      rw [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc, step, ih]
  have h1 := key l 1
  rw [one_mul, map_one, show Crossing.lowerElement (1 :
    (CompletedChordAlgebra ℂ (Fin (m + 1)))ˣ ⋊[permAut ℂ (Fin (m + 1))] Equiv.Perm (Fin (m + 1))) =
      1 from map_one _] at h1
  exact h1

/-- **The value of a braid diagram depends only on the braid.** -/
theorem braidValue_eq_of_braid_eq {l l' : List (Fin m × Bool)}
    (h : (l.map crossingBraid).prod = (l'.map crossingBraid).prod) :
    braidValue l = braidValue l' := by
  rw [braidValue_eq_lowerElement, braidValue_eq_lowerElement, h]

/-- **The third Reidemeister move** does not change the value: on any number of strands and in
every degree, for three neighbouring strands that cross each other. -/
theorem braidValue_third_move (k k' : Fin m) (h : (k : ℕ) + 1 = k') :
    braidValue [(k, true), (k', true), (k, true)] =
      braidValue [(k', true), (k, true), (k', true)] := by
  refine braidValue_eq_of_braid_eq ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, crossingBraid,
    ← mul_assoc]
  exact BraidGroup.σ_braid (n := m + 1) (i := k) (j := k') h

/-- **The second Reidemeister move** does not change the value: two opposite crossings of the same
two strands give the value `1` of strands that do not cross. -/
theorem braidValue_second_move (k : Fin m) :
    braidValue [(k, true), (k, false)] = 1 ∧ braidValue [(k, false), (k, true)] = 1 := by
  have h : braidValue ([] : List (Fin m × Bool)) = 1 := rfl
  constructor
  · rw [← h]
    refine braidValue_eq_of_braid_eq ?_
    simp [crossingBraid]
  · rw [← h]
    refine braidValue_eq_of_braid_eq ?_
    simp [crossingBraid]

end ElementaryTangleValueSanity

end ComplementaryLemmas
