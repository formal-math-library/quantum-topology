import Canon.Topology.Knot.FiniteType.ChordDiagram.Algebra
import Canon.Lemmas.Knot.LinearChordCross

namespace ChordDiagramAlgebraSanity

open JacobiDiagram JacobiDiagram.HalfEdge TangleSkeleton
open scoped TensorProduct

/-- The line `X(1,0)`. -/
abbrev Line : TangleSkeleton := linesCircles 1 0

/-- The component of the line. -/
def l : Fin Line.circles ⊕ Fin Line.arcs := .inr ⟨0, by decide⟩

theorem line_comp (j : Fin Line.circles ⊕ Fin Line.arcs) : j = l := by
  rcases j with ⟨j, hj⟩ | ⟨j, hj⟩
  · change j < 0 at hj; omega
  · change j < 1 at hj; obtain rfl : j = 0 := by omega
    rfl

@[simp] theorem line_eq (j : Fin Line.circles ⊕ Fin Line.arcs) : (j = l) = True :=
  eq_true (line_comp j)

@[simp] theorem line_eq' (j : Fin Line.circles ⊕ Fin Line.arcs) : (l = j) = True :=
  eq_true (line_comp j).symm

/-- Split a half-edge into the finitely many named ones and the rest. -/
macro "he_cases" : tactic => `(tactic| (intro e; rcases e with
  ⟨_ | _ | _, k⟩ | ⟨y, _ | _ | _⟩ |
  ⟨j, _ | _ | _ | _ | _ | _⟩ <;> (try fin_cases k) <;> (try contradiction)))

/-- The empty diagram. -/
def emptyD (X : TangleSkeleton) (Y : Type*) : JacobiDiagram X Y :=
  ⟨∅, id, fun _ => rfl, fun _ => by simp, fun _ _ _ h => by simp at h⟩

theorem emptyD_isChordDiagram (X : TangleSkeleton) : (emptyD X Empty).IsChordDiagram :=
  fun e he => by simp [emptyD] at he

/-- One edge between two distinct univalent half-edges `a`, `b`. -/
def chordAt {X : TangleSkeleton} {Y : Type*} [DecidableEq Y] (a b : HalfEdge X Y) (hab : a ≠ b)
    (ha : a.isInner = false) (hb : b.isInner = false) : JacobiDiagram X Y where
  ends := {a, b}
  pair := Equiv.swap a b
  pair_pair := Equiv.swap_apply_self a b
  pair_eq_self e := by
    by_cases h1 : e = a
    · subst h1; simp [Equiv.swap_apply_left, Ne.symm hab]
    · by_cases h2 : e = b
      · subst h2; simp [Equiv.swap_apply_right, hab]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  inner_mem v k k' h := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> subst h <;> simp [HalfEdge.isInner] at ha hb

theorem pair_mem {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) (e : HalfEdge X Y)
    (he : e ∈ D.ends) : D.pair e ∈ D.ends := by
  by_contra hn
  exact (D.pair_eq_self e).1 (by simpa [D.pair_pair] using ((D.pair_eq_self _).2 hn).symm) he

theorem ends_eq_empty {X : TangleSkeleton} (D : JacobiDiagram X Empty) (hc : D.IsChordDiagram)
    (hd : D.degree = 0) : D.ends = ∅ := by
  by_contra hne
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hne
  have hne' : D.pair e ≠ e := fun h => (D.pair_eq_self e).1 h he
  have h2 : 2 ≤ D.ends.card := by
    have h := Finset.card_le_card (show ({e, D.pair e} : Finset _) ⊆ D.ends by
      simp [Finset.insert_subset_iff, he, pair_mem D e he])
    rwa [Finset.card_pair hne'.symm] at h
  have h1 : D.ends.filter (·.isInner) = ∅ := Finset.filter_eq_empty_iff.2 fun x hx => by
    obtain ⟨j, t, rfl⟩ := hc x hx; simp [HalfEdge.isInner]
  have h3 : D.ends.filter (!·.isInner) = D.ends := Finset.filter_true_of_mem fun x hx => by
    obtain ⟨j, t, rfl⟩ := hc x hx; simp [HalfEdge.isInner]
  simp only [JacobiDiagram.degree, h1, h3, Finset.card_empty] at hd
  omega

instance (X : TangleSkeleton) : Unique (X.ChordGenerator 0) where
  default := ⟨emptyD X Empty, emptyD_isChordDiagram X, by simp [JacobiDiagram.degree, emptyD]⟩
  uniq D := Subtype.ext <| by
    have h1 := ends_eq_empty D.1 D.2.1 D.2.2
    refine JacobiDiagram.ext h1 (funext fun e => ?_)
    exact (D.1.pair_eq_self e).2 (by simp [h1])

/-- Degenerate: the relations of `A_0(X)` vanish (one generator, renaming and 4T give `0`). Fails
for a renaming relator `D + D'` in place of `D - D'`.
Catalogue: qt-def-space-of-chord-diagrams-modulo-the-four-term-relation. -/
theorem chordRelations_zero (X : TangleSkeleton) : chordRelations ℚ X 0 = ⊥ := by
  refine Submodule.span_eq_bot.2 fun x hx => ?_
  rcases hx with ⟨D, D', -, rfl⟩ | ⟨D, -, rfl⟩
  · rw [Subsingleton.elim D D', sub_self]
  · rw [Subsingleton.elim (D 1) (D 0), Subsingleton.elim (D 2) (D 0),
      Subsingleton.elim (D 3) (D 0)]
    abel

/-- `A_0(X)` is one-dimensional over `ℚ`. Fails for generators without the degree restriction,
or relations that kill the empty diagram.
Catalogue: qt-def-space-of-chord-diagrams-modulo-the-four-term-relation. -/
theorem finrank_chordModule_zero (X : TangleSkeleton) :
    Module.finrank ℚ (X.ChordModule ℚ 0) = 1 := by
  rw [(Submodule.quotEquivOfEqBot _ (chordRelations_zero X)).finrank_eq,
    Module.finrank_finsupp_self, Fintype.card_unique]

/-- Degenerate: 1T does not touch degree `0`, `A'_0(X)` is one-dimensional. Fails if 1T is imposed
on diagrams without an isolated chord (the empty one).
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem finrank_framingFreeChordModule_zero (X : TangleSkeleton) :
    Module.finrank ℚ (X.FramingFreeChordModule ℚ 0) = 1 := by
  have h : chordRelations ℚ X 0 ⊔ oneTermRelations ℚ X 0 = ⊥ := by
    rw [chordRelations_zero, bot_sup_eq]
    refine Submodule.span_eq_bot.2 fun x hx => ?_
    obtain ⟨D, ⟨j, t, t', htt, hp, -⟩, -⟩ := hx
    rw [(D.1.pair_eq_self _).2 (by simp [ends_eq_empty D.1 D.2.1 D.2.2])] at hp
    cases hp; omega
  rw [(Submodule.quotEquivOfEqBot _ h).finrank_eq, Module.finrank_finsupp_self,
    Fintype.card_unique]

/-- The coefficient sum, which kills renaming and 4T. -/
noncomputable def coeffSum (X : TangleSkeleton) (n : ℕ) : X.ChordModule ℚ n →ₗ[ℚ] ℚ :=
  (chordRelations ℚ X n).liftQ (Finsupp.linearCombination ℚ fun _ => 1) <| by
    unfold chordRelations
    exact Submodule.span_le.2 fun x hx => by
      rcases hx with ⟨D, D', -, rfl⟩ | ⟨D, -, rfl⟩ <;> simp

/-- Non-degeneracy: the class of every chord diagram in `A_n(X)` is nonzero. Fails if the quotient
is by too much (all of the free module, or relators with nonzero coefficient sum).
Catalogue: qt-def-space-of-chord-diagrams-modulo-the-four-term-relation. -/
theorem mk_ne_zero (X : TangleSkeleton) (n : ℕ) (D : X.ChordGenerator n) :
    (Submodule.Quotient.mk (.single D 1) : X.ChordModule ℚ n) ≠ 0 := fun h => by
  have := congrArg (coeffSum X n) h
  rw [map_zero, coeffSum, Submodule.liftQ_apply, Finsupp.linearCombination_single, smul_eq_mul,
    mul_one] at this
  exact one_ne_zero this

/-- The tripod `S` on the line: slots `2, 0, 1` at the feet `0, 1, 3`. -/
def tripodPair (e : HalfEdge Line Empty) : HalfEdge Line Empty :=
  if e = inner 0 0 then foot l 1 else if e = foot l 1 then inner 0 0 else
  if e = inner 0 1 then foot l 3 else if e = foot l 3 then inner 0 1 else
  if e = inner 0 2 then foot l 0 else if e = foot l 0 then inner 0 2 else e

/-- The tripod `S`. -/
def tripod : JacobiDiagram Line Empty where
  ends := {inner 0 0, inner 0 1, inner 0 2, foot l 0, foot l 1, foot l 3}
  pair := tripodPair
  pair_pair := by he_cases <;> simp [tripodPair]
  pair_eq_self := by he_cases <;> simp [tripodPair]
  inner_mem := by rintro (_ | v) k k' h <;> fin_cases k' <;> simp_all

/-- The rotated tripod `S'`: slots `1, 2, 0` at the feet `0, 1, 3`. -/
def tripod'Pair (e : HalfEdge Line Empty) : HalfEdge Line Empty :=
  if e = inner 0 2 then foot l 1 else if e = foot l 1 then inner 0 2 else
  if e = inner 0 0 then foot l 3 else if e = foot l 3 then inner 0 0 else
  if e = inner 0 1 then foot l 0 else if e = foot l 0 then inner 0 1 else e

/-- The rotated tripod `S'`. -/
def tripod' : JacobiDiagram Line Empty where
  ends := {inner 0 0, inner 0 1, inner 0 2, foot l 0, foot l 1, foot l 3}
  pair := tripod'Pair
  pair_pair := by he_cases <;> simp [tripod'Pair]
  pair_eq_self := by he_cases <;> simp [tripod'Pair]
  inner_mem := by rintro (_ | v) k k' h <;> fin_cases k' <;> simp_all

/-- A chord diagram on the line from a pairing of the feet `0, 1, 3, 4` (or `0, 1, 2, 3`). -/
def fourFeet (a b c d : ℕ) (e : HalfEdge Line Empty) : HalfEdge Line Empty :=
  if e = foot l a then foot l b else if e = foot l b then foot l a else
  if e = foot l c then foot l d else if e = foot l d then foot l c else e

/-- `seq = {0, 1}, {2, 3}`. -/
def seqD : JacobiDiagram Line Empty where
  ends := {foot l 0, foot l 1, foot l 2, foot l 3}
  pair := fourFeet 0 1 2 3
  pair_pair := by he_cases <;> simp [fourFeet]
  pair_eq_self := by he_cases <;> simp [fourFeet]
  inner_mem := by simp

/-- `cross = {0, 2}, {1, 3}`. -/
def crossD : JacobiDiagram Line Empty where
  ends := {foot l 0, foot l 1, foot l 2, foot l 3}
  pair := fourFeet 0 2 1 3
  pair_pair := by he_cases <;> simp [fourFeet]
  pair_eq_self := by he_cases <;> simp [fourFeet]
  inner_mem := by simp

/-- `nest = {0, 4}, {1, 3}`. -/
def nestD : JacobiDiagram Line Empty where
  ends := {foot l 0, foot l 1, foot l 3, foot l 4}
  pair := fourFeet 0 4 1 3
  pair_pair := by he_cases <;> simp [fourFeet]
  pair_eq_self := by he_cases <;> simp [fourFeet]
  inner_mem := by simp

/-- `cross' = {0, 3}, {1, 4}`. -/
def cross'D : JacobiDiagram Line Empty where
  ends := {foot l 0, foot l 1, foot l 3, foot l 4}
  pair := fourFeet 0 3 1 4
  pair_pair := by he_cases <;> simp [fourFeet]
  pair_eq_self := by he_cases <;> simp [fourFeet]
  inner_mem := by simp

/-- The rotation `k ↦ k + 2` of the slots of vertex `0`. -/
def rot2 : Equiv.Perm (HalfEdge Line Empty) where
  toFun e := match e with
    | .inner 0 0 => .inner 0 2 | .inner 0 1 => .inner 0 0 | .inner 0 2 => .inner 0 1 | e => e
  invFun e := match e with
    | .inner 0 0 => .inner 0 1 | .inner 0 1 => .inner 0 2 | .inner 0 2 => .inner 0 0 | e => e
  left_inv := by he_cases <;> rfl
  right_inv := by he_cases <;> rfl

theorem isIso_tripod : IsIso tripod tripod' := by
  refine ⟨rot2, ?_, fun v => ?_, fun y => y.elim, fun _ t => t, fun _ _ => rfl,
    fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h1 h2 => Or.inl ⟨h1, h2⟩⟩
  · he_cases <;> simp [rot2, tripod, tripod', tripodPair, tripod'Pair]
  · rcases v with _ | v
    · exact ⟨0, 2, fun k => by fin_cases k <;> rfl⟩
    · exact ⟨v + 1, 0, fun k => by fin_cases k <;> rfl⟩

theorem isSTU_tripod : IsSTU tripod seqD crossD := by
  refine ⟨0, l, 1, 2, by decide, by decide, fun s h1 h2 => ?_, ?_, ?_⟩
  · obtain rfl : s = 2 := by omega
    decide
  · he_cases <;> simp [seqD, crossD, fourFeet, Equiv.swap_apply_def]
  · he_cases <;> simp [seqD, fourFeet, tripod, tripodPair]

theorem isSTU_tripod' : IsSTU tripod' nestD cross'D := by
  refine ⟨0, l, 3, 4, by decide, by decide, fun s h1 h2 => ?_, ?_, ?_⟩
  · obtain rfl : s = 4 := by omega
    decide
  · he_cases <;> simp [nestD, cross'D, fourFeet, Equiv.swap_apply_def]
  · he_cases <;> simp [nestD, fourFeet, tripod', tripod'Pair]

theorem isChordDiagram_of_ends {D : JacobiDiagram Line Empty} {a b c d : ℕ}
    (h : D.ends = {foot l a, foot l b, foot l c, foot l d}) : D.IsChordDiagram := by
  intro e he
  rw [h] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩

/-- Test (4T): `seq, cross, nest, cross'` form a 4T quadruple, by STU at two legs of the tripod.
Fails if 4T demands `S' = S` (STU at one leg: no relation).
Catalogue: qt-def-four-term-relation-2. -/
theorem isFourTerm_tripod : IsFourTerm seqD crossD nestD cross'D :=
  ⟨isChordDiagram_of_ends rfl, isChordDiagram_of_ends rfl, isChordDiagram_of_ends rfl,
    isChordDiagram_of_ends rfl, tripod, tripod', isIso_tripod, isSTU_tripod, isSTU_tripod'⟩

/-- Non-instance (4T): the empty diagram is never the first term of a 4T quadruple. Fails if 4T
does not tie `D₁` to the tripod by STU.
Catalogue: qt-def-four-term-relation-2. -/
theorem not_isFourTerm_empty (D₂ D₃ D₄ : JacobiDiagram Line Empty) :
    ¬ (emptyD Line Empty).IsFourTerm D₂ D₃ D₄ := by
  rintro ⟨-, -, -, -, S, -, -, ⟨v, j, t, t', htt, hS, -, -, hT⟩, -⟩
  have h := hT (.foot j t)
  rw [if_pos rfl] at h
  change foot j t = _ at h
  split_ifs at h with hl
  · cases h; omega
  · have h1 : S.pair (foot j t) = inner v 2 := by rw [h, S.pair_pair]
    rw [← hS, S.pair_pair] at h1
    exact absurd (HalfEdge.inner.inj h1).2 (by decide)

/-- Property (4T): the relation `D₁ - D₂ = D₃ - D₄` may be read from either side, since the
isomorphism of the two one-vertex diagrams is symmetric. -/
theorem isFourTerm_symm {X : TangleSkeleton} {Y : Type*} {D₁ D₂ D₃ D₄ : JacobiDiagram X Y}
    (h : D₁.IsFourTerm D₂ D₃ D₄) : D₃.IsFourTerm D₄ D₁ D₂ := by
  obtain ⟨h1, h2, h3, h4, S, S', hS, hs, hs'⟩ := h
  exact ⟨h3, h4, h1, h2, S', S, (JacobiDiagram.isoSetoid X Y).iseqv.symm hS, hs', hs⟩

/-- Test (4T): the same quadruple read from the other leg, `nest - cross' = seq - cross`. -/
theorem isFourTerm_tripod_symm : IsFourTerm nestD cross'D seqD crossD :=
  isFourTerm_symm isFourTerm_tripod

/-- Non-instance (4T): the empty diagram is never the third term of a 4T quadruple either: the
third term comes from the second one-vertex diagram by STU. -/
theorem not_isFourTerm_empty_third (D₁ D₂ D₄ : JacobiDiagram Line Empty) :
    ¬ D₁.IsFourTerm D₂ (emptyD Line Empty) D₄ :=
  fun h => not_isFourTerm_empty D₄ D₁ D₂ (isFourTerm_symm h)

/-- Non-instance (4T): a diagram with a trivalent vertex is not a term of a 4T quadruple; the
four terms are chord diagrams. -/
theorem not_isFourTerm_tripod_first (D₂ D₃ D₄ : JacobiDiagram Line Empty) :
    ¬ tripod.IsFourTerm D₂ D₃ D₄ := fun h => by
  obtain ⟨j, t, h⟩ := h.1 (inner 0 0) (by decide)
  cases h

/-- `seq' = {0, 1}, {3, 4}`. -/
def seq'D : JacobiDiagram Line Empty where
  ends := {foot l 0, foot l 1, foot l 3, foot l 4}
  pair := fourFeet 0 1 3 4
  pair_pair := by he_cases <;> simp [fourFeet]
  pair_eq_self := by he_cases <;> simp [fourFeet]
  inner_mem := by simp

/-- The two feet exchanged between `seq'` and `nest` are `1, 4` or `0, 3`. -/
theorem swap_seq'D_nestD (i : DecidableEq (HalfEdge Line Empty)) {t t' : ℕ} (htt : t < t')
    (h : IsRelabel (@Equiv.swap _ i (foot l t) (foot l t')) seq'D nestD) :
    t = 1 ∧ t' = 4 ∨ t = 0 ∧ t' = 3 := by
  have h0 := h (foot l 0)
  have h1 := h (foot l 1)
  have h3 := h (foot l 3)
  have h4 := h (foot l 4)
  have ht := h (foot l t)
  have ht' := h (foot l t')
  rcases t with _ | _ | _ | _ | _ | t <;> rcases t' with _ | _ | _ | _ | _ | t' <;>
    simp [seq'D, nestD, fourFeet, Equiv.swap_apply_def] at h0 h1 h3 h4 ht ht' htt ⊢

/-- No diagram with a trivalent vertex resolves to `seq'` and `nest`: the two feet to exchange are
separated by a third foot. -/
theorem not_isSTU_seq'D_nestD (S : JacobiDiagram Line Empty) : ¬ IsSTU S seq'D nestD := by
  rintro ⟨v, j, t, t', htt, -, hfree, hrel, hT⟩
  obtain rfl := line_comp j
  have hfree' : ∀ s, t < s → s ≤ t' → S.pair (foot l s) = foot l s :=
    fun s h1 h2 => (S.pair_eq_self _).2 (hfree s h1 h2)
  rcases swap_seq'D_nestD _ htt hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h3 := hT (foot l 3)
    have hf3 := hfree' 3 (by decide) (by decide)
    rw [show seq'D.pair (foot l 3) = foot l 4 from by simp [seq'D, fourFeet], if_neg (by simp),
      if_neg (by simp), if_neg (by simp)] at h3
    split_ifs at h3 with h5 h6
    · have h7 := congrArg S.pair h5
      rw [hf3, S.pair_pair] at h7
      cases h7
    · simp at h3
    · rw [hf3] at h3
      simp at h3
  · have h1 := hT (foot l 1)
    have hf1 := hfree' 1 (by decide) (by decide)
    rw [show seq'D.pair (foot l 1) = foot l 0 from by simp [seq'D, fourFeet], if_neg (by simp),
      if_neg (by simp), if_neg (by simp)] at h1
    split_ifs at h1 with h5 h6
    · simp at h1
    · have h7 := congrArg S.pair h6
      rw [hf1, S.pair_pair] at h7
      cases h7
    · rw [hf1] at h1
      simp at h1

/-- Non-instance (4T, neighbouring feet): `seq' - nest` is no side of a four-term relation.
Exchanging the feet `1, 4` (or `0, 3`) of `seq'` gives `nest`, but these are not neighbours on
the line: the foot `3` (or `1`) lies between them. Fails if the two feet that replace the vertex
may be separated by other feet; then `cross = nest = seq` in degree 2. -/
theorem not_isFourTerm_seq'D_nestD (D₃ D₄ : JacobiDiagram Line Empty) :
    ¬ seq'D.IsFourTerm nestD D₃ D₄ :=
  fun ⟨_, _, _, _, S, _, _, h, _⟩ => not_isSTU_seq'D_nestD S h

/-- The same on the other side of the relation. -/
theorem not_isFourTerm_seq'D_nestD_right (D₁ D₂ : JacobiDiagram Line Empty) :
    ¬ D₁.IsFourTerm D₂ seq'D nestD :=
  fun h => not_isFourTerm_seq'D_nestD D₁ D₂ (isFourTerm_symm h)

/-- The two feet exchanged between `seq` and `cross` are `1, 2` or `0, 3`. -/
theorem swap_seqD_crossD (i : DecidableEq (HalfEdge Line Empty)) {t t' : ℕ} (htt : t < t')
    (h : IsRelabel (@Equiv.swap _ i (foot l t) (foot l t')) seqD crossD) :
    t = 1 ∧ t' = 2 ∨ t = 0 ∧ t' = 3 := by
  have h0 := h (foot l 0)
  have h1 := h (foot l 1)
  have h2 := h (foot l 2)
  have h3 := h (foot l 3)
  have ht := h (foot l t)
  have ht' := h (foot l t')
  rcases t with _ | _ | _ | _ | t <;> rcases t' with _ | _ | _ | _ | t' <;>
    simp [seqD, crossD, fourFeet, Equiv.swap_apply_def] at h0 h1 h2 h3 ht ht' htt ⊢

/-- The two feet exchanged between `cross'` and `nest` are `3, 4` or `0, 1`. -/
theorem swap_cross'D_nestD (i : DecidableEq (HalfEdge Line Empty)) {t t' : ℕ} (htt : t < t')
    (h : IsRelabel (@Equiv.swap _ i (foot l t) (foot l t')) cross'D nestD) :
    t = 3 ∧ t' = 4 ∨ t = 0 ∧ t' = 1 := by
  have h0 := h (foot l 0)
  have h1 := h (foot l 1)
  have h3 := h (foot l 3)
  have h4 := h (foot l 4)
  have ht := h (foot l t)
  have ht' := h (foot l t')
  rcases t with _ | _ | _ | _ | _ | t <;> rcases t' with _ | _ | _ | _ | _ | t' <;>
    simp [cross'D, nestD, fourFeet, Equiv.swap_apply_def] at h0 h1 h3 h4 ht ht' htt ⊢

/-- A diagram that resolves to `seq - cross` is the tripod with its slots `0, 1, 2` at the feet
`1, 3, 0`. -/
theorem stu_seqD_crossD {S : JacobiDiagram Line Empty} (h : IsSTU S seqD crossD) :
    ∃ v, S.pair (inner v 0) = foot l 1 ∧ S.pair (inner v 1) = foot l 3 ∧
      S.pair (inner v 2) = foot l 0 := by
  obtain ⟨v, j, t, t', htt, hS, hfree, hrel, hT⟩ := h
  obtain rfl := line_comp j
  have hfree' : ∀ s, t < s → s ≤ t' → S.pair (foot l s) = foot l s :=
    fun s h1 h2 => (S.pair_eq_self _).2 (hfree s h1 h2)
  rcases swap_seqD_crossD _ htt hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 := hT (foot l 1)
    have h2 := hT (foot l 2)
    rw [show seqD.pair (foot l 1) = foot l 0 from by simp [seqD, fourFeet], if_pos rfl] at h1
    rw [show seqD.pair (foot l 2) = foot l 3 from by simp [seqD, fourFeet], if_neg (by simp),
      if_pos rfl] at h2
    split_ifs at h1 h2 with h5
    · simp at h1
    · exact ⟨v, hS, h2.symm, h1.symm⟩
  · exfalso
    have h1 := hT (foot l 1)
    have hf1 := hfree' 1 (by decide) (by decide)
    rw [show seqD.pair (foot l 1) = foot l 0 from by simp [seqD, fourFeet], if_neg (by simp),
      if_neg (by simp), if_neg (by simp)] at h1
    split_ifs at h1 with h5 h6
    · simp at h1
    · have h7 := congrArg S.pair h6
      rw [hf1, S.pair_pair] at h7
      cases h7
    · rw [hf1] at h1
      simp at h1

/-- A diagram that resolves to `cross' - nest` is a tripod with its slots `0, 1, 2` at the feet
`3, 1, 0` or `0, 4, 3`, and has no other vertex. -/
theorem stu_cross'D_nestD {S : JacobiDiagram Line Empty} (h : IsSTU S cross'D nestD) :
    ∃ w, (S.pair (inner w 0) = foot l 3 ∧ S.pair (inner w 1) = foot l 1 ∧
        S.pair (inner w 2) = foot l 0 ∨
      S.pair (inner w 0) = foot l 0 ∧ S.pair (inner w 1) = foot l 4 ∧
        S.pair (inner w 2) = foot l 3) ∧
      ∀ u k, u ≠ w → S.pair (inner u k) = inner u k := by
  obtain ⟨w, j, t, t', htt, hS, -, hrel, hT⟩ := h
  obtain rfl := line_comp j
  refine ⟨w, ?_, fun u k hu => ?_⟩
  · rcases swap_cross'D_nestD _ htt hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h3 := hT (foot l 3)
      have h4 := hT (foot l 4)
      rw [show cross'D.pair (foot l 3) = foot l 0 from by simp [cross'D, fourFeet],
        if_pos rfl] at h3
      rw [show cross'D.pair (foot l 4) = foot l 1 from by simp [cross'D, fourFeet],
        if_neg (by simp), if_pos rfl] at h4
      split_ifs at h3 h4 with h5
      · simp at h3
      · exact Or.inl ⟨hS, h4.symm, h3.symm⟩
    · have h0 := hT (foot l 0)
      have h1 := hT (foot l 1)
      rw [show cross'D.pair (foot l 0) = foot l 3 from by simp [cross'D, fourFeet],
        if_pos rfl] at h0
      rw [show cross'D.pair (foot l 1) = foot l 4 from by simp [cross'D, fourFeet],
        if_neg (by simp), if_pos rfl] at h1
      split_ifs at h0 h1 with h5
      · simp at h0
      · exact Or.inr ⟨hS, h1.symm, h0.symm⟩
  · have h := hT (inner u k)
    rw [show cross'D.pair (inner u k) = inner u k from by simp [cross'D, fourFeet],
      if_neg (by simp), if_neg (by simp),
      if_neg (fun ⟨k', hk'⟩ => hu (HalfEdge.inner.inj hk').1)] at h
    split_ifs at h with h5 h6
    exact h.symm

/-- The tripods behind `seq - cross` and behind `cross' - nest` have opposite orientations at
the vertex: no isomorphism carries one to the other. -/
theorem not_isIso_of_isSTU {S S' : JacobiDiagram Line Empty} (h : IsSTU S seqD crossD)
    (h' : IsSTU S' cross'D nestD) : ¬ IsIso S S' := by
  obtain ⟨v, e0, e1, e2⟩ := stu_seqD_crossD h
  obtain ⟨w, hw, hother⟩ := stu_cross'D_nestD h'
  rintro ⟨σ, hσ, hv, -, φ, hφ, harc, -⟩
  obtain ⟨u, r, hu⟩ := hv v
  have q0 := hσ (inner v 0)
  have q1 := hσ (inner v 1)
  have q2 := hσ (inner v 2)
  rw [hu, e0, hφ] at q0
  rw [hu, e1, hφ] at q1
  rw [hu, e2, hφ] at q2
  have huw : u = w := by
    by_contra hne
    rw [hother u _ hne] at q0
    cases q0
  subst huw
  have hmem : ∀ {a : HalfEdge Line Empty} {b}, S.pair a = b → a ≠ b → b ∈ S.ends :=
    fun {a b} hab hne => by
      by_contra hb
      have := (S.pair_eq_self b).2 hb
      rw [← hab, S.pair_pair] at this
      exact hne (this.trans hab)
  have m0 : foot l 0 ∈ S.ends := hmem e2 (by simp)
  have m1 : foot l 1 ∈ S.ends := hmem e0 (by simp)
  have m3 : foot l 3 ∈ S.ends := hmem e1 (by simp)
  have a01 : φ l 0 < φ l 1 := harc ⟨0, by decide⟩ 0 1 m0 m1 (by decide)
  have a13 : φ l 1 < φ l 3 := harc ⟨0, by decide⟩ 1 3 m1 m3 (by decide)
  fin_cases r <;> rcases hw with ⟨w0, w1, w2⟩ | ⟨w0, w1, w2⟩ <;>
    simp [w0, w1, w2] at q0 q1 q2 <;> omega

/-- Non-instance (4T, signs): `seq - cross = nest - cross'` is a four-term relation
(`isFourTerm_tripod`), `seq - cross = cross' - nest` is not. Both differences come from tripods,
but from tripods with opposite orientations at the vertex. Fails if the second difference is
taken in the other order. -/
theorem not_isFourTerm_seqD_crossD_cross'D_nestD : ¬ IsFourTerm seqD crossD cross'D nestD :=
  fun ⟨_, _, _, _, _, _, hiso, h, h'⟩ => not_isIso_of_isSTU h h' hiso

/-- The four diagrams as generators of `A_2(X(1,0))`. -/
def gen (D : JacobiDiagram Line Empty) (hc : D.IsChordDiagram) (hd : D.degree = 2) :
    Line.ChordGenerator 2 := ⟨D, hc, hd⟩

/-- Characterisation (4T with its signs): in `A_2(X(1,0))`, `seq - cross = nest - cross'`. Fails
if the four-term relation is not imposed (the free module on the chord diagrams).
Catalogue: qt-def-space-of-chord-diagrams-modulo-the-four-term-relation. -/
theorem fourTerm_relation :
    (Submodule.Quotient.mk (.single (gen seqD (isChordDiagram_of_ends rfl) (by decide)) 1) -
      Submodule.Quotient.mk (.single (gen crossD (isChordDiagram_of_ends rfl) (by decide)) 1) :
        Line.ChordModule ℚ 2) =
    Submodule.Quotient.mk (.single (gen nestD (isChordDiagram_of_ends rfl) (by decide)) 1) -
      Submodule.Quotient.mk (.single (gen cross'D (isChordDiagram_of_ends rfl) (by decide)) 1) := by
  rw [← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq]
  refine Submodule.subset_span (Or.inr ⟨![gen seqD (isChordDiagram_of_ends rfl) (by decide),
    gen crossD (isChordDiagram_of_ends rfl) (by decide),
    gen nestD (isChordDiagram_of_ends rfl) (by decide),
    gen cross'D (isChordDiagram_of_ends rfl) (by decide)], isFourTerm_tripod, ?_⟩)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  abel

/-- Two chords of a diagram on the line cross: their four feet alternate along the line. -/
def Crossing (D : JacobiDiagram Line Empty) : Prop :=
  ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ D.pair (foot l a) = foot l c ∧ D.pair (foot l b) = foot l d

/-- Some trivalent vertex has its three legs on the line, and they meet the line in their cyclic
order at the vertex. -/
def PosVertex (S : JacobiDiagram Line Empty) : Prop :=
  ∃ v k a b c, a < b ∧ b < c ∧ S.pair (inner v k) = foot l a ∧
    S.pair (inner v (k + 1)) = foot l b ∧ S.pair (inner v (k + 2)) = foot l c

/-- Some trivalent vertex has its three legs on the line, and they meet the line against their
cyclic order at the vertex. -/
def NegVertex (S : JacobiDiagram Line Empty) : Prop :=
  ∃ v k a b c, a < b ∧ b < c ∧ S.pair (inner v k) = foot l a ∧
    S.pair (inner v (k + 2)) = foot l b ∧ S.pair (inner v (k + 1)) = foot l c

theorem mem_ends_of_pair_ne {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y)
    {e : HalfEdge X Y} (h : D.pair e ≠ e) : e ∈ D.ends := by
  by_contra hn
  exact h ((D.pair_eq_self e).2 hn)

theorem mem_ends_of_pair_eq {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y)
    {e e' : HalfEdge X Y} (h : D.pair e = e') (hne : e ≠ e') : e' ∈ D.ends :=
  mem_ends_of_pair_ne D (by rw [← h, D.pair_pair]; exact fun h' => hne (h'.trans h))

theorem Crossing.of_isIso {D D' : JacobiDiagram Line Empty} (h : IsIso D D') (hc : Crossing D) :
    Crossing D' := by
  obtain ⟨σ, hσ, -, -, φ, hφ, harc, -⟩ := h
  obtain ⟨a, b, c, d, hab, hbc, hcd, h1, h2⟩ := hc
  have ma : foot l a ∈ D.ends := mem_ends_of_pair_ne D (by rw [h1]; simp; omega)
  have mb : foot l b ∈ D.ends := mem_ends_of_pair_ne D (by rw [h2]; simp; omega)
  have mc : foot l c ∈ D.ends := mem_ends_of_pair_eq D h1 (by simp; omega)
  have md : foot l d ∈ D.ends := mem_ends_of_pair_eq D h2 (by simp; omega)
  refine ⟨φ l a, φ l b, φ l c, φ l d, harc ⟨0, by decide⟩ a b ma mb hab,
    harc ⟨0, by decide⟩ b c mb mc hbc, harc ⟨0, by decide⟩ c d mc md hcd, ?_, ?_⟩
  · rw [← hφ, hσ, h1, hφ]
  · rw [← hφ, hσ, h2, hφ]

theorem PosVertex.of_isIso {S S' : JacobiDiagram Line Empty} (h : IsIso S S') (hp : PosVertex S) :
    PosVertex S' := by
  obtain ⟨σ, hσ, hv, -, φ, hφ, harc, -⟩ := h
  obtain ⟨v, k, a, b, c, hab, hbc, h0, h1, h2⟩ := hp
  obtain ⟨w, r, hw⟩ := hv v
  have ma : foot l a ∈ S.ends := mem_ends_of_pair_eq S h0 (by simp)
  have mb : foot l b ∈ S.ends := mem_ends_of_pair_eq S h1 (by simp)
  have mc : foot l c ∈ S.ends := mem_ends_of_pair_eq S h2 (by simp)
  refine ⟨w, k + r, φ l a, φ l b, φ l c, harc ⟨0, by decide⟩ a b ma mb hab,
    harc ⟨0, by decide⟩ b c mb mc hbc, ?_, ?_, ?_⟩
  · rw [← hw, hσ, h0, hφ]
  · rw [add_right_comm, ← hw, hσ, h1, hφ]
  · rw [add_right_comm, ← hw, hσ, h2, hφ]

theorem NegVertex.of_isIso {S S' : JacobiDiagram Line Empty} (h : IsIso S S') (hp : NegVertex S) :
    NegVertex S' := by
  obtain ⟨σ, hσ, hv, -, φ, hφ, harc, -⟩ := h
  obtain ⟨v, k, a, b, c, hab, hbc, h0, h1, h2⟩ := hp
  obtain ⟨w, r, hw⟩ := hv v
  have ma : foot l a ∈ S.ends := mem_ends_of_pair_eq S h0 (by simp)
  have mb : foot l b ∈ S.ends := mem_ends_of_pair_eq S h1 (by simp)
  have mc : foot l c ∈ S.ends := mem_ends_of_pair_eq S h2 (by simp)
  refine ⟨w, k + r, φ l a, φ l b, φ l c, harc ⟨0, by decide⟩ a b ma mb hab,
    harc ⟨0, by decide⟩ b c mb mc hbc, ?_, ?_, ?_⟩
  · rw [← hw, hσ, h0, hφ]
  · rw [add_right_comm, ← hw, hσ, h1, hφ]
  · rw [add_right_comm, ← hw, hσ, h2, hφ]

/-- A chord diagram of degree two has no half-edges besides four feet closed under the pairing. -/
theorem ends_eq_of_degree_two {D : JacobiDiagram Line Empty} (hc : D.IsChordDiagram)
    (hd : D.degree = 2) {F : Finset (HalfEdge Line Empty)} (hF : F ⊆ D.ends) (hcard : F.card = 4)
    (hpair : ∀ e ∈ F, D.pair e ∈ F) : D.ends = F := by
  have h1 : D.ends.filter (·.isInner) = ∅ := Finset.filter_eq_empty_iff.2 fun x hx => by
    obtain ⟨j, t, rfl⟩ := hc x hx; simp [HalfEdge.isInner]
  have h3 : D.ends.filter (!·.isInner) = D.ends := Finset.filter_true_of_mem fun x hx => by
    obtain ⟨j, t, rfl⟩ := hc x hx; simp [HalfEdge.isInner]
  simp only [JacobiDiagram.degree, h1, h3, Finset.card_empty] at hd
  refine Finset.Subset.antisymm (fun e he => ?_) hF
  by_contra hn
  have hne : D.pair e ≠ e := fun h => (D.pair_eq_self e).1 h he
  have hn' : D.pair e ∉ F := fun h => hn (by simpa [D.pair_pair] using hpair _ h)
  have hsub : insert e (insert (D.pair e) F) ⊆ D.ends := by
    intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact he
    · exact pair_mem D _ he
    · exact hF hx
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hn, Ne.symm hne]),
    Finset.card_insert_of_notMem hn', hcard] at this
  omega

/-- Whether the two chords `{x₁, y₁}` and `{x₂, y₂}` of a diagram of degree two cross. -/
theorem crossing_iff {D : JacobiDiagram Line Empty} {x1 y1 x2 y2 : ℕ}
    (h1 : D.pair (foot l x1) = foot l y1) (h2 : D.pair (foot l x2) = foot l y2)
    (hends : D.ends = {foot l x1, foot l y1, foot l x2, foot l y2}) :
    Crossing D ↔ (x1 < x2 ∧ x2 < y1 ∧ y1 < y2) ∨ (x1 < y2 ∧ y2 < y1 ∧ y1 < x2) ∨
      (y1 < x2 ∧ x2 < x1 ∧ x1 < y2) ∨ (y1 < y2 ∧ y2 < x1 ∧ x1 < x2) ∨
      (x2 < x1 ∧ x1 < y2 ∧ y2 < y1) ∨ (x2 < y1 ∧ y1 < y2 ∧ y2 < x1) ∨
      (y2 < x1 ∧ x1 < x2 ∧ x2 < y1) ∨ (y2 < y1 ∧ y1 < x2 ∧ x2 < x1) := by
  have h1' : D.pair (foot l y1) = foot l x1 := by rw [← h1, D.pair_pair]
  have h2' : D.pair (foot l y2) = foot l x2 := by rw [← h2, D.pair_pair]
  have key : ∀ s, D.pair (foot l s) = foot l (if s = x1 then y1 else if s = y1 then x1 else
      if s = x2 then y2 else if s = y2 then x2 else s) := by
    intro s
    split_ifs with e1 e2 e3 e4
    · rw [e1, h1]
    · rw [e2, h1']
    · rw [e3, h2]
    · rw [e4, h2']
    · exact (D.pair_eq_self _).2 (by rw [hends]; simp [e1, e2, e3, e4])
  constructor
  · rintro ⟨a, b, c, d, hab, hbc, hcd, p1, p2⟩
    rw [key] at p1 p2
    have q1 := (HalfEdge.foot.inj p1).2
    have q2 := (HalfEdge.foot.inj p2).2
    split_ifs at q1 q2 <;> omega
  · rintro (⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩ |
      ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩)
    · exact ⟨x1, x2, y1, y2, h, h', h'', h1, h2⟩
    · exact ⟨x1, y2, y1, x2, h, h', h'', h1, h2'⟩
    · exact ⟨y1, x2, x1, y2, h, h', h'', h1', h2⟩
    · exact ⟨y1, y2, x1, x2, h, h', h'', h1', h2'⟩
    · exact ⟨x2, x1, y2, y1, h, h', h'', h2, h1⟩
    · exact ⟨x2, y1, y2, x1, h, h', h'', h2, h1'⟩
    · exact ⟨y2, x1, x2, y1, h, h', h'', h2', h1⟩
    · exact ⟨y2, y1, x2, x1, h, h', h'', h2', h1'⟩

theorem swap_left {α : Type*} (i : DecidableEq α) (a b : α) : @Equiv.swap α i a b a = b :=
  @Equiv.swap_apply_left α i a b

theorem swap_right {α : Type*} (i : DecidableEq α) (a b : α) : @Equiv.swap α i a b b = a :=
  @Equiv.swap_apply_right α i a b

theorem swap_of_ne {α : Type*} (i : DecidableEq α) {a b x : α} (h1 : x ≠ a) (h2 : x ≠ b) :
    @Equiv.swap α i a b x = x :=
  @Equiv.swap_apply_of_ne_of_ne α i a b x h1 h2

theorem fin3_cases (k : Fin 3) : (k = 0 ∧ k + 1 = 1 ∧ k + 2 = 2) ∨ (k = 1 ∧ k + 1 = 2 ∧ k + 2 = 0) ∨
    (k = 2 ∧ k + 1 = 0 ∧ k + 2 = 1) := by
  revert k; decide

/-- One STU relation between chord diagrams of degree two on the line: either the two diagrams
have the same chords (the vertex of `S` carries a loop), or exactly one of them has crossing
chords, and which one is read from the order in which the three legs of `S` meet the line. -/
theorem crossing_stu {S T U : JacobiDiagram Line Empty} (h : IsSTU S T U)
    (hc : T.IsChordDiagram) (hd : T.degree = 2) (hcU : U.IsChordDiagram) (hdU : U.degree = 2) :
    (Crossing T ↔ Crossing U) ∧ ¬ PosVertex S ∧ ¬ NegVertex S ∨
    ¬ Crossing T ∧ Crossing U ∧ PosVertex S ∧ ¬ NegVertex S ∨
    Crossing T ∧ ¬ Crossing U ∧ ¬ PosVertex S ∧ NegVertex S := by
  obtain ⟨v, j, t, t', htt, hS, hfree, hrel, hT⟩ := h
  obtain rfl := line_comp j
  have hinj : ∀ {a b}, S.pair a = S.pair b → a = b := fun {a b} h => by
    rw [← S.pair_pair a, h, S.pair_pair]
  -- the only trivalent vertex of `S` is `v`
  have hnv : ∀ w k, w ≠ v → S.pair (inner w k) = inner w k := by
    intro w k hw
    by_contra hne
    have h := hT (inner w k)
    rw [if_neg (by simp), if_neg (by simp),
      if_neg (fun ⟨k', hk'⟩ => hw (HalfEdge.inner.inj hk').1)] at h
    have hm : inner w k ∈ T.ends := mem_ends_of_pair_ne T (by
      rw [h]
      split_ifs
      · simp
      · simp
      · exact hne)
    obtain ⟨j, s, hj⟩ := hc _ hm
    cases hj
  have hvert : ∀ {w k s}, S.pair (inner w k) = foot l s → w = v := by
    intro w k s hw
    by_contra hne
    rw [hnv w k hne] at hw
    cases hw
  by_cases hl : S.pair (inner v 1) = inner v 2
  · -- the loop: `T` and `U` have the same chords
    left
    have hTt : T.pair (foot l t) = foot l t' := by rw [hT, if_pos rfl, if_pos hl]
    have hTt' : T.pair (foot l t') = foot l t := by
      rw [hT, if_neg (by simp; omega), if_pos rfl, if_pos hl]
    have hUT : U.pair = T.pair := by
      funext e
      by_cases e1 : e = foot l t
      · have := hrel (foot l t')
        rw [swap_right _, hTt', swap_left _] at this
        rw [e1, this, hTt]
      · by_cases e2 : e = foot l t'
        · have := hrel (foot l t)
          rw [swap_left _, hTt, swap_right _] at this
          rw [e2, this, hTt']
        · have := hrel e
          rw [swap_of_ne _ e1 e2, swap_of_ne _] at this
          · exact this
          · exact fun h' => e2 (by rw [← T.pair_pair e, h', hTt])
          · exact fun h' => e1 (by rw [← T.pair_pair e, h', hTt'])
    refine ⟨by simp only [Crossing, hUT], ?_, ?_⟩
    · rintro ⟨w, k, a, b, c, -, -, p0, p1, p2⟩
      obtain rfl := hvert p0
      rcases fin3_cases k with ⟨-, e1, -⟩ | ⟨e0, -, -⟩ | ⟨-, -, e2⟩
      · rw [e1, hl] at p1; cases p1
      · rw [e0, hl] at p0; cases p0
      · rw [e2, hl] at p2; cases p2
    · rintro ⟨w, k, a, b, c, -, -, p0, p1, p2⟩
      obtain rfl := hvert p0
      rcases fin3_cases k with ⟨-, e1, -⟩ | ⟨e0, -, -⟩ | ⟨-, -, e2⟩
      · rw [e1, hl] at p2; cases p2
      · rw [e0, hl] at p0; cases p0
      · rw [e2, hl] at p1; cases p1
  · -- the tripod: the legs `1` and `2` of `v` end on the line, at `p1` and `p2`
    right
    have hTt : T.pair (foot l t) = S.pair (inner v 2) := by rw [hT, if_pos rfl, if_neg hl]
    have hTt' : T.pair (foot l t') = S.pair (inner v 1) := by
      rw [hT, if_neg (by simp; omega), if_pos rfl, if_neg hl]
    have mt : foot l t ∈ T.ends := mem_ends_of_pair_ne T (by
      rw [hTt, ← hS]
      exact fun h => absurd (HalfEdge.inner.inj (hinj h)).2 (by decide))
    have mt' : foot l t' ∈ T.ends := mem_ends_of_pair_ne T (by
      rw [hTt']
      intro h
      exact hfree t' htt le_rfl (mem_ends_of_pair_eq S h (by simp)))
    obtain ⟨j2, p2, hp2⟩ := hc _ (pair_mem T _ mt)
    obtain rfl := line_comp j2
    rw [hTt] at hp2
    obtain ⟨j1, p1, hp1⟩ := hc _ (pair_mem T _ mt')
    obtain rfl := line_comp j1
    rw [hTt'] at hp1
    rw [hp2] at hTt
    rw [hp1] at hTt'
    have n1 : p1 ≠ t := fun h => by
      rw [h, ← hS] at hp1
      exact absurd (HalfEdge.inner.inj (hinj hp1)).2 (by decide)
    have n2 : p2 ≠ t := fun h => by
      rw [h, ← hS] at hp2
      exact absurd (HalfEdge.inner.inj (hinj hp2)).2 (by decide)
    have n12 : p1 ≠ p2 := fun h => by
      rw [h, ← hp2] at hp1
      exact absurd (HalfEdge.inner.inj (hinj hp1)).2 (by decide)
    have f1 : ¬ (t < p1 ∧ p1 ≤ t') := fun h =>
      hfree p1 h.1 h.2 (mem_ends_of_pair_eq S hp1 (by simp))
    have f2 : ¬ (t < p2 ∧ p2 ≤ t') := fun h =>
      hfree p2 h.1 h.2 (mem_ends_of_pair_eq S hp2 (by simp))
    have hTp2 : T.pair (foot l p2) = foot l t := by rw [← hTt, T.pair_pair]
    have hTp1 : T.pair (foot l p1) = foot l t' := by rw [← hTt', T.pair_pair]
    have hUt' : U.pair (foot l t') = foot l p2 := by
      have := hrel (foot l t)
      rwa [swap_left _, hTt, swap_of_ne _ (by simp; omega) (by simp; omega)] at this
    have hUt : U.pair (foot l t) = foot l p1 := by
      have := hrel (foot l t')
      rwa [swap_right _, hTt', swap_of_ne _ (by simp; omega) (by simp; omega)] at this
    have hUp2 : U.pair (foot l p2) = foot l t' := by rw [← hUt', U.pair_pair]
    have hUp1 : U.pair (foot l p1) = foot l t := by rw [← hUt, U.pair_pair]
    have eT : T.ends = {foot l t, foot l p2, foot l t', foot l p1} := by
      refine ends_eq_of_degree_two hc hd ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact mt
        · exact mem_ends_of_pair_eq T hTt (by simp; omega)
        · exact mt'
        · exact mem_ends_of_pair_eq T hTt' (by simp; omega)
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;>
          simp <;> omega
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · rw [hTt]; simp
        · rw [hTp2]; simp
        · rw [hTt']; simp
        · rw [hTp1]; simp
    have eU : U.ends = {foot l t, foot l p1, foot l t', foot l p2} := by
      refine ends_eq_of_degree_two hcU hdU ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact mem_ends_of_pair_ne U (by rw [hUt]; simp; omega)
        · exact mem_ends_of_pair_eq U hUt (by simp; omega)
        · exact mem_ends_of_pair_ne U (by rw [hUt']; simp; omega)
        · exact mem_ends_of_pair_eq U hUt' (by simp; omega)
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;>
          simp <;> omega
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · rw [hUt]; simp
        · rw [hUp1]; simp
        · rw [hUt']; simp
        · rw [hUp2]; simp
    have cT := crossing_iff hTt hTt' eT
    have cU := crossing_iff hUt hUt' eU
    have pos : PosVertex S ↔ (t < p1 ∧ p1 < p2) ∨ (p1 < p2 ∧ p2 < t) ∨ (p2 < t ∧ t < p1) := by
      constructor
      · rintro ⟨w, k, a, b, c, hab, hbc, q0, q1, q2⟩
        obtain rfl := hvert q0
        rcases fin3_cases k with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
          rw [e0] at q0 <;> rw [e1] at q1 <;> rw [e2] at q2
        · have := (HalfEdge.foot.inj (hS.symm.trans q0)).2
          have := (HalfEdge.foot.inj (hp1.symm.trans q1)).2
          have := (HalfEdge.foot.inj (hp2.symm.trans q2)).2
          omega
        · have := (HalfEdge.foot.inj (hp1.symm.trans q0)).2
          have := (HalfEdge.foot.inj (hp2.symm.trans q1)).2
          have := (HalfEdge.foot.inj (hS.symm.trans q2)).2
          omega
        · have := (HalfEdge.foot.inj (hp2.symm.trans q0)).2
          have := (HalfEdge.foot.inj (hS.symm.trans q1)).2
          have := (HalfEdge.foot.inj (hp1.symm.trans q2)).2
          omega
      · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
        · exact ⟨v, 0, t, p1, p2, h, h', hS, hp1, hp2⟩
        · exact ⟨v, 1, p1, p2, t, h, h', hp1, hp2, hS⟩
        · exact ⟨v, 2, p2, t, p1, h, h', hp2, hS, hp1⟩
    have neg : NegVertex S ↔ (t < p2 ∧ p2 < p1) ∨ (p2 < p1 ∧ p1 < t) ∨ (p1 < t ∧ t < p2) := by
      constructor
      · rintro ⟨w, k, a, b, c, hab, hbc, q0, q2, q1⟩
        obtain rfl := hvert q0
        rcases fin3_cases k with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
          rw [e0] at q0 <;> rw [e1] at q1 <;> rw [e2] at q2
        · have := (HalfEdge.foot.inj (hS.symm.trans q0)).2
          have := (HalfEdge.foot.inj (hp1.symm.trans q1)).2
          have := (HalfEdge.foot.inj (hp2.symm.trans q2)).2
          omega
        · have := (HalfEdge.foot.inj (hp1.symm.trans q0)).2
          have := (HalfEdge.foot.inj (hp2.symm.trans q1)).2
          have := (HalfEdge.foot.inj (hS.symm.trans q2)).2
          omega
        · have := (HalfEdge.foot.inj (hp2.symm.trans q0)).2
          have := (HalfEdge.foot.inj (hS.symm.trans q1)).2
          have := (HalfEdge.foot.inj (hp1.symm.trans q2)).2
          omega
      · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
        · exact ⟨v, 0, t, p2, p1, h, h', hS, hp2, hp1⟩
        · exact ⟨v, 2, p2, p1, t, h, h', hp2, hp1, hS⟩
        · exact ⟨v, 1, p1, t, p2, h, h', hp1, hS, hp2⟩
    have hcase : (t < p1 ∧ p1 < p2) ∨ (p1 < p2 ∧ p2 < t) ∨ (p2 < t ∧ t < p1) ∨
        (t < p2 ∧ p2 < p1) ∨ (p2 < p1 ∧ p1 < t) ∨ (p1 < t ∧ t < p2) := by
      clear cT cU pos neg
      omega
    rcases hcase with h | h | h | h | h | h
    · exact Or.inl ⟨cT.not.2 (by clear cT cU pos neg; omega), cU.2 (by clear cT cU pos neg; omega),
        pos.2 (by clear cT cU pos neg; omega), neg.not.2 (by clear cT cU pos neg; omega)⟩
    · exact Or.inl ⟨cT.not.2 (by clear cT cU pos neg; omega), cU.2 (by clear cT cU pos neg; omega),
        pos.2 (by clear cT cU pos neg; omega), neg.not.2 (by clear cT cU pos neg; omega)⟩
    · exact Or.inl ⟨cT.not.2 (by clear cT cU pos neg; omega), cU.2 (by clear cT cU pos neg; omega),
        pos.2 (by clear cT cU pos neg; omega), neg.not.2 (by clear cT cU pos neg; omega)⟩
    · exact Or.inr ⟨cT.2 (by clear cT cU pos neg; omega), cU.not.2 (by clear cT cU pos neg; omega),
        pos.not.2 (by clear cT cU pos neg; omega), neg.2 (by clear cT cU pos neg; omega)⟩
    · exact Or.inr ⟨cT.2 (by clear cT cU pos neg; omega), cU.not.2 (by clear cT cU pos neg; omega),
        pos.not.2 (by clear cT cU pos neg; omega), neg.2 (by clear cT cU pos neg; omega)⟩
    · exact Or.inr ⟨cT.2 (by clear cT cU pos neg; omega), cU.not.2 (by clear cT cU pos neg; omega),
        pos.not.2 (by clear cT cU pos neg; omega), neg.2 (by clear cT cU pos neg; omega)⟩

open Classical in
/-- The crossing weight on the chord diagrams of degree two on the line: `1` when the two chords
cross, `0` when they do not. -/
noncomputable def crossWeight : (Line.ChordGenerator 2 →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun D => if Crossing D.1 then 1 else 0

/-- The crossing weight respects renaming and the four-term relation. -/
theorem crossWeight_chordRelations : chordRelations ℚ Line 2 ≤ LinearMap.ker crossWeight := by
  classical
  unfold chordRelations
  refine Submodule.span_le.2 fun x hx => ?_
  rcases hx with ⟨D, D', hiso, rfl⟩ | ⟨D, h4, rfl⟩
  · have h : Crossing D.1 ↔ Crossing D'.1 :=
      ⟨Crossing.of_isIso hiso, Crossing.of_isIso (isIso_equivalence.symm hiso)⟩
    simp [crossWeight, h]
  · obtain ⟨-, -, -, -, S, S', hS, h1, h2⟩ := h4
    have hp : PosVertex S ↔ PosVertex S' :=
      ⟨PosVertex.of_isIso hS, PosVertex.of_isIso (isIso_equivalence.symm hS)⟩
    have hn : NegVertex S ↔ NegVertex S' :=
      ⟨NegVertex.of_isIso hS, NegVertex.of_isIso (isIso_equivalence.symm hS)⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, crossWeight,
      Finsupp.linearCombination_single, one_smul]
    rcases crossing_stu h1 (D 0).2.1 (D 0).2.2 (D 1).2.1 (D 1).2.2 with
        ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
      rcases crossing_stu h2 (D 2).2.1 (D 2).2.2 (D 3).2.1 (D 3).2.2 with
        ⟨b1, b2, b3⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
    · simp [a1, b1]
    · exact absurd (hp.2 b3) a2
    · exact absurd (hn.2 b4) a3
    · exact absurd (hp.1 a3) b2
    · simp [a1, a2, b1, b2]
    · exact absurd (hp.1 a3) b3
    · exact absurd (hn.1 a4) b3
    · exact absurd (hn.1 a4) b4
    · simp [a1, a2, b1, b2]

/-- Non-degeneracy (4T is not STU without its trivalent term): in `A_2(X(1,0))` the diagram `seq`,
with its two chords side by side, is not the diagram `cross`, with its two chords crossing. The
weight that is `1` on the diagrams with crossing chords and `0` on the others respects renaming
and 4T, and tells them apart. Fails for the relator `D₁ - D₂ + D₃ - D₄`, which makes the two
diagrams of every STU pair equal.
Catalogue: qt-def-space-of-chord-diagrams-modulo-the-four-term-relation. -/
theorem mk_seqD_ne_mk_crossD :
    (Submodule.Quotient.mk (.single (gen seqD (isChordDiagram_of_ends rfl) (by decide)) 1) :
        Line.ChordModule ℚ 2) ≠
      Submodule.Quotient.mk (.single (gen crossD (isChordDiagram_of_ends rfl) (by decide)) 1) := by
  classical
  intro h
  rw [Submodule.Quotient.eq] at h
  have h0 := crossWeight_chordRelations h
  have hs : ¬ Crossing seqD :=
    (crossing_iff (D := seqD) (x1 := 0) (y1 := 1) (x2 := 2) (y2 := 3) (by simp [seqD, fourFeet])
      (by simp [seqD, fourFeet]) rfl).not.2 (by omega)
  have hx : Crossing crossD :=
    ⟨0, 1, 2, 3, by decide, by decide, by decide, by simp [crossD, fourFeet],
      by simp [crossD, fourFeet]⟩
  simp [crossWeight, gen, hs, hx] at h0

/-- Non-instance: the tripod (a trivalent vertex) is not a chord diagram. Fails if a chord diagram
only needs some foot.
Catalogue: qt-def-space-of-chord-diagrams-modulo-the-four-term-relation. -/
theorem tripod_not_isChordDiagram : ¬ tripod.IsChordDiagram := fun h => by
  obtain ⟨j, t, h⟩ := h (inner 0 0) (by simp [tripod])
  cases h

/-- The chord `{0, 1}` on the line. -/
def chordL : JacobiDiagram Line Empty :=
  chordAt (foot l 0) (foot l 1) (by simp) rfl rfl

theorem chordL_isChordDiagram : chordL.IsChordDiagram := fun e he => by
  simp only [chordL, chordAt, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> exact ⟨_, _, rfl⟩

/-- The chord `{0, 1}` as a generator of `A_1(X(1,0))`. -/
def chordG : Line.ChordGenerator 1 := ⟨chordL, chordL_isChordDiagram, by decide⟩

/-- Value (degree of a generator): the chord `{0, 1}` on the line, with its two feet, is a generator
of degree one, so the degree of a generator counts its chords and not its feet. Fails if the
generators of degree `n` are the chord diagrams with twice the degree equal to `n`.
Catalogue: qt-def-space-of-chord-diagrams-modulo-the-four-term-relation. -/
theorem exists_chordGenerator_one :
    ∃ D : Line.ChordGenerator 1, D.1.ends = {foot l 0, foot l 1} := ⟨chordG, rfl⟩

/-- 1T: the chord joining adjacent points is isolated, so it vanishes in `A'_1(X(1,0))`. Fails if
1T is dropped from `A'` or imposed on the diagrams without an isolated chord.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem chordL_eq_zero :
    (Submodule.Quotient.mk (.single chordG 1) : Line.FramingFreeChordModule ℚ 1) = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right (Submodule.subset_span
    ⟨chordG, ⟨l, 0, 1, by omega, by simp [chordG, chordL, chordAt, Equiv.swap_apply_left],
      Or.inl fun s h1 h2 => by omega⟩, rfl⟩))

/-- Non-instance (1T): in `cross = {0, 2}, {1, 3}` no chord is isolated. Fails if ⸢isolated⸣ drops
the adjacency of the two feet.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem crossD_not_hasIsolatedChord : ¬ crossD.HasIsolatedChord := by
  rintro ⟨j, t, t', htt, hp, hb⟩
  obtain rfl := line_comp j
  obtain hb | ⟨hc, -⟩ := hb
  swap
  · exact absurd hc (by simp [l])
  have key : t + 1 < t' ∧ t + 1 ≤ 3 := by
    rcases t with _ | _ | _ | _ | t <;> simp [crossD, fourFeet] at hp <;> omega
  apply hb (t + 1) (by omega) key.1
  have : t + 1 = 1 ∨ t + 1 = 2 ∨ t + 1 = 3 := by omega
  rcases this with h | h | h <;> rw [h] <;> simp [crossD]

@[simp] theorem mapComponents_foot {X X' : TangleSkeleton} (ψ : Fin X.circles ⊕ Fin X.arcs ≃
    Fin X'.circles ⊕ Fin X'.arcs) (j : Fin X.circles ⊕ Fin X.arcs) (t : ℕ) :
    HalfEdge.mapComponents (Y := Empty) ψ (foot j t) = foot (ψ j) t := rfl

/-- The circle of `X(0,1)`. -/
def c : Fin (linesCircles 0 1).circles ⊕ Fin (linesCircles 0 1).arcs := .inl ⟨0, by decide⟩

theorem close_l : closeLineEquiv 0 0 0 l = c := by decide

/-- The pairing `{0, 5}, {1, 3}, {2, 4}`. -/
def wrapPair (i : ℕ) : ℕ :=
  if i = 0 then 5 else if i = 5 then 0 else if i = 1 then 3 else if i = 3 then 1 else
  if i = 2 then 4 else if i = 4 then 2 else i

/-- The chords `{0, 5}, {1, 3}, {2, 4}`: only `{0, 5}` joins adjacent points, `5` and `0`, and
only on a circle. -/
def wrapCD : LinearChordDiagram where
  degree := 3
  pair := wrapPair
  pair_pair i := by
    by_cases h : i < 6
    · interval_cases i <;> decide
    · have hi : wrapPair i = i := by unfold wrapPair; split_ifs <;> omega
      rw [hi, hi]
  pair_eq_self i := by
    show wrapPair i = i ↔ 2 * 3 ≤ i
    by_cases h : i < 6
    · interval_cases i <;> decide
    · have hi : wrapPair i = i := by unfold wrapPair; split_ifs <;> omega
      simp only [hi, true_iff]; omega

/-- 1T on a circle: the wrap-around chord `{0, 5}` of `{0, 5}, {1, 3}, {2, 4}` on the circle of
`X(0,1)` is isolated (no foot outside `[0, 5]`), though no chord has adjacent feet `t < t'` with
none between. Fails if the wrap-around case is dropped or not confined to circles' wrap.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem hasIsolatedChord_wrap : (wrapCD.toJacobiDiagram c).HasIsolatedChord := by
  refine ⟨c, 0, 5, by omega, by simp [LinearChordDiagram.toJacobiDiagram, wrapCD, wrapPair],
    Or.inr ⟨rfl, fun s hs h => ?_⟩⟩
  simp only [LinearChordDiagram.toJacobiDiagram, wrapCD, Finset.mem_image, Finset.mem_range,
    HalfEdge.foot.injEq, true_and] at h
  obtain ⟨a, ha, rfl⟩ := h
  omega

/-- Characterisation: closing the line of `X(1,0)` sends the chord `{0, 1}` to the chord `{0, 1}`
on the circle of `X(0,1)`. Fails if the carried diagram forgets the chords.
Catalogue: qt-con-closing-a-line-into-a-circle-a-p-q-a-p-1-q-1. -/
theorem close_chordL : chordL.mapComponents (closeLineEquiv 0 0 0) =
    chordAt (foot c 0) (foot c 1) (by simp) rfl rfl := by
  refine JacobiDiagram.ext ?_ (funext fun e => ?_)
  · simp [JacobiDiagram.mapComponents, chordL, chordAt, close_l]
  · change HalfEdge.mapComponents _ (Equiv.swap _ _ ((HalfEdge.mapComponents _).symm e)) = _
    rw [← Equiv.trans_apply, ← Equiv.trans_apply, ← Equiv.trans_assoc,
      Equiv.symm_trans_swap_trans]
    simp [chordAt, close_l]

/-- Characterisation: closing line `1` of `X(2,0)` makes it the circle and keeps line `0`; closing
line `0` renumbers line `1` as line `0`. Fails if the closed line is not the one numbered `i`.
Catalogue: qt-con-closing-a-line-into-a-circle-a-p-q-a-p-1-q-1. -/
theorem closeLineEquiv_renumber :
    closeLineEquiv 1 0 1 (.inr ⟨1, by decide⟩) = .inl ⟨0, by decide⟩ ∧
    closeLineEquiv 1 0 1 (.inr ⟨0, by decide⟩) = .inr ⟨0, by decide⟩ ∧
    closeLineEquiv 1 0 0 (.inr ⟨1, by decide⟩) = .inr ⟨0, by decide⟩ := by decide

/-- The chord `{0, 1}` on the circle of `X(0,1)`, a generator of `A_1(X(0,1))`. -/
def chordCG : (linesCircles 0 1).ChordGenerator 1 :=
  ⟨chordAt (foot c 0) (foot c 1) (by simp) rfl rfl, fun e he => by
    simp only [chordAt, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact ⟨_, _, rfl⟩, by decide⟩

/-- On free modules, closing the line sends the chord `{0, 1}` on the line to the chord on
the circle. Fails for a map that forgets or kills diagrams.
Catalogue: qt-con-closing-a-line-into-a-circle-a-p-q-a-p-1-q-1. -/
theorem closeLine_chordG : closeLine ℚ 0 0 0 1 (.single chordG 1) = .single chordCG 1 := by
  rw [closeLine, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact congrArg (Finsupp.single · 1) (Subtype.ext close_chordL)

/-- The induced map `A_1(1,0) → A_1(0,1)` sends the class of the chord to the class of the
chord on the circle. Fails for a map on quotients not induced by `closeLine`.
Catalogue: qt-con-closing-a-line-into-a-circle-a-p-q-a-p-1-q-1. -/
theorem closeLineMap_chordG
    (h : chordRelations ℚ _ 1 ≤ (chordRelations ℚ _ 1).comap (closeLine ℚ 0 0 0 1)) :
    closeLineMap ℚ 0 0 0 1 h (Submodule.Quotient.mk (.single chordG 1)) =
      Submodule.Quotient.mk (.single chordCG 1) := by
  rw [closeLineMap, Submodule.mapQ_apply, closeLine_chordG]

/-- Dictionary: line `k` of `X(p,q)` starts at `(k, false)`, the point `k` of the bottom line, and
ends at `(k, true)`, the point `k` of the top line. Fails if the two ends of a line are swapped.
Catalogue: qt-def-space-of-chord-diagrams-modulo-the-four-term-relation. -/
theorem linesCircles_ends (p q : ℕ) (k : Fin p) :
    (linesCircles p q).ends (k, false) = .inr k ∧ (linesCircles p q).ends (k, true) = .inl k :=
  ⟨rfl, rfl⟩

/-- Closing the line with no hypothesis, `A_1(1,0) → A_1(0,1)` sends the class of the
chord to the class of the chord on the circle. Fails for a map on quotients not induced by
`closeLine`, or for the zero map.
Catalogue: qt-con-closing-a-line-into-a-circle-a-p-q-a-p-1-q-1. -/
theorem closeLineChordMap_chordG :
    closeLineChordMap ℚ 0 0 0 1 (Submodule.Quotient.mk (.single chordG 1)) =
      Submodule.Quotient.mk (.single chordCG 1) :=
  closeLineMap_chordG _

/-- Non-degeneracy: closing the line of `X(1,0)` is not the zero map on `A_1`. Fails for the zero
map.
Catalogue: qt-con-closing-a-line-into-a-circle-a-p-q-a-p-1-q-1. -/
theorem closeLineChordMap_ne_zero :
    ∃ x : (linesCircles 1 0).ChordModule ℚ 1, closeLineChordMap ℚ 0 0 0 1 x ≠ 0 :=
  ⟨_, fun h => mk_ne_zero _ 1 chordCG ((closeLineMap_chordG _).symm.trans h)⟩

/-- On `A(1,0) = ⊕_n A_n(1,0)`, closing the line sends the chord in degree `1` to the chord
on the circle in degree `1`. Fails for a map that moves degrees or kills diagrams.
Catalogue: qt-con-closing-a-line-into-a-circle-a-p-q-a-p-1-q-1. -/
theorem gradedCloseLineMap_chordG :
    gradedCloseLineMap ℚ 0 0 0 (DirectSum.lof ℚ ℕ _ 1 (Submodule.Quotient.mk (.single chordG 1))) =
      DirectSum.lof ℚ ℕ _ 1 (Submodule.Quotient.mk (.single chordCG 1)) := by
  rw [gradedCloseLineMap, DirectSum.lmap_lof, closeLineChordMap_chordG]

/-- Non-degeneracy: closing the line is not the zero map on `A(1,0)`. Fails for the zero map.
Catalogue: qt-con-closing-a-line-into-a-circle-a-p-q-a-p-1-q-1. -/
theorem gradedCloseLineMap_ne_zero :
    ∃ x : (linesCircles 1 0).GradedChordModule ℚ, gradedCloseLineMap ℚ 0 0 0 x ≠ 0 :=
  ⟨DirectSum.lof ℚ ℕ _ 1 (Submodule.Quotient.mk (.single chordG 1)), fun h =>
    mk_ne_zero _ 1 chordCG (by
    have h1 := congrArg (fun y => y 1) h
    simp only [gradedCloseLineMap, DirectSum.lmap_lof, DirectSum.lof_apply,
      DirectSum.zero_apply] at h1
    rwa [closeLineChordMap_chordG] at h1)⟩

/-- On the completion `Â(1,0)`, closing the line sends the chord in degree `1` to the chord
on the circle in degree `1`. Fails for a map that moves degrees or kills diagrams.
Catalogue: qt-con-closing-a-line-into-a-circle-a-p-q-a-p-1-q-1. -/
theorem completedCloseLineMap_chordG :
    completedCloseLineMap ℚ 0 0 0
      (Pi.single (M := fun n => (linesCircles 1 0).ChordModule ℚ n) 1
        (Submodule.Quotient.mk (.single chordG 1))) 1 =
      Submodule.Quotient.mk (.single chordCG 1) := by
  rw [completedCloseLineMap, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Pi.single_eq_same, closeLineChordMap_chordG]

/-- Non-degeneracy: closing the line is not the zero map on `Â(1,0)`. Fails for the zero map.
Catalogue: qt-con-closing-a-line-into-a-circle-a-p-q-a-p-1-q-1. -/
theorem completedCloseLineMap_ne_zero :
    ∃ x : (linesCircles 1 0).CompletedChordModule ℚ, completedCloseLineMap ℚ 0 0 0 x ≠ 0 :=
  ⟨Pi.single (M := fun n => (linesCircles 1 0).ChordModule ℚ n) 1
      (Submodule.Quotient.mk (.single chordG 1)), fun h => mk_ne_zero _ 1 chordCG (by
    have h1 := congrFun h 1
    rwa [completedCloseLineMap, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Pi.single_eq_same, closeLineChordMap_chordG] at h1)⟩

/-- Agreement with `LinearChordDiagram.concat` on one line: `D · E` is `D` then `E`. Fails for the
opposite product (`E` first).
Catalogue: qt-con-algebra-of-chord-diagrams-on-p-lines. -/
theorem isConcat_toJacobiDiagram (C C' : LinearChordDiagram) :
    (C.toJacobiDiagram l).IsConcat (C'.toJacobiDiagram l) ((C.concat C').toJacobiDiagram l) := by
  refine ⟨2 * C.degree, ?_, ?_, ?_⟩
  · rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) <;>
      simp [LinearChordDiagram.toJacobiDiagram, HalfEdge.moveOn]
  · rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
    · rfl
    · exact y.elim
    · obtain rfl := line_comp j
      simp [LinearChordDiagram.toJacobiDiagram, LinearChordDiagram.concat, HalfEdge.moveOn, line_eq]
  · rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) h
    · rfl
    · exact y.elim
    · obtain rfl := line_comp j
      have ht : t < 2 * C.degree := by
        by_contra hn
        exact h (.foot _ (t - 2 * C.degree)) (congrArg _ (Nat.sub_add_cancel (not_lt.1 hn)))
      simp [LinearChordDiagram.toJacobiDiagram, LinearChordDiagram.concat, line_eq, ht]

theorem isUnionOfComponents_ends {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) :
    D.IsUnionOfComponents D.ends := ⟨subset_rfl, pair_mem D, D.inner_mem⟩

theorem isUnionOfComponents_empty {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) :
    D.IsUnionOfComponents ∅ := ⟨by simp, by simp, by simp⟩

theorem restrict_of_eq_ends {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) (S h)
    (hS : ∀ e, e ∈ S ↔ e ∈ D.ends) : D.restrict S h = D := by
  obtain rfl : S = D.ends := Finset.ext hS
  refine JacobiDiagram.ext rfl (funext fun e => ?_)
  simp only [JacobiDiagram.restrict]
  split_ifs with he
  · rfl
  · exact ((D.pair_eq_self e).2 he).symm

theorem restrict_of_eq_empty {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) (S h)
    (hS : ∀ e, e ∉ S) : D.restrict S h = emptyD X Y := by
  obtain rfl : S = ∅ := Finset.ext fun e => by simp [hS e]
  exact JacobiDiagram.ext rfl (funext fun e => by simp [JacobiDiagram.restrict, emptyD])

open Classical in
theorem restrict_sdiff_self {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) (h) :
    D.restrict (D.ends \ D.ends) h = emptyD X Y :=
  restrict_of_eq_empty _ _ _ fun e he => by simp at he

/-- The strut with legs of colours `0` and `1`. -/
def strut2 : JacobiDiagram (.twist 0) (Fin 2) := chordAt (leg 0 0) (leg 1 0) (by simp) rfl rfl

/-- Instance: the two-coloured strut is a `2`-coloured Jacobi diagram. Fails if the condition
asks for a trivalent vertex or forbids univalent ones.
Catalogue: qt-def-jacobi-diagram-2. -/
theorem strut2_isBoundaryConnected : strut2.IsBoundaryConnected := fun e he => by
  simp only [strut2, chordAt, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> exact ⟨_, rfl, .refl⟩

/-- The pairing of the vacuum theta graph. -/
def thetaPair {Y : Type*} : HalfEdge (.twist 0) Y → HalfEdge (.twist 0) Y
  | .inner 0 k => .inner 1 k
  | .inner 1 k => .inner 0 k
  | e => e

/-- The vacuum theta graph (two trivalent vertices joined by three edges). -/
def theta (Y : Type*) [DecidableEq Y] : JacobiDiagram (.twist 0) Y where
  ends := {inner 0 0, inner 0 1, inner 0 2, inner 1 0, inner 1 1, inner 1 2}
  pair := thetaPair
  pair_pair := by rintro (⟨_ | _ | v, k⟩ | _ | _) <;> rfl
  pair_eq_self := by
    rintro (⟨_ | _ | v, k⟩ | _ | _) <;> (try fin_cases k) <;> simp [thetaPair]
  inner_mem := by rintro (_ | _ | v) k k' h <;> fin_cases k' <;> simp_all

/-- Non-instance: the vacuum theta graph (no univalent vertex) is no coloured Jacobi diagram. Fails
without the univalent-vertex-per-component condition.
Catalogue: qt-def-jacobi-diagram-2. -/
theorem coloured_ne_theta (p : ℕ) (D : ColouredJacobiDiagram p) : D.1 ≠ theta (Fin p) := by
  intro hD
  have h := D.2
  rw [hD] at h
  obtain ⟨e', he', hr⟩ := h (inner 0 0) (by simp [theta])
  suffices ∀ e, Relation.ReflTransGen (fun a b => b = (theta (Fin p)).pair a ∨
      ∃ v k k', a = inner v k ∧ b = inner v k') (inner 0 0) e → e.isInner = true by
    simp [this e' hr] at he'
  intro e hr
  induction hr with
  | refl => rfl
  | @tail b c _ hbc ih =>
    rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
    · rcases b with ⟨_ | _ | v, k⟩ | _ | _ <;> simp_all [theta, thetaPair, HalfEdge.isInner]
    · rfl

/-- Characterisation: `transport` is the basis vector of the renamed diagram whenever that exists.
Fails if the renamed diagram is chosen without matching the pairing.
Catalogue: qt-con-symmetrization-map-2. -/
theorem transport_eq {X X' : TangleSkeleton} {Y Y' : Type*} (f : HalfEdge X Y → HalfEdge X' Y')
    (D : JacobiDiagram X Y) (D' : JacobiDiagram X' Y') (hf : Set.InjOn f D.ends)
    (hE : ∀ e, e ∈ D'.ends ↔ ∃ a ∈ D.ends, f a = e)
    (hp : ∀ e ∈ D.ends, D'.pair (f e) = f (D.pair e)) : transport ℚ f D = .single D' 1 := by
  classical
  have : Nonempty (HalfEdge X Y) := ⟨.inner 0 0⟩
  have hD' : D'.ends = D.ends.image f ∧
      ∀ e ∈ D.ends.image f, D'.pair e = f (D.pair (Function.invFunOn f D.ends e)) := by
    refine ⟨Finset.ext fun e => by rw [Finset.mem_image]; exact hE e, fun e he => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
    have h := Function.invFunOn_pos (f := f) (s := (D.ends : Set (HalfEdge X Y))) ⟨a, ha, rfl⟩
    rw [hf h.1 ha h.2]
    exact hp a ha
  have hex : ∃ D'' : JacobiDiagram X' Y', D''.ends = D.ends.image f ∧
      ∀ e ∈ D.ends.image f, D''.pair e = f (D.pair (Function.invFunOn f D.ends e)) := ⟨D', hD'⟩
  unfold transport ofPairing
  rw [dif_pos hex]
  obtain ⟨k1, k2⟩ := hex.choose_spec
  obtain ⟨h1, h2⟩ := hD'
  congr 1
  refine JacobiDiagram.ext (k1.trans h1.symm) (funext fun e => ?_)
  by_cases he : e ∈ D.ends.image f
  · rw [k2 e he, h2 e he]
  · rw [(hex.choose.pair_eq_self e).2 (by rw [k1]; exact he),
      (D'.pair_eq_self e).2 (by rw [h1]; exact he)]

/-- The strut with both legs of colour `0`. -/
def strut1 : JacobiDiagram (.twist 0) (Fin 1) := chordAt (leg 0 0) (leg 0 1) (by simp) rfl rfl

/-- Characterisation: the legs of colour `0` of the one-coloured strut are `0` and `1`. Fails if
`legIndices` does not read the legs off the diagram.
Catalogue: qt-con-symmetrization-map-2. -/
theorem legIndices_strut1 (y : Fin 1) : strut1.legIndices y = {0, 1} := by
  obtain rfl : y = 0 := Subsingleton.elim _ _
  ext n; simp [legIndices, strut1, chordAt]

/-- `χ_1` sends the strut of one colour to the chord on the line (the average of the two
orderings of its legs, which give the same diagram). Fails for the sum in place of the average.
Catalogue: qt-con-symmetrization-map-2. -/
theorem symmetrization_strut1 :
    colouredSymmetrization ℚ 1 (.single strut1 1) = .single chordL 1 := by
  have key : ∀ n ∈ strut1.legIndices 0, n = 0 ∨ n = 1 := fun n hn => by
    rw [legIndices_strut1] at hn; simpa using hn
  have h0 : (0 : ℕ) ∈ strut1.legIndices 0 := by simp [legIndices_strut1]
  have h1 : (1 : ℕ) ∈ strut1.legIndices 0 := by simp [legIndices_strut1]
  have p0 : strut1.pair (leg 0 0) = leg 0 1 := Equiv.swap_apply_left _ _
  have p1 : strut1.pair (leg 0 1) = leg 0 0 := Equiv.swap_apply_right _ _
  have hs : strut1.ends = {leg 0 0, leg 0 1} := rfl
  have hτ : ∀ τ : ∀ y, Equiv.Perm (strut1.legIndices y),
      transport ℚ (strut1.attachColoured τ) strut1 = .single chordL 1 := by
    intro τ
    have hab : (τ 0 ⟨0, h0⟩).1 ≠ (τ 0 ⟨1, h1⟩).1 := fun h => by
      have := (τ 0).injective (Subtype.ext h); simp at this
    have ha := key _ (τ 0 ⟨0, h0⟩).2
    have hb := key _ (τ 0 ⟨1, h1⟩).2
    have f0 : strut1.attachColoured τ (leg 0 0) = foot l (τ 0 ⟨0, h0⟩).1 := by
      show foot _ (dite _ _ _) = _
      rw [dif_pos h0]; exact congrArg (foot · _) (line_comp _)
    have f1 : strut1.attachColoured τ (leg 0 1) = foot l (τ 0 ⟨1, h1⟩).1 := by
      show foot _ (dite _ _ _) = _
      rw [dif_pos h1]; exact congrArg (foot · _) (line_comp _)
    generalize (τ 0 ⟨0, h0⟩).1 = a at hab ha f0
    generalize (τ 0 ⟨1, h1⟩).1 = b at hab hb f1
    apply transport_eq
    · intro x hx y hy hxy
      simp only [hs, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | rfl | (rw [f0, f1] at hxy; exact absurd (HalfEdge.foot.inj hxy).2 hab) |
          (rw [f0, f1] at hxy; exact absurd (HalfEdge.foot.inj hxy).2.symm hab)
    · intro x
      rw [hs]
      simp only [chordL, chordAt, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
        exists_eq_left, f0, f1]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl hab | (constructor <;> rintro (rfl | rfl) <;> simp)
    · intro e he
      rw [hs] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · rw [p0, f0, f1]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first | exact absurd rfl hab | exact Equiv.swap_apply_left _ _ |
            exact Equiv.swap_apply_right _ _
      · rw [p1, f0, f1]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first | exact absurd rfl hab | exact Equiv.swap_apply_left _ _ |
            exact Equiv.swap_apply_right _ _
  rw [colouredSymmetrization, Finsupp.linearCombination_single, one_smul]
  simp only [hτ, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_perm,
    Fintype.card_coe, legIndices_strut1, Fin.prod_univ_one]
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  norm_num

theorem strut1_isBoundaryConnected : strut1.IsBoundaryConnected := fun e he => by
  simp only [strut1, chordAt, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> exact ⟨_, rfl, .refl⟩

/-- `χ_1 : B(1) → A(1)` sends the class of the strut to the class of the chord. Fails for
a map on quotients not induced by `colouredSymmetrization`.
Catalogue: qt-con-symmetrization-map-2. -/
theorem symmetrizationMap_strut1 (h : Submodule.span ℚ {r | Relator ℚ true r} ≤
      (Submodule.span ℚ {r | Relator ℚ true r}).comap (colouredSymmetrization ℚ 1)) :
    symmetrizationMap ℚ 1 h ⟨Submodule.Quotient.mk (.single strut1 1),
      Submodule.subset_span ⟨strut1, strut1_isBoundaryConnected, rfl⟩⟩ =
      Submodule.Quotient.mk (.single chordL 1) := by
  rw [symmetrizationMap, LinearMap.domRestrict_apply, Submodule.mapQ_apply,
    symmetrization_strut1]

/-- The transposition of the two legs of the one-coloured strut. -/
def swapLegs : ∀ y, Equiv.Perm (strut1.legIndices y) := fun y =>
  Equiv.swap ⟨0, by simp [legIndices_strut1]⟩ ⟨1, by simp [legIndices_strut1]⟩

/-- Characterisation: attaching the strut along the transposition puts leg `0` at position `1`.
Fails if the legs are attached at their own indices, ignoring the ordering `τ`.
Catalogue: qt-con-symmetrization-map-2. -/
theorem attachColoured_swapLegs : strut1.attachColoured swapLegs (leg 0 0) = foot l 1 := by
  have h0 : (0 : ℕ) ∈ strut1.legIndices 0 := by simp [legIndices_strut1]
  show foot _ (dite _ _ _) = _
  rw [dif_pos h0]
  exact congrArg₂ foot (line_comp _) (by simp [swapLegs])

/-- Degenerate: `χ_p(∅) = ∅` (no legs, one ordering, coefficient `1`). Fails if the empty diagram
is sent to `0` or the normalisation is not `1 / ∏ k_y!`.
Catalogue: qt-con-symmetrization-map-2. -/
theorem colouredSymmetrization_empty (p : ℕ) :
    colouredSymmetrization ℚ p (.single (emptyD _ _) 1) = .single (emptyD _ Empty) 1 := by
  have hl : ∀ y, (emptyD (.twist 0) (Fin p)).legIndices y = ∅ := fun y => by
    ext n; simp [legIndices, emptyD]
  have ht : ∀ τ, transport ℚ ((emptyD (.twist 0) (Fin p)).attachColoured τ) (emptyD _ _) =
      .single (emptyD _ Empty) 1 := fun τ =>
    transport_eq _ _ _ (by simp [emptyD]) (by simp [emptyD]) (by simp [emptyD])
  rw [colouredSymmetrization, Finsupp.linearCombination_single, one_smul]
  simp [ht, hl]

/-- The chord joining line `0` to line `1` of `X(2,0)`. -/
def chord2 : JacobiDiagram (linesCircles 2 0) Empty :=
  chordAt (foot (.inr ⟨0, by decide⟩) 0) (foot (.inr ⟨1, by decide⟩) 0) (by simp) rfl rfl

/-- Test (`p = 2`): `χ_2` sends the strut with legs of colours `0` and `1` to the chord joining
line `0` to line `1`, with coefficient `1`: colour `y` goes to line `y`. Fails if colours are
attached to the wrong lines, or all to one line.
Catalogue: qt-con-symmetrization-map-2. -/
theorem symmetrization_strut2 :
    colouredSymmetrization ℚ 2 (.single strut2 1) = .single chord2 1 := by
  have hl : ∀ y, strut2.legIndices y = {0} := fun y => by
    fin_cases y <;> ext n <;> simp [legIndices, strut2, chordAt]
  have hs : strut2.ends = {leg 0 0, leg 1 0} := rfl
  have hτ : ∀ τ, transport ℚ (strut2.attachColoured τ) strut2 = .single chord2 1 := by
    intro τ
    have hsub : ∀ y, ∀ n ∈ strut2.legIndices y, n = 0 := fun y n hn => by
      rw [hl] at hn; simpa using hn
    have hv : ∀ y (h : (0 : ℕ) ∈ strut2.legIndices y), (τ y ⟨0, h⟩).1 = 0 := fun y h =>
      hsub y _ (τ y ⟨0, h⟩).2
    have f0 : strut2.attachColoured τ (leg 0 0) = foot (.inr ⟨0, by decide⟩) 0 := by
      show foot _ (dite _ _ _) = _
      rw [dif_pos (by rw [hl]; simp), hv]; rfl
    have f1 : strut2.attachColoured τ (leg 1 0) = foot (.inr ⟨1, by decide⟩) 0 := by
      show foot _ (dite _ _ _) = _
      rw [dif_pos (by rw [hl]; simp), hv]; rfl
    apply transport_eq
    · intro x hx y hy hxy
      simp only [hs, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | rfl | (rw [f0, f1] at hxy; simp at hxy)
    · intro x
      simp only [hs, chord2, chordAt, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
        exists_eq_left, f0, f1]
      exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
    · intro e he
      simp only [hs, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · rw [show strut2.pair (leg 0 0) = leg 1 0 from Equiv.swap_apply_left _ _, f0, f1]
        exact Equiv.swap_apply_left _ _
      · rw [show strut2.pair (leg 1 0) = leg 0 0 from Equiv.swap_apply_right _ _, f0, f1]
        exact Equiv.swap_apply_right _ _
  rw [colouredSymmetrization, Finsupp.linearCombination_single, one_smul]
  simp [hτ, hl]

/-- Degenerate: `1` (the empty diagram, the only one with the empty intersection graph) is
in `A^M`. Fails if `mk` does not send the empty diagram to `1`, or `A^M` asks less than isomorphic
intersection graphs.
Catalogue: qt-def-subspace-a-m-of-chord-diagrams-determined-by-their-intersect. -/
theorem one_mem_intersectionDetermined :
    (1 : ReducedChordDiagramAlgebra ℚ) ∈
      ReducedChordDiagramAlgebra.intersectionDetermined ℚ := by
  have h1 : ReducedChordDiagramAlgebra.mk ℚ LinearChordDiagram.empty = 1 := by
    rw [ReducedChordDiagramAlgebra.mk, LinearChordDiagram.of_empty, map_one]
  rw [← h1]
  refine Submodule.subset_span ⟨_, rfl, fun E ⟨f⟩ => ?_⟩
  have hd : E.degree = 0 := by
    by_contra hd
    have h0 : E.pair 0 ≠ 0 := fun h => by have := (E.pair_eq_self 0).1 h; omega
    obtain ⟨i, hi⟩ := f.symm ⟨0, Nat.pos_of_ne_zero h0⟩
    exact absurd hi (lt_irrefl _)
  congr 1
  exact LinearChordDiagram.ext hd (funext fun i => (E.pair_eq_self i).2 (by omega))

/-- The pairing `{0, 2}, {1, 3}`. -/
def crossPair (i : ℕ) : ℕ :=
  if i = 0 then 2 else if i = 2 then 0 else if i = 1 then 3 else if i = 3 then 1 else i

/-- Two crossed chords `{0, 2}, {1, 3}`. -/
def crossCD : LinearChordDiagram where
  degree := 2
  pair := crossPair
  pair_pair i := by
    by_cases h : i < 4
    · interval_cases i <;> decide
    · have hi : crossPair i = i := by unfold crossPair; split_ifs <;> omega
      rw [hi, hi]
  pair_eq_self i := by show crossPair i = i ↔ 2 * 2 ≤ i; unfold crossPair; split_ifs <;> omega

/-- Characterisation: two crossing chords are the only diagram with intersection graph `K₂`, so
their class is in `A^M`. Fails if the intersection graph joins nested rather than crossing chords.
Catalogue: qt-def-subspace-a-m-of-chord-diagrams-determined-by-their-intersect. -/
theorem crossCD_mem_intersectionDetermined :
    ReducedChordDiagramAlgebra.mk ℚ crossCD ∈
      ReducedChordDiagramAlgebra.intersectionDetermined ℚ := by
  refine Submodule.subset_span ⟨_, rfl, fun E ⟨f⟩ => ?_⟩
  have hv : ∀ v : {i // i < crossCD.pair i}, v.1 = 0 ∨ v.1 = 1 := by
    rintro ⟨i, hi⟩
    show i = 0 ∨ i = 1
    change i < crossPair i at hi
    unfold crossPair at hi; split_ifs at hi <;> omega
  have hadj : E.intersectionGraph.Adj (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) :=
    f.map_adj_iff.2 (Or.inl ⟨by decide, by decide, by decide⟩)
  have hall : ∀ v, v = f ⟨0, by decide⟩ ∨ v = f ⟨1, by decide⟩ := fun v => by
    rw [← f.apply_symm_apply v]
    rcases hv (f.symm v) with h | h
    · exact Or.inl (congrArg f (Subtype.ext h))
    · exact Or.inr (congrArg f (Subtype.ext h))
  generalize f ⟨0, by decide⟩ = a, f ⟨1, by decide⟩ = b at hadj hall
  obtain ⟨x, hx⟩ := a
  obtain ⟨y, hy⟩ := b
  have hlt : ∀ i, E.pair i ≠ i → i < 2 * E.degree := fun i h => by
    by_contra h'; exact h ((E.pair_eq_self i).2 (by omega))
  have hpt : ∀ i, i < 2 * E.degree → i = x ∨ i = y ∨ i = E.pair x ∨ i = E.pair y := by
    intro i hi
    have hne : E.pair i ≠ i := fun h => by have := (E.pair_eq_self i).1 h; omega
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · rcases hall ⟨E.pair i, by rw [E.pair_pair]; exact h⟩ with h' | h' <;>
        have := congrArg (fun v => E.pair v.1) h' <;> simp only [E.pair_pair] at this <;> omega
    · rcases hall ⟨i, h⟩ with h' | h' <;> have := congrArg Subtype.val h' <;> simp at this <;>
        omega
  have bx := hlt x (by omega)
  have by' := hlt y (by omega)
  have bpx := hlt (E.pair x) (by rw [E.pair_pair]; omega)
  have bpy := hlt (E.pair y) (by rw [E.pair_pair]; omega)
  have p0 := hpt 0
  have p1 := hpt 1
  have p2 := hpt 2
  have p3 := hpt 3
  have p4 := hpt 4
  have key : E.degree = 2 ∧ (x = 0 ∧ y = 1 ∧ E.pair x = 2 ∧ E.pair y = 3 ∨
      x = 1 ∧ y = 0 ∧ E.pair x = 3 ∧ E.pair y = 2) := by
    simp only [LinearChordDiagram.intersectionGraph] at hadj
    omega
  obtain ⟨hd, ⟨rfl, rfl, e0, e1⟩ | ⟨rfl, rfl, e1, e0⟩⟩ := key <;>
  · have e2 : E.pair 2 = 0 := by rw [← e0, E.pair_pair]
    have e3 : E.pair 3 = 1 := by rw [← e1, E.pair_pair]
    congr 1
    refine LinearChordDiagram.ext hd (funext fun i => ?_)
    by_cases hi : i < 4
    · interval_cases i <;> simp_all [crossCD, crossPair]
    · rw [(E.pair_eq_self i).2 (by omega)]
      show i = crossPair i
      unfold crossPair; split_ifs <;> omega

end ChordDiagramAlgebraSanity

namespace ChordDiagramAlgebraSanity

open JacobiDiagram JacobiDiagram.HalfEdge TangleSkeleton
open scoped TensorProduct

/-- The restriction of the chord `{0, 1}` to all its half-edges is a chord diagram. Fails if a
restriction of a chord diagram may carry a half-edge that is not a foot.
Catalogue: qt-def-coproduct-on-the-chord-diagram-hopf-algebra. -/
theorem chordL_restrict_isChordDiagram :
    (chordL.restrict chordL.ends (isUnionOfComponents_ends chordL)).IsChordDiagram :=
  chordL_isChordDiagram.restrict _ _

/-- Moving on by `N` places is injective. -/
theorem moveOn_injective {X : TangleSkeleton} {Y : Type*} (N : ℕ) :
    Function.Injective (HalfEdge.moveOn (X := X) (Y := Y) N) := by
  rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) (⟨v', k'⟩ | ⟨y', n'⟩ | ⟨j', t'⟩) h <;>
    simp_all [HalfEdge.moveOn]

/-- The order of feet in a product `F = D · E`: the feet of `D` stay feet of `F`, all before some
`N`, and each foot of `E` is a foot of `F` moved on by `N`. With the ends of `X(p,0)` (line `k`
runs from `(k, false)`, the point `k` of the bottom line) this puts `D` at the initial, bottom
side of each line. Fails for the opposite product (`E` first).
Catalogue: qt-def-space-of-chord-diagrams-modulo-the-four-term-relation. -/
theorem IsConcat.feet_order {X : TangleSkeleton} {Y : Type*} {D E F : JacobiDiagram X Y}
    (h : D.IsConcat E F) :
    ∃ N, (∀ j t, .foot j t ∈ D.ends → .foot j t ∈ F.ends ∧ t < N) ∧
      ∀ j t, .foot j t ∈ E.ends → .foot j (t + N) ∈ F.ends := by
  obtain ⟨N, hN, hE, hD⟩ := h
  refine ⟨N, fun j t ht => ⟨?_, ?_⟩, fun j t ht => ?_⟩
  · by_contra hn
    have h1 := hD (.foot j t) fun e' he => hN e' (he ▸ ht)
    rw [(F.pair_eq_self _).2 hn] at h1
    exact (D.pair_eq_self _).1 h1.symm ht
  · by_contra hn
    refine hN (.foot j (t - N)) ?_
    rwa [HalfEdge.moveOn, Nat.sub_add_cancel (not_lt.1 hn)]
  · by_contra hn
    have h1 := hE (.foot j t)
    rw [HalfEdge.moveOn, (F.pair_eq_self _).2 hn] at h1
    exact (E.pair_eq_self _).1 (moveOn_injective N h1.symm) ht

/-- A product `F = D · E` has no half-edges beside those of `D` and `E`. -/
theorem IsConcat.card_ends {X : TangleSkeleton} {Y : Type*} {D E F : JacobiDiagram X Y}
    (h : D.IsConcat E F) : F.ends.card = D.ends.card + E.ends.card := by
  classical
  obtain ⟨N, hN, hE, hD⟩ := h
  have hF : F.ends = D.ends.disjUnion (E.ends.map ⟨_, moveOn_injective N⟩)
      (Finset.disjoint_right.2 fun e he => by
        obtain ⟨e', -, rfl⟩ := Finset.mem_map.1 he
        exact hN e') := by
    ext e
    rw [Finset.mem_disjUnion, Finset.mem_map, ← not_iff_not, ← F.pair_eq_self, not_or,
      ← D.pair_eq_self]
    by_cases he : ∃ e', HalfEdge.moveOn N e' = e
    · obtain ⟨e', rfl⟩ := he
      rw [hE, (moveOn_injective N).eq_iff, E.pair_eq_self]
      refine ⟨fun h => ⟨(D.pair_eq_self _).2 (hN e'), ?_⟩, fun h h' => h.2 ⟨e', h', rfl⟩⟩
      rintro ⟨e'', h'', he''⟩
      exact h (moveOn_injective N he'' ▸ h'')
    · rw [hD e fun e' h => he ⟨e', h⟩]
      exact ⟨fun h => ⟨h, fun ⟨e', _, h'⟩ => he ⟨e', h'⟩⟩, And.left⟩
  rw [hF, Finset.card_disjUnion, Finset.card_map]

/-- The product of the empty diagram with itself is the empty diagram and no other: no theta graph
or other component without feet can be added. -/
theorem isConcat_empty_iff {X : TangleSkeleton} {Y : Type*} {F : JacobiDiagram X Y} :
    (emptyD X Y).IsConcat (emptyD X Y) F ↔ F = emptyD X Y := by
  refine ⟨fun h => ?_, ?_⟩
  · have h0 : F.ends = ∅ := Finset.card_eq_zero.1 (IsConcat.card_ends h)
    exact JacobiDiagram.ext h0 (funext fun e => (F.pair_eq_self e).2 (h0 ▸ Finset.notMem_empty e))
  · rintro rfl
    exact ⟨0, fun _ => Finset.notMem_empty _, fun _ => rfl, fun _ _ => rfl⟩

section Coloured

/-- Example: the strut with legs of colours `0` and `1`, a coloured Jacobi diagram with no
trivalent vertex. -/
def strutColoured : ColouredJacobiDiagram 2 := ⟨strut2, strut2_isBoundaryConnected⟩

/-- The strut has two half-edges, its two legs. -/
theorem ends_strutColoured : strutColoured.1.ends = {leg 0 0, leg 1 0} := rfl

/-- The strut has degree one. -/
theorem degree_strutColoured : strutColoured.1.degree = 1 := by decide

/-- The pairing of the tripod: the three half-edges of vertex `0` are joined to legs of colours
`0`, `1`, `2`. -/
def tripodColouredPair : HalfEdge (.twist 0) (Fin 3) → HalfEdge (.twist 0) (Fin 3)
  | .inner 0 k => .leg k 0
  | .leg y 0 => .inner 0 y
  | e => e

/-- The tripod: one trivalent vertex joined to three univalent vertices of colours `0`, `1`,
`2`. -/
def tripodColouredDiagram : JacobiDiagram (.twist 0) (Fin 3) where
  ends := {inner 0 0, inner 0 1, inner 0 2, leg 0 0, leg 1 0, leg 2 0}
  pair := tripodColouredPair
  pair_pair := by
    rintro (⟨_ | v, k⟩ | ⟨y, _ | n⟩ | _) <;> rfl
  pair_eq_self := by
    rintro (⟨_ | v, k⟩ | ⟨y, _ | n⟩ | _) <;> (try fin_cases k) <;> (try fin_cases y) <;>
      simp [tripodColouredPair]
  inner_mem := by rintro (_ | v) k k' h <;> fin_cases k' <;> simp_all

/-- Example: the tripod is a `3`-coloured Jacobi diagram; every half-edge of its trivalent vertex
is joined to a leg. -/
def tripodColoured : ColouredJacobiDiagram 3 :=
  ⟨tripodColouredDiagram, fun e he => by
    simp only [tripodColouredDiagram, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨leg 0 0, rfl, .single (.inl rfl)⟩
    · exact ⟨leg 1 0, rfl, .single (.inl rfl)⟩
    · exact ⟨leg 2 0, rfl, .single (.inl rfl)⟩
    · exact ⟨_, rfl, .refl⟩
    · exact ⟨_, rfl, .refl⟩
    · exact ⟨_, rfl, .refl⟩⟩

/-- The tripod has degree two: half the number of its four vertices. -/
theorem degree_tripodColoured : tripodColoured.1.degree = 2 := by decide

/-- The pairing of the wheel with one spoke: two half-edges of vertex `0` form a loop, the third
is joined to a leg. -/
def wheelOnePair : HalfEdge (.twist 0) (Fin 1) → HalfEdge (.twist 0) (Fin 1)
  | .inner 0 0 => .inner 0 1
  | .inner 0 1 => .inner 0 0
  | .inner 0 2 => .leg 0 0
  | .leg 0 0 => .inner 0 2
  | e => e

/-- The wheel with one spoke: a loop at a trivalent vertex, which is joined to one univalent
vertex. -/
def wheelOneDiagram : JacobiDiagram (.twist 0) (Fin 1) where
  ends := {inner 0 0, inner 0 1, inner 0 2, leg 0 0}
  pair := wheelOnePair
  pair_pair := by
    rintro (⟨_ | v, k⟩ | ⟨y, _ | n⟩ | _) <;> (try fin_cases k) <;> (try fin_cases y) <;> rfl
  pair_eq_self := by
    rintro (⟨_ | v, k⟩ | ⟨y, _ | n⟩ | _) <;> (try fin_cases k) <;> (try fin_cases y) <;>
      simp [wheelOnePair]
  inner_mem := by rintro (_ | v) k k' h <;> fin_cases k' <;> simp_all

/-- Example: loops are allowed. The wheel with one spoke is a `1`-coloured Jacobi diagram: from
each half-edge of the loop one passes to the third half-edge of the vertex and along it to the
leg. -/
def wheelOne : ColouredJacobiDiagram 1 :=
  ⟨wheelOneDiagram, fun e he => by
    simp only [wheelOneDiagram, Finset.mem_insert, Finset.mem_singleton] at he
    have step : ∀ k : Fin 3, Relation.ReflTransGen (fun a b : HalfEdge (.twist 0) (Fin 1) =>
        b = wheelOneDiagram.pair a ∨ ∃ v k k', a = inner v k ∧ b = inner v k')
        (inner 0 k) (leg 0 0) := fun k =>
      .tail (.single (.inr ⟨0, k, 2, rfl, rfl⟩)) (.inl rfl)
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨leg 0 0, rfl, step 0⟩
    · exact ⟨leg 0 0, rfl, step 1⟩
    · exact ⟨leg 0 0, rfl, step 2⟩
    · exact ⟨_, rfl, .refl⟩⟩

/-- The loop of the wheel: the first two half-edges of its vertex are joined to each other. -/
theorem pair_wheelOne : wheelOne.1.pair (inner 0 0) = inner 0 1 := rfl

/-- The wheel with one spoke has degree one. -/
theorem degree_wheelOne : wheelOne.1.degree = 1 := by decide

/-- Along the walks of the connectivity condition one stays among the half-edges of the
diagram. -/
theorem mem_ends_of_reflTransGen {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y)
    {e e' : HalfEdge X Y} (he : e ∈ D.ends)
    (h : Relation.ReflTransGen (fun a b => b = D.pair a ∨ ∃ v k k', a = inner v k ∧ b = inner v k')
      e e') : e' ∈ D.ends := by
  induction h with
  | refl => exact he
  | tail _ hbc ih =>
    rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
    · exact pair_mem D _ ih
    · exact D.inner_mem v k k' ih

/-- Every component has a univalent vertex: a coloured Jacobi diagram with a half-edge has a
leg. -/
theorem exists_leg_mem (p : ℕ) (D : ColouredJacobiDiagram p) (h : D.1.ends.Nonempty) :
    ∃ y n, leg y n ∈ D.1.ends := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he', hr⟩ := D.2 e he
  have hmem := mem_ends_of_reflTransGen D.1 he hr
  rcases e' with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · simp [HalfEdge.isInner] at he'
  · exact ⟨y, n, hmem⟩
  · exact j.elim (fun i => i.elim0) (fun i => i.elim0)

/-- Without colours there is no univalent vertex, so the only `0`-coloured Jacobi diagram is the
empty one. -/
theorem ends_eq_empty_of_zero (D : ColouredJacobiDiagram 0) : D.1.ends = ∅ := by
  by_contra h
  obtain ⟨y, -, -⟩ := exists_leg_mem 0 D (Finset.nonempty_iff_ne_empty.mpr h)
  exact y.elim0

/-- The empty diagram is a coloured Jacobi diagram for every number of colours. -/
def emptyColoured (p : ℕ) : ColouredJacobiDiagram p :=
  ⟨emptyD _ _, fun e he => by simp [emptyD] at he⟩

/-- The pairing of a theta graph beside a strut. -/
def thetaStrutPair : HalfEdge (.twist 0) (Fin 2) → HalfEdge (.twist 0) (Fin 2)
  | .inner 0 k => .inner 1 k
  | .inner 1 k => .inner 0 k
  | .leg 0 0 => .leg 1 0
  | .leg 1 0 => .leg 0 0
  | e => e

/-- A theta graph beside a strut with legs of colours `0` and `1`: two components, of which only
the strut has univalent vertices. -/
def thetaStrut : JacobiDiagram (.twist 0) (Fin 2) where
  ends := {inner 0 0, inner 0 1, inner 0 2, inner 1 0, inner 1 1, inner 1 2, leg 0 0, leg 1 0}
  pair := thetaStrutPair
  pair_pair := by
    rintro (⟨_ | _ | v, k⟩ | ⟨y, _ | n⟩ | _) <;> (try fin_cases y) <;> rfl
  pair_eq_self := by
    rintro (⟨_ | _ | v, k⟩ | ⟨y, _ | n⟩ | _) <;> (try fin_cases k) <;> (try fin_cases y) <;>
      simp [thetaStrutPair]
  inner_mem := by rintro (_ | _ | v) k k' h <;> fin_cases k' <;> simp_all

/-- The half-edges of the theta graph beside a strut: six at trivalent vertices and two legs. -/
@[simp] theorem ends_thetaStrut : thetaStrut.ends =
    {inner 0 0, inner 0 1, inner 0 2, inner 1 0, inner 1 1, inner 1 2, leg 0 0, leg 1 0} := rfl

/-- Non-example: a theta graph beside a strut is no coloured Jacobi diagram, although the diagram
has univalent vertices: its theta component has none. -/
theorem coloured_ne_thetaStrut (D : ColouredJacobiDiagram 2) : D.1 ≠ thetaStrut := by
  intro hD
  have h := D.2
  rw [hD] at h
  obtain ⟨e', he', hr⟩ := h (inner 0 0) (by simp [thetaStrut])
  suffices ∀ e, Relation.ReflTransGen (fun a b => b = thetaStrut.pair a ∨
      ∃ v k k', a = inner v k ∧ b = inner v k') (inner 0 0) e → e.isInner = true by
    simp [this e' hr] at he'
  intro e hr
  induction hr with
  | refl => rfl
  | @tail b c _ hbc ih =>
    rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
    · rcases b with ⟨_ | _ | v, k⟩ | _ | _ <;> simp_all [thetaStrut, thetaStrutPair,
        HalfEdge.isInner]
    · rfl

/-- The pairing of two struts side by side. -/
def twoStrutsPair : HalfEdge (.twist 0) (Fin 2) → HalfEdge (.twist 0) (Fin 2)
  | .leg 0 0 => .leg 1 0
  | .leg 1 0 => .leg 0 0
  | .leg 0 1 => .leg 1 1
  | .leg 1 1 => .leg 0 1
  | e => e

/-- Two struts side by side, each with legs of colours `0` and `1`: a graph with two connected
components and four univalent vertices. -/
def twoStrutsDiagram : JacobiDiagram (.twist 0) (Fin 2) where
  ends := {leg 0 0, leg 1 0, leg 0 1, leg 1 1}
  pair := twoStrutsPair
  pair_pair := by
    rintro (⟨v, k⟩ | ⟨y, _ | _ | n⟩ | _) <;> (try fin_cases y) <;> rfl
  pair_eq_self := by
    rintro (⟨v, k⟩ | ⟨y, _ | _ | n⟩ | _) <;> (try fin_cases y) <;> simp [twoStrutsPair]
  inner_mem := by
    intro v k k' h
    simp at h

/-- Example: a graph that is not connected. Two struts side by side form a `2`-coloured Jacobi
diagram: each of its two components has univalent vertices. -/
def twoStruts : ColouredJacobiDiagram 2 :=
  ⟨twoStrutsDiagram, fun e he => by
    simp only [twoStrutsDiagram, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, .refl⟩⟩

/-- The two struts have four half-edges, all of them legs. -/
theorem ends_twoStruts : twoStruts.1.ends = {leg 0 0, leg 1 0, leg 0 1, leg 1 1} := rfl

/-- The two struts have degree two. -/
theorem degree_twoStruts : twoStruts.1.degree = 2 := by decide

/-- The two struts are two components: no walk along edges and around trivalent vertices leads
from the first strut to the second. So the condition on a coloured Jacobi diagram does not ask
the graph to be connected. -/
theorem not_reflTransGen_twoStruts :
    ¬ Relation.ReflTransGen (fun a b : HalfEdge (.twist 0) (Fin 2) =>
      b = twoStruts.1.pair a ∨ ∃ v k k', a = inner v k ∧ b = inner v k') (leg 0 0) (leg 0 1) := by
  intro h
  suffices ∀ e, Relation.ReflTransGen (fun a b : HalfEdge (.twist 0) (Fin 2) =>
      b = twoStruts.1.pair a ∨ ∃ v k k', a = inner v k ∧ b = inner v k') (leg 0 0) e →
      e = leg 0 0 ∨ e = leg 1 0 by
    rcases this _ h with h | h <;> simp at h
  intro e hr
  induction hr with
  | refl => exact .inl rfl
  | @tail b c _ hbc ih =>
    rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
    · rcases ih with rfl | rfl
      · exact .inr rfl
      · exact .inl rfl
    · rcases ih with h | h <;> simp at h

/-- There is a coloured Jacobi diagram with two components: its four half-edges are legs, joined
in two pairs. Fails if a coloured Jacobi diagram has to be connected. -/
theorem exists_coloured_two_components :
    ∃ D : ColouredJacobiDiagram 2, D.1.ends = {leg 0 0, leg 1 0, leg 0 1, leg 1 1} ∧
      D.1.pair (leg 0 0) = leg 1 0 ∧ D.1.pair (leg 0 1) = leg 1 1 :=
  ⟨twoStruts, rfl, rfl, rfl⟩

/-- The pairing of the wheel with two spokes: the first two half-edges of the vertices `0` and
`1` form a cycle of two edges, the third half-edge of each vertex is joined to a leg. -/
def wheelTwoPair : HalfEdge (.twist 0) (Fin 1) → HalfEdge (.twist 0) (Fin 1)
  | .inner 0 0 => .inner 1 1
  | .inner 1 1 => .inner 0 0
  | .inner 0 1 => .inner 1 0
  | .inner 1 0 => .inner 0 1
  | .inner 0 2 => .leg 0 0
  | .leg 0 0 => .inner 0 2
  | .inner 1 2 => .leg 0 1
  | .leg 0 1 => .inner 1 2
  | e => e

/-- The wheel with two spokes: two trivalent vertices joined by two edges, each joined to one
univalent vertex. -/
def wheelTwoDiagram : JacobiDiagram (.twist 0) (Fin 1) where
  ends := {inner 0 0, inner 0 1, inner 0 2, inner 1 0, inner 1 1, inner 1 2, leg 0 0, leg 0 1}
  pair := wheelTwoPair
  pair_pair := by
    rintro (⟨_ | _ | v, k⟩ | ⟨y, _ | _ | n⟩ | _) <;> (try fin_cases k) <;> (try fin_cases y) <;>
      rfl
  pair_eq_self := by
    rintro (⟨_ | _ | v, k⟩ | ⟨y, _ | _ | n⟩ | _) <;> (try fin_cases k) <;> (try fin_cases y) <;>
      simp [wheelTwoPair]
  inner_mem := by rintro (_ | _ | v) k k' h <;> fin_cases k' <;> simp_all

/-- Example: several edges may join the same pair of vertices. The wheel with two spokes is a
`1`-coloured Jacobi diagram. -/
def wheelTwo : ColouredJacobiDiagram 1 :=
  ⟨wheelTwoDiagram, fun e he => by
    simp only [wheelTwoDiagram, Finset.mem_insert, Finset.mem_singleton] at he
    have step0 : ∀ k : Fin 3, Relation.ReflTransGen (fun a b : HalfEdge (.twist 0) (Fin 1) =>
        b = wheelTwoDiagram.pair a ∨ ∃ v k k', a = inner v k ∧ b = inner v k')
        (inner 0 k) (leg 0 0) := fun k =>
      .tail (.single (.inr ⟨0, k, 2, rfl, rfl⟩)) (.inl rfl)
    have step1 : ∀ k : Fin 3, Relation.ReflTransGen (fun a b : HalfEdge (.twist 0) (Fin 1) =>
        b = wheelTwoDiagram.pair a ∨ ∃ v k k', a = inner v k ∧ b = inner v k')
        (inner 1 k) (leg 0 1) := fun k =>
      .tail (.single (.inr ⟨1, k, 2, rfl, rfl⟩)) (.inl rfl)
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨leg 0 0, rfl, step0 0⟩
    · exact ⟨leg 0 0, rfl, step0 1⟩
    · exact ⟨leg 0 0, rfl, step0 2⟩
    · exact ⟨leg 0 1, rfl, step1 0⟩
    · exact ⟨leg 0 1, rfl, step1 1⟩
    · exact ⟨leg 0 1, rfl, step1 2⟩
    · exact ⟨_, rfl, .refl⟩
    · exact ⟨_, rfl, .refl⟩⟩

/-- The double edge of the wheel with two spokes: two half-edges of the vertex `0` are joined to
two half-edges of the vertex `1`. -/
theorem pair_wheelTwo : wheelTwo.1.pair (inner 0 0) = inner 1 1 ∧
    wheelTwo.1.pair (inner 0 1) = inner 1 0 := ⟨rfl, rfl⟩

/-- The wheel with two spokes has degree two: half the number of its four vertices. -/
theorem degree_wheelTwo : wheelTwo.1.degree = 2 := by decide

end Coloured

end ChordDiagramAlgebraSanity

namespace ChordDiagramAlgebraSanity

open JacobiDiagram JacobiDiagram.HalfEdge TangleSkeleton

section FramingFree

/-- Instance: the chord `{0, 1}` on the line is isolated.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem chordL_hasIsolatedChord : chordL.HasIsolatedChord :=
  ⟨l, 0, 1, by omega, by simp [chordL, chordAt, Equiv.swap_apply_left],
    Or.inl fun s h1 h2 => by omega⟩

/-- Instance: in `seq = {0, 1}, {2, 3}` the second chord is isolated as well as the first.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem seqD_hasIsolatedChord : seqD.HasIsolatedChord :=
  ⟨l, 2, 3, by omega, by simp [seqD, fourFeet], Or.inl fun s h1 h2 => by omega⟩

/-- Instance: adjacency is about the endpoints present, not the numbering: the inner chord
`{1, 3}` of `nest = {0, 4}, {1, 3}` is isolated, the point `2` carrying no endpoint.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem nestD_hasIsolatedChord : nestD.HasIsolatedChord := by
  refine ⟨l, 1, 3, by omega, by simp [nestD, fourFeet], Or.inl fun s h1 h2 => ?_⟩
  obtain rfl : s = 2 := by omega
  simp [nestD]

/-- Non-instance: the empty diagram has no isolated chord.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem not_hasIsolatedChord_emptyD (X : TangleSkeleton) :
    ¬ (emptyD X Empty).HasIsolatedChord := by
  rintro ⟨j, t, t', htt, hp, -⟩
  cases hp
  omega

/-- Non-instance: a line has two ends, so the arc of `{0, 5}` through the ends of the line does not
count: `{0, 5}, {1, 3}, {2, 4}` on the line has no isolated chord, unlike on the circle.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem not_hasIsolatedChord_wrap_line : ¬ (wrapCD.toJacobiDiagram l).HasIsolatedChord := by
  rintro ⟨j, t, t', htt, hp, hb⟩
  obtain rfl := line_comp j
  simp only [LinearChordDiagram.toJacobiDiagram, if_true, HalfEdge.foot.injEq, true_and] at hp
  obtain hb | ⟨hc, -⟩ := hb
  swap
  · exact absurd hc (by simp [l])
  have key : t + 1 < t' ∧ t + 1 < 6 := by
    change wrapPair t = t' at hp
    unfold wrapPair at hp
    split_ifs at hp <;> omega
  refine hb (t + 1) (by omega) key.1 ?_
  simp only [LinearChordDiagram.toJacobiDiagram, wrapCD, Finset.mem_image, Finset.mem_range,
    HalfEdge.foot.injEq, true_and]
  exact ⟨t + 1, by omega, rfl⟩

/-- Non-instance: on the circle, both arcs between the endpoints of either chord of the cross
`{0, 2}, {1, 3}` carry an endpoint of the other chord: no chord is isolated.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem not_hasIsolatedChord_cross_circle : ¬ (crossCD.toJacobiDiagram c).HasIsolatedChord := by
  rintro ⟨j, t, t', htt, hp, hb⟩
  by_cases hj : j = c
  · subst hj
    simp only [LinearChordDiagram.toJacobiDiagram, if_true, HalfEdge.foot.injEq, true_and] at hp
    have hm : ∀ s, s < 4 → foot c s ∈ (crossCD.toJacobiDiagram c).ends := fun s hs => by
      simp only [LinearChordDiagram.toJacobiDiagram, crossCD, Finset.mem_image, Finset.mem_range,
        HalfEdge.foot.injEq, true_and]
      exact ⟨s, by omega, rfl⟩
    have key : t' = t + 2 ∧ t < 2 := by
      change crossPair t = t' at hp
      unfold crossPair at hp
      split_ifs at hp <;> omega
    obtain hb | ⟨-, hb⟩ := hb
    · exact hb (t + 1) (by omega) (by omega) (hm _ (by omega))
    · rcases Nat.eq_zero_or_pos t with h0 | h0
      · exact hb 3 (by omega) (hm _ (by omega))
      · exact hb 0 (by omega) (hm _ (by omega))
  · simp only [LinearChordDiagram.toJacobiDiagram, hj, if_false, HalfEdge.foot.injEq, true_and]
      at hp
    omega

/-- The exchange of the two lines of `X(2,0)`. -/
def otherLine : Equiv.Perm (Fin (linesCircles 2 0).circles ⊕ Fin (linesCircles 2 0).arcs) :=
  Equiv.swap (.inr ⟨0, by decide⟩) (.inr ⟨1, by decide⟩)

theorem otherLine_ne (j : Fin (linesCircles 2 0).circles ⊕ Fin (linesCircles 2 0).arcs) :
    otherLine j ≠ j := by
  revert j
  decide

/-- `n` chords on `X(2,0)`, the `i`-th joining the points `i` of the two lines. -/
def bridgesD (n : ℕ) : JacobiDiagram (linesCircles 2 0) Empty where
  ends := (Finset.univ ×ˢ Finset.range n).image fun p => foot p.1 p.2
  pair
    | .foot j t => if t < n then .foot (otherLine j) t else .foot j t
    | e => e
  pair_pair
    | .foot j t => by by_cases h : t < n <;> simp [h, otherLine]
    | .inner .. | .leg .. => rfl
  pair_eq_self
    | .foot j t => by by_cases h : t < n <;> simp [h, otherLine_ne]
    | .inner .. | .leg .. => by simp
  inner_mem _ _ _ h := by simp at h

theorem bridgesD_isChordDiagram (n : ℕ) : (bridgesD n).IsChordDiagram := fun e he => by
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he
  exact ⟨_, _, rfl⟩

theorem degree_bridgesD (n : ℕ) : (bridgesD n).degree = n := by
  have h1 : (bridgesD n).ends.filter (·.isInner) = ∅ := Finset.filter_eq_empty_iff.2 fun x hx => by
    obtain ⟨j, t, rfl⟩ := bridgesD_isChordDiagram n x hx; simp [HalfEdge.isInner]
  have h3 : (bridgesD n).ends.filter (!·.isInner) = (bridgesD n).ends :=
    Finset.filter_true_of_mem fun x hx => by
      obtain ⟨j, t, rfl⟩ := bridgesD_isChordDiagram n x hx; simp [HalfEdge.isInner]
  have hc : (bridgesD n).ends.card = 2 * n := by
    rw [bridgesD, Finset.card_image_of_injective _ (fun p q h => by
      cases p; cases q; simpa using h), Finset.card_product, Finset.card_univ, Finset.card_range]
    rfl
  simp only [JacobiDiagram.degree, h1, h3, Finset.card_empty, hc]
  omega

/-- The `n` bridges as a generator of `A_n(X(2,0))`. -/
def bridgesG (n : ℕ) : (linesCircles 2 0).ChordGenerator n :=
  ⟨bridgesD n, bridgesD_isChordDiagram n, degree_bridgesD n⟩

/-- Some chord has both endpoints on one component. -/
def HasSelfChord {X : TangleSkeleton} (D : JacobiDiagram X Empty) : Prop :=
  ∃ j t t', foot j t ∈ D.ends ∧ D.pair (foot j t) = foot j t'

theorem HasSelfChord.of_isRelabel {X : TangleSkeleton} {D D' : JacobiDiagram X Empty}
    {σ : Equiv.Perm (HalfEdge X Empty)} (hσ : ∀ j s, ∃ s', σ (foot j s) = foot j s')
    (h : IsRelabel σ D D') (hD : HasSelfChord D) : HasSelfChord D' := by
  obtain ⟨j, t, t', ht, hp⟩ := hD
  obtain ⟨s, hs⟩ := hσ j t
  obtain ⟨s', hs'⟩ := hσ j t'
  refine ⟨j, s, s', ?_, by rw [← hs, h, hp, hs']⟩
  rw [← hs]
  by_contra hn
  have h1 := (D'.pair_eq_self _).2 hn
  rw [h, σ.apply_eq_iff_eq] at h1
  exact (D.pair_eq_self _).1 h1 ht

theorem hasSelfChord_iff_of_isIso {X : TangleSkeleton} {D D' : JacobiDiagram X Empty}
    (h : IsIso D D') : HasSelfChord D ↔ HasSelfChord D' := by
  have key : ∀ {D D' : JacobiDiagram X Empty}, IsIso D D' → HasSelfChord D → HasSelfChord D' := by
    rintro D D' ⟨σ, hσ, -, -, φ, hφ, -⟩
    exact HasSelfChord.of_isRelabel (fun j s => ⟨_, hφ j s⟩) hσ
  exact ⟨key h, key ((isoSetoid X Empty).iseqv.symm h)⟩

theorem hasSelfChord_iff_of_swap {X : TangleSkeleton} {T U : JacobiDiagram X Empty}
    (i : DecidableEq (HalfEdge X Empty)) (j : Fin X.circles ⊕ Fin X.arcs) (t t' : ℕ)
    (h : IsRelabel (@Equiv.swap _ i (foot j t) (foot j t')) T U) :
    HasSelfChord T ↔ HasSelfChord U := by
  have hσ : ∀ j' s, ∃ s', @Equiv.swap _ i (foot j t) (foot j t') (foot j' s) = foot j' s' :=
    fun j' s => by
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · cases h1; exact ⟨t', rfl⟩
      · cases h2; exact ⟨t, rfl⟩
      · exact ⟨s, rfl⟩
  refine ⟨HasSelfChord.of_isRelabel hσ h, HasSelfChord.of_isRelabel hσ fun e => ?_⟩
  have h1 := h (@Equiv.swap _ i (foot j t) (foot j t') e)
  rw [Equiv.swap_apply_self] at h1
  rw [h1, Equiv.swap_apply_self]

theorem hasSelfChord_iff_of_isSTU {X : TangleSkeleton} {S T U : JacobiDiagram X Empty}
    (h : IsSTU S T U) : HasSelfChord T ↔ HasSelfChord U := by
  obtain ⟨v, j, t, t', -, -, -, hTU, -⟩ := h
  exact hasSelfChord_iff_of_swap _ j t t' hTU

theorem hasSelfChord_of_hasIsolatedChord {X : TangleSkeleton} {D : JacobiDiagram X Empty}
    (h : D.HasIsolatedChord) : HasSelfChord D := by
  obtain ⟨j, t, t', htt, hp, -⟩ := h
  refine ⟨j, t, t', ?_, hp⟩
  by_contra hn
  rw [(D.pair_eq_self _).2 hn] at hp
  cases hp
  omega

theorem not_hasSelfChord_bridgesD (n : ℕ) : ¬ HasSelfChord (bridgesD n) := by
  rintro ⟨j, t, t', ht, hp⟩
  have htn : t < n := by simpa [bridgesD] using ht
  simp only [bridgesD, htn, if_true, HalfEdge.foot.injEq] at hp
  exact otherLine_ne j hp.1

/-- Non-instance: a chord between two different components is never isolated: the `n` bridges
between the two lines of `X(2,0)` have no isolated chord.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem not_hasIsolatedChord_bridgesD (n : ℕ) : ¬ (bridgesD n).HasIsolatedChord :=
  fun h => not_hasSelfChord_bridgesD n (hasSelfChord_of_hasIsolatedChord h)

open Classical in
/-- The weight `1` on the chord diagrams all of whose chords join two different components of `X`,
and `0` on the others. -/
noncomputable def selfWeight {X : TangleSkeleton} (D : JacobiDiagram X Empty) : ℚ :=
  if HasSelfChord D then 0 else 1

theorem selfWeight_congr {X : TangleSkeleton} {D D' : JacobiDiagram X Empty}
    (h : HasSelfChord D ↔ HasSelfChord D') : selfWeight D = selfWeight D' := by
  unfold selfWeight
  by_cases h1 : HasSelfChord D
  · rw [if_pos h1, if_pos (h.1 h1)]
  · rw [if_neg h1, if_neg (mt h.2 h1)]

/-- The weight `selfWeight` on the formal combinations of chord diagrams of degree `n`. -/
noncomputable def bridgeWeight (X : TangleSkeleton) (n : ℕ) : (X.ChordGenerator n →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun D => selfWeight D.1

theorem bridgeWeight_chordRelations (X : TangleSkeleton) (n : ℕ) :
    chordRelations ℚ X n ≤ LinearMap.ker (bridgeWeight X n) := by
  refine Submodule.span_le.2 ?_
  rintro x (⟨D, D', hD, rfl⟩ | ⟨D, ⟨-, -, -, -, S, S', -, h1, h2⟩, rfl⟩)
  · simp [bridgeWeight, selfWeight_congr (hasSelfChord_iff_of_isIso hD)]
  · simp [bridgeWeight, selfWeight_congr (hasSelfChord_iff_of_isSTU h1),
      selfWeight_congr (hasSelfChord_iff_of_isSTU h2)]

theorem bridgeWeight_oneTermRelations (X : TangleSkeleton) (n : ℕ) :
    oneTermRelations ℚ X n ≤ LinearMap.ker (bridgeWeight X n) := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨D, hD, rfl⟩
  simp [bridgeWeight, selfWeight, hasSelfChord_of_hasIsolatedChord hD]

/-- Non-degeneracy: `A'_n(X(2,0))` is nonzero in every degree `n`: the class of the `n` bridges
between the two lines is not `0`, the relations (renaming, 4T, 1T) only relating diagrams that
have a chord with both endpoints on one line, or none. Fails if 1T kills the diagrams without an
isolated chord.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem mk_bridgesG_ne_zero (n : ℕ) :
    (Submodule.Quotient.mk (.single (bridgesG n) 1) :
      (linesCircles 2 0).FramingFreeChordModule ℚ n) ≠ 0 := by
  intro h
  have h1 := sup_le (bridgeWeight_chordRelations _ n) (bridgeWeight_oneTermRelations _ n)
    ((Submodule.Quotient.mk_eq_zero _).1 h)
  simp [bridgeWeight, selfWeight, bridgesG, not_hasSelfChord_bridgesD] at h1

/-- The projection `A_n(X) → A'_n(X)` of the classes modulo renaming and 4T to the classes modulo
renaming, 4T and 1T. -/
noncomputable def toFramingFree (X : TangleSkeleton) (n : ℕ) :
    X.ChordModule ℚ n →ₗ[ℚ] X.FramingFreeChordModule ℚ n :=
  Submodule.mapQ _ _ LinearMap.id (by rw [Submodule.comap_id]; exact le_sup_left)

/-- The projection sends the class of a chord diagram to its class.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem toFramingFree_mk (X : TangleSkeleton) (n : ℕ) (D : X.ChordGenerator n) :
    toFramingFree X n (Submodule.Quotient.mk (.single D 1)) =
      Submodule.Quotient.mk (.single D 1) := by
  rw [toFramingFree, Submodule.mapQ_apply, LinearMap.id_apply]

/-- Characterisation: `A'_n(X)` is a quotient of `A_n(X)`.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem toFramingFree_surjective (X : TangleSkeleton) (n : ℕ) :
    Function.Surjective (toFramingFree X n) := by
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨Submodule.Quotient.mk x, by rw [toFramingFree, Submodule.mapQ_apply, LinearMap.id_apply]⟩

/-- Characterisation: `A'_n(X)` is the quotient of `A_n(X)` by the span of the classes of the chord
diagrams having an isolated chord, and by nothing more. Fails if 1T is imposed on other diagrams,
or not on all those with an isolated chord.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem ker_toFramingFree (X : TangleSkeleton) (n : ℕ) :
    LinearMap.ker (toFramingFree X n) = Submodule.span ℚ {x | ∃ D : X.ChordGenerator n,
      D.1.HasIsolatedChord ∧ x = Submodule.Quotient.mk (.single D 1)} := by
  rw [toFramingFree, Submodule.ker_mapQ, Submodule.comap_id, Submodule.map_sup,
    Submodule.mkQ_map_self, bot_sup_eq, oneTermRelations, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨D, hD, rfl⟩, rfl⟩
    exact ⟨D, hD, rfl⟩
  · rintro ⟨D, hD, rfl⟩
    exact ⟨_, ⟨D, hD, rfl⟩, rfl⟩

/-- The projection `A(X) → A'(X)`, degree by degree. -/
noncomputable def gradedToFramingFree (X : TangleSkeleton) :
    X.GradedChordModule ℚ →ₗ[ℚ] X.GradedFramingFreeChordModule ℚ :=
  DirectSum.lmap (toFramingFree X)

/-- Characterisation: `A'(X)` is a quotient of `A(X)`, with the grading by the number of chords.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem gradedToFramingFree_surjective (X : TangleSkeleton) :
    Function.Surjective (gradedToFramingFree X) :=
  (DirectSum.lmap_surjective _).2 (toFramingFree_surjective X)

/-- Characterisation: `A'(X)` is the quotient of `A(X)` by the span of the classes of the chord
diagrams having an isolated chord. Fails if the graded module is not the sum of the `A'_n(X)`.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem ker_gradedToFramingFree (X : TangleSkeleton) :
    LinearMap.ker (gradedToFramingFree X) = Submodule.span ℚ
      {x | ∃ (n : ℕ) (D : X.ChordGenerator n), D.1.HasIsolatedChord ∧
        x = DirectSum.lof ℚ ℕ (fun n => X.ChordModule ℚ n) n
          (Submodule.Quotient.mk (.single D 1))} := by
  classical
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · have hx' : ∀ n, x n ∈ LinearMap.ker (toFramingFree X n) := fun n => by
      have h := congrArg (fun y => y n) (LinearMap.mem_ker.1 hx)
      simpa [gradedToFramingFree] using h
    rw [← DirectSum.sum_support_of x]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hi := hx' i
    rw [ker_toFramingFree] at hi
    have hmap : (Submodule.span ℚ {x | ∃ D : X.ChordGenerator i, D.1.HasIsolatedChord ∧
        x = Submodule.Quotient.mk (.single D 1)}).map
          (DirectSum.lof ℚ ℕ (fun n => X.ChordModule ℚ n) i) ≤ Submodule.span ℚ
        {x | ∃ (n : ℕ) (D : X.ChordGenerator n), D.1.HasIsolatedChord ∧
          x = DirectSum.lof ℚ ℕ (fun n => X.ChordModule ℚ n) n
            (Submodule.Quotient.mk (.single D 1))} := by
      rw [Submodule.map_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨y, ⟨D, hD, rfl⟩, rfl⟩
      exact ⟨i, D, hD, rfl⟩
    exact hmap ⟨_, hi, rfl⟩
  · rintro _ ⟨n, D, hD, rfl⟩
    have h0 : toFramingFree X n (Submodule.Quotient.mk (.single D 1)) = 0 := by
      rw [← LinearMap.mem_ker, ker_toFramingFree]
      exact Submodule.subset_span ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, gradedToFramingFree, DirectSum.lmap_lof, h0, map_zero]

/-- 1T in `A'(X(1,0))`: the isolated chord is `0` in degree `1` of the graded module. Fails if 1T
is dropped from `A'`.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem graded_chordL_eq_zero :
    DirectSum.of (fun n => Line.FramingFreeChordModule ℚ n) 1
      (Submodule.Quotient.mk (.single chordG 1)) = (0 : Line.GradedFramingFreeChordModule ℚ) := by
  rw [chordL_eq_zero, map_zero]

/-- Characterisation: an element of `A'(X)` is a finite sum of homogeneous terms: some term of it
vanishes. Fails for the module of all formal sums.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem graded_exists_eq_zero (X : TangleSkeleton) (a : X.GradedFramingFreeChordModule ℚ) :
    ∃ n, a n = 0 := by
  classical
  obtain ⟨n, hn⟩ := Finset.exists_notMem (DFinsupp.support a)
  exact ⟨n, DFinsupp.notMem_support_iff.1 hn⟩

/-- Characterisation: `A'(X)` sits in its completion as the formal sums with finitely many nonzero
terms.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem exists_graded_iff (X : TangleSkeleton) (b : X.CompletedFramingFreeChordModule ℚ) :
    (∃ a : X.GradedFramingFreeChordModule ℚ, ∀ n, a n = b n) ↔ {n | b n ≠ 0}.Finite := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    have h := DFinsupp.finite_support a
    simpa only [ha] using h
  · intro hb
    refine ⟨DirectSum.mk _ hb.toFinset fun i => b i, fun n => ?_⟩
    by_cases hn : b n = 0
    · rw [hn]
      by_cases hm : n ∈ hb.toFinset
      · rw [DirectSum.mk_apply_of_mem hm, hn]
      · exact DirectSum.mk_apply_of_notMem hm
    · exact DirectSum.mk_apply_of_mem (hb.mem_toFinset.2 hn)

/-- Non-degeneracy: `A'(X(2,0))` is nonzero in every degree.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem graded_bridgesG_ne_zero (n : ℕ) :
    DirectSum.of (fun n => (linesCircles 2 0).FramingFreeChordModule ℚ n) n
      (Submodule.Quotient.mk (.single (bridgesG n) 1)) ≠
        (0 : (linesCircles 2 0).GradedFramingFreeChordModule ℚ) := fun h =>
  mk_bridgesG_ne_zero n (DirectSum.of_injective n (h.trans (map_zero _).symm))

/-- Instance: in the completion, infinitely many terms may be nonzero: the formal sum of the
bridge diagrams of `X(2,0)`, one in each degree, has no zero term. Fails if the completion only
has the finite sums.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem exists_completed_forall_ne_zero :
    ∃ a : (linesCircles 2 0).CompletedFramingFreeChordModule ℚ, ∀ n, a n ≠ 0 :=
  ⟨fun n => Submodule.Quotient.mk (.single (bridgesG n) 1), mk_bridgesG_ne_zero⟩

/-- Every chord diagram of degree `1` on the line is one chord, which is isolated. -/
theorem hasIsolatedChord_of_degree_one (D : Line.ChordGenerator 1) : D.1.HasIsolatedChord := by
  obtain ⟨D, hc, hd⟩ := D
  have hfoot : ∀ e ∈ D.ends, ∃ t, e = foot l t := fun e he => by
    obtain ⟨j, t, rfl⟩ := hc e he
    exact ⟨t, by rw [line_comp j]⟩
  have h1 : D.ends.filter (·.isInner) = ∅ := Finset.filter_eq_empty_iff.2 fun x hx => by
    obtain ⟨j, t, rfl⟩ := hc x hx; simp [HalfEdge.isInner]
  have h3 : D.ends.filter (!·.isInner) = D.ends := Finset.filter_true_of_mem fun x hx => by
    obtain ⟨j, t, rfl⟩ := hc x hx; simp [HalfEdge.isInner]
  simp only [JacobiDiagram.degree, h1, h3, Finset.card_empty] at hd
  have hne : D.ends.Nonempty := Finset.card_pos.1 (by omega)
  have hex : ∃ t, foot l t ∈ D.ends := by
    obtain ⟨e, he⟩ := hne
    obtain ⟨t, rfl⟩ := hfoot e he
    exact ⟨t, he⟩
  classical
  have h0 := Nat.find_spec hex
  have hmin : ∀ s, foot l s ∈ D.ends → Nat.find hex ≤ s := fun s hs => Nat.find_min' hex hs
  generalize Nat.find hex = t0 at h0 hmin
  obtain ⟨t1, ht1⟩ := hfoot _ (pair_mem D _ h0)
  have h1m : foot l t1 ∈ D.ends := ht1 ▸ pair_mem D _ h0
  have hne01 : t1 ≠ t0 := fun h => (D.pair_eq_self _).1 (by rw [ht1, h]) h0
  have hlt : t0 < t1 := lt_of_le_of_ne (hmin t1 h1m) (Ne.symm hne01)
  refine ⟨l, t0, t1, hlt, ht1, Or.inl fun s hs1 hs2 hs => ?_⟩
  obtain ⟨u, hu⟩ := hfoot _ (pair_mem D _ hs)
  have hum : foot l u ∈ D.ends := hu ▸ pair_mem D _ hs
  have hus : u ≠ s := fun h => (D.pair_eq_self _).1 (by rw [hu, h]) hs
  have hu0 : u ≠ t0 := fun h => by
    have h2 := congrArg D.pair hu
    rw [D.pair_pair, h, ht1] at h2
    cases h2
    omega
  have hu1 : u ≠ t1 := fun h => by
    have h2 := congrArg D.pair ht1
    rw [D.pair_pair, ← h, ← hu, D.pair_pair] at h2
    cases h2
    omega
  have h4 : ({foot l t0, foot l t1, foot l s, foot l u} : Finset (HalfEdge Line Empty)) ⊆
      D.ends := by
    simp [Finset.insert_subset_iff, h0, h1m, hs, hum]
  have h5 := Finset.card_le_card h4
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_pair (by simp; omega)] at h5
  omega

/-- `A'_1(X(1,0)) = 0`, a chord diagram of degree `1` on the line being one isolated
chord. Fails if 1T is dropped from `A'`.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem framingFree_line_one (x : Line.FramingFreeChordModule ℚ 1) : x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right ?_)
  induction y using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | single D r =>
    rw [← Finsupp.smul_single_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span
      ⟨D, hasIsolatedChord_of_degree_one D, rfl⟩)

/-- The term of degree `1` of every element of `A'(X(1,0))` is `0`. Fails if the graded
module is built from the `A_n`, without 1T.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem graded_line_one (x : Line.GradedFramingFreeChordModule ℚ) : x 1 = 0 :=
  framingFree_line_one _

/-- The term of degree `1` of every element of the completion `Â'(X(1,0))` is `0`. Fails
if the completion is built from the `A_n`, without 1T.
Catalogue: qt-def-one-term-framing-independence-relation. -/
theorem completed_line_one (x : Line.CompletedFramingFreeChordModule ℚ) : x 1 = 0 :=
  framingFree_line_one _

section Competitors

/-- Competitor: modulo the intersection of the renaming and 4T relations with the 1T relations,
in place of their sum, the isolated chord `{0, 1}` on the line does not vanish. -/
theorem inf_mk_chordG_ne_zero :
    ¬ (Submodule.Quotient.mk (.single chordG 1) :
      (Line.ChordGenerator 1 →₀ ℚ) ⧸ (chordRelations ℚ Line 1 ⊓ oneTermRelations ℚ Line 1)) =
        0 := fun h =>
  mk_ne_zero Line 1 chordG ((Submodule.Quotient.mk_eq_zero _).2
    ((Submodule.Quotient.mk_eq_zero _).1 h).1)

/-- Competitor: the completion has formal sums with no zero term, which the graded module has
not. -/
theorem not_completed_exists_eq_zero :
    ¬ ∀ (X : TangleSkeleton) (a : X.CompletedFramingFreeChordModule ℚ), ∃ n, a n = 0 :=
  fun h => by
    obtain ⟨a, ha⟩ := exists_completed_forall_ne_zero
    obtain ⟨n, hn⟩ := h _ a
    exact ha n hn

/-- Competitor: the graded module has no element all of whose terms are nonzero, which the
completion has. -/
theorem not_exists_graded_forall_ne_zero :
    ¬ ∃ a : (linesCircles 2 0).GradedFramingFreeChordModule ℚ, ∀ n, a n ≠ 0 := fun ⟨a, ha⟩ => by
  obtain ⟨n, hn⟩ := graded_exists_eq_zero _ a
  exact ha n hn

/-- Competitor: without 1T the term of degree `1` need not vanish in `A(X(1,0))`. -/
theorem not_gradedChordModule_line_one : ¬ ∀ x : Line.GradedChordModule ℚ, x 1 = 0 := fun h =>
  mk_ne_zero Line 1 chordG (by
    have h1 := h (DirectSum.of (fun n => Line.ChordModule ℚ n) 1
      (Submodule.Quotient.mk (.single chordG 1)))
    rwa [DirectSum.of_eq_same] at h1)

/-- Competitor: without 1T the term of degree `1` need not vanish in `Â(X(1,0))`. -/
theorem not_completedChordModule_line_one : ¬ ∀ x : Line.CompletedChordModule ℚ, x 1 = 0 :=
  fun h => mk_ne_zero Line 1 chordG (by
    have h1 := h (Pi.single (M := fun n => Line.ChordModule ℚ n) 1
      (Submodule.Quotient.mk (.single chordG 1)))
    rwa [Pi.single_eq_same] at h1)

end Competitors

end FramingFree

end ChordDiagramAlgebraSanity

namespace ChordDiagramAlgebraSanity

open JacobiDiagram JacobiDiagram.HalfEdge TangleSkeleton

section ChordModules

/-- Characterisation: an element of `A(X)` is a finite sum of homogeneous terms, so some term of
it vanishes. Fails for the module of all formal sums.
Catalogue: qt-def-space-of-chord-diagrams-modulo-the-four-term-relation. -/
theorem gradedChordModule_exists_eq_zero (X : TangleSkeleton) (a : X.GradedChordModule ℚ) :
    ∃ n, a n = 0 := by
  classical
  obtain ⟨n, hn⟩ := Finset.exists_notMem (DFinsupp.support a)
  exact ⟨n, DFinsupp.notMem_support_iff.1 hn⟩

/-- Characterisation: `A(X)` sits in its completion `Â(X)` as the formal sums with finitely many
nonzero terms.
Catalogue: qt-def-space-of-chord-diagrams-modulo-the-four-term-relation. -/
theorem exists_gradedChordModule_iff (X : TangleSkeleton) (b : X.CompletedChordModule ℚ) :
    (∃ a : X.GradedChordModule ℚ, ∀ n, a n = b n) ↔ {n | b n ≠ 0}.Finite := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    have h := DFinsupp.finite_support a
    simpa only [ha] using h
  · intro hb
    refine ⟨DirectSum.mk _ hb.toFinset fun i => b i, fun n => ?_⟩
    by_cases hn : b n = 0
    · rw [hn]
      by_cases hm : n ∈ hb.toFinset
      · rw [DirectSum.mk_apply_of_mem hm, hn]
      · exact DirectSum.mk_apply_of_notMem hm
    · exact DirectSum.mk_apply_of_mem (hb.mem_toFinset.2 hn)

/-- Instance: in the completion `Â(X(2,0))` infinitely many terms may be nonzero: the formal sum
of the bridge diagrams, one in each degree, has no zero term. Fails if the completion only has
the finite sums.
Catalogue: qt-def-space-of-chord-diagrams-modulo-the-four-term-relation. -/
theorem exists_completedChordModule_forall_ne_zero :
    ∃ a : (linesCircles 2 0).CompletedChordModule ℚ, ∀ n, a n ≠ 0 :=
  ⟨fun n => Submodule.Quotient.mk (.single (bridgesG n) 1), fun n => mk_ne_zero _ n _⟩

/-- Non-instance: the formal sum of the bridge diagrams is not an element of `A(X(2,0))`. -/
theorem not_exists_gradedChordModule_bridges :
    ¬ ∃ a : (linesCircles 2 0).GradedChordModule ℚ, ∀ n,
      a n = Submodule.Quotient.mk (.single (bridgesG n) 1) := fun ⟨a, ha⟩ => by
  obtain ⟨n, hn⟩ := gradedChordModule_exists_eq_zero _ a
  exact mk_ne_zero _ n (bridgesG n) ((ha n).symm.trans hn)

end ChordModules

section Competitors

/-- Two of the four generators differ when their chords at the point `0` differ. -/
theorem gen_ne {D D' : JacobiDiagram Line Empty} (hc hd hc' hd')
    (h : D.pair (foot l 0) ≠ D'.pair (foot l 0)) : gen D hc hd ≠ gen D' hc' hd' :=
  fun e => h (congrArg (fun G : Line.ChordGenerator 2 => G.1.pair (foot l 0)) e)

/-- Competitor: in the free module on the chord diagrams of degree `2` on the line, with no
relation imposed, `seq - cross` is not `nest - cross'`: the four diagrams are different, so they
are linearly independent there. The equality in `A_2(X(1,0))` is the four-term relation. -/
theorem free_fourTerm_ne :
    ¬ ((Submodule.Quotient.mk (.single (gen seqD (isChordDiagram_of_ends rfl) (by decide)) 1) -
      Submodule.Quotient.mk (.single (gen crossD (isChordDiagram_of_ends rfl) (by decide)) 1) :
        (Line.ChordGenerator 2 →₀ ℚ) ⧸ (⊥ : Submodule ℚ (Line.ChordGenerator 2 →₀ ℚ))) =
    Submodule.Quotient.mk (.single (gen nestD (isChordDiagram_of_ends rfl) (by decide)) 1) -
      Submodule.Quotient.mk (.single (gen cross'D (isChordDiagram_of_ends rfl)
          (by decide)) 1)) := by
  intro h
  rw [← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq,
    Submodule.mem_bot, sub_eq_zero] at h
  have h1 := DFunLike.congr_fun h (gen seqD (isChordDiagram_of_ends rfl) (by decide))
  have n1 : gen crossD (isChordDiagram_of_ends rfl) (by decide) ≠
      gen seqD (isChordDiagram_of_ends rfl) (by decide) :=
    gen_ne _ _ _ _ (by simp [crossD, seqD, fourFeet])
  have n2 : gen nestD (isChordDiagram_of_ends rfl) (by decide) ≠
      gen seqD (isChordDiagram_of_ends rfl) (by decide) :=
    gen_ne _ _ _ _ (by simp [nestD, seqD, fourFeet])
  have n3 : gen cross'D (isChordDiagram_of_ends rfl) (by decide) ≠
      gen seqD (isChordDiagram_of_ends rfl) (by decide) :=
    gen_ne _ _ _ _ (by simp [cross'D, seqD, fourFeet])
  rw [Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne n1.symm, Finsupp.single_eq_of_ne n2.symm,
    Finsupp.single_eq_of_ne n3.symm] at h1
  norm_num at h1

/-- Competitor: the completion `Â(X)` has formal sums with no zero term, which `A(X)` has not. -/
theorem not_completedChordModule_exists_eq_zero :
    ¬ ∀ (X : TangleSkeleton) (a : X.CompletedChordModule ℚ), ∃ n, a n = 0 := fun h => by
  obtain ⟨a, ha⟩ := exists_completedChordModule_forall_ne_zero
  obtain ⟨n, hn⟩ := h _ a
  exact ha n hn

/-- Competitor: `A(X(2,0))` has no element all of whose terms are nonzero, which the completion
has. -/
theorem not_exists_gradedChordModule_forall_ne_zero :
    ¬ ∃ a : (linesCircles 2 0).GradedChordModule ℚ, ∀ n, a n ≠ 0 := fun ⟨a, ha⟩ => by
  obtain ⟨n, hn⟩ := gradedChordModule_exists_eq_zero _ a
  exact ha n hn

end Competitors

end ChordDiagramAlgebraSanity

namespace ChordDiagramAlgebraSanity

open JacobiDiagram JacobiDiagram.HalfEdge TangleSkeleton

section Reparametrised

/-- The lines of `X(p,q)` run upwards: each point of the top line is the end of its line and each
point of the bottom line is the start of its line, so both sign words consist of `p` signs `-1`.
Fails if the lines run downwards. -/
theorem topWord_bottomWord_linesCircles (p q : ℕ) :
    (linesCircles p q).topWord = FreeMonoid.ofList (List.replicate p (-1)) ∧
      (linesCircles p q).bottomWord = FreeMonoid.ofList (List.replicate p (-1)) := by
  refine ⟨congrArg FreeMonoid.ofList ?_, congrArg FreeMonoid.ofList ?_⟩
  · exact List.ofFn_const p (-1)
  · exact List.ofFn_const p (-1)

/-- The chord `{0, 2}` on the line: the chord `{0, 1}` with its second foot moved up. -/
def chordL02 : JacobiDiagram Line Empty :=
  chordAt (foot l 0) (foot l 2) (by simp) rfl rfl

theorem chordL02_isChordDiagram : chordL02.IsChordDiagram := fun e he => by
  simp only [chordL02, chordAt, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> exact ⟨_, _, rfl⟩

/-- The chord `{0, 2}` as a generator of `A_1(X(1,0))`. -/
def chordG02 : Line.ChordGenerator 1 := ⟨chordL02, chordL02_isChordDiagram, by decide⟩

theorem chordG_ne_chordG02 : chordG ≠ chordG02 := fun h => by
  have h1 : chordL.ends = chordL02.ends := congrArg (fun D => D.1.ends) h
  have h2 : foot l 2 ∈ chordL.ends := by rw [h1]; simp [chordL02, chordAt]
  simp [chordL, chordAt] at h2

theorem mem_ends_chordL {j : Fin Line.circles ⊕ Fin Line.arcs} {s : ℕ}
    (h : foot j s ∈ chordL.ends) : s = 0 ∨ s = 1 := by
  simpa [chordL, chordAt] using h

theorem isIso_chordL_chordL02 : IsIso chordL chordL02 := by
  refine ⟨Equiv.swap (foot l 1) (foot l 2), ?_, fun v => ⟨v, 0, fun k => ?_⟩, fun y => y.elim,
    fun _ => Equiv.swap 1 2, fun j t => ?_, fun a s t hs ht hst => ?_,
    fun j s t u hs ht hu hst htu => ?_⟩
  · intro e
    have h := Equiv.swap_apply_apply (Equiv.swap (foot l 1) (foot l 2) :
      Equiv.Perm (HalfEdge Line Empty)) (foot l 0) (foot l 1)
    rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), Equiv.swap_apply_left] at h
    show Equiv.swap (foot l 0) (foot l 2) _ = _
    rw [h]
    simp [chordL, chordAt]
  · rw [add_zero]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => by cases h) (fun h => by cases h)
  · obtain rfl := line_comp j
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp_all
  · rcases mem_ends_chordL hs with rfl | rfl <;> rcases mem_ends_chordL ht with rfl | rfl <;>
      simp [Equiv.swap_apply_def] at hst ⊢
  · rcases mem_ends_chordL hs with rfl | rfl <;> rcases mem_ends_chordL ht with rfl | rfl <;>
      rcases mem_ends_chordL hu with rfl | rfl <;> omega

/-- Reparametrisation: the chords `{0, 1}` and `{0, 2}` on the line are different diagrams, carried
to each other by a diffeomorphism of the line, and they have the same class in `A_1(X(1,0))`.
Fails if diagrams are not taken up to the diffeomorphisms of the components. -/
theorem chordModule_chord_reparam :
    Finsupp.single chordG (1 : ℚ) ≠ Finsupp.single chordG02 1 ∧
      (Submodule.Quotient.mk (.single chordG 1) : Line.ChordModule ℚ 1) =
        Submodule.Quotient.mk (.single chordG02 1) := by
  refine ⟨fun h => chordG_ne_chordG02 ?_, (Submodule.Quotient.eq _).2 (Submodule.subset_span
    (Or.inl ⟨chordG, chordG02, isIso_chordL_chordL02, rfl⟩))⟩
  exact (Finsupp.single_left_injective (one_ne_zero : (1 : ℚ) ≠ 0)) h

end Reparametrised

end ChordDiagramAlgebraSanity

/-! ### Chord diagrams determined by their intersection graph: `A^M` and the quotient `A / A^M`

Tests of `ReducedChordDiagramAlgebra.MutantQuotient` and of what it is built from: the class
`ReducedChordDiagramAlgebra.mk` of a diagram in `Aʳ`, the intersection graph of a linear chord
diagram, and the span `A^M = ReducedChordDiagramAlgebra.intersectionDetermined` of the classes of
the diagrams determined by their intersection graph. The diagrams with at most two chords are
worked out: for each, its intersection graph, its class in `Aʳ` and its class in `A / A^M`.

The source records that `A_n / A^M_n` is zero for `n ≤ 10` and that no explicit pair of diagrams
with the same intersection graph and different classes is known (the least such pair has eleven
chords). So the tests below show classes of `A` that die in `A / A^M`, among them a nonzero one,
and none that survives. -/

namespace ChordDiagramAlgebraSanity

section MutantQuotient

open LinearChordDiagram

/-- The class of two crossed chords is not a rational multiple of the unit of `Aʳ`. -/
theorem smul_one_ne_mk_crossCD (c : ℚ) :
    c • (1 : ReducedChordDiagramAlgebra ℚ) ≠ ReducedChordDiagramAlgebra.mk ℚ crossCD :=
  smul_one_ne_mkAlgHom_of_pair_zero rfl rfl c

/-- The diagram `{0, 1}, {2, 3}, …` of `n` chords side by side has no two chords that intersect. -/
theorem intersectionGraph_parallel (n : ℕ) : (parallel n).intersectionGraph = ⊥ := by
  have hv : ∀ a : {i // i < (parallel n).pair i}, (parallel n).pair a.1 = a.1 + 1 := by
    rintro ⟨i, hi⟩
    change i < (if i < 2 * n then (if i % 2 = 0 then i + 1 else i - 1) else i) at hi
    show (if i < 2 * n then (if i % 2 = 0 then i + 1 else i - 1) else i) = i + 1
    split_ifs at hi ⊢ <;> omega
  ext a b
  simp only [LinearChordDiagram.intersectionGraph, SimpleGraph.bot_adj, iff_false]
  rw [hv a, hv b]
  omega

/-- A diagram with the two nested chords `{0, 3}` and `{1, 2}` has no two chords that intersect. -/
theorem intersectionGraph_nested (D : LinearChordDiagram) (hD : D.degree = 2)
    (h0 : D.pair 0 = 3) : D.intersectionGraph = ⊥ := by
  obtain ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e1, e2, e3⟩ := degree_two_cases D hD
  · omega
  · omega
  · have hv : ∀ a : {i // i < D.pair i}, a.1 = 0 ∨ a.1 = 1 := by
      rintro ⟨i, hi⟩
      show i = 0 ∨ i = 1
      by_cases h4 : i < 4
      · interval_cases i <;> omega
      · have := (D.pair_eq_self i).2 (by omega)
        omega
    ext a b
    simp only [LinearChordDiagram.intersectionGraph, SimpleGraph.bot_adj, iff_false]
    rcases hv a with ha | ha <;> rcases hv b with hb | hb <;> rw [ha, hb] <;> omega

/-- The class of every chord diagram with at most two chords lies in `A^M`: such a diagram is
empty, or has an isolated chord (its class is zero), or is the diagram of two crossed chords,
which is the only diagram with its intersection graph. -/
theorem mk_mem_intersectionDetermined_of_degree_le_two (D : LinearChordDiagram)
    (h : D.degree ≤ 2) :
    ReducedChordDiagramAlgebra.mk ℚ D ∈ ReducedChordDiagramAlgebra.intersectionDetermined ℚ := by
  rcases (by omega : D.degree = 0 ∨ D.degree = 1 ∨ D.degree = 2) with h0 | h1 | h2
  · rw [eq_empty_of_degree_eq_zero D h0, show ReducedChordDiagramAlgebra.mk ℚ
      LinearChordDiagram.empty = 1 from mkAlgHom_empty ℚ]
    exact one_mem_intersectionDetermined
  · rw [show ReducedChordDiagramAlgebra.mk ℚ D = 0 from
      mkAlgHom_eq_zero_of_hasIsolatedChord ℚ (hasIsolatedChord_of_degree_eq_one D h1)]
    exact Submodule.zero_mem _
  · by_cases hp : D.pair 0 = 2
    · rw [eq_of_degree_two_of_pair_zero h2 (rfl : crossCD.degree = 2) hp
        (rfl : crossCD.pair 0 = 2)]
      exact crossCD_mem_intersectionDetermined
    · rw [show ReducedChordDiagramAlgebra.mk ℚ D = 0 from mkAlgHom_eq_zero_of_hasIsolatedChord ℚ
        (hasIsolatedChord_of_degree_two_of_pair_zero_ne D h2 hp)]
      exact Submodule.zero_mem _

/-- Value: in `A / A^M` the class of a chord diagram with at most two chords is zero: no chord
diagram with at most two chords distinguishes mutants. -/
theorem mutantQuotient_mk_eq_zero_of_degree_le_two (D : LinearChordDiagram) (h : D.degree ≤ 2) :
    Submodule.Quotient.mk (ReducedChordDiagramAlgebra.mk ℚ D) =
      (0 : ReducedChordDiagramAlgebra.MutantQuotient ℚ) :=
  (Submodule.Quotient.mk_eq_zero _).2 (mk_mem_intersectionDetermined_of_degree_le_two D h)

/-- Value, the empty diagram: its class is the unit of `Aʳ`, and is zero in `A / A^M`; so `A^M`
is a subspace of `A` and not an ideal unless it is everything. -/
theorem mutantQuotient_empty :
    ReducedChordDiagramAlgebra.mk ℚ LinearChordDiagram.empty = 1 ∧
      Submodule.Quotient.mk (ReducedChordDiagramAlgebra.mk ℚ LinearChordDiagram.empty) =
        (0 : ReducedChordDiagramAlgebra.MutantQuotient ℚ) :=
  ⟨mkAlgHom_empty ℚ, mutantQuotient_mk_eq_zero_of_degree_le_two _ (Nat.zero_le 2)⟩

/-- Value, two crossed chords `{0, 2}`, `{1, 3}`: the two chords intersect, so they are joined in
the intersection graph; the class of the diagram in `Aʳ` is not a multiple of the unit, so it is
not zero; and it is zero in `A / A^M`. Fails if the graph joins nested chords in place of crossing
ones, if no chords are ever joined, or if the class of a diagram is always zero. -/
theorem mutantQuotient_crossCD :
    crossCD.intersectionGraph.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
      (∀ c : ℚ, c • (1 : ReducedChordDiagramAlgebra ℚ) ≠ ReducedChordDiagramAlgebra.mk ℚ crossCD) ∧
      Submodule.Quotient.mk (ReducedChordDiagramAlgebra.mk ℚ crossCD) =
        (0 : ReducedChordDiagramAlgebra.MutantQuotient ℚ) :=
  ⟨Or.inl ⟨by decide, by decide, by decide⟩, smul_one_ne_mk_crossCD,
    mutantQuotient_mk_eq_zero_of_degree_le_two crossCD le_rfl⟩

/-- Value, `n + 1` chords side by side `{0, 1}, {2, 3}, …`: no two of them intersect, so the
intersection graph has no edge; each chord is isolated, so the class of the diagram is zero in
`Aʳ` (one-term relation), and in `A / A^M`. -/
theorem mutantQuotient_parallel (n : ℕ) :
    (parallel (n + 1)).intersectionGraph = ⊥ ∧
      ReducedChordDiagramAlgebra.mk ℚ (parallel (n + 1)) = 0 ∧
      Submodule.Quotient.mk (ReducedChordDiagramAlgebra.mk ℚ (parallel (n + 1))) =
        (0 : ReducedChordDiagramAlgebra.MutantQuotient ℚ) := by
  have h0 : ReducedChordDiagramAlgebra.mk ℚ (parallel (n + 1)) = 0 :=
    mkAlgHom_eq_zero_of_hasIsolatedChord ℚ (hasIsolatedChord_parallel n.succ_pos)
  exact ⟨intersectionGraph_parallel _, h0, by rw [h0, Submodule.Quotient.mk_zero]⟩

/-- Value, two nested chords `{0, 3}`, `{1, 2}`: nested chords do not intersect, so the
intersection graph has no edge, as for two chords side by side; the class is zero in `A / A^M`. -/
theorem mutantQuotient_nested (D : LinearChordDiagram) (hD : D.degree = 2) (h0 : D.pair 0 = 3) :
    D.intersectionGraph = ⊥ ∧
      Submodule.Quotient.mk (ReducedChordDiagramAlgebra.mk ℚ D) =
        (0 : ReducedChordDiagramAlgebra.MutantQuotient ℚ) :=
  ⟨intersectionGraph_nested D hD h0, mutantQuotient_mk_eq_zero_of_degree_le_two D hD.le⟩

/-- Property: a diagram whose class is shared by all diagrams with an isomorphic intersection
graph has class zero in `A / A^M`; with `E = D` this is the rule that puts `[D]` into `A^M`. -/
theorem mutantQuotient_mk_eq_zero_of_iso {D E : LinearChordDiagram}
    (hD : ∀ F : LinearChordDiagram, Nonempty (D.intersectionGraph ≃g F.intersectionGraph) →
      ReducedChordDiagramAlgebra.mk ℚ F = ReducedChordDiagramAlgebra.mk ℚ D)
    (h : Nonempty (D.intersectionGraph ≃g E.intersectionGraph)) :
    Submodule.Quotient.mk (ReducedChordDiagramAlgebra.mk ℚ E) =
      (0 : ReducedChordDiagramAlgebra.MutantQuotient ℚ) := by
  rw [hD E h]
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨D, rfl, hD⟩)

/-- Property: `A^M` is the sum of its parts `A^M_n`, the span of the classes of the diagrams with
`n` chords that are determined by their intersection graph; so two elements of `A` have the same
class in `A / A^M` exactly when their difference lies in the sum of the `A^M_n`. -/
theorem mutantQuotient_mk_eq_iff (x y : ReducedChordDiagramAlgebra ℚ) :
    @Eq (ReducedChordDiagramAlgebra.MutantQuotient ℚ) (Submodule.Quotient.mk x)
        (Submodule.Quotient.mk y) ↔
      x - y ∈ ⨆ n : ℕ, Submodule.span ℚ {z | ∃ D : LinearChordDiagram, D.degree = n ∧
        z = ReducedChordDiagramAlgebra.mk ℚ D ∧ ∀ E : LinearChordDiagram,
          Nonempty (D.intersectionGraph ≃g E.intersectionGraph) →
            ReducedChordDiagramAlgebra.mk ℚ E = ReducedChordDiagramAlgebra.mk ℚ D} := by
  have hsup : ReducedChordDiagramAlgebra.intersectionDetermined ℚ =
      ⨆ n : ℕ, Submodule.span ℚ {z | ∃ D : LinearChordDiagram, D.degree = n ∧
        z = ReducedChordDiagramAlgebra.mk ℚ D ∧ ∀ E : LinearChordDiagram,
          Nonempty (D.intersectionGraph ≃g E.intersectionGraph) →
            ReducedChordDiagramAlgebra.mk ℚ E = ReducedChordDiagramAlgebra.mk ℚ D} := by
    refine le_antisymm (Submodule.span_le.2 ?_) (iSup_le fun n => Submodule.span_mono ?_)
    · rintro z ⟨D, rfl, hD⟩
      exact Submodule.mem_iSup_of_mem D.degree (Submodule.subset_span ⟨D, rfl, rfl, hD⟩)
    · rintro z ⟨D, -, rfl, hD⟩
      exact ⟨D, rfl, hD⟩
  rw [← hsup]
  exact Submodule.Quotient.eq _

/-- Non-example: `A / A^M` is a proper quotient of `A`: the class of two crossed chords is not
zero in `A` and is zero in `A / A^M`, so the map `A → A / A^M` is not injective. Fails if nothing
is divided out. -/
theorem mutantQuotient_mk_not_injective :
    ¬ Function.Injective (β := ReducedChordDiagramAlgebra.MutantQuotient ℚ)
      Submodule.Quotient.mk := fun hinj =>
  smul_one_ne_mk_crossCD 0 (by
    rw [zero_smul]
    exact (hinj ((mutantQuotient_mk_eq_zero_of_degree_le_two crossCD le_rfl).trans
      (Submodule.Quotient.mk_zero _).symm)).symm)

/-- Property: `A / A^M` is spanned by the classes of the chord diagrams. -/
theorem mutantQuotient_span_range_mk :
    Submodule.span ℚ (Set.range (α := ReducedChordDiagramAlgebra.MutantQuotient ℚ)
      fun D : LinearChordDiagram => Submodule.Quotient.mk (ReducedChordDiagramAlgebra.mk ℚ D)) =
        ⊤ := by
  have h := congrArg (Submodule.map (ReducedChordDiagramAlgebra.intersectionDetermined ℚ).mkQ)
    (span_range_mkAlgHom ℚ)
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_mkQ, ← Set.range_comp] at h
  exact h

end MutantQuotient

end ChordDiagramAlgebraSanity

namespace ChordDiagramAlgebraSanity

open TangleSkeleton

section Counting

/-- Counting: `X(p,q)` has `p + q` components, and `2 * p` boundary points: two for each line and
none for a circle. Fails with a circle too many or too few, with a line too many or too few, and
if `p` counts the circles and `q` the lines. -/
theorem card_components_card_boundary_linesCircles (p q : ℕ) :
    Fintype.card (Fin (linesCircles p q).circles ⊕ Fin (linesCircles p q).arcs) = p + q ∧
      Fintype.card (Fin (linesCircles p q).top ⊕ Fin (linesCircles p q).bottom) = 2 * p := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  exact ⟨Nat.add_comm q p, (Nat.two_mul p).symm⟩

/-- Non-example: `X(p,0)`, the manifold under the algebra `A(p)`, has no circle: each of its
components is a line. Fails with a circle too many. -/
theorem isRight_of_linesCircles_zero (p : ℕ)
    (j : Fin (linesCircles p 0).circles ⊕ Fin (linesCircles p 0).arcs) : j.isRight = true := by
  rcases j with j | j
  · exact j.elim0
  · rfl

end Counting

end ChordDiagramAlgebraSanity

namespace ChordDiagramAlgebraSanity

open JacobiDiagram JacobiDiagram.HalfEdge TangleSkeleton

section Legs

/-- A strut from the point `0` of the line to a univalent vertex of colour `0` off the line. -/
def legStrut : JacobiDiagram Line (Fin 1) := chordAt (foot l 0) (leg 0 0) (by simp) rfl rfl

/-- Non-instance: a diagram with a univalent vertex off the skeleton is no chord diagram, although
it has no trivalent vertex. Fails if a chord diagram is any diagram without trivalent vertices. -/
theorem legStrut_not_isChordDiagram :
    (∀ e ∈ legStrut.ends, e.isInner = false) ∧ ¬ legStrut.IsChordDiagram := by
  refine ⟨fun e he => ?_, fun h => ?_⟩
  · simp only [legStrut, chordAt, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rfl
  · obtain ⟨j, t, h⟩ := h (leg 0 0) (by simp [legStrut, chordAt])
    cases h

/-- No skeleton: each univalent vertex of a coloured Jacobi diagram is a leg, with its colour in
`Fin p`; none is a point of a line or of a circle. Fails if the diagrams are drawn on a line. -/
theorem coloured_univalent_eq_leg (p : ℕ) (D : ColouredJacobiDiagram p) :
    ∀ e ∈ D.1.ends, e.isInner = false → ∃ y n, e = leg y n := by
  rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) _ h
  · cases h
  · exact ⟨y, n, rfl⟩
  · exact j.elim (fun i => i.elim0) (fun i => i.elim0)

/-- Without colours and without skeleton there is one coloured Jacobi diagram only, the empty
one. Fails if the diagrams are drawn on a line: a chord between two points of the line is then a
second one. -/
theorem subsingleton_coloured_zero : Subsingleton (ColouredJacobiDiagram 0) := by
  refine ⟨fun D D' => Subtype.ext ?_⟩
  have h := ends_eq_empty_of_zero D
  have h' := ends_eq_empty_of_zero D'
  have hp : D.1.pair = D'.1.pair := funext fun x =>
    ((D.1.pair_eq_self x).2 (h ▸ Finset.notMem_empty x)).trans
      ((D'.1.pair_eq_self x).2 (h' ▸ Finset.notMem_empty x)).symm
  obtain ⟨⟨e, f, _, _, _⟩, _⟩ := D
  obtain ⟨⟨e', f', _, _, _⟩, _⟩ := D'
  dsimp only at h h' hp ⊢
  subst h h' hp
  rfl

end Legs

end ChordDiagramAlgebraSanity
