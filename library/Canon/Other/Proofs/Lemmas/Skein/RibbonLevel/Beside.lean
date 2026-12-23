import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.LevelPath

/-!
# Points beside a group of points

A level may consist of a group of points and of others that are each wholly to its left or to its
right. Then the others are listed round the group, and while they stand still the word of the whole
is the word of the group between their strands.

## Main definitions

* `Canon.Skein.RibbonLevel.IsBeside`: other points are to one side of a group or to the other.
* `Canon.Skein.RibbonLevel.leftPart`, `Canon.Skein.RibbonLevel.rightPart`: the points on each side.

## Main results

* `Canon.Skein.RibbonLevel.listing_sumElim`: the order of a level with a group in it.
* `Canon.Skein.RibbonLevel.IsLevelWord.exists_whisker`: strands that stand still are padding.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w w'

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}
  {ι' : Type w'}

/-- Legs given by offsets and framings, placed round a centre. -/
def placed (c : ℝ × ℝ) (b : Level ι') : Level ι' := fun j => (c + (b j).1, (b j).2)

/-- The points of `o` are off the line over `x₀`, and each is on that side of the points of `c` on
which it is of the line. -/
def IsBeside (o : Level ι) (x₀ : ℝ) (c : Level ι') : Prop :=
  ∀ i, ((o i).1.1 < x₀ ∧ ∀ j, (o i).1.1 < (c j).1.1) ∨ (x₀ < (o i).1.1 ∧ ∀ j, (c j).1.1 < (o i).1.1)

/-- Points that are nearer to a line in `x` than all points of `o` have these beside them. -/
theorem isBeside_of_lt {o : Level ι} {x₀ : ℝ} {c : Level ι'} (hne : ∀ i, (o i).1.1 ≠ x₀)
    (h : ∀ i j, |(c j).1.1 - x₀| < |(o i).1.1 - x₀|) : IsBeside o x₀ c := by
  intro i
  rcases (hne i).lt_or_gt with hi | hi
  · refine .inl ⟨hi, fun j => ?_⟩
    have := h i j
    rw [abs_of_neg (sub_neg.2 hi)] at this
    linarith [(abs_lt.1 this).1]
  · refine .inr ⟨hi, fun j => ?_⟩
    have := h i j
    rw [abs_of_pos (sub_pos.2 hi)] at this
    linarith [(abs_lt.1 this).2]

theorem IsBeside.ne {o : Level ι} {x₀ : ℝ} {c : Level ι'} (h : IsBeside o x₀ c) (i : ι) :
    (o i).1.1 ≠ x₀ := by
  rcases h i with ⟨hi, -⟩ | ⟨hi, -⟩
  exacts [hi.ne, hi.ne']

/-- Two groups of distinct points without a common place form a level. -/
theorem IsLevel.sumElim_of_ne {o : Level ι} {c : Level ι'} (ho : IsLevel o) (hc : IsLevel c)
    (h : ∀ i j, (o i).1 ≠ (c j).1) : IsLevel (Sum.elim o c) := by
  refine ⟨?_, Sum.forall.2 ⟨ho.2, hc.2⟩⟩
  rintro (i | i) (j | j) hij
  exacts [congrArg _ (ho.1 hij), absurd hij (h i j), absurd hij.symm (h j i), congrArg _ (hc.1 hij)]

theorem IsLevel.inl {o : Level ι} {c : Level ι'} (h : IsLevel (Sum.elim o c)) : IsLevel o :=
  ⟨fun _ _ hij => Sum.inl_injective (h.1 hij), fun i => h.2 (.inl i)⟩

theorem IsLevel.inr {o : Level ι} {c : Level ι'} (h : IsLevel (Sum.elim o c)) : IsLevel c :=
  ⟨fun _ _ hij => Sum.inr_injective (h.1 hij), fun i => h.2 (.inr i)⟩

variable [Fintype ι] [Fintype ι'] (e : ι → TangleEnd κ) (e' : ι' → TangleEnd κ)

/-- The points left of the line over `x₀`. -/
def leftPart (o : Level ι) (x₀ : ℝ) : List ι :=
  (listing o).filter fun i => decide ((o i).1.1 < x₀)

/-- The points right of the line over `x₀`. -/
def rightPart (o : Level ι) (x₀ : ℝ) : List ι :=
  (listing o).filter fun i => decide (x₀ < (o i).1.1)

theorem mem_leftPart {o : Level ι} {x₀ : ℝ} {i : ι} :
    i ∈ leftPart o x₀ ↔ (o i).1.1 < x₀ := by
  simp [leftPart, mem_listing]

theorem mem_rightPart {o : Level ι} {x₀ : ℝ} {i : ι} :
    i ∈ rightPart o x₀ ↔ x₀ < (o i).1.1 := by
  simp [rightPart, mem_listing]

theorem nodup_leftPart_append_rightPart (o : Level ι) (x₀ : ℝ) :
    (leftPart o x₀ ++ rightPart o x₀).Nodup :=
  List.nodup_append.2 ⟨(nodup_listing o).filter _, (nodup_listing o).filter _, fun _ hi _ hj hij =>
    (mem_leftPart.1 hi).not_gt (hij ▸ mem_rightPart.1 hj)⟩

/-- The points on the two sides of a free line are all points. -/
theorem perm_leftPart_rightPart {o o' : Level ι} {x₀ x₁ : ℝ} (h : ∀ i, (o i).1.1 ≠ x₀)
    (h' : ∀ i, (o' i).1.1 ≠ x₁) :
    (leftPart o x₀ ++ rightPart o x₀).Perm (leftPart o' x₁ ++ rightPart o' x₁) := by
  refine (List.perm_ext_iff_of_nodup (nodup_leftPart_append_rightPart o x₀)
    (nodup_leftPart_append_rightPart o' x₁)).2 fun i => ?_
  simp [mem_leftPart, mem_rightPart, (h i).lt_or_gt, (h' i).lt_or_gt]

/-- A group with other points beside it stands between them. -/
theorem listing_sumElim {o : Level ι} {x₀ : ℝ} {c : Level ι'} (h : IsLevel (Sum.elim o c))
    (hb : IsBeside o x₀ c) : listing (Sum.elim o c) =
      (leftPart o x₀).map .inl ++ ((listing c).map .inr ++ (rightPart o x₀).map .inl) := by
  have hl : ∀ i ∈ leftPart o x₀, ∀ j, (o i).1.1 < (c j).1.1 := fun i hi j => by
    rcases hb i with ⟨-, h'⟩ | ⟨h', -⟩
    exacts [h' j, absurd (mem_leftPart.1 hi) h'.not_gt]
  have hr : ∀ i ∈ rightPart o x₀, ∀ j, (c j).1.1 < (o i).1.1 := fun i hi j => by
    rcases hb i with ⟨h', -⟩ | ⟨-, h'⟩
    exacts [absurd (mem_rightPart.1 hi) h'.not_gt, h' j]
  refine listing_eq _ h ?_ (Sum.forall.2 ⟨fun i => ?_, fun j => ?_⟩) ?_
  · refine List.nodup_append.2 ⟨((nodup_listing o).filter _).map Sum.inl_injective,
      List.nodup_append.2 ⟨(nodup_listing c).map Sum.inr_injective,
        ((nodup_listing o).filter _).map Sum.inl_injective, ?_⟩, ?_⟩
    · simp
    · simp only [List.forall_mem_map, List.forall_mem_append, ne_eq, Sum.inl.injEq, reduceCtorEq,
        not_false_eq_true, implies_true, true_and]
      rintro i hi j hj rfl
      exact (mem_leftPart.1 hi).not_gt (mem_rightPart.1 hj)
  · simpa [mem_leftPart, mem_rightPart] using (hb.ne i).lt_or_gt
  · simp [mem_listing]
  · simp only [List.pairwise_append, List.pairwise_map, List.forall_mem_map,
      List.forall_mem_append, leftOf, Sum.elim_inl, Sum.elim_inr, decide_eq_true_eq]
    refine ⟨?_, ⟨?_, ?_, fun j _ i hi => .inl (hr i hi j)⟩, fun i hi =>
      ⟨fun j _ => .inl (hl i hi j),
        fun k hk => .inl ((mem_leftPart.1 hi).trans (mem_rightPart.1 hk))⟩⟩
    · exact ((pairwise_listing o).filter _).imp fun h => of_decide_eq_true h
    · exact (pairwise_listing c).imp fun h => of_decide_eq_true h
    · exact ((pairwise_listing o).filter _).imp fun h => of_decide_eq_true h

/-- A group with other points beside it has its ends between theirs. -/
theorem levelEnds_sumElim {o : Level ι} {x₀ : ℝ} {c : Level ι'} (h : IsLevel (Sum.elim o c))
    (hb : IsBeside o x₀ c) : levelEnds (Sum.elim e e') (Sum.elim o c) =
      (leftPart o x₀).map e ++ (levelEnds e' c ++ (rightPart o x₀).map e) := by
  simp [levelEnds, listing_sumElim h hb, Function.comp_def]

/-- Points in increasing `x` are listed in their order. -/
theorem listing_eq_finRange {n : ℕ} {c : Level (Fin n)} (hc : IsLevel c)
    (hmono : StrictMono fun j => (c j).1.1) : listing c = List.finRange n :=
  listing_eq _ hc (List.nodup_finRange n) List.mem_finRange
    ((List.pairwise_lt_finRange n).imp fun {i j} hij => by simp [leftOf, hmono hij])

omit [Fintype ι] [Fintype ι'] in
/-- Strands that keep their places on the right may be left out. -/
theorem layeredWord_append_right [DecidableEq ι] (over : ι → ι → Bool) {l m : List ι} (R : List ι)
    (hp : l.Perm m) : layeredWord (Coupon := Coupon) e over (l ++ R) (m ++ R) =
      (layeredWord e over l m).map (Slice.whisker · [] (R.map e)) := by
  induction m generalizing l with
  | nil => simp [hp.eq_nil]
  | cons a m ih =>
    obtain ⟨A, B, ha, rfl, -⟩ := List.exists_erase_eq (hp.symm.subset List.mem_cons_self)
    have hp' : (A ++ B).Perm m := (List.perm_middle.symm.trans hp).cons_inv
    rw [List.append_assoc, List.cons_append, List.cons_append, layeredWord_split e over ha,
      layeredWord_split e over ha, ← List.append_assoc, ih hp']
    simp [Function.comp_def, Slice.whisker_whisker]

variable {e e'}

/-- A small move of a group between standing strands is the move of the group padded by them. -/
theorem stepWord_sumElim {o : Level ι} {x₀ : ℝ} {a c : Level ι'} (ha : IsLevel (Sum.elim o a))
    (hc : IsLevel (Sum.elim o c)) (hba : IsBeside o x₀ a) (hbc : IsBeside o x₀ c) :
    stepWord (Coupon := Coupon) (Sum.elim e e') (Sum.elim o a) (Sum.elim o c) =
      (stepWord e' a c).map
        (Slice.whisker · ((leftPart o x₀).map e) ((rightPart o x₀).map e)) := by
  let := Classical.decEq (ι ⊕ ι')
  let := Classical.decEq ι'
  have hzero : ∀ l : List ι, curlsWord (Coupon := Coupon) (Sum.elim e e')
      (turns (Sum.elim e e') (Sum.elim o a) (Sum.elim o c)) (l.map Sum.inl) = [] := fun l =>
    curlsWord_eq_nil _ (by simp [turns])
  have hperm : ((listing a).map (Sum.inr : ι' → ι ⊕ ι')).Perm ((listing c).map Sum.inr) :=
    ((listing_perm a).trans (listing_perm c).symm).map _
  simp only [stepWord, listing_sumElim ha hba, listing_sumElim hc hbc, curlsWord_append, hzero,
    layeredWord_append_left]
  rw [layeredWord_append_right _ _ _ hperm, layeredWord_map _ _ Sum.inr_injective, curlsWord_map]
  simp [Slice.whisker_whisker, Function.comp_def]
  rfl

/-- The word of a group that moves between standing strands is a word of the group padded by
them. -/
theorem IsLevelWord.exists_whisker {o : Level ι} {x₀ : ℝ} {γ : ℝ → Level ι'} {p q : ℝ}
    {w : List (Slice κ Coupon)}
    (h : IsLevelWord (Sum.elim e e') (fun s => Sum.elim o (γ s)) p q w)
    (hb : ∀ s ∈ Icc p q, IsBeside o x₀ (γ s)) :
    ∃ w', IsLevelWord e' γ p q w' ∧
      w = w'.map (Slice.whisker · ((leftPart o x₀).map e) ((rightPart o x₀).map e)) := by
  obtain ⟨n, t, h0, hn, ht, rfl⟩ := h
  have hmem := mem_Icc_of_monotone_below h0 hn fun k hk => (ht k hk).1
  refine ⟨_, ⟨n, t, h0, hn, fun k hk => ?_, rfl⟩, ?_⟩
  · obtain ⟨hle, a, ha, hc⟩ := ht k hk
    exact ⟨hle, fun j => a (.inr j), ⟨fun i j hij => Sum.inr_injective (ha.1 hij), fun _ => ha.2 _⟩,
      fun s hs i => ⟨(hc s hs (.inr i)).1,
        fun j hj => (hc s hs (.inr i)).2 (.inr j) (by simpa using hj)⟩⟩
  · clear hn
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨hle, a, -, hc⟩ := ht n n.lt_succ_self
      have hlev := fun s hs => (hc s hs).isLevel
      rw [chainWord, chainWord, ih (fun k hk => ht k (by omega)) fun k hk => hmem k (by omega),
        stepWord_sumElim (hlev _ (left_mem_Icc.2 hle)) (hlev _ (right_mem_Icc.2 hle))
          (hb _ (hmem n (by omega))) (hb _ (hmem (n + 1) le_rfl)), List.map_append]

omit [Fintype ι] [Fintype ι'] in
/-- A path of two groups is continuous where both are. -/
theorem continuousOn_sumElim {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → Level ι}
    {g : X → Level ι'} (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun x => Sum.elim (f x) (g x)) S :=
  continuousOn_pi.2 (Sum.forall.2 ⟨continuousOn_pi.1 hf, continuousOn_pi.1 hg⟩)

/-- The chosen word of a group that moves between standing strands is the chosen word of the group
padded by them. -/
theorem wordIsotopic_levelWord_sumElim {o : Level ι} {x₀ : ℝ} {γ : ℝ → Level ι'} {p q : ℝ}
    (hpq : p ≤ q) (hγ : ContinuousOn γ (Icc p q))
    (hlev : ∀ s ∈ Icc p q, IsLevel (Sum.elim o (γ s)))
    (hb : ∀ s ∈ Icc p q, IsBeside o x₀ (γ s)) :
    WordIsotopic (Coupon := Coupon)
      ((leftPart o x₀).map e ++ (levelEnds e' (γ p) ++ (rightPart o x₀).map e))
      ((leftPart o x₀).map e ++ (levelEnds e' (γ q) ++ (rightPart o x₀).map e))
      (levelWord (Sum.elim e e') (fun s => Sum.elim o (γ s)) p q)
      ((levelWord e' γ p q).map
        (Slice.whisker · ((leftPart o x₀).map e) ((rightPart o x₀).map e))) := by
  obtain ⟨w', hw', he⟩ := (isLevelWord_levelWord (Coupon := Coupon) hpq
    (continuousOn_sumElim continuousOn_const hγ) hlev).exists_whisker hb
  rw [he]
  exact hw'.wordIsotopic_levelWord.whisker _ _

end Canon.Skein.RibbonLevel

end
