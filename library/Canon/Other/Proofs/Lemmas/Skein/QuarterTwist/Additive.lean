import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.Degree

/-!
# The degree of one chord diagram above another

Put one list of chords above another with other ends. The degree of the whole is the sum of the
degrees and of the number of pairs of an end of the upper one below an end of the lower one.
-/

namespace Canon.ChordCalculus

variable {α : Type*} [LinearOrder α]

/-- The number of pairs of a point of the first list below a point of the second. -/
def pairsBelow (S T : List α) : ℕ := (T.map (numBelow S)).sum

lemma pairsBelow_append_left (S S' T : List α) :
    pairsBelow (S ++ S') T = pairsBelow S T + pairsBelow S' T := by
  simp [pairsBelow, funext (numBelow_append S S'), List.sum_map_add]

lemma pairsBelow_append_right (S T T' : List α) :
    pairsBelow S (T ++ T') = pairsBelow S T + pairsBelow S T' := by
  simp [pairsBelow]

lemma pairsBelow_perm_left {S S' : List α} (h : S.Perm S') (T : List α) :
    pairsBelow S T = pairsBelow S' T := by
  simp [pairsBelow, funext (numBelow_perm h)]

lemma pairsBelow_perm_right (S : List α) {T T' : List α} (h : T.Perm T') :
    pairsBelow S T = pairsBelow S T' :=
  (h.map _).sum_eq

/-- Of two different points one is below the other. -/
lemma pairsBelow_add_swap {S T : List α} (h : ∀ s ∈ S, s ∉ T) :
    pairsBelow S T + pairsBelow T S = S.length * T.length := by
  induction T with
  | nil => simp [pairsBelow, show numBelow ([] : List α) = fun _ => 0 from rfl]
  | cons t T ih =>
    have h' : ∀ s ∈ S, s ≠ t := fun s hs e => h s hs (e ▸ List.mem_cons_self)
    have key : numBelow S t + pairsBelow [t] S = S.length := by
      have : pairsBelow [t] S = S.countP fun s => !decide (s < t) := by
        clear ih h
        induction S with
        | nil => rfl
        | cons s S ihS =>
          have hs := h' s List.mem_cons_self
          simp only [pairsBelow, numBelow, List.map_cons, List.sum_cons, List.countP_cons,
            List.countP_nil] at ihS ⊢
          rw [ihS fun s' hs' => h' s' (List.mem_cons_of_mem _ hs')]
          rcases lt_or_gt_of_ne hs with hlt | hlt <;> simp [hlt, hlt.not_gt, add_comm]
      rw [this, numBelow, List.length_eq_countP_add_countP (fun s => decide (s < t)) (l := S)]
      simp [-not_lt]
    rw [show t :: T = [t] ++ T from rfl, pairsBelow_append_left, pairsBelow_append_right,
      List.length_append, List.length_singleton, mul_add, mul_one,
      ← ih fun s hs hT => h s hs (List.mem_cons_of_mem _ hT)]
    have : pairsBelow S [t] = numBelow S t := by simp [pairsBelow]
    omega

lemma length_ends {β : Type*} (l : List (β × β)) : (ends l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x r ih => simp [ih]; omega

/-- The ends are the smaller and the greater ends. -/
lemma ends_perm_min_max (l : List (α × α)) :
    (ends l).Perm ((l.map fun x => min x.1 x.2) ++ l.map fun x => max x.1 x.2) := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    rw [ends_cons, List.map_cons, List.map_cons, List.cons_append]
    have h : [x.1, x.2].Perm [min x.1 x.2, max x.1 x.2] := by
      rcases le_total x.1 x.2 with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]
        exact List.Perm.swap _ _ _
    refine (h.append ih).trans ?_
    simp only [List.cons_append, List.nil_append]
    exact List.perm_middle.symm.cons _

/-- Membership between the ends, counted by the ends below the point. -/
lemma betweenNum_eq {x : α × α} {t : α} (h1 : x.1 ≠ t) (h2 : x.2 ≠ t) :
    betweenNum x t = (numBelow [x.1, x.2] t : ZMod 4) + 2 * (numBelow [max x.1 x.2] t : ZMod 4) :=
        by
  rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b <;>
    simp [betweenNum, Between, numBelow, a, b, a.not_gt, b.not_gt] <;> decide

/-- One diagram above another: the degrees and the pairs of ends add up. -/
theorem twistDegree_append {l m : List (α × α)} (hn : (ends (l ++ m)).Nodup) :
    twistDegree (l ++ m) =
      twistDegree l + twistDegree m + (pairsBelow (ends l) (ends m) : ZMod 4) := by
  rw [ends_append] at hn
  have hd : ∀ s ∈ ends l, s ∉ ends m := fun s hs ht => (List.nodup_append.1 hn).2.2 s hs s ht rfl
  set mins := fun k : List (α × α) => k.map fun x => min x.1 x.2
  set maxs := fun k : List (α × α) => k.map fun x => max x.1 x.2
  have hmm : ∀ {k : List (α × α)} {t : α}, t ∈ mins k ++ maxs k ↔ t ∈ ends k := fun {k t} =>
    (ends_perm_min_max k).mem_iff.symm
  -- the signs by the pairs below
  have hG : ∀ k : List (α × α), ∀ t, t ∉ ends k → (k.map fun x => betweenNum x t).sum =
      (numBelow (ends k) t : ZMod 4) + 2 * (numBelow (maxs k) t : ZMod 4) := by
    intro k t
    induction k with
    | nil => simp [numBelow, maxs]
    | cons x r ih =>
      intro ht
      simp only [ends_cons, List.mem_cons, not_or] at ht
      rw [List.map_cons, List.sum_cons, ih ht.2.2, betweenNum_eq (Ne.symm ht.1) (Ne.symm ht.2.1)]
      simp only [ends_cons, maxs, List.map_cons, numBelow, List.countP_cons, List.countP_nil]
      push_cast
      ring
  have hsign : ∀ k : List (α × α), (∀ t ∈ ends k, t ∉ ends l) → signBetween l k =
      (pairsBelow (ends l) (mins k) : ZMod 4) + 2 * pairsBelow (maxs l) (mins k) -
        (pairsBelow (ends l) (maxs k) + 2 * pairsBelow (maxs l) (maxs k)) := by
    intro k
    induction k with
    | nil => simp [signBetween, pairsBelow, mins, maxs]
    | cons y r ih =>
      intro hk
      have h1 : min y.1 y.2 ∈ ends (y :: r) ∧ max y.1 y.2 ∈ ends (y :: r) :=
        ⟨hmm.1 (by simp [mins]), hmm.1 (by simp [maxs])⟩
      have : signBetween l (y :: r) = (l.map fun x => chordSign x y).sum + signBetween l r := by
        simp [signBetween, List.sum_map_add]
      rw [this, ih fun t ht => hk t (by simp [ht])]
      have hsub : ∀ f g : α × α → ZMod 4,
          (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := fun f g => by
        rw [eq_sub_iff_add_eq, ← List.sum_map_add]
        simp
      simp only [chordSign, hsub, hG l _ (hk _ h1.1), hG l _ (hk _ h1.2)]
      simp only [pairsBelow, mins, maxs, List.map_cons, List.sum_cons, Nat.cast_add]
      ring
  have q1 := pairsBelow_add_swap (S := maxs l) (T := ends m) fun s hs =>
    hd s (hmm.1 (List.mem_append_right _ hs))
  have q2 := pairsBelow_add_swap (S := ends l) (T := ends m) hd
  rw [pairsBelow_perm_left (ends_perm_min_max l) (ends m), pairsBelow_append_left] at q2
  rw [pairsBelow_perm_right (ends m) (ends_perm_min_max l), pairsBelow_append_right] at q2
  rw [pairsBelow_perm_right _ (ends_perm_min_max m), pairsBelow_append_right,
    length_ends, show (maxs l).length = l.length by simp [maxs]] at q1
  simp only [pairsBelow_perm_right _ (ends_perm_min_max m), pairsBelow_append_right,
    length_ends] at q2
  have hrank : startRank (l ++ m) = startRank l + startRank m +
      (pairsBelow (ends m) (mins l) + pairsBelow (ends l) (mins m)) := by
    simp only [startRank, pairsBelow, ends_append, numBelow_append, mins, List.map_append,
      List.sum_append, List.map_map, List.sum_map_add, Function.comp_def]
    ring
  simp only [twistDegree, crossingSignSum_append, hsign m fun t ht hl' => hd t hl' ht, hrank]
  have q1' := congrArg (Nat.cast : ℕ → ZMod 4) q1
  have q2' := congrArg (Nat.cast : ℕ → ZMod 4) q2
  push_cast at q1' q2' ⊢
  simp only [pairsBelow_perm_left (ends_perm_min_max l), pairsBelow_append_left,
    pairsBelow_perm_right _ (ends_perm_min_max m), pairsBelow_append_right]
  push_cast
  simp only [mins, maxs] at q1' ⊢
  linear_combination (norm := (ring_nf; reduce_mod_char)) 2 * q2' + 2 * q1'

end Canon.ChordCalculus
