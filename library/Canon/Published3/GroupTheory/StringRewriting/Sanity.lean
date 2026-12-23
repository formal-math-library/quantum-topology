/-
Tests for leftmost reduction and for the completion of string rewriting systems.
-/
import Canon.Lemmas.Links3.GroupTheory.KnuthBendix
import Canon.Published3.GroupTheory.StringRewriting
import Canon.Published3.GroupTheory.StringRewritingSystem.Sanity
import Mathlib.Data.Bool.Count
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.PresentedGroup

/-!
# Tests for the reduction and the completion of string rewriting systems

* Completion leads to a system that terminates, is confluent and presents the same monoid, and no
  rule of which is superfluous (`complete_spec`, `complete_rules`); so it solves the word problem
  (`normalForm_eq_iff`).
* For a total ordering it stops exactly when there is a finite complete system for the given
  ordering (`complete_dom_iff`), and its result depends on the monoid only (`complete_perm`).  For
  other orderings it may fail (`complete_of_not_comparable`, `complete_length`).
* Examples: for one letter it finds the greatest common divisor; the relations of the triangle group
  `Δ(2, 3, 2)` lead to six rules; for the rule `a b a → a b` it does not stop.
-/

namespace Published3

namespace StringRewritingSanity

open Relation StringRewritingSystem

variable {α : Type*}

/-! ### Reduction orderings -/

section Order

variable (o : ReductionOrder α)

/-- Example: the length-lexicographic ordering for a well-ordering of the letters. -/
theorem exists_reductionOrder_shortlex (r : α → α → Prop) [IsWellOrder α r] :
    ∃ o : ReductionOrder α, o.lt = List.Shortlex r :=
  ⟨.shortlex r, rfl⟩

/-- Example: the ordering by length, in which different words of equal length are not comparable. -/
theorem exists_reductionOrder_length (α : Type*) :
    ∃ o : ReductionOrder α, ∀ u v, o.lt u v ↔ u.length < v.length :=
  ⟨{ lt := fun u v => u.length < v.length
     trans := lt_trans
     wellFounded := InvImage.wf List.length wellFounded_lt
     append := fun x y h => by simpa using h }, fun _ _ => .rfl⟩

/-- Non-example: the lexicographic ordering of the words in two letters, since `b > a b > a a b > ⋯`
is an infinite descending sequence. -/
theorem not_exists_reductionOrder_lex :
    ¬ ∃ o : ReductionOrder Bool, o.lt = List.Lex (· < ·) := by
  rintro ⟨o, h⟩
  have := o.wellFounded.has_min (Set.range fun n => List.replicate n false ++ [true])
    (Set.range_nonempty _)
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := this
  refine hn _ ⟨n + 1, rfl⟩ ?_
  rw [h]
  induction n with
  | zero => exact .rel (by decide)
  | succ n ih =>
    exact .cons (ih fun _ ⟨m, hm⟩ hlt => hn _ ⟨m + 1, rfl⟩ (by
      subst hm
      rw [h] at hlt ⊢
      exact .cons hlt))

/-- No word is smaller than the empty one. -/
theorem not_lt_nil (w : List α) : ¬ o.lt w [] := by
  intro h
  have := o.wellFounded.has_min (Set.range fun n => (List.replicate n w).flatten)
    (Set.range_nonempty _)
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := this
  refine hn _ ⟨n + 1, rfl⟩ ?_
  simpa [List.replicate_succ] using o.append [] (List.replicate n w).flatten h

/-- Non-example: the longer word cannot always be the smaller one. -/
theorem not_exists_reductionOrder_longer :
    ¬ ∃ o : ReductionOrder Unit, ∀ u v, o.lt u v ↔ v.length < u.length := by
  rintro ⟨o, h⟩
  exact not_lt_nil o [()] ((h _ _).2 (by simp))

variable [Std.Trichotomous o.lt]

/-- The empty word is the smallest one in a total ordering. -/
theorem nil_lt {w : List α} (hw : w ≠ []) : o.lt [] w :=
  (trichotomous_of o.lt [] w).resolve_right fun h =>
    h.elim (fun h => hw h.symm) (not_lt_nil o w)

/-- In a total ordering a word is smaller than every longer word that contains it. -/
theorem lt_of_infix {u v : List α} (h : u <:+: v) (hne : u ≠ v) : o.lt u v := by
  obtain ⟨x, y, rfl⟩ := h
  have hx : ∀ x u, x ≠ [] → o.lt u (x ++ u) := fun x u hx => by
    simpa using o.append [] u (nil_lt o hx)
  have hy : ∀ u y, y ≠ [] → o.lt u (u ++ y) := fun u y hy => by
    simpa using o.append u [] (nil_lt o hy)
  by_cases h : x = []
  · subst h
    exact hy _ _ fun hy => hne (by simp [hy])
  · by_cases h' : y = []
    · subst h'
      simpa using hx x u h
    · exact o.trans (hx x u h) (hy _ _ h')

end Order

/-! ### Leftmost reduction -/

section Leftmost

variable [DecidableEq α] {R : StringRewritingSystem α} {w v : List α}

/-- A leftmost step is a reduction, and no rule applies further left. -/
theorem leftmostStep_spec (h : R.leftmostStep w = some v) :
    ∃ s ∈ R, ∃ x y, w = x ++ s.1 ++ y ∧ v = x ++ s.2 ++ y ∧
      ∀ t ∈ R, ∀ x' y', w = x' ++ t.1 ++ y' → x.length ≤ x'.length :=
  exists_of_leftmostStep h

/-- There is no leftmost step exactly when no rule applies. -/
theorem leftmostStep_eq_none : R.leftmostStep w = none ↔ ∀ v, ¬ R.Step w v :=
  leftmostStep_eq_none_iff

/-- The rule applies at two places; it is used at the first of them. -/
theorem leftmostStep_first :
    leftmostStep [([1, 0], [0, 1])] [1, 0, 1, 0] = some ([0, 1, 1, 0] : List ℕ) := by decide

/-- A rule may apply at the end of the word. -/
theorem leftmostStep_last : leftmostStep [([1], [0])] [0, 1] = some ([0, 0] : List ℕ) := by decide

/-- Of two rules that apply at one place the first in the list is used. -/
theorem leftmostStep_order :
    leftmostStep [([0], [1]), ([0, 0], [2])] [0, 0] = some ([1, 0] : List ℕ) ∧
      leftmostStep [([0, 0], [2]), ([0], [1])] [0, 0] = some ([2] : List ℕ) := by decide

/-! ### Repeated reduction -/

/-- The word that is reached is reached by reductions. -/
theorem reduce_spec (n : ℕ) (w : List α) : ReflTransGen R.Step w (R.reduce n w) :=
  reflTransGen_reduce n w

/-- Nothing happens to a normal form. -/
theorem reduce_eq_self (n : ℕ) (h : ∀ v, ¬ R.Step w v) : R.reduce n w = w := by
  cases n with
  | zero => rfl
  | succ n => simp [reduce, leftmostStep_eq_none_iff.2 h]

/-- If every rule makes the word shorter, as many steps as the word has letters lead to a normal
form. -/
theorem not_step_reduce (hR : ∀ s ∈ R, s.2.length < s.1.length) (n : ℕ) (w : List α)
    (hn : w.length ≤ n) (v : List α) : ¬ R.Step (R.reduce n w) v := by
  induction n generalizing w with
  | zero =>
    rintro ⟨s, hs, x, y, h, -⟩
    have h₁ := hR s hs
    have h₂ := congrArg List.length h
    simp only [reduce, List.length_append] at h₂
    omega
  | succ n ih =>
    unfold reduce
    cases h : R.leftmostStep w with
    | none => exact leftmostStep_eq_none_iff.1 h v
    | some u =>
      refine ih u ?_
      obtain ⟨s, hs, x, y, rfl, rfl⟩ := step_of_leftmostStep h
      have := hR s hs
      simp at hn ⊢
      omega

/-- Two exchanges sort the word; after one of them it is not yet sorted. -/
theorem reduce_exchange : reduce [([1, 0], [0, 1])] 2 [1, 1, 0] = ([0, 1, 1] : List ℕ) ∧
    reduce [([1, 0], [0, 1])] 1 [1, 1, 0] = ([1, 0, 1] : List ℕ) := by decide

/-! ### Normal forms -/

/-- If leftmost rewriting stops within `n` steps, it stops at the normal form. -/
theorem normalForm_of_reduce {n : ℕ} (h : ∀ v, ¬ R.Step (R.reduce n w) v) :
    R.normalForm w = R.reduce n w :=
  normalForm_eq_reduce (leftmostStep_eq_none_iff.2 h)

/-- The normal form of a word under exchanges is the sorted word. -/
theorem normalForm_exchange :
    normalForm [([1, 0], [0, 1])] [1, 1, 0] = ([0, 1, 1] : List ℕ) :=
  normalForm_eq_reduce (n := 2) (by decide)

/-- Each word has a normal form, to which no rule applies, if the rules make the words smaller for
some reduction ordering. -/
theorem normalForm_spec (o : ReductionOrder α) (h : ∀ s ∈ R, o.lt s.2 s.1) (w : List α) :
    ReflTransGen R.Step w (R.normalForm w) ∧ ∀ v, ¬ R.Step (R.normalForm w) v :=
  ⟨reflTransGen_normalForm h w, isNormalForm_normalForm h w⟩

/-- The rewriting of `0` by the rule `0 → 0 0` never stops. -/
theorem normalForm_of_not_stop : normalForm [([0], [0, 0])] [0] = ([0] : List ℕ) := by
  rw [normalForm, Part.getOrElse, dif_neg]
  intro h
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 h
  obtain ⟨h₁, h₂⟩ := StateTransition.mem_eval.1 hb
  have hmem : (0 : ℕ) ∈ b := by
    clear h₂ hb
    induction h₁ with
    | refl => simp
    | tail _ h ih =>
      obtain ⟨s, hs, x, y, -, rfl⟩ := step_of_leftmostStep h
      obtain rfl := List.mem_singleton.1 hs
      simp
  obtain ⟨x, y, rfl⟩ := List.append_of_mem hmem
  exact leftmostStep_eq_none_iff.1 h₂ (x ++ [0, 0] ++ y)
    ⟨_, List.mem_singleton_self _, x, y, by simp, rfl⟩

end Leftmost

/-! ### Critical pairs -/

section CriticalPair

variable [DecidableEq α] {R : StringRewritingSystem α}

/-- Two left sides that overlap in the letter `1`: the word `0 1 0` is reduced to `2 0` and to
`0 3`. -/
theorem criticalPair_overlap :
    criticalPair ([0, 1], [2]) ([1, 0], [3]) 1 = some (([2, 0], [0, 3]) : List ℕ × List ℕ) := by
  decide

/-- A left side inside another one: the word `0 1 2` is reduced to `3` and to `0 4 2`. -/
theorem criticalPair_inside :
    criticalPair ([0, 1, 2], [3]) ([1], [4]) 1 = some (([3], [0, 4, 2]) : List ℕ × List ℕ) := by
  decide

/-- There is no critical pair where the letters do not agree or do not lie on each other. -/
theorem criticalPair_none :
    criticalPair ([0, 1], [2]) ([1, 0], [3]) 0 = (none : Option (List ℕ × List ℕ)) ∧
      criticalPair ([0, 1], [2]) ([1, 0], [3]) 2 = (none : Option (List ℕ × List ℕ)) := by
  decide

/-- The two words of a critical pair are reached in one step from one word. -/
theorem criticalPair_spec {s t p : List α × List α} {i : ℕ} (hs : s ∈ R) (ht : t ∈ R)
    (h : criticalPair s t i = some p) : ∃ w, R.Step w p.1 ∧ R.Step w p.2 :=
  exists_step_of_criticalPair hs ht h

/-- **The critical pair lemma.** A system is locally confluent exactly when the two words of each
critical pair can be reduced to one word. -/
theorem locallyConfluent_iff : LocallyConfluent R.Step ↔
    ∀ s ∈ R, ∀ t ∈ R, ∀ i p, criticalPair s t i = some p → Join (ReflTransGen R.Step) p.1 p.2 := by
  refine ⟨fun h s hs t ht i p hp => ?_, fun h a b c =>
    join_of_criticalPair (fun u v h => step_append h) le_rfl h⟩
  obtain ⟨w, h₁, h₂⟩ := exists_step_of_criticalPair hs ht hp
  exact h w _ _ h₁ h₂

end CriticalPair

/-! ### Completion -/

theorem thue_eq_iff {R S : StringRewritingSystem α} :
    thue S = thue R ↔ ∀ u v, EqvGen S.Step u v ↔ EqvGen R.Step u v :=
  Con.ext_iff

section Complete

variable [DecidableEq α] {o : ReductionOrder α} {R R' S S' : StringRewritingSystem α}

/-- **The result of completion is complete**: it terminates, it is confluent, and it presents the
same monoid as the given system. -/
theorem complete_spec (h : some S ∈ R.complete o) :
    Terminating S.Step ∧ Confluent S.Step ∧ thue S = thue R := by
  have := (isCompleteFor_of_mem_complete h).1
  exact ⟨this.directs.terminating, this.confluent, thue_eq_iff.2 this.eqvGen_iff⟩

/-- The rules of the result replace words by smaller ones, and none is superfluous: no left side
contains another one, and no rule applies to a right side. -/
theorem complete_rules (h : some S ∈ R.complete o) : (∀ s ∈ S, o.lt s.2 s.1) ∧
    (∀ s ∈ S, ∀ t ∈ S, t.1 <:+: s.1 → t = s) ∧ ∀ s ∈ S, ∀ v, ¬ S.Step s.2 v := by
  obtain ⟨h₁, h₂, -⟩ := isCompleteFor_of_mem_complete h
  exact ⟨h₁.directs, fun s hs => (h₂ s hs).1, fun s hs => (h₂ s hs).2⟩

/-- **Completion solves the word problem**: two words represent one element of the monoid exactly
when they have the same normal form for the result. -/
theorem normalForm_eq_iff (h : some S ∈ R.complete o) (u v : FreeMonoid α) :
    S.normalForm u.toList = S.normalForm v.toList ↔ thue R u v := by
  have hS := (isCompleteFor_of_mem_complete h).1
  have hn (w) := eqvGen_of_reflTransGen (reflTransGen_normalForm hS.directs w)
  refine ⟨fun he => (hS.eqvGen_iff _ _).1 ?_, fun he => ?_⟩
  · exact (hn u.toList).trans _ _ _ (he ▸ (hn v.toList).symm)
  · exact eq_of_confluent hS.confluent ((hn u.toList).symm.trans _ _ _
      (((hS.eqvGen_iff _ _).2 he).trans _ _ _ (hn v.toList)))
      (isNormalForm_normalForm hS.directs _) (isNormalForm_normalForm hS.directs _)

/-- **Completion succeeds exactly when it does not fail and there is a finite complete system** for
the given ordering that presents the same monoid. -/
theorem exists_some_mem_complete_iff : (∃ S, some S ∈ R.complete o) ↔
    none ∉ R.complete o ∧ ∃ T : StringRewritingSystem α,
      (∀ t ∈ T, o.lt t.2 t.1) ∧ Confluent T.Step ∧ thue T = thue R := by
  refine ⟨fun ⟨S, hS⟩ => ⟨fun h => Option.some_ne_none S (Part.mem_unique hS h), S,
    (complete_rules hS).1, (complete_spec hS).2⟩, fun ⟨hn, T, h₁, h₂, h₃⟩ => ?_⟩
  obtain ⟨X, hX⟩ := Part.dom_iff_mem.1
    (IsCompleteFor.dom_complete (R := R) ⟨h₁, h₂, thue_eq_iff.1 h₃⟩)
  obtain ⟨S, rfl⟩ := Option.ne_none_iff_exists'.1 fun h => hn (h ▸ hX)
  exact ⟨S, hX⟩

/-- For a total ordering completion does not fail.  **It stops exactly when there is a finite
complete system** that presents the same monoid. -/
theorem complete_dom_iff [Std.Trichotomous o.lt] : none ∉ R.complete o ∧ ((R.complete o).Dom ↔
    ∃ T : StringRewritingSystem α,
      (∀ t ∈ T, o.lt t.2 t.1) ∧ Confluent T.Step ∧ thue T = thue R) := by
  refine ⟨none_notMem_complete, fun h => ?_, fun ⟨T, h₁, h₂, h₃⟩ =>
    IsCompleteFor.dom_complete ⟨h₁, h₂, thue_eq_iff.1 h₃⟩⟩
  obtain ⟨X, hX⟩ := Part.dom_iff_mem.1 h
  obtain ⟨S, rfl⟩ := Option.ne_none_iff_exists'.1 fun h : X = none => none_notMem_complete (h ▸ hX)
  exact ⟨S, (complete_rules hX).1, (complete_spec hX).2⟩

/-- **The result depends on the monoid only**, up to the order of the rules. -/
theorem complete_perm (h : some S ∈ R.complete o) (h' : some S' ∈ R'.complete o)
    (hR : thue R = thue R') : S.Perm S' := by
  obtain ⟨h₁, h₂, h₃⟩ := isCompleteFor_of_mem_complete h
  obtain ⟨h₁', h₂', h₃'⟩ := isCompleteFor_of_mem_complete h'
  have h₁'' : IsCompleteFor o R S' :=
    ⟨h₁'.directs, h₁'.confluent, fun u v =>
      (h₁'.eqvGen_iff u v).trans (thue_eq_iff.1 hR u v).symm⟩
  exact (List.perm_ext_iff_of_nodup h₃ h₃').2 fun s =>
    ⟨fun h => h₁.subset h₁'' h₂ h₂' h, fun h => h₁''.subset h₁ h₂' h₂ h⟩

/-- For a total ordering the result of completion is found by guessing it: each finite complete
system without superfluous rules is the result, up to the order of the rules. -/
theorem exists_mem_complete [Std.Trichotomous o.lt] (h₁ : ∀ s ∈ S, o.lt s.2 s.1)
    (h₂ : Confluent S.Step) (h₃ : thue S = thue R) (h₄ : ∀ s ∈ S, ∀ t ∈ S, t.1 <:+: s.1 → t = s)
    (h₅ : ∀ s ∈ S, ∀ v, ¬ S.Step s.2 v) (h₆ : S.Nodup) : ∃ T, some T ∈ R.complete o ∧ T.Perm S :=
  IsCompleteFor.exists_mem_complete ⟨h₁, h₂, thue_eq_iff.1 h₃⟩
    (fun s hs => ⟨h₄ s hs, h₅ s hs⟩) h₆ none_notMem_complete

/-- **Completion fails if a rule cannot be directed**, since its two words are different and not
comparable. -/
theorem complete_of_not_comparable {s : List α × List α} (hs : s ∈ R) (hne : s.1 ≠ s.2)
    (h₁ : ¬ o.lt s.1 s.2) (h₂ : ¬ o.lt s.2 s.1) : none ∈ R.complete o := by
  have hd : R.direct o = none := by
    induction R with
    | nil => cases hs
    | cons t R ih =>
      rcases List.mem_cons.1 hs with rfl | hs
      · simp [direct, ReductionOrder.rule_eq_none_iff.2 ⟨hne, h₂, h₁⟩]
      · have := ih hs
        simp_all [direct]
  rw [complete_eq, hd]
  exact (Part.mem_map_iff _).2 ⟨none, StateTransition.mem_eval.2 ⟨.refl, if_pos rfl⟩, rfl⟩

end Complete

/-! ### Examples of completion -/

/-- For the ordering by length the completion of the rule `0 0 → 1` fails: the word `0 0 0` is
reduced to `1 0` and to `0 1`, and neither of these is shorter. -/
theorem complete_length (o : ReductionOrder ℕ) (ho : ∀ u v, o.lt u v ↔ u.length < v.length) :
    none ∈ complete o [([0, 0], [1])] := by
  set R : StringRewritingSystem ℕ := [([0, 0], [1])]
  have hd : R.direct o = some R := by
    simp [R, direct, ReductionOrder.rule, ho]
  have hR : R.addCriticalPairs o = none := by
    have h : R.criticalPairs = [([1], [1]), ([1, 0], [0, 1])] := by decide
    have hn (w : List ℕ) (h : R.leftmostStep w = none) : R.normalForm w = w :=
      normalForm_eq_reduce (n := 0) h
    have h₁ := hn [1] (by decide)
    have h₂ := hn [1, 0] (by decide)
    have h₃ := hn [0, 1] (by decide)
    simp [addCriticalPairs, h, h₁, h₂, h₃, ReductionOrder.rule, ho]
  rw [complete_eq, hd]
  refine (Part.mem_map_iff _).2
    ⟨none, StateTransition.mem_eval.2 ⟨.single (?_ : roundStep o _ = _), if_pos rfl⟩, rfl⟩
  simp [roundStep, hR]

/-- In the length-lexicographic ordering `0 1` is smaller than `1 0`, and the completion of the same
rule succeeds. -/
theorem complete_square : ∃ T, some T ∈ complete (.shortlex (· < ·)) [([0, 0], [1])] ∧
    T.Perm ([([0, 0], [1]), ([1, 0], [0, 1])] : StringRewritingSystem ℕ) := by
  have hd : ∀ s ∈ ([([0, 0], [1]), ([1, 0], [0, 1])] : StringRewritingSystem ℕ),
      List.Shortlex (· < ·) s.2 s.1 := by
    simp only [List.shortlex_def]
    decide
  refine exists_mem_complete hd (confluent_of_reduce_eq (o := .shortlex (· < ·)) hd 2 (by decide))
    (thue_eq_iff.2 fun u v => ⟨eqvGen_of_forall fun s hs => ?_, eqvGen_of_forall fun s hs => ?_⟩)
    (by decide) (fun s hs v => ?_) (by decide)
  · have h : EqvGen (Step ([([0, 0], [1])] : StringRewritingSystem ℕ)) [0, 0] [1] :=
      .rel _ _ (step_of_mem (s := ([0, 0], [1])) (List.mem_singleton_self _))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact h
    · exact (eqvGen_context h [] [0]).symm.trans _ _ _ (eqvGen_context h [0] [])
  · obtain rfl := List.mem_singleton.1 hs
    exact .rel _ _ (step_of_mem List.mem_cons_self)
  · have : ∀ s ∈ ([([0, 0], [1]), ([1, 0], [0, 1])] : StringRewritingSystem ℕ),
        leftmostStep [([0, 0], [1]), ([1, 0], [0, 1])] s.2 = none := by decide
    exact leftmostStep_eq_none_iff.1 (this s hs) v

/-- **For one letter, completion finds the greatest common divisor**: the rules `x ⋯ x → 1` with `m`
and with `n` letters become the one rule with as many letters as that divisor. -/
theorem complete_powers (o : ReductionOrder Unit) [Std.Trichotomous o.lt] {m n : ℕ}
    (h : m.gcd n ≠ 0) : some [(List.replicate (m.gcd n) (), [])] ∈
      complete o [(List.replicate m (), []), (List.replicate n (), [])] := by
  set R : StringRewritingSystem Unit := [(List.replicate m (), []), (List.replicate n (), [])]
  have hx (S : StringRewritingSystem Unit) (k : ℕ) :
      EqvGen S.Step (List.replicate k ()) [] ↔ (thue S).mk' (.of ()) ^ k = 1 := by
    have : (thue S).mk' (FreeMonoid.ofList (List.replicate k ())) =
        (thue S).mk' (.of ()) ^ k := by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ, FreeMonoid.ofList_cons, map_mul, ih, pow_succ']
    rw [← this]
    exact (thue S).eq.symm
  suffices ∃ T, some T ∈ R.complete o ∧ T.Perm [(List.replicate (m.gcd n) (), [])] by
    obtain ⟨T, hT, hp⟩ := this
    rwa [← List.perm_singleton.1 hp]
  refine exists_mem_complete (by simpa using nil_lt o (by simpa using h)) ?_ ?_
    (by simp) (fun s hs v hv => ?_) (List.nodup_singleton _)
  · refine confluent_of_locallyConfluent
      (ReductionOrder.Directs.terminating (o := o) fun s hs => ?_)
      (locallyConfluent_iff.2 fun s hs t ht i p hp => ?_)
    · obtain rfl := List.mem_singleton.1 hs
      exact nil_lt o (by simpa using h)
    · obtain rfl := List.mem_singleton.1 hs
      obtain rfl := List.mem_singleton.1 ht
      unfold criticalPair at hp
      split_ifs at hp with hi
      obtain rfl := Option.some.inj hp
      have hi := hi.1
      rw [List.length_replicate] at hi
      refine ⟨List.replicate i (), ?_, ?_⟩
      · simp [Nat.sub_sub_self hi.le, ReflTransGen.refl]
      · simp [hi.le, ReflTransGen.refl]
  · refine thue_eq_iff.2 fun u v =>
      ⟨eqvGen_of_forall fun s hs => ?_, eqvGen_of_forall fun s hs => ?_⟩
    · obtain rfl := List.mem_singleton.1 hs
      exact (hx _ _).2 (pow_gcd_eq_one.2
        ⟨(hx R m).1 (.rel _ _ (step_of_mem List.mem_cons_self)),
          (hx R n).1 (.rel _ _ (step_of_mem (List.mem_cons_of_mem _ List.mem_cons_self)))⟩)
    · have hg := pow_gcd_eq_one.1 ((hx _ _).1 (.rel _ _ (step_of_mem
        (R := [(List.replicate (m.gcd n) (), [])]) (List.mem_singleton_self _))))
      rcases List.mem_cons.1 hs with rfl | hs
      · exact (hx _ _).2 hg.1
      · obtain rfl := List.mem_singleton.1 hs
        exact (hx _ _).2 hg.2
  · obtain rfl := List.mem_singleton.1 hs
    obtain ⟨t, ht, x, y, hxy, -⟩ := hv
    obtain rfl := List.mem_singleton.1 ht
    simp at hxy
    exact h (Nat.gcd_eq_zero_iff.2 hxy.2.1)

/-- By the rules `2 → 0`, `2 → 1` and `1 1 → ε`, with the empty word `ε`, the three letters are one
element of order two.  The first round of completion finds the rule `1 → 0`, and the second one
`0 0 → ε`. -/
theorem complete_rounds (o : ReductionOrder ℕ) [Std.Trichotomous o.lt] (h₁ : o.lt [0] [1])
    (h₂ : o.lt [1] [2]) : ∃ T, some T ∈ complete o [([2], [0]), ([2], [1]), ([1, 1], [])] ∧
      T.Perm [([1], [0]), ([2], [0]), ([0, 0], [])] := by
  set R : StringRewritingSystem ℕ := [([2], [0]), ([2], [1]), ([1, 1], [])]
  set S : StringRewritingSystem ℕ := [([1], [0]), ([2], [0]), ([0, 0], [])]
  have hd : ∀ s ∈ S, o.lt s.2 s.1 := by
    simpa [S] using ⟨h₁, o.trans h₁ h₂, nil_lt o (List.cons_ne_nil 0 [0])⟩
  refine exists_mem_complete hd (confluent_of_reduce_eq hd 2 (by decide))
    (thue_eq_iff.2 fun u v => ⟨eqvGen_of_forall fun s hs => ?_, eqvGen_of_forall fun s hs => ?_⟩)
    (by decide) (fun s hs v => ?_) (by decide)
  · set c := thue R
    have hr : ∀ s ∈ R, c.mk' (.ofList s.1) = c.mk' (.ofList s.2) := fun s hs =>
      c.eq.2 (.rel _ _ (step_of_mem hs))
    have h₀ : c.mk' (.of 2) = c.mk' (.of 0) := hr ([2], [0]) (by decide)
    have h₁ : c.mk' (.of 2) = c.mk' (.of 1) := hr ([2], [1]) (by decide)
    have h₂ : c.mk' (.of 1) * c.mk' (.of 1) = 1 := hr ([1, 1], []) (by decide)
    refine c.eq.1 (?_ : c.mk' (.ofList s.1) = c.mk' (.ofList s.2))
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    exacts [h₁.symm.trans h₀, h₀, by rw [← h₁, h₀] at h₂; exact h₂]
  · have : ∀ s ∈ R, S.reduce 3 s.1 = S.reduce 3 s.2 := by decide
    exact eqvGen_of_reduce_eq 3 (this s hs)
  · have : ∀ s ∈ S, S.leftmostStep s.2 = none := by decide
    exact leftmostStep_eq_none_iff.1 (this s hs) v

/-- The rule `a b a → a b` in the letters `a = false` and `b = true`. -/
def endless : StringRewritingSystem Bool := [([false, true, false], [false, true])]

/-- The words `a b ⋯ b a` and `a b ⋯ b` with the same number of letters `b` are equivalent. -/
theorem eqvGen_endless (n : ℕ) : EqvGen endless.Step
    (false :: List.replicate (n + 1) true ++ [false]) (false :: List.replicate (n + 1) true) := by
  set c := thue endless
  set x := c.mk' (.of false)
  set y := c.mk' (.of true)
  have hrep (k : ℕ) : c.mk' (FreeMonoid.ofList (List.replicate k true)) = y ^ k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, FreeMonoid.ofList_cons, map_mul, ih, pow_succ']
  have hxy : x * y * x = x * y := c.eq.2 (.rel _ _ (step_of_mem
    (s := ([false, true, false], [false, true])) (List.mem_singleton_self _)))
  have key : x * y ^ (n + 1) * x = x * y ^ (n + 1) := by
    induction n with
    | zero => simpa using hxy
    | succ n ih =>
      calc x * y ^ (n + 1 + 1) * x = x * y ^ (n + 1) * y * x := by
            rw [pow_succ y (n + 1), ← mul_assoc x]
        _ = x * y ^ (n + 1) * (x * y * x) := by rw [← mul_assoc, ← mul_assoc, ih]
        _ = x * y ^ (n + 1) * y := by rw [hxy, ← mul_assoc, ih]
        _ = x * y ^ (n + 1 + 1) := by rw [pow_succ y (n + 1), ← mul_assoc x]
  have h : c.mk' (.ofList (false :: (List.replicate (n + 1) true ++ [false]))) =
      c.mk' (.ofList (false :: List.replicate (n + 1) true)) := by
    simp only [FreeMonoid.ofList_cons, FreeMonoid.ofList_append, FreeMonoid.ofList_nil, mul_one,
      map_mul, hrep, ← mul_assoc]
    exact key
  exact c.eq.1 h

/-- The number of letters `b`, the number of them before the first `a`, and whether there is an `a`
are the same for equivalent words. -/
theorem invariants_endless {u v : List Bool} (h : EqvGen endless.Step u v) :
    u.count true = v.count true ∧ u.takeWhile id = v.takeWhile id ∧ (false ∈ u ↔ false ∈ v) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨s, hs, x, y, rfl, rfl⟩ := h
    obtain rfl := List.mem_singleton.1 hs
    refine ⟨by simp, ?_, by simp⟩
    induction x with
    | nil => rfl
    | cons a x ih => cases a <;> simp_all
  | refl => simp
  | symm _ _ _ h => exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  | trans _ _ _ _ _ h h' => exact ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

/-- A word with at most one letter `a` is determined by these data. -/
theorem eq_of_invariants {u v : List Bool} (h : u.count true = v.count true)
    (h' : u.takeWhile id = v.takeWhile id) (h'' : false ∈ u ↔ false ∈ v) (hu : u.count false ≤ 1)
    (hv : v.count false ≤ 1) : u = v := by
  have hall : ∀ w : List Bool, w.count false = 0 → w = List.replicate (w.count true) true := by
    intro w hw
    have h₁ := List.count_false_add_count_true w
    refine List.eq_replicate_iff.2 ⟨by omega, fun b hb => ?_⟩
    cases b with
    | true => rfl
    | false => exact absurd (List.count_pos_iff.2 hb) (by omega)
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => cases b <;> simp at h h' h''
  | cons a u ih =>
    cases v with
    | nil => cases a <;> simp at h h' h''
    | cons b v =>
      cases a <;> cases b
      · rw [List.count_cons_self] at hu hv
        rw [List.count_cons_of_ne (by decide), List.count_cons_of_ne (by decide)] at h
        rw [hall u (by omega), hall v (by omega), h]
      · simp at h'
      · simp at h'
      · simp only [List.count_cons_self, add_left_inj, List.takeWhile_cons, id, if_true,
          List.cons.injEq, true_and, List.mem_cons, Bool.false_eq_true, false_or] at h h' h''
        rw [List.count_cons_of_ne (by decide)] at hu hv
        rw [ih h h' h'' hu hv]

/-- **Completion need not stop**: the system with the one rule `a b a → a b` has the rules
`a b ⋯ b a → a b ⋯ b` as consequences, and no finite system is complete for the length-lexicographic
ordering. -/
theorem not_dom_complete_endless :
    ¬ (endless.complete (.shortlex (· < ·))).Dom := by
  rw [complete_dom_iff.2]
  rintro ⟨T, hT, hc, he⟩
  rw [thue_eq_iff] at he
  obtain ⟨n, hn⟩ : ∃ n, ∀ t ∈ T, t.1.length ≤ n :=
    ⟨(T.map fun t => t.1.length).sum, fun t ht => List.single_le_sum (by simp) _
      (List.mem_map.2 ⟨t, ht, rfl⟩)⟩
  set w := false :: List.replicate (n + 1) true ++ [false]
  have hw : ¬ IsNormalForm T.Step w := by
    intro hw
    have h := lt_of_isNormalForm (o := .shortlex (· < ·)) hT hc ((he _ _).2 (eqvGen_endless n)) hw
      (by simp)
    exact ReductionOrder.irrefl _ _ (ReductionOrder.trans _ h (lt_of_infix _
      (List.prefix_append _ _).isInfix (by simp)))
  obtain ⟨t, ht, x, y, hxy⟩ := exists_infix_of_not_isNormalForm hw
  have hcount : t.1.count false ≤ 1 := by
    have h₁ := congrArg (List.count false) hxy
    have h₂ := congrArg List.length hxy
    have h₃ := hn t ht
    simp only [w, List.count_append, List.count_cons, List.length_append, List.length_cons,
      List.length_replicate, List.count_replicate] at h₁ h₂
    simp at h₁ h₂
    rcases x with _ | ⟨a, x⟩
    · rcases List.eq_nil_or_concat y with rfl | ⟨y, b, rfl⟩
      · simp at h₂
        omega
      · rw [List.concat_eq_append, ← List.append_assoc] at hxy
        obtain rfl : b = false := by simpa using (List.append_inj' hxy rfl).2
        simp at h₁
        omega
    · obtain rfl : a = false := by simpa [w] using congrArg List.head? hxy
      simp at h₁
      omega
  have hlt := hT t ht
  obtain ⟨h₁, h₂, h₃⟩ := invariants_endless ((he _ _).1 (.rel _ _ (step_of_mem ht)))
  have hlen : t.2.length ≤ t.1.length := by
    rcases List.shortlex_def.1 hlt with h | h
    exacts [h.le, h.1.le]
  have h₄ := List.count_false_add_count_true t.1
  have h₅ := List.count_false_add_count_true t.2
  refine ReductionOrder.irrefl (.shortlex (· < ·)) t.1 ?_
  nth_rw 1 [eq_of_invariants h₁ h₂ h₃ hcount (by omega)]
  exact hlt

/-! ### The triangle group `Δ(2, 3, 2)`, of order six -/

/-- The rules `x x → 1`, `y y y → 1`, `y x y → x`, `y y x → x y`, `x y y → y x` and
`x y x → y y`. -/
def completed : StringRewritingSystem Bool :=
  [([false, false], []), ([true, true, true], []), ([true, false, true], [false]),
    ([true, true, false], [false, true]), ([false, true, true], [true, false]),
    ([false, true, false], [true, true])]

/-- The rules follow from the relations of the triangle group, and those relations from the
rules. -/
theorem thue_completed : thue completed = thue (triangleRules 2 3 2) := by
  have key : ∀ {M : Type} [Monoid M] (a b : M), a * a = 1 → b * b * b = 1 → a * b * a * b = 1 →
      b * a * b = a ∧ b * b * a = a * b ∧ a * b * b = b * a ∧ a * b * a = b * b := by
    intro M _ a b ha hb hab
    have h₁ : b * a * b = a := by
      calc b * a * b = a * a * b * a * b := by rw [ha, one_mul]
        _ = a * (a * b * a * b) := by simp only [mul_assoc]
        _ = a := by rw [hab, mul_one]
    refine ⟨h₁, ?_, ?_, ?_⟩
    · calc b * b * a = b * (b * (b * a * b)) := by rw [h₁, mul_assoc]
        _ = b * b * b * (a * b) := by simp only [mul_assoc]
        _ = a * b := by rw [hb, one_mul]
    · calc a * b * b = b * a * b * b * b := by rw [h₁]
        _ = b * a * (b * b * b) := by simp only [mul_assoc]
        _ = b * a := by rw [hb, mul_one]
    · calc a * b * a = a * b * a * (b * b * b) := by rw [hb, mul_one]
        _ = a * b * a * b * (b * b) := by simp only [mul_assoc]
        _ = b * b := by rw [hab, one_mul]
  set c := thue (triangleRules 2 3 2)
  have hr : ∀ s ∈ triangleRules 2 3 2, c.mk' (.ofList s.1) = c.mk' (.ofList s.2) := fun s hs =>
    c.eq.2 (.rel _ _ (step_of_mem hs))
  obtain ⟨h₁, h₂, h₃, h₄⟩ := key (c.mk' (.of false)) (c.mk' (.of true))
    (hr ([false, false], []) (by decide)) (hr ([true, true, true], []) (by decide))
    (hr ([false, true, false, true], []) (by decide))
  refine thue_eq_iff.2 fun u v => ⟨eqvGen_of_forall fun s hs => ?_, eqvGen_of_forall fun s hs => ?_⟩
  · refine c.eq.1 (?_ : c.mk' (.ofList s.1) = c.mk' (.ofList s.2))
    simp only [completed, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hr ([false, false], []) (by decide), hr ([true, true, true], []) (by decide), h₁, h₂,
      h₃, h₄]
  · have : ∀ s ∈ triangleRules 2 3 2, completed.reduce 4 s.1 = completed.reduce 4 s.2 := by decide
    exact eqvGen_of_reduce_eq 4 (this s hs)

/-- **The completion of the relations of the triangle group** for the length-lexicographic ordering
with `x < y`. -/
theorem complete_triangleRules :
    ∃ S, some S ∈ (triangleRules 2 3 2).complete (.shortlex (· < ·)) ∧ S.Perm completed := by
  have hd : ∀ s ∈ completed, List.Shortlex (· < ·) s.2 s.1 := by
    simp only [List.shortlex_def]
    decide
  refine exists_mem_complete hd (confluent_of_reduce_eq (o := .shortlex (· < ·)) hd 4
    (by decide)) thue_completed (by decide) (fun s hs v => ?_) (by decide)
  have : ∀ s ∈ completed, completed.leftmostStep s.2 = none := by decide
  exact leftmostStep_eq_none_iff.1 (this s hs) v

/-- The completed system has six normal forms. -/
theorem normalForm_completed (w : List Bool) : completed.leftmostStep w = none ↔
    w ∈ [[], [false], [true], [false, true], [true, false], [true, true]] := by
  match w with
  | [] => decide
  | [a] => revert a; decide
  | [a, b] => revert a b; decide
  | a :: b :: c :: w =>
    refine ⟨fun h => ?_, fun h => by simp at h⟩
    have h₃ : ∀ a b c, completed.leftmostStep [a, b, c] ≠ none := by decide
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (h₃ a b c)
    exact (leftmostStep_eq_none_iff.1 h _ (step_append (step_of_leftmostStep hv) [] w)).elim

/-- The permutation of three letters that a word represents: `x` is a transposition and `y` a
cycle. -/
def toPerm (w : List Bool) : Equiv.Perm (Fin 3) :=
  (w.map fun b => bif b then finRotate 3 else Equiv.swap 0 1).prod

theorem toPerm_eq_of_step {u v : List Bool} (h : completed.Step u v) : toPerm u = toPerm v := by
  obtain ⟨s, hs, x, y, rfl, rfl⟩ := h
  have : ∀ s ∈ completed, toPerm s.1 = toPerm s.2 := by decide
  have := this s hs
  simp only [toPerm, List.map_append, List.prod_append] at this ⊢
  rw [this]

/-- Completion solves the word problem: two words represent one permutation exactly when they have
the same normal form. -/
theorem reduce_completed_eq_iff (u v : List Bool) :
    completed.reduce u.length u = completed.reduce v.length v ↔ toPerm u = toPerm v := by
  have hc : ∀ s ∈ completed, s.2.length < s.1.length := by decide
  have hr (w : List Bool) : toPerm w = toPerm (completed.reduce w.length w) := by
    have := reflTransGen_reduce (R := completed) w.length w
    generalize completed.reduce w.length w = v at this
    induction this with
    | refl => rfl
    | tail _ h ih => exact ih.trans (toPerm_eq_of_step h)
  have hn (w : List Bool) := (normalForm_completed _).1
    (leftmostStep_eq_none_iff.2 (not_step_reduce hc w.length w le_rfl))
  refine ⟨fun h => by rw [hr u, h, ← hr v], fun h => ?_⟩
  rw [hr u, hr v] at h
  have key : ∀ x ∈ [[], [false], [true], [false, true], [true, false], [true, true]],
      ∀ y ∈ [[], [false], [true], [false, true], [true, false], [true, true]],
      toPerm x = toPerm y → x = y := by decide
  exact key _ (hn u) _ (hn v) h

/-! ### Triangle groups -/

/-- A transposition and a cycle of three letters satisfy the relations of `Δ(2, 3, 2)`. -/
theorem triangleRules_perm : ∀ s ∈ triangleRules 2 3 2, s.2 = [] ∧
    (s.1.map fun b => bif b then finRotate 3 else Equiv.swap (0 : Fin 3) 1).prod = 1 := by decide

/-- The relators of the triangle group `⟨x, y | x ^ p, y ^ q, (x y) ^ r⟩`. -/
def relators (p q r : ℕ) : Set (FreeGroup Bool) :=
  {FreeGroup.of false ^ p, FreeGroup.of true ^ q, (FreeGroup.of false * FreeGroup.of true) ^ r}

/-- Modulo the rules, the words in `x` and `y` form the triangle group. -/
theorem nonempty_mulEquiv_triangle (p q r : ℕ) (hp : p ≠ 0) (hq : q ≠ 0) :
    Nonempty ((thue (triangleRules p q r)).Quotient ≃* PresentedGroup (relators p q r)) := by
  set c := thue (triangleRules p q r)
  let x : Bool → c.Quotient := fun b => c.mk' (FreeMonoid.of b)
  have hmk (l : List Bool) : c.mk' (FreeMonoid.ofList l) = (l.map x).prod := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [FreeMonoid.ofList_cons, map_mul, ih, List.map_cons, List.prod_cons]
  have hrel (l : List Bool) (hl : (l, []) ∈ triangleRules p q r) : (l.map x).prod = 1 := by
    rw [← hmk]
    exact c.eq.2 (.rel _ _ (step_of_mem hl))
  have hx : x false ^ p = 1 := by
    simpa using hrel (List.replicate p false) (by simp [triangleRules])
  have hy : x true ^ q = 1 := by simpa using hrel (List.replicate q true) (by simp [triangleRules])
  have hxy : (x false * x true) ^ r = 1 := by
    simpa [List.map_flatten, List.prod_flatten] using
      hrel (List.replicate r [false, true]).flatten (by simp [triangleRules])
  let u : Bool → c.Quotientˣ := fun b =>
    bif b then Units.ofPowEqOne _ q hy hq else Units.ofPowEqOne _ p hx hp
  have hu (b : Bool) : (u b : c.Quotient) = x b := by cases b <;> rfl
  have hrels : ∀ z ∈ relators p q r, FreeGroup.lift u z = 1 := by
    rintro _ (rfl | rfl | rfl) <;> ext <;> simp [hu, hx, hy, hxy]
  let f : PresentedGroup (relators p q r) →* c.Quotientˣ := PresentedGroup.toGroup hrels
  have hf (b : Bool) : (f (PresentedGroup.of b) : c.Quotient) = x b :=
    (congrArg Units.val (PresentedGroup.toGroup.of hrels)).trans (hu b)
  have hone (z : FreeGroup Bool) (hz : z ∈ relators p q r) : PresentedGroup.mk _ z = 1 :=
    (QuotientGroup.eq_one_iff z).2 (Subgroup.subset_normalClosure hz)
  let g : c.Quotient →* PresentedGroup (relators p q r) :=
    c.lift (FreeMonoid.lift PresentedGroup.of) (by
      refine (thue_eq_conGen _).trans_le (Con.conGen_le.2 fun v w h => ?_)
      have hw : w = 1 := by
        simp only [triangleRules, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        tauto
      have hv : ∀ l : List Bool, (l, []) ∈ triangleRules p q r →
          (l.map (PresentedGroup.of (rels := relators p q r))).prod = 1 := by
        intro l hl
        simp only [triangleRules, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          and_true] at hl
        rcases hl with rfl | rfl | rfl
        · simpa [PresentedGroup.of] using hone (FreeGroup.of false ^ p) (by simp [relators])
        · simpa [PresentedGroup.of] using hone (FreeGroup.of true ^ q) (by simp [relators])
        · simpa [PresentedGroup.of, List.map_flatten, List.prod_flatten] using
            hone ((FreeGroup.of false * FreeGroup.of true) ^ r) (by simp [relators])
      subst hw
      exact (FreeMonoid.lift_apply _ v).trans ((hv v.toList h).trans (map_one _).symm))
  have hfg : ((Units.coeHom _).comp (f.comp g)).comp c.mk' = c.mk' :=
    FreeMonoid.hom_eq fun b => hf b
  have hgf : g.comp ((Units.coeHom _).comp f) = MonoidHom.id _ := by
    ext b
    exact (congrArg g (hf b)).trans rfl
  refine ⟨{ g with invFun := fun z => f z, left_inv := ?_, right_inv := DFunLike.congr_fun hgf }⟩
  intro z
  obtain ⟨w, rfl⟩ := c.mk'_surjective z
  exact DFunLike.congr_fun hfg w

end StringRewritingSanity

end Published3
