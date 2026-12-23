/-
Leftmost reduction and Knuth–Bendix completion of string rewriting systems.
-/
import Canon.Published3.GroupTheory.StringRewritingSystem
import Mathlib.Computability.StateTransition
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Infix
import Mathlib.Data.List.ProdSigma

/-!
# Reduction and completion of string rewriting systems

A word is reduced by replacing a left side that occurs in it by the right side of the same rule, as
far to the left as possible.  Two rules whose left sides overlap reduce one word in two ways, to the
two words of a critical pair.  Completion adds rules until the two words of each critical pair have
the same normal form; a reduction ordering of the words gives the direction of the new rules.

## Main definitions

* `Published3.StringRewritingSystem.leftmostStep R`: one step of leftmost rewriting.
* `Published3.StringRewritingSystem.reduce R n`: leftmost rewriting for at most `n` steps.
* `Published3.StringRewritingSystem.normalForm R`: leftmost rewriting until no rule applies.
* `Published3.StringRewritingSystem.criticalPair s t i`: the critical pair of two rules, the left
  side of the second of which is put on that of the first after `i` letters.
* `Published3.StringRewritingSystem.ReductionOrder α`: the reduction orderings of the words.
* `Published3.StringRewritingSystem.complete o R`: Knuth–Bendix completion.
* `Published3.StringRewritingSystem.triangleRules p q r`: the relations of a triangle group as
  rules. -/

namespace Published3

namespace StringRewritingSystem

variable {α : Type*} [DecidableEq α]

/-- One step of **leftmost rewriting**: at the first place of the word `w` where the left side of a
rule begins, that left side is replaced by the right side.  If no rule applies to `w` there is no
result.

See more: standard textbooks
Convention: leftmost means that the replaced word begins as far to the left as possible; of several rules that apply there, the first in the list is used. -/
def leftmostStep (R : StringRewritingSystem α) (w : List α) : Option (List α) :=
  (List.range (w.length + 1)).findSome? fun i =>
    (R.find? fun s => s.1 <+: w.drop i).map fun s => w.take i ++ s.2 ++ w.drop (i + s.1.length)

/-- The word reached from `w` by repeated **leftmost rewriting**.  It stops at a normal form, that
is, a word to which no rule applies, and in any case after `n` steps.

See more: standard textbooks
Convention: the number of steps is bounded, since a system need not terminate; if a normal form is reached within `n` steps, the value is that normal form. -/
def reduce (R : StringRewritingSystem α) : ℕ → List α → List α
  | 0, w => w
  | n + 1, w => (R.leftmostStep w).elim w (R.reduce n)

open Classical in
/-- The **normal form** of the word `w`: the word at which repeated leftmost rewriting of `w` stops,
because no rule applies to it.

See more: standard textbooks
Convention: if the rewriting of `w` never stops, the value is `w` itself. -/
noncomputable def normalForm (R : StringRewritingSystem α) (w : List α) : List α :=
  (StateTransition.eval R.leftmostStep w).getOrElse w

/-- The **critical pair** of the rules `s` and `t` at the place `i`.  The left side of `t` is put on
the left side of `s` so that it begins after the first `i` letters.  If the letters that come to lie
on each other agree, then `s` and `t` both apply to the word that the two left sides cover together,
and the pair consists of the two words to which they reduce it.

See more: standard textbooks
Convention: the left side of `t` may reach beyond the end of that of `s` or lie inside it; at `i = 0` a rule has with itself the trivial pair of its right side and its right side. -/
def criticalPair (s t : List α × List α) (i : ℕ) : Option (List α × List α) :=
  if i < s.1.length ∧ (s.1.drop i <+: t.1 ∨ t.1 <+: s.1.drop i) then
    some (s.2 ++ t.1.drop (s.1.length - i), s.1.take i ++ t.2 ++ s.1.drop (i + t.1.length))
  else none

/-- All critical pairs of two rules of the system `R`, or of a rule with itself. -/
def criticalPairs (R : StringRewritingSystem α) : List (List α × List α) :=
  (R ×ˢ R).flatMap fun c => (List.range c.1.1.length).filterMap (criticalPair c.1 c.2)

/-- A **reduction ordering** of the words in the letters `α`: a well-founded strict ordering that is
kept when the same letters are written before and after two words.  Two different words need not be
comparable.

See more: standard textbooks -/
structure ReductionOrder (α : Type*) where
  /-- The word `u` is smaller than the word `v`. -/
  lt : List α → List α → Prop
  /-- The ordering is transitive. -/
  trans {u v w : List α} : lt u v → lt v w → lt u w
  /-- There is no infinite descending sequence of words. -/
  wellFounded : WellFounded lt
  /-- The ordering is kept inside longer words. -/
  append {u v : List α} (x y : List α) : lt u v → lt (x ++ u ++ y) (x ++ v ++ y)

open Classical in
/-- The rules for an equation between the words `u` and `v`: the one rule that replaces the larger
of them by the smaller one, and no rule if they are equal.  If the words differ and neither is
smaller, the equation cannot be directed, and there is no value. -/
noncomputable def ReductionOrder.rule (o : ReductionOrder α) (u v : List α) :
    Option (StringRewritingSystem α) :=
  if u = v then some []
  else if o.lt v u then some [(u, v)]
  else if o.lt u v then some [(v, u)]
  else none

/-- One round of completion.  The critical pairs of `R` are treated one after another: the two words
of the pair are brought to normal form, and if the normal forms differ, the rule that replaces the
larger of them by the smaller one is added to the system.  There is no value if neither of the two
normal forms is smaller. -/
noncomputable def addCriticalPairs (o : ReductionOrder α) (R : StringRewritingSystem α) :
    Option (StringRewritingSystem α) :=
  R.criticalPairs.foldlM
    (fun S p => (o.rule (S.normalForm p.1) (S.normalForm p.2)).map (S ++ ·)) R

/-- The system `R` without its superfluous rules: the rules whose left side contains the left side
of another rule and differs from it are left out, and all right sides are brought to normal form. -/
noncomputable def interreduce (R : StringRewritingSystem α) : StringRewritingSystem α :=
  ((R.filter fun s => ∀ t ∈ R, t.1 <:+: s.1 → t.1 = s.1).map fun s =>
    (s.1, R.normalForm s.2)).dedup

/-- **Knuth–Bendix completion** of the system `R` for the reduction ordering `o`.  First each rule
of `R` is turned so that it replaces the larger of its two words by the smaller one.  Then the
critical pairs are treated in rounds, until a round adds no rule.  Last the rules that have become
superfluous are left out.  The completion fails, with the result `none`, as soon as it meets two
different words neither of which is smaller.  There is no result at all if it goes on for ever.

See more: standard textbooks
Convention: a round treats the critical pairs of the rules that are there at its beginning, in the order of the list; superfluous rules are left out at the end only. -/
noncomputable def complete (o : ReductionOrder α) (R : StringRewritingSystem α) :
    Part (Option (StringRewritingSystem α)) :=
  (StateTransition.eval (fun S : Option (StringRewritingSystem α) =>
    if S.bind (addCriticalPairs o) = S then none else some (S.bind (addCriticalPairs o)))
    ((R.mapM fun s => o.rule s.1 s.2).map List.flatten)).map (Option.map interreduce)

/-- The defining relations `x ^ p = 1`, `y ^ q = 1`, `(x y) ^ r = 1` of the **triangle group** (von
Dyck group) `Δ(p, q, r)`, as the rules of a string rewriting system in two letters, which replace
the words `x ⋯ x`, `y ⋯ y` and `x y ⋯ x y` by the empty word.

See more: hara-kitayama-character-varieties-splittings p.29
Convention: the letter `x` is `false` and `y` is `true`; the monoid of words modulo the rules is the group when `p` and `q` are positive. -/
def triangleRules (p q r : ℕ) : StringRewritingSystem Bool :=
  [(List.replicate p false, []), (List.replicate q true, []),
    ((List.replicate r [false, true]).flatten, [])]

end StringRewritingSystem

end Published3
