import Canon.Lemmas.Links2.Graph.Dart
import Canon.Lemmas.Links2.Graph.Line
import Canon.Lemmas.Links2.Graph.Star
import Canon.Published2.Graph.Action
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Algebra.Group.Action.TypeTags

/-!
# Tests for group actions on graphs

* On a simple graph there are no inversions if and only if no element exchanges two neighbours.
* There are none if and only if the group keeps an orientation of the edges.
* An element that takes an edge to itself or to its reverse fixes the ends of the edge.
* The integers act on the line by translations, freely on the edges of this tree.
* A group that acts freely on a set acts freely on the edges of a star, and fixes its centre.
* The exchange of the ends of a single edge is an inversion.
-/

namespace Published2.Graph.ActionSanity

variable {V L G : Type} [Group G] [MulAction G V] [MulAction G L] {Γ : LinkGraph V L}

/-! ### Properties -/

/-- The start of an edge goes to the start of its image. -/
theorem source_smul (h : IsAction G Γ) (g : G) (e : L) : Γ.source (g • e) = g • Γ.source e := by
  rw [LinkGraph.source, h.reverse_smul, h.target_smul, LinkGraph.source]

/-- An element that takes an edge to itself or to its reverse fixes both ends of the edge. -/
theorem smul_ends (h : ActsWithoutInversions G Γ) {g : G} {e : L}
    (he : g • e = e ∨ g • e = Γ.reverse e) :
    g • Γ.source e = Γ.source e ∧ g • Γ.target e = Γ.target e := by
  have he := he.resolve_right (h.smul_ne_reverse g e)
  rw [← source_smul h.toIsAction, ← h.target_smul, he]
  exact ⟨rfl, rfl⟩

/-- There are no inversions if and only if the group keeps a set of oriented edges that contains one
of the two directions of each edge. -/
theorem actsWithoutInversions_iff_orientation (h : IsAction G Γ) :
    ActsWithoutInversions G Γ ↔
      ∃ O : Set L, (∀ e, Γ.reverse e ∈ O ↔ e ∉ O) ∧ ∀ (g : G), ∀ e ∈ O, g • e ∈ O := by
  constructor
  · intro h'
    let q (e : L) : MulAction.orbitRel.Quotient G L := Quotient.mk'' e
    have hq : ∀ e f, q e = q f ↔ ∃ g : G, g • f = e := fun e f => Quotient.eq''
    let r (e : L) : MulAction.orbitRel.Quotient G L := (Quot.out s(q e, q (Γ.reverse e))).1
    have hr : ∀ e, r (Γ.reverse e) = r e := fun e => by
      simp only [r, Γ.reverse_reverse, Sym2.eq_swap]
    have hre : ∀ e, r e = q e ∨ r e = q (Γ.reverse e) := fun e => by
      have : r e ∈ s(q e, q (Γ.reverse e)) := Sym2.out_fst_mem _
      simpa using this
    have hne : ∀ e, q (Γ.reverse e) ≠ q e := fun e he => by
      obtain ⟨g, hg⟩ := (hq _ _).1 he
      exact h'.smul_ne_reverse g e hg
    have hg : ∀ (g : G) e, q (g • e) = q e := fun g e => (hq _ _).2 ⟨g, rfl⟩
    refine ⟨{e | r e = q e}, fun e => ?_, fun g e he => ?_⟩
    · simp only [Set.mem_ofPred_eq, hr]
      exact ⟨fun h1 h2 => hne e (h1.symm.trans h2), fun h1 => (hre e).resolve_left h1⟩
    · have : r (g • e) = r e := by simp only [r, h.reverse_smul, hg]
      simpa only [Set.mem_ofPred_eq, this, hg] using he
  · rintro ⟨O, hO, hG⟩
    refine ⟨h, fun g e he => ?_⟩
    by_cases h1 : e ∈ O
    · exact (hO e).1 (he ▸ hG g e h1) h1
    · have h2 := hG g _ ((hO e).2 h1)
      rw [← h.reverse_smul, he, Γ.reverse_reverse] at h2
      exact h1 h2

/-- On a simple graph there are no inversions if and only if no element exchanges two
neighbours. -/
theorem actsWithoutInversions_ofSimpleGraph (T : SimpleGraph V) [MulAction G T.Dart]
    (hG : ∀ (g : G) (e : T.Dart), (g • e).toProd = (g • e.fst, g • e.snd)) :
    ActsWithoutInversions G (ofSimpleGraph T) ↔
      ∀ (g : G) (v w : V), T.Adj v w → ¬ (g • v = w ∧ g • w = v) := by
  constructor
  · intro h g v w hvw ⟨h1, h2⟩
    refine h.smul_ne_reverse g ⟨(v, w), hvw⟩ (SimpleGraph.Dart.ext _ _ ?_)
    rw [hG]
    exact Prod.ext h1 h2
  · intro h
    refine ⟨⟨fun g e => congrArg Prod.snd (hG g e), fun g e => SimpleGraph.Dart.ext _ _ ?_⟩,
      fun g e he => h g e.fst e.snd e.adj ?_⟩
    · rw [hG]
      exact congrArg Prod.swap (hG g e)
    · have := hG g e
      rw [he] at this
      exact ⟨(congrArg Prod.fst this).symm, (congrArg Prod.snd this).symm⟩

/-! ### Examples -/

/-- The integers act on the line by translations, without inversions and freely on the edges. -/
theorem isEdgeFreeTree_line : IsEdgeFreeTree (Multiplicative ℤ) line where
  toIsTree := isTree_line
  target_smul g e := by
    obtain n | n := e
    · exact add_assoc g.toAdd n 1
    · rfl
  reverse_smul g e := by cases e <;> rfl
  smul_ne_reverse g e := by cases e <;> simp [line]
  eq_one_of_smul_eq g e h := by
    obtain n | n := e
    · exact add_eq_right.1 (Sum.inl_injective h : g.toAdd + n = n)
    · exact add_eq_right.1 (Sum.inr_injective h : g.toAdd + n = n)

/-- A group that acts on the ends of a star acts on it without inversions, and it acts freely on the
edges exactly when it does so on the ends.  It always fixes the centre. -/
theorem isEdgeFreeTree_star_iff {X : Type} [MulAction G X] :
    IsEdgeFreeTree G (star X) ↔ ∀ (g : G) (x : X), g • x = x → g = 1 := by
  refine ⟨fun h g x hx => h.eq_one_of_smul_eq g (.inl x) (congrArg Sum.inl hx), fun h => ?_⟩
  refine { toIsTree := isTree_star X, target_smul := ?_, reverse_smul := ?_,
           smul_ne_reverse := ?_, eq_one_of_smul_eq := ?_ }
  · rintro g (x | x) <;> rfl
  · rintro g (x | x) <;> rfl
  · rintro g (x | x) <;> simp [star]
  · rintro g (x | x) hx
    exacts [h g x (Sum.inl_injective hx), h g x (Sum.inr_injective hx)]

/-- The permutations of three letters do not act freely on the edges of the star with three
ends. -/
theorem not_isEdgeFreeTree_star : ¬ IsEdgeFreeTree (Equiv.Perm (Fin 3)) (star (Fin 3)) := fun h =>
  absurd (isEdgeFreeTree_star_iff.1 h (Equiv.swap 0 1) 2 (by decide)) (by decide)

/-- A single edge with its two ends. -/
def edge : LinkGraph Bool Bool where
  reverse := not
  reverse_reverse := Bool.not_not
  reverse_ne := Bool.not_ne_self
  target := id

/-- The permutations of the two ends of an edge act on this graph. -/
theorem isAction_edge : IsAction (Equiv.Perm Bool) edge where
  target_smul _ _ := rfl
  reverse_smul g e := by
    change (!g e) = g !e
    revert g e
    decide

/-- The exchange of the two ends is an inversion. -/
theorem not_actsWithoutInversions_edge : ¬ ActsWithoutInversions (Equiv.Perm Bool) edge :=
  fun h => h.smul_ne_reverse (Equiv.swap true false) true rfl

end Published2.Graph.ActionSanity
