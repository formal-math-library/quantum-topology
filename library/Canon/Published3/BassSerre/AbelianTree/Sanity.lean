/-
Tests for abelian trees.
-/
import Canon.Lemmas.Links3.BassSerre.StarTree
import Canon.Published3.BassSerre.AbelianTree
import Canon.Published3.BassSerre.HyperbolicAutomorphism.Sanity
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Algebra.Order.Group.Action.End
import Mathlib.Data.Fintype.Perm

/-!
# Tests for `Published3.BassSerre.IsAbelianTree`

* Values on a star, with one edge for every element of a set: the tree is abelian exactly when the
  stabilisers of the elements are (`isAbelianTree_star_iff`).  So the star with `n` edges is an
  abelian tree of the symmetric group for `n = 3`, though the centre is fixed by the whole group
  (`isAbelianTree_star_perm`), but not for `n = 4` (`not_isAbelianTree_star_perm`).
* Example: the line is an abelian tree of its automorphism group, which is not abelian and fixes no
  vertex (`isAbelianTree_line`).
* Non-examples: a triangle (`not_isAbelianTree_triangle`), permutations of the vertices which are no
  automorphisms (`not_isAbelianTree_perm`).
* Properties: subgroups inherit the notion (`isAbelianTree_subgroup`); every tree on which an
  abelian group acts is abelian (`isAbelianTree_of_commGroup`).
-/

namespace Published3.BassSerre.AbelianTreeSanity

open SimpleGraph MulAction

/-- **Values.**  A group acts on the star of a set through its action on the set.  The star is an
abelian tree exactly when the stabilisers of the elements of the set are abelian. -/
theorem isAbelianTree_star_iff {G α : Type*} [Group G] [MulAction G α] :
    IsAbelianTree G (SimpleGraph.comap Option.isNone ⊤ : SimpleGraph (Option α)) ↔
      ∀ x : α, IsMulCommutative ↥(stabilizer G x) := by
  have hs : ∀ x : α, stabilizer G (none : Option α) ⊓ stabilizer G (some x) = stabilizer G x :=
    fun x => by ext; simp [mem_stabilizer_iff]
  refine ⟨fun h x => hs x ▸ h.2.2 none (some x) (star_adj.2 ⟨x, .inl ⟨rfl, rfl⟩⟩), fun h =>
    ⟨isTree_star α, fun g v w hvw => ?_, fun v w hvw => ?_⟩⟩
  · obtain ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := star_adj.1 hvw
    · exact star_adj.2 ⟨g • x, .inl ⟨rfl, rfl⟩⟩
    · exact star_adj.2 ⟨g • x, .inr ⟨rfl, rfl⟩⟩
  · obtain ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := star_adj.1 hvw
    · rw [hs]
      exact h x
    · rw [inf_comm, hs]
      exact h x

/-- **Example.**  The star with three edges is an abelian tree of the symmetric group on them: the
stabilisers of the edges have order two. -/
theorem isAbelianTree_star_perm : IsAbelianTree (Equiv.Perm (Fin 3))
    (SimpleGraph.comap Option.isNone ⊤ : SimpleGraph (Option (Fin 3))) := by
  refine isAbelianTree_star_iff.2 fun x => ⟨⟨fun a b => Subtype.ext ?_⟩⟩
  have key : ∀ (x : Fin 3) (a b : Equiv.Perm (Fin 3)), a x = x → b x = x → a * b = b * a := by
    decide
  exact key x a b a.2 b.2

/-- **Non-example.**  The star with four edges is no abelian tree of the symmetric group on them:
the stabilisers of the edges are symmetric groups on three elements. -/
theorem not_isAbelianTree_star_perm : ¬ IsAbelianTree (Equiv.Perm (Fin 4))
    (SimpleGraph.comap Option.isNone ⊤ : SimpleGraph (Option (Fin 4))) := by
  intro h
  have := isAbelianTree_star_iff.1 h 0
  have h' : (⟨Equiv.swap 1 2, by decide⟩ : stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4)) *
      ⟨Equiv.swap 2 3, by decide⟩ = ⟨Equiv.swap 2 3, by decide⟩ * ⟨Equiv.swap 1 2, by decide⟩ :=
    mul_comm' _ _
  exact absurd (congrArg Subtype.val h') (by decide)

/-- An automorphism of the line which fixes both ends of an edge is the identity. -/
theorem eq_one_of_line (g : hasse ℤ ≃g hasse ℤ) {v w : ℤ} (h : (hasse ℤ).Adj v w) (hv : g v = v)
    (hw : g w = w) : g = 1 := by
  have step : ∀ {a b : ℤ}, a = b + 1 ∨ b = a + 1 → g a = g b + 1 ∨ g b = g a + 1 := by
    intro a b h
    have h' := g.map_adj_iff.2 (show (hasse ℤ).Adj a b by
      rw [hasse_adj, Order.covBy_iff_add_one_eq, Order.covBy_iff_add_one_eq]; omega)
    rw [hasse_adj, Order.covBy_iff_add_one_eq, Order.covBy_iff_add_one_eq] at h'
    omega
  rw [hasse_adj, Order.covBy_iff_add_one_eq, Order.covBy_iff_add_one_eq] at h
  obtain ⟨u, hu, hu'⟩ : ∃ u, g u = u ∧ g (u + 1) = u + 1 := by
    rcases h with rfl | rfl
    exacts [⟨v, hv, hw⟩, ⟨w, hw, hv⟩]
  have key : ∀ n : ℤ, g n = n ∧ g (n + 1) = n + 1 := fun n => by
    induction n using Int.inductionOn' (b := u) with
    | zero => exact ⟨hu, hu'⟩
    | succ k _ ih =>
      have h1 := step (a := k + 1) (b := k + 1 + 1) (.inr rfl)
      have h2 : g (k + 1 + 1) ≠ g k := g.injective.ne (by omega)
      omega
    | pred k _ ih =>
      have h1 := step (a := k - 1) (b := k) (.inr (by omega))
      have h2 : g (k - 1) ≠ g (k + 1) := g.injective.ne (by omega)
      rw [sub_add_cancel]
      omega
  exact RelIso.ext fun n => (key n).1

/-- **Example.**  The line, with the integers for vertices, is an abelian tree of the group of all
its automorphisms, which is not abelian and fixes no vertex. -/
theorem isAbelianTree_line : IsAbelianTree (hasse ℤ ≃g hasse ℤ) (hasse ℤ) ∧
    ¬ IsMulCommutative (hasse ℤ ≃g hasse ℤ) ∧ ∀ v : ℤ, ∃ g : hasse ℤ ≃g hasse ℤ, g v ≠ v := by
  obtain ⟨⟨s, hs⟩, -⟩ := HyperbolicAutomorphismSanity.exists_translation_reflection 1
  obtain ⟨-, r, hr⟩ := HyperbolicAutomorphismSanity.exists_translation_reflection 0
  refine ⟨⟨HyperbolicAutomorphismSanity.isTree_line, fun g v w h => g.map_adj_iff.2 h,
    fun v w h => ⟨⟨fun a b => ?_⟩⟩⟩, fun h => ?_, fun v => ⟨s, by rw [hs]; omega⟩⟩
  · exact Subtype.ext (by simp [eq_one_of_line a.1 h a.2.1 a.2.2, eq_one_of_line b.1 h b.2.1 b.2.2])
  · have := congrArg (fun g : hasse ℤ ≃g hasse ℤ => g 0) (mul_comm' s r)
    simp [hs, hr] at this

/-- **Non-example.**  A triangle is no abelian tree, not even of the trivial group. -/
theorem not_isAbelianTree_triangle : ¬ IsAbelianTree (⊥ : Subgroup (Equiv.Perm (Fin 3)))
    (⊤ : SimpleGraph (Fin 3)) :=
  fun h => h.1.isAcyclic.cliqueFree le_rfl Finset.univ ⟨by simp, by simp⟩

/-- **Non-example.**  The group of all permutations of the vertices of a star with two edges does
not act by automorphisms. -/
theorem not_isAbelianTree_perm :
    ¬ IsAbelianTree (Equiv.Perm (Option (Fin 2)))
      (SimpleGraph.comap Option.isNone ⊤ : SimpleGraph (Option (Fin 2))) := by
  intro h
  have := h.2.1 (Equiv.swap none (some 0)) none (some 1) (star_adj.2 ⟨1, .inl ⟨rfl, rfl⟩⟩)
  simp [Equiv.swap_apply_of_ne_of_ne] at this

/-- **Property.**  An abelian tree of a group is one of every subgroup. -/
theorem isAbelianTree_subgroup {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}
    (h : IsAbelianTree G T) (H : Subgroup G) : IsAbelianTree H T := by
  refine ⟨h.1, fun g => h.2.1 g, fun v w hvw => ⟨⟨fun a b => Subtype.ext (Subtype.ext ?_)⟩⟩⟩
  have := h.2.2 v w hvw
  exact congrArg (fun c : ↥(stabilizer G v ⊓ stabilizer G w) => c.1)
    (mul_comm' ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩)

/-- **Property.**  Every tree on which an abelian group acts by automorphisms is abelian. -/
theorem isAbelianTree_of_commGroup {G V : Type*} [CommGroup G] [MulAction G V] {T : SimpleGraph V}
    (hT : T.IsTree) (h : ∀ (g : G) (v w : V), T.Adj v w → T.Adj (g • v) (g • w)) :
    IsAbelianTree G T :=
  ⟨hT, h, fun _ _ _ => inferInstance⟩

end Published3.BassSerre.AbelianTreeSanity
