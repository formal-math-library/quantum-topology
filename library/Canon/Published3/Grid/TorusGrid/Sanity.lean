import Canon.Published3.Grid.TorusGrid
import Canon.Published3.Grid.Symmetry
import Canon.Grid.HatTau.Sanity
import Canon.Lemmas.KnotFloer.GenusOneTop.Presentations

/-!
# Tests for the standard grid diagram of a torus link

* The rows of the `O`s and of the `X`s of `T(2, 3)`, and those of a general column.
* The numbers of components of `T(2, 3)`, `T(2, 2)`, `T(4, 2)` and `T(3, 3)`.
* The diagram of `T(2, 3)` presents the right-handed trefoil.
* The diagram of `T(3, 2)` has the `τ`-invariant `1` of the right-handed trefoil.
* The reflection in a horizontal line has the `O`s on the other diagonal and each `X` `q` rows above
  its `O`.
-/

namespace Published3.Grid.TorusGridTest

/-- The diagram of `T(2, 3)`. -/
theorem two_three : (∀ i, (torusGrid 2 3).O i = (![4, 3, 2, 1, 0] : Fin 5 → Fin 5) i) ∧
    ∀ i, (torusGrid 2 3).X i = (![1, 0, 4, 3, 2] : Fin 5 → Fin 5) i := by
  decide

/-- In the first `p` columns the `X` lies `q` rows below the `O`. -/
theorem X_add (p q : ℕ) [NeZero p] [NeZero q] (i : Fin (p + q)) (hi : (i : ℕ) < p) :
    ((torusGrid p q).X i : ℕ) + q = (torusGrid p q).O i := by
  change ((Fin.rev ((finRotate (p + q) ^ q) i) : Fin (p + q)) : ℕ) + q = (Fin.rev i : Fin (p + q))
  rw [Fin.val_rev, Fin.val_rev, val_finRotate_pow, Nat.mod_eq_of_lt (by omega)]
  omega

/-- In the last `q` columns the `X` lies `p` rows above the `O`. -/
theorem X_eq_add (p q : ℕ) [NeZero p] [NeZero q] (i : Fin (p + q)) (hi : p ≤ (i : ℕ)) :
    ((torusGrid p q).X i : ℕ) = (torusGrid p q).O i + p := by
  change ((Fin.rev ((finRotate (p + q) ^ q) i) : Fin (p + q)) : ℕ) = (Fin.rev i : Fin (p + q)) + p
  rw [Fin.val_rev, Fin.val_rev, val_finRotate_pow, Nat.mod_eq_sub_mod (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- Numbers of components. -/
theorem card_component : Fintype.card (torusGrid 2 3).Component = 1 ∧
    Fintype.card (torusGrid 2 2).Component = 2 ∧ Fintype.card (torusGrid 4 2).Component = 2 ∧
      Fintype.card (torusGrid 3 3).Component = 3 := by
  decide +kernel

/-- The diagram of `T(2, 3)` presents the right-handed trefoil. -/
theorem presents_two_three : (torusGrid 2 3).Presents Knot.rightTrefoil.toSphere := by
  refine Grid.Diagram.presents_of_isClosure (N := 2) (w := [(0, true), (0, true), (0, true)]) _ 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  have h : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)] :
      FreeGroup (Fin (2 - 1))) = FreeGroup.of 0 ^ 3 := rfl
  rw [h, map_pow, Braid.BraidGroup.mk_of]
  exact Braid.ClosedBraid.isClosure_rightTrefoil

/-- The diagram of `T(3, 2)` has the `τ`-invariant `1`, that of the right-handed trefoil. -/
theorem isHatTau_three_two (m : ℤ) : Grid.Diagram.IsHatTau (torusGrid 3 2) m ↔ m = 1 := by
  have ext : ∀ G G' : Grid.Diagram 5, G.O = G'.O → G.X = G'.X → G = G' := by
    rintro ⟨⟩ ⟨⟩ rfl rfl
    rfl
  rw [ext (torusGrid 3 2) ⟨⟨![4, 3, 2, 1, 0], ![4, 3, 2, 1, 0], by decide, by decide⟩,
    ⟨![2, 1, 0, 4, 3], ![2, 1, 0, 4, 3], by decide, by decide⟩, by decide⟩ (by decide) (by decide)]
  exact Grid.Diagram.HatTauSanity.isHatTau_trefoilFiveMirror_iff m

/-- The reflection in a horizontal line, a diagram of the mirror image, has the `O`s on the diagonal
from the lower left to the upper right corner, and each `X` lies `q` rows above its `O`,
cyclically. -/
theorem mirror (p q : ℕ) [NeZero p] [NeZero q] (i : Fin (p + q)) :
    (transpose (reflect (transpose (torusGrid p q)))).O i = i ∧
      (transpose (reflect (transpose (torusGrid p q)))).X i = (finRotate (p + q) ^ q) i := by
  have h1 (σ : Equiv.Perm (Fin (p + q))) :
      (Fin.revPerm.trans (σ.trans Fin.revPerm).symm).symm i = σ i := by
    simp
  exact ⟨(h1 1).trans rfl, h1 _⟩

end Published3.Grid.TorusGridTest
