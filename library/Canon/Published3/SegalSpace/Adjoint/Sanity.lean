import Canon.CobordismLurie.AdjointCells
import Canon.Lemmas.CobordismLurie.AdjointCells.MonoidExample
import Canon.Published3.SegalSpace.Adjoint

/-!
# Tests for morphisms with adjoints in Segal spaces

* `admitsAdjoints_iff_hasAdjointsAt`: an n-fold Segal space admits adjoints for `j`-morphisms when
  every `j`-morphism has adjoints; `hasAdjointsAt_one_iff`: a 1-morphism has adjoints when it has
  one on each side.
* `hasAdjointsAt_arrow_iff`: in the 2-category of a preordered monoid adjoints are read in the
  monoid.
* `hasAdjointsAt_collapse`: the adjoints on the two sides may differ.
* `exists_not_hasAdjointsAt`, `not_hasAdjointsAt_const_false`: an adjoint on one side, left or
  right, is not enough.
-/

namespace Published3.SegalSpace.AdjointSanity

universe u

open CategoryTheory HigherCat CobordismLurie

/-- An n-fold Segal space admits adjoints for `j`-morphisms exactly when every `j`-morphism has
adjoints on both sides. -/
theorem admitsAdjoints_iff_hasAdjointsAt {N : ℕ} (j : ℕ) (X : NUpleSimplicialSpace.{u} N) :
    AdmitsAdjoints j X ↔ ∀ f, HasAdjointsAt j X f :=
  Iff.rfl

/-- A 1-morphism has adjoints exactly when it has a left one and a right one. -/
theorem hasAdjointsAt_one_iff {N : ℕ} (X : NUpleSimplicialSpace.{u} (N + 1)) (f : OneMorphism X) :
    HasAdjointsAt 1 X f ↔ HasLeftAdjointCell X f ∧ HasRightAdjointCell X f :=
  Iff.rfl

/-- In the 2-category of a preordered monoid `x` has adjoints exactly when it has a left adjoint
`y`, with `1 ≤ y * x` and `x * y ≤ 1`, and a right adjoint `z`, with `1 ≤ x * z` and
`z * x ≤ 1`. -/
theorem hasAdjointsAt_arrow_iff {M : Type u} [Monoid M] [Preorder M] [MulLeftMono M]
    [MulRightMono M] (x : M) : HasAdjointsAt 1 (MonoidExample.space M) (MonoidExample.arrow x) ↔
      (∃ y, 1 ≤ y * x ∧ x * y ≤ 1) ∧ ∃ z, 1 ≤ x * z ∧ z * x ≤ 1 := by
  refine and_congr ⟨fun ⟨l, hl⟩ => ⟨MonoidExample.val l, ?_⟩, fun ⟨y, hy⟩ =>
      ⟨MonoidExample.arrow y, (MonoidExample.isAdjointPair_iff _ _).2 ?_⟩⟩
    ⟨fun ⟨r, hr⟩ => ⟨MonoidExample.val r, ?_⟩, fun ⟨z, hz⟩ =>
      ⟨MonoidExample.arrow z, (MonoidExample.isAdjointPair_iff _ _).2 ?_⟩⟩
  · simpa [MonoidExample.val_arrow] using (MonoidExample.isAdjointPair_iff _ _).1 hl
  · simpa [MonoidExample.val_arrow] using hy
  · simpa [MonoidExample.val_arrow] using (MonoidExample.isAdjointPair_iff _ _).1 hr
  · simpa [MonoidExample.val_arrow] using hz

/-- The self-map of a chain of three elements that sends the middle one to the least one has
adjoints on both sides: the middle element goes to the greatest one under the left adjoint, and
under the right adjoint the least element goes to the middle one. -/
theorem hasAdjointsAt_collapse :
    HasAdjointsAt 1 (MonoidExample.space (MonotoneEnd (Fin 3)))
      (MonoidExample.arrow ⟨⟨![0, 0, 2], by decide⟩⟩) :=
  (hasAdjointsAt_arrow_iff _).2
    ⟨⟨⟨⟨![0, 2, 2], by decide⟩⟩, show ∀ _, _ from by decide, show ∀ _, _ from by decide⟩,
      ⟨⟨![1, 1, 2], by decide⟩⟩, show ∀ _, _ from by decide, show ∀ _, _ from by decide⟩

/-- In the 2-category of unbounded monotone self-maps of the natural numbers every map has a left
adjoint, but some map does not have adjoints on both sides. -/
theorem exists_not_hasAdjointsAt :
    ∃ f, ¬ HasAdjointsAt 1 (MonoidExample.space UnboundedEnd) f :=
  ⟨_, fun h => MonoidExample.not_exists_right_succ h.2⟩

/-- The constant map to the least truth value has a right adjoint, the constant map to the greatest
one, but it does not have adjoints on both sides. -/
theorem not_hasAdjointsAt_const_false :
    ¬ HasAdjointsAt 1 (MonoidExample.space (MonotoneEnd Bool))
      (MonoidExample.arrow ⟨OrderHom.const Bool false⟩) := fun h => by
  obtain ⟨⟨y, hy, -⟩, -⟩ := (hasAdjointsAt_arrow_iff _).1 h
  exact absurd (show true ≤ false from hy true) (by decide)

end Published3.SegalSpace.AdjointSanity
