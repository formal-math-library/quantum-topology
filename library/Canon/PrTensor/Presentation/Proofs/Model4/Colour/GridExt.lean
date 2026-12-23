import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridData

/-!
# Equality of grids

A grid is determined by its planes together with the level diagrams of its rows and of its
columns: the rows give the products, points and constraints box by box, the columns the exchanges
along the second preorder. So equalities of grids follow from equalities of level diagrams.

## Main results

* `BraidedDualizability.BrTensModel.GridData.ext_of_levels`: the criterion.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]

namespace GridData

/-- Grids with the same planes, the same levels on rows and the same levels on columns are
equal. -/
theorem ext_of_levels {L L' : GridData k m P Q} (plane : ∀ S, L.plane S = L'.plane S)
    (level : ∀ p q g, L.level p q g = L'.level p q g)
    (colLevel : ∀ i j h, L.colLevel i j h = L'.colLevel i j h) : L = L' := by
  obtain ⟨pl, pr, o, a, s, u⟩ := L
  obtain ⟨pl', pr', o', a', s', u'⟩ := L'
  obtain rfl : pl = pl' := funext plane
  obtain rfl : @pr = @pr' := by
    funext T U W d
    refine PlaneProduct.ext_of_eq (fun p q g ↦ ?_) (fun {p q r} g g' {i j} h X Y X' Y' ↦ ?_)
      fun p {i j} h ↦ ?_
    · exact eq_of_heq (congr_arg_heq (fun M : LevelData k m P ↦ M.prod d) (level p q g))
    · have e : (pr d).col i j h = (pr' d).col i j h :=
        eq_of_heq (congr_arg_heq (fun M : LevelData k m Q ↦ M.prod d) (colLevel i j h))
      exact congr_arg_heq (fun Φ : CollageProduct _ _ _ ↦ Φ.interchange g g' X Y X' Y') e
    · have e : (pr d).col i j h = (pr' d).col i j h :=
        eq_of_heq (congr_arg_heq (fun M : LevelData k m Q ↦ M.prod d) (colLevel i j h))
      exact congr_arg_heq (fun Φ : CollageProduct _ _ _ ↦ Φ.unitIso p) e
  obtain rfl : @o = @o' := by
    funext S hS
    refine PlanePoint.ext_of_eq (fun p q g ↦ ?_) (fun {p q r} g g' {i j} h ↦ ?_)
      fun p {i j} h ↦ ?_
    · exact eq_of_heq (congr_arg_heq (fun M : LevelData k m P ↦ M.one hS) (level p q g))
    · have e : (o hS).col i j h = (o' hS).col i j h :=
        eq_of_heq (congr_arg_heq (fun M : LevelData k m Q ↦ M.one hS) (colLevel i j h))
      exact congr_arg_heq (fun E : CollagePoint _ ↦ E.compIso g g') e
    · have e : (o hS).col i j h = (o' hS).col i j h :=
        eq_of_heq (congr_arg_heq (fun M : LevelData k m Q ↦ M.one hS) (colLevel i j h))
      exact congr_arg_heq (fun E : CollagePoint _ ↦ E.unitIso p) e
  obtain rfl : @a = @a' := by
    funext T U V TU UV W h₁ h₂ h₃ h₄ p q g i j h
    exact eq_of_heq (congr_arg_heq (fun M : LevelData k m P ↦ M.α h₁ h₂ h₃ h₄ h) (level p q g))
  obtain rfl : @s = @s' := by
    funext T U W h₁ h₂ p q g i j h
    exact eq_of_heq (congr_arg_heq (fun M : LevelData k m P ↦ M.σ h₁ h₂ h) (level p q g))
  obtain rfl : @u = @u' := by
    funext E S hE h₁ p q g i j h
    exact eq_of_heq (congr_arg_heq (fun M : LevelData k m P ↦ M.υ hE h₁ h) (level p q g))
  rfl

end GridData

end BraidedDualizability.BrTensModel

end
