/-
The morphisms of the highest dimension of a higher category.
-/
import Canon.HigherCat.Truncation

/-!
# The morphisms of the highest dimension

The morphisms of dimension `n + 1` of an (n+1)-fold Segal space `X` lie in the levels with last
index `1`.  Their sources, their targets and the identities are maps between these levels and those
with last index `0`, which form the truncation of `X`.

## Main definitions

* `Published2.NUple.topArrows n`: the levels of an (n+1)-uple simplicial space with last index `1`.
* `Published2.NUple.source n`, `Published2.NUple.target n`: the source and the target.
* `Published2.NUple.identity n`: the identities.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace

namespace Published2.NUple

/-- The functor that puts a simplex `q` behind a multi-index, as a functor of `q`. -/
def snoc (n : ℕ) :
    SimplexCategory ⥤ (Fin n → SimplexCategory) ⥤ (Fin (n + 1) → SimplexCategory) :=
  Functor.curry.obj (Functor.pi' (Fin.lastCases (CategoryTheory.Prod.fst _ _)
    fun j => CategoryTheory.Prod.snd _ _ ⋙ Pi.eval (fun _ : Fin n => SimplexCategory) j))

/-- Putting `⦋0⦌` behind a multi-index is what the truncation does. -/
theorem snoc_zero (n : ℕ) : (snoc n).obj ⦋0⦌ = appendZeroFunctor n 1 := by
  refine Functor.pi_ext _ _ fun j => ?_
  change Prod.sectR ⦋0⦌ _ ⋙ Fin.lastCases _ _ j = _
  induction j using Fin.lastCases with
  | last =>
    rw [appendZeroFunctor_comp_eval_last, Fin.lastCases_last]
    rfl
  | cast j =>
    rw [appendZeroFunctor_comp_eval_castSucc, Fin.lastCases_castSucc]
    rfl

/-- The **morphisms of the highest dimension** of an (n+1)-uple simplicial space `X`: the n-uple
simplicial space of the levels `X_{•, …, •, 1}`, as a functor of `X`.  When `X` is an (n+1)-fold
Segal space the points of `X_{1, …, 1, 1}` are its (n+1)-morphisms.

See more: calaque-scheimbauer-infinity-n-cobordisms p.13 -/
def topArrows (n : ℕ) : NUpleSimplicialSpace.{u} (n + 1) ⥤ NUpleSimplicialSpace.{u} n :=
  (Functor.whiskeringLeft _ _ _).obj ((snoc n).obj ⦋1⦌).op

/-- The **source** of the morphisms of the highest dimension of an (n+1)-uple simplicial space `X`:
the map from the levels `X_{•, …, •, 1}` to the truncation `X_{•, …, •, 0}` of `X` that is the
face `d_1` in the last direction, the vertex `0` of an edge.  It is natural in `X`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.13
See more: rezk-model-homotopy-theory p.11 -/
def source (n : ℕ) : topArrows.{u} n ⟶ truncation n 1 :=
  (Functor.whiskeringLeft _ _ _).map
    (NatTrans.op (eqToHom (snoc_zero n).symm ≫ (snoc n).map (SimplexCategory.δ 1)))

/-- The **target** of the morphisms of the highest dimension of an (n+1)-uple simplicial space `X`:
the map from the levels `X_{•, …, •, 1}` to the truncation `X_{•, …, •, 0}` of `X` that is the
face `d_0` in the last direction, the vertex `1` of an edge.  It is natural in `X`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.13
See more: rezk-model-homotopy-theory p.11 -/
def target (n : ℕ) : topArrows.{u} n ⟶ truncation n 1 :=
  (Functor.whiskeringLeft _ _ _).map
    (NatTrans.op (eqToHom (snoc_zero n).symm ≫ (snoc n).map (SimplexCategory.δ 0)))

/-- The **identities** among the morphisms of the highest dimension of an (n+1)-uple simplicial
space `X`: the map from the truncation `X_{•, …, •, 0}` of `X` to the levels `X_{•, …, •, 1}` that
is the degeneracy `s_0` in the last direction.  It is natural in `X`.

See more: rezk-model-homotopy-theory p.11 -/
def identity (n : ℕ) : truncation.{u} n 1 ⟶ topArrows n :=
  (Functor.whiskeringLeft _ _ _).map
    (NatTrans.op ((snoc n).map (SimplexCategory.σ 0) ≫ eqToHom (snoc_zero n)))

end Published2.NUple
