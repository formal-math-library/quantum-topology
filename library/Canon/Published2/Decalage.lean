import Mathlib.AlgebraicTopology.SimplexCategory.Rev
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# The décalage of a simplicial object

The simplex category has the shift functor `[n] ↦ [0] ⋆ [n] = [n + 1]`, which puts a new vertex in
front of the old ones.  Precomposition with it takes a simplicial object `X` of a category to its
*décalage*, which has `X_{n + 1}` in degree `n`.  One can as well put the new vertex behind the old
ones: this is the décalage at the last vertex, in particular the path object of a bar construction.

Keeping nothing but the new vertex gives a map from the décalage to the constant simplicial object
on `X_0`.  The map to `X` that forgets the new vertex is in `Canon.Published2.Decalage.Projection`.

## Main definitions

* `Published2.Decalage.shift`: the functor `[n] ↦ [0] ⋆ [n]`.
* `Published2.Decalage.dec C`: the décalage, a functor on the simplicial objects of `C`.
* `Published2.Decalage.vertex C`: the natural map from the décalage of `X` to `X_0`.
* `Published2.Decalage.shiftLast`, `Published2.Decalage.decLast C`: the shift functor and the
  décalage with the new vertex at the end.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace Published2.Decalage

/-- The *shift functor* of the simplex category, `[n] ↦ [0] ⋆ [n] = [n + 1]`, which puts a new
vertex in front of the old ones.  A monotone map `f` goes to the map with `0 ↦ 0` and
`i + 1 ↦ f i + 1`.

See more: lurie-ha p.679
Convention: the category has no empty simplex `[-1]`, which the functor of the source takes to `[0]`. -/
def shift : SimplexCategory ⥤ SimplexCategory where
  obj n := ⦋n.len + 1⦌
  map f := SimplexCategory.mkHom
    ⟨Fin.cases 0 fun i => (f.toOrderHom i).succ, fun i j h => by
      induction i using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd h (by simp)
        | succ j => simpa using f.toOrderHom.monotone (by simpa using h)⟩
  map_id n := by
    ext i : 3
    induction i using Fin.cases <;> rfl
  map_comp f g := by
    ext i : 3
    induction i using Fin.cases <;> rfl

/-- The *shift functor at the last vertex*, `[n] ↦ [n] ⋆ [0] = [n + 1]`, which puts a new vertex
behind the old ones: the functor `shift` between two reversals of the order.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.365.
See more: Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474, §2.1, before and
in Definition 2; Lurie, Kerodon, Construction 10.1.6.22 -/
def shiftLast : SimplexCategory ⥤ SimplexCategory :=
  SimplexCategory.rev ⋙ shift ⋙ SimplexCategory.rev

variable (C : Type u) [Category.{v} C]

/-- The *décalage* of simplicial objects of a category `C`, precomposition with the shift functor
`[n] ↦ [0] ⋆ [n]`.  The décalage of `X` has `X_{n + 1}` in degree `n`; its faces and degeneracies
are those of `X` that leave the vertex `0` alone.

See more: lurie-ha p.681
See more: lurie-ha p.683
Convention: `C` is an ordinary category, and the simplicial object comes without the term `X_0` in degree `-1`. -/
def dec : SimplicialObject C ⥤ SimplicialObject C :=
  (Functor.whiskeringLeft _ _ _).obj shift.op

/-- The *décalage at the last vertex* of simplicial objects of a category `C`, precomposition with
the functor `[n] ↦ [n] ⋆ [0]`.  It has `X_{n + 1}` in degree `n`, with the faces and degeneracies of
`X` that leave the last vertex alone.

See more: standard textbooks
Convention: the new vertex comes last, as in the path object of a bar construction. -/
def decLast : SimplicialObject C ⥤ SimplicialObject C :=
  (Functor.whiskeringLeft _ _ _).obj shiftLast.op

/-- The augmentation of the décalage of a simplicial object `X`: the natural map to the constant
simplicial object on `X_0` that keeps nothing but the new vertex.  In degree `n` it is the map
`X_{n + 1} ⟶ X_0` along the vertex `0`.

See more: lurie-ha p.683
Convention: `C` is an ordinary category. -/
def vertex : dec C ⟶ (evaluation _ _).obj (op ⦋0⦌) ⋙ SimplicialObject.const C where
  app X :=
    { app := fun n => X.map (SimplexCategory.const ⦋0⦌ ⦋n.unop.len + 1⦌ 0).op
      naturality := fun m n f => (X.map_comp _ _).symm.trans (Category.comp_id _).symm }
  naturality X Y f := by
    ext n
    exact (f.naturality _).symm

end Published2.Decalage
