import Canon.Published2.Decalage

/-!
# The projection of the décalage

The décalage of a simplicial object `X` has `X_{n + 1}` in degree `n`.  Forgetting the new vertex
gives a natural map from it back to `X`.

## Main definitions

* `Published2.Decalage.proj C`: the natural map from the décalage of `X` to `X`.
* `Published2.Decalage.projLast C`: the same from the décalage at the last vertex.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace Published2.Decalage

private theorem shiftLast_castSucc {m n : SimplexCategory} (f : m ⟶ n) (i : Fin (m.len + 1)) :
    (shiftLast.map f).toOrderHom i.castSucc = (f.toOrderHom i).castSucc := by
  refine (congrArg (fun k => Fin.rev ((shift.map (SimplexCategory.rev.map f)).toOrderHom k))
    (Fin.rev_castSucc i)).trans ?_
  change Fin.rev (Fin.rev (f.toOrderHom i.rev.rev)).succ = _
  rw [Fin.rev_succ, Fin.rev_rev, Fin.rev_rev]

variable (C : Type u) [Category.{v} C]

/-- The projection of the décalage of a simplicial object `X` to `X`: the natural map that forgets
the new vertex.  In degree `n` it is the face `d_0 : X_{n + 1} ⟶ X_n`.

See more: lurie-ha p.682
Convention: `C` is an ordinary category, and the simplicial objects come without the term `X_0` in degree `-1`. -/
def proj : dec C ⟶ 𝟭 (SimplicialObject C) where
  app X :=
    { app := fun n => X.map (SimplexCategory.δ 0).op
      naturality := fun m n f => (X.map_comp _ _).symm.trans <|
        (congrArg (fun g => X.map (Quiver.Hom.op g)) (by rfl)).trans (X.map_comp _ _) }
  naturality X Y f := by
    ext n
    exact (f.naturality _).symm

/-- The projection to `X` of the décalage of a simplicial object `X` at the last vertex: the
natural map that forgets the new vertex.  In degree `n` it is the last face
`d_{n + 1} : X_{n + 1} ⟶ X_n`.

See more: standard textbooks -/
def projLast : decLast C ⟶ 𝟭 (SimplicialObject C) where
  app X :=
    { app := fun n => X.map (SimplexCategory.δ (Fin.last _)).op
      naturality := fun m n f => (X.map_comp _ _).symm.trans <|
        (congrArg (fun g => X.map (Quiver.Hom.op g)) (by
          ext i : 3
          exact (congrArg _ (Fin.succAbove_last_apply i)).trans
            ((shiftLast_castSucc f.unop i).trans (Fin.succAbove_last_apply _).symm))).trans
        (X.map_comp _ _) }
  naturality X Y f := by
    ext n
    exact (f.naturality _).symm

end Published2.Decalage
