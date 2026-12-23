import Canon.Tangle.Higher.Tang
import Canon.Bordism.Higher.Interval

/-!
# Empty tangles

Every family of intervals carries the empty tangle.  The empty tangles form a copy of the
multi-simplicial space of intervals inside the space of framed tangles; in a level with an
index `0` among the delooping directions they are the only tangles.

## Main definitions

* `HigherTangle.TangSimplex.empty r I`: the empty tangle with intervals `I`.
* `HigherTangle.Tang.empty r e n`: the inclusion of the empty tangles, a map from the
  multi-simplicial space of intervals to `HigherTangle.Tang r e n`.
-/

open CategoryTheory Opposite

namespace HigherTangle

open HigherBord

/-- The empty tangle with the intervals `I`: the family of bordisms whose manifold is the empty
set, with the only framing of the empty set on each fibre. -/
noncomputable def TangSimplex.empty (r : ℕ) {e n l : ℕ} {k : Fin (e + n) → ℕ}
    (I : ∀ i : Fin (e + n), IntSimplex (k i) l) : TangSimplex r e n k l where
  I := I
  M := ∅
  subset_box _ h := h.elim
  isBounded := by simp
  isClosed _ h _ := by simp at h
  proper _ _ _ := by simp
  submersion _ h := h.elim
  cut_submersive _ _ _ h := h.elim
  framing _ :=
    Framing.ofEuclidean
      (isSubmanifold := fun _ h => h.elim)
      (toFun := fun x => x.2.elim)
      (continuous_toFun := continuous_of_const fun p => p.1.2.elim)
      (map_zero := fun x => x.2.elim)
      (map_one := fun x => x.2.elim)
  continuous_framing := continuous_of_const fun p => p.1.2.elim

/-- The inclusion of the empty tangles into the space of framed tangles in `ℝ^r × ℝ^e × ℝ^n`:
the map of `(e+n)`-uple simplicial spaces, from the space of families of intervals in the
`e + n` box directions, that sends a family of intervals to the empty tangle with these
intervals.  It is the base point of the space of framed tangles: every tangle carries its
intervals, and the levels of the space of families of intervals are weakly contractible.

See more: ayala-francis-cobordism-hypothesis p.22
Convention: the point of the source, the one-element value made of the empty tangle, is presented in the multi-simplicial model, where every simplex carries its intervals, as the map from the levelwise weakly contractible space of families of intervals sending each family to the empty tangle over it. -/
noncomputable def Tang.empty (r e n : ℕ) : IntN (e + n) ⟶ Tang r e n where
  app K :=
    { app := fun L => TypeCat.ofHom fun I => TangSimplex.empty r I
      naturality := fun L L' f => by
        ext I : 3
        exact TangSimplex.ext_framing (PBordSimplex.ext rfl rfl) fun _ _ hv => hv.elim }
  naturality K K' g := by
    ext L I : 4
    exact TangSimplex.ext_framing (PBordSimplex.ext rfl (Set.empty_inter _).symm)
      fun _ _ hv => hv.elim

end HigherTangle
