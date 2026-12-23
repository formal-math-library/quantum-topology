import Canon.Lemmas.Links3.SegalSpace.MappingSpace

/-!
# Products of mapping spaces of Segal spaces

Products of mapping spaces occur in two places. The Segal map takes a chain of arrows through the
objects `x_0, …, x_a` to the arrows `x_0 → x_1`, …, `x_{a-1} → x_a` of which it consists; it is an
equivalence in a Segal space, and its fibres are the compositions of these arrows. And an arrow of a
product `X × Y` of Segal spaces is a pair of an arrow of `X` and an arrow of `Y`.

## Main definitions

* `Published3.SegalSpace.chainSpace.segalMap x`: the map from `map(x_0, …, x_a)` to the product of
  the mapping spaces `map(x_i, x_{i+1})`.
* `Published3.SegalSpace.mappingSpace.prodIso X Y x x' y y'`: the isomorphism between
  `map_X(x, x') × map_Y(y, y')` and `map_{X × Y}((x, y), (x', y'))`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace

namespace Published3.SegalSpace

variable {n : ℕ}

/-- The *Segal map* from the space of chains through the objects `x_0, …, x_a` to the product of
the mapping spaces `map(x_0, x_1)`, …, `map(x_{a-1}, x_a)`: it takes a chain, a simplex of dimension
`a`, to its edges from the vertex `i` to the vertex `i + 1`.

See more: rezk-model-homotopy-theory p.12
Convention: stated for every (n+1)-uple simplicial space, level by level in its last n indices; the source's Segal spaces are the case n = 0, where the map is a trivial fibration. The factors are in the order of the arrows, in the source in the opposite order. -/
noncomputable def chainSpace.segalMap {X : NUpleSimplicialSpace.{u} (n + 1)} {a : ℕ}
    (x : Fin (a + 1) → X.Obj) :
    chainSpace X x ⟶ ∏ᶜ fun i : Fin a => mappingSpace X (x i.castSucc) (x i.succ) :=
  Pi.lift fun i => restrict (SimplexCategory.mkOfSucc i) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- The mapping spaces of a product: an arrow of `X × Y` from `(x, y)` to `(x', y')` is a pair of an
arrow of `X` from `x` to `x'` and an arrow of `Y` from `y` to `y'`.

See more: standard notion (mapping spaces of a product of two Segal spaces)
Convention: stated for all (n+1)-uple simplicial spaces, level by level; it is an isomorphism, the mapping spaces being strict fibres. -/
def mappingSpace.prodIso (X Y : NUpleSimplicialSpace.{u} (n + 1)) (x x' : X.Obj) (y y' : Y.Obj) :
    mappingSpace X x x' ⊗ mappingSpace Y y y' ≅ mappingSpace (X ⊗ Y) (x, y) (x', y') where
  hom :=
    { app k := SSet.Subcomplex.lift
        ((chainSpace.ι ![x, x']).app k ⊗ₘ (chainSpace.ι ![y, y']).app k) (by
          rintro m _ ⟨⟨s, t⟩, rfl⟩
          have hs := (mem_level_iff _ _ _).1 s.2
          have ht := (mem_level_iff _ _ _).1 t.2
          exact (mem_level_iff _ _ _).2 (Fin.forall_fin_two.2
            ⟨Prod.ext (hs 0) (ht 0), Prod.ext (hs 1) (ht 1)⟩)) }
  inv := lift (chainSpace.map (fst X Y) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    (chainSpace.map (snd X Y) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

end Published3.SegalSpace
