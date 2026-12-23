/-
The factorisation of a map of simplicial sets through its mapping path object of invertible paths.
-/
import Canon.Lemmas.Links3.SimplicialSet.InvertiblePaths
import Mathlib.CategoryTheory.Category.Factorisation

/-!
# The maps of the mapping path object

The mapping path object `Export.mappingPathSpace f` of a map `f : X ⟶ Y` of simplicial sets consists
of a simplex `x` of `X` and an invertible path in `Y` that starts at `f x`.  Every map `f` between
quasicategories is the composite of the map of constant paths, an equivalence, and of the end point
map, an isofibration.

## Main definitions

* `Published3.InvertiblePathSpace.path`: the map to the paths in `Y`.
* `Published3.InvertiblePathSpace.finish`: the end point map to `Y`.
* `Published3.InvertiblePathSpace.factorisation`: the Brown factorisation, the map of constant paths
  from `X` followed by the end point map.
* `Published3.InvertiblePathSpace.map`: the map induced by a commutative square.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial Export

namespace Published3.InvertiblePathSpace

variable {X Y X' Y' : SSet.{u}}

/-- The map from the mapping path object of `f : X ⟶ Y` to the paths in `Y`: it sends a simplex `x`
of `X` together with an invertible path that starts at `f x` to the path.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.37.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.1.6 and
its proof
Convention: the path object is that of `mappingPathSpace`, the full subobject of invertible edges in place of the cotensor with the free isomorphism; `X` and `Y` are any simplicial sets. -/
noncomputable def path (f : X ⟶ Y) : mappingPathSpace f ⟶ (ihom Δ[1]).obj Y :=
  pullback.snd _ _ ≫ (invertiblePaths Y).ι

/-- The end point map of the mapping path object of `f : X ⟶ Y`: it sends a simplex `x` of `X`
together with an invertible path that starts at `f x` to the end of the path.  It is the map `p` of
the Brown factorisation of `f`, an isofibration for a map between quasicategories.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.37.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.1.6 and
its proof
Convention: the path object is that of `mappingPathSpace`, the full subobject of invertible edges in place of the cotensor with the free isomorphism; `X` and `Y` are any simplicial sets. -/
noncomputable def finish (f : X ⟶ Y) : mappingPathSpace f ⟶ Y :=
  path f ≫ SSet.evalArrow Y 1

/-- The map of constant paths from `X` to the mapping path object of `f : X ⟶ Y`: it sends a simplex
`x` of `X` to `x` together with the constant path at `f x`.  It is the map `s` of the Brown
factorisation of `f`, an equivalence for a map between quasicategories.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.37.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.1.6 and
its proof
Convention: the path object is that of `mappingPathSpace`, the full subobject of invertible edges in place of the cotensor with the free isomorphism; `X` and `Y` are any simplicial sets. -/
noncomputable def constPath (f : X ⟶ Y) : X ⟶ mappingPathSpace f :=
  pullback.lift (𝟙 X) (f ≫ SSet.Subcomplex.lift (SSet.constArrow Y) (range_constArrow_le Y)) (by
    rw [Category.assoc, SSet.Subcomplex.lift_ι_assoc, constArrow_comp_evalArrow, Category.id_comp,
      Category.comp_id])

/-- The Brown factorisation of `f : X ⟶ Y`: the map `constPath f` of constant paths from `X` to the
mapping path object, followed by the end point map `finish f`.  For a map between quasicategories
the first map is an equivalence and the second an isofibration.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.37.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.1.6 and
its proof
Convention: the path object is that of `mappingPathSpace`, the full subobject of invertible edges in place of the cotensor with the free isomorphism; `X` and `Y` are any simplicial sets. -/
noncomputable def factorisation (f : X ⟶ Y) : Factorisation f where
  mid := mappingPathSpace f
  ι := constPath f
  π := finish f
  ι_π := by
    have h : constPath f ≫ path f = f ≫ SSet.constArrow Y :=
      (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (f ≫ ·) (SSet.Subcomplex.lift_ι _ _)))
    rw [finish, ← Category.assoc, h, Category.assoc, constArrow_comp_evalArrow, Category.comp_id]

/-- The map of mapping path objects induced by a commutative square from `f : X ⟶ Y` to
`f' : X' ⟶ Y'` with the maps `a : X ⟶ X'` and `b : Y ⟶ Y'`: it sends a simplex `x` of `X` and a path
`γ` that starts at `f x` to `a x` and the path `b γ`, which starts at `f' (a x)`.

See more: standard textbooks -/
noncomputable def map {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ f') : mappingPathSpace f ⟶ mappingPathSpace f' :=
  pullback.map _ _ _ _ a
    (SSet.Subcomplex.lift ((invertiblePaths Y).ι ≫ (ihom Δ[1]).map b)
      (range_invertiblePaths_map_le b)) b h (by
    rw [SSet.Subcomplex.lift_ι_assoc, Category.assoc, Category.assoc, map_comp_evalArrow])

end Published3.InvertiblePathSpace
