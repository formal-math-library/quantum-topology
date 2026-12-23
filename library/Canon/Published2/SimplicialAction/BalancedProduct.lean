import Canon.Lemmas.HigherCat.Equivariant

/-!
# The balanced product of simplicial sets with an action

Two simplicial sets `X` and `P` with an action of a simplicial group `G` have a balanced product,
the simplicial set of orbits of the diagonal action on `X × P`.  If `P` is contractible and `G` acts
freely on it, these are the homotopy orbits of `X`.

## Main definitions

* `Published2.SimplicialAction.balancedProduct G P`: the balanced product with `P`, as a functor.
* `Published2.SimplicialAction.balancedProduct.mk G P X x p`: the orbit of a pair of simplices.
-/

open CategoryTheory HigherCat

universe u

namespace Published2.SimplicialAction

/-- The **balanced product** `X ×_G P` of simplicial sets `X` and `P` with an action of a simplicial
group `G`, as a functor of `X`: an `n`-simplex is an orbit of pairs of an `n`-simplex `x` of `X` and
an `n`-simplex `p` of `P`, where an `n`-simplex `g` of `G` carries `(x, p)` to `(g x, g p)`.  If `P`
is contractible and `G` acts freely on it, these are the homotopy orbits of `X`.

See more: schommer-pries-dualizability-low-dimensional p.28
Convention: simplicial sets in place of spaces; `P` is any simplicial set with an action, where the source takes a contractible one on which the group acts freely. -/
def balancedProduct (G P : SSet.{u}) [GrpObj G] [ModObj G P] : Mod SSet.{u} G ⥤ SSet.{u} where
  obj X :=
    { obj n := Quot fun x y : X.X.obj n × P.obj n =>
        ∃ g : G.obj n, (smulApp G X.X g x.1, smulApp G P g x.2) = y
      map θ := TypeCat.ofHom (Quot.map (fun x => (X.X.map θ x.1, P.map θ x.2)) (by
        rintro x _ ⟨g, rfl⟩
        exact ⟨G.map θ g, Prod.ext (map_smulApp G X.X θ g x.1).symm (map_smulApp G P θ g x.2).symm⟩))
      map_id n := by
        ext ⟨x⟩
        exact congrArg (Quot.mk _) (Prod.ext (X.X.map_id_apply n x.1) (P.map_id_apply n x.2))
      map_comp θ τ := by
        ext ⟨x⟩
        exact congrArg (Quot.mk _)
          (Prod.ext (X.X.map_comp_apply θ τ x.1) (P.map_comp_apply θ τ x.2)) }
  map {X Y} f :=
    { app n := TypeCat.ofHom (Quot.map (fun x => (f.hom.app n x.1, x.2)) (by
        rintro x _ ⟨g, rfl⟩
        exact ⟨g, Prod.ext ((isModHom_iff_smulApp G X.X Y.X f.hom).1 inferInstance n g x.1).symm
          rfl⟩))
      naturality n m θ := by
        ext ⟨x⟩
        exact congrArg (Quot.mk _) (Prod.ext (f.hom.naturality_apply θ x.1) rfl) }
  map_id X := by
    ext n ⟨x⟩
    rfl
  map_comp f g := by
    ext n ⟨x⟩
    rfl

/-- The orbit of a pair of simplices, as a simplex of the balanced product. -/
def balancedProduct.mk (G P : SSet.{u}) [GrpObj G] [ModObj G P] (X : Mod SSet.{u} G)
    {n : SimplexCategoryᵒᵖ} (x : X.X.obj n) (p : P.obj n) : ((balancedProduct G P).obj X).obj n :=
  Quot.mk _ (x, p)

end Published2.SimplicialAction
