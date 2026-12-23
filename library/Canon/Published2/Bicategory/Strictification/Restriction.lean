import Canon.Published2.Bicategory.Strictification

/-!
# Restriction in the strictification of a pseudofunctor

An object of `F(c)` gives the family of its restrictions; this is the comparison of a pseudofunctor
`F` from `Cᵒᵖ` to categories with its strictification.  An arrow `d ⟶ c` acts on the strictification
by composition with `C(-, d) ⟶ C(-, c)`, and in this way the strictification is a strict functor.

## Main definitions

* `Published2.Strictification.of F c`: the comparison functor from `F(c)`.
* `Published2.Strictification.restrict u`: the restriction along an arrow `u`.
-/

namespace Published2.Strictification

universe v u v' u'

open CategoryTheory Opposite Bicategory

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {c : C}

variable (F c) in
/-- The comparison of a pseudofunctor with its strictification: an object `x` of `F(c)` goes to the
family of all its restrictions.

See more: standard textbooks -/
@[simps]
def of : F.obj (.mk (op c)) ⥤ Strictification F c where
  obj x :=
    { obj _ f := (F.map f.op.toLoc).toFunctor.obj x
      iso _ _ f g gf w :=
        ((Cat.Hom.toNatIso (F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc)).app x).symm
      iso_id _ f := F.mapComp'_comp_id_inv_app f.op.toLoc x
      iso_comp _ _ _ f g h gf hg hgf w₁ w₂ w₃ :=
        (F.mapComp'₀₁₃_inv_app f.op.toLoc g.op.toLoc h.op.toLoc gf.op.toLoc hg.op.toLoc
          hgf.op.toLoc (by cat_disch) (by cat_disch) (by cat_disch) x).symm }
  map φ :=
    { app _ f := (F.map f.op.toLoc).toFunctor.map φ
      naturality _ _ f g gf w :=
        F.mapComp'_inv_naturality f.op.toLoc g.op.toLoc gf.op.toLoc (by cat_disch) φ }
  map_id x := Hom.ext (by ext; simp; rfl)
  map_comp φ ψ := Hom.ext (by ext; simp; rfl)

/-- The action of an arrow `u : d ⟶ c` on the strictification: the object of `f : e ⟶ d` in the
restricted family is the object of the composite `f ≫ u`.

See more: standard textbooks -/
@[simps]
def restrict {d : C} (u : d ⟶ c) : Strictification F c ⥤ Strictification F d where
  obj X :=
    { obj _ f := X.obj (f ≫ u)
      iso _ _ f g gf w := X.iso (f ≫ u) g (gf ≫ u)
      iso_id _ f := X.iso_id (f ≫ u)
      iso_comp _ _ _ f g h gf hg hgf w₁ w₂ w₃ :=
        X.iso_comp (f ≫ u) g h (gf ≫ u) hg (hgf ≫ u) (by cat_disch) w₂ (by cat_disch) }
  map φ :=
    { app _ f := φ.app (f ≫ u)
      naturality _ _ f g gf w := φ.naturality (f ≫ u) g (gf ≫ u) (by cat_disch) }

end Published2.Strictification
