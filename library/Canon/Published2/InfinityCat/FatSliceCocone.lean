import Canon.InfinityCat.AltSlice

/-!
# The tautological cocone of a fat slice

The objects of the fat slice `C^{p/}` under a diagram `p : K ⟶ C` are the cocones on `p`.  All of
them together form one cocone, on the diagram `p` repeated over the slice.

## Main definitions

* `Published2.InfinityCat.altSliceCocone p`: the map `(K × C^{p/}) × Δ[1] ⟶ C`.
-/

universe u

open CategoryTheory SSet InfinityCat MonoidalCategory Simplicial

namespace Published2.InfinityCat

variable {K C : SSet.{u}}

/-- The **tautological cocone** `(K × C^{p/}) × Δ[1] ⟶ C` of the fat slice under a diagram
`p : K ⟶ C`: over an object of the slice, which is a cocone on `p`, it is this cocone.  It is the
restriction to the cylinder of the map `K ◇ C^{p/} ⟶ C` that corresponds to the identity of the
slice.  If `K` is a point and `p` an object `s` of `C`, the objects of the slice are the morphisms
out of `s`, and each goes to itself.

See more: lurie-htt p.259 -/
noncomputable def altSliceCocone (p : K ⟶ C) : (K ⊗ altSlice p) ⊗ Δ[1] ⟶ C where
  app n := ↾fun z ↦ z.1.2.1.1.app n ((z.1.1, stdSimplex.objEquiv.symm (𝟙 n.unop)), z.2)
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦
      Eq.trans ?_ (NatTrans.naturality_apply z.1.2.1.1 θ _)
    exact congrArg (z.1.2.1.1.app m) (Prod.ext (Prod.ext rfl (stdSimplex.objEquiv.injective
      ((Category.id_comp _).trans (Category.comp_id θ.unop).symm))) rfl)

end Published2.InfinityCat
