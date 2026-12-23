/-
The structure maps of the reduced mapping cone.
-/
import Canon.Published2.MappingCone.Basic

/-!
# The structure maps of the reduced mapping cone

For a map `f : X → Y` of based spaces with reduced mapping cone `C_f = Y ∪_f CX`, this file has the
inclusion of `Y` in `C_f`, the map from the cylinder on `X` to `C_f`, and the map out of `C_f` that
a map on `Y` and a null-homotopy on `X` glue to.

## Main definitions

* `Published2.MappingCone.inclusion f`: the inclusion `Y → C_f`.
* `Published2.MappingCone.cylinderMap f`: the map `X × [0, 1] → C_f`.
* `Published2.MappingCone.glue f g H`: the map `C_f → Z` given by `g : Y → Z` and a based
  null-homotopy `H` of `g ∘ f`.
-/

namespace Published2.MappingCone

open CategoryTheory unitInterval

universe u

variable {X Y Z : PointedTopCat.{u}}

/-- The **inclusion** `i : Y → C_f` of the target of a based map `f : X → Y` in its reduced mapping
cone.

See more: schwede-global-homotopy-theory p.263
Convention: any topological spaces; the interval has base point 1 in our cone and 0 in the source's, which does not change this map. -/
def inclusion (f : X ⟶ Y) : Y ⟶ reducedMappingCone f :=
  PointedTopCat.homotopyCofiber.incl f

/-- The map `X × [0, 1] → C_f`, `(x, t) ↦ [x, t]`, from the **cylinder** on `X` to the reduced
mapping cone of a based map `f : X → Y`.  It is the quotient map onto the cone `CX = X ∧ [0, 1]`,
followed by the map of `CX` to the pushout `C_f = Y ∪_f CX`.

See more: schwede-symmetric-spectra p.26
Convention: the interval has base point 1 here and 0 in the source, so that the ends of the cylinder are exchanged. -/
def cylinderMap (f : X ⟶ Y) : C(X.right × I, (reducedMappingCone f).right) :=
  ⟨fun p => Quot.mk _ (.inl p), continuous_quot_mk.comp continuous_inl⟩

/-- The map `H ∪ g : C_f → Z` that `g : Y → Z` and a based homotopy `H` from `g ∘ f` to the constant
map **glue** to: it is `g` on `Y`, and sends `[x, t]` to `H(t, x)`.

See more: schwede-symmetric-spectra p.322
Convention: any based maps, where the source has maps between spheres; our homotopy starts at `g ∘ f` and ends at the constant map, in the source it runs the other way. -/
def glue (f : X ⟶ Y) (g : Y ⟶ Z)
    (H : ContinuousMap.BasedHomotopy (f ≫ g).right.hom (.const _ Z.pt) X.pt Z.pt) :
    reducedMappingCone f ⟶ Z :=
  Under.homMk
    (TopCat.ofHom ⟨Quot.lift (Sum.elim (fun p => H (p.2, p.1)) g.right.hom) (by
        have hg : g.right.hom Y.pt = Z.pt := ConcreteCategory.congr_hom (Under.w g) PUnit.unit
        rintro _ _ (x | x | t)
        · exact H.apply_zero x
        · exact (H.apply_one x).trans hg.symm
        · exact (H.prop t rfl).trans hg.symm),
      continuous_quot_lift _
        ((H.continuous.comp continuous_swap).sumElim g.right.hom.continuous)⟩)
    (by
      ext ⟨⟩
      exact ConcreteCategory.congr_hom (Under.w g) PUnit.unit)

end Published2.MappingCone
