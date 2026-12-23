import Canon.Algebra.Homology.DerivedCategory.Basic
import Canon.RepresentationTheory.GeometricLanglands.WeakAction

universe t w v u u' v'

noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry.AffineGroupScheme.WeakAction

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {F : CommAlgCat.{u} k ⥤ Cat.{v, w}} (a : WeakAction k A F)
  [Preadditive (F.obj (pt k))] [Abelian a.WeaklyEquivariant]

/-- The DG category `C(C^{w,H})` of complexes of weakly `H`-equivariant objects: the
`ℤ`-graded cochain complexes in the abelian category `C^{w,H}` (with Mathlib's Hom complexes
`CochainComplex.HomComplex` as its DG enrichment).
See more: frenkel-gaitsgory-local-geometric-langlands, §20.3, unnumbered.
Catalogue: rt-def-dg-derived-category-weakly-equivariant-objects. -/
abbrev ComplexWeaklyEquivariant [a.forget.Additive] : Type _ :=
  CochainComplex a.WeaklyEquivariant ℤ

variable [HasDerivedCategory.{t} a.WeaklyEquivariant]

/-- The derived category `D(C^{w,H})` of weakly `H`-equivariant objects: the localisation of
`C(C^{w,H})` at the quasi-isomorphisms (Mathlib's `DerivedCategory` of `C^{w,H}`).
See more: frenkel-gaitsgory-local-geometric-langlands, §20.3, unnumbered.
Catalogue: rt-def-dg-derived-category-weakly-equivariant-objects. -/
abbrev DerivedWeaklyEquivariant [a.forget.Additive] : Type _ :=
  DerivedCategory a.WeaklyEquivariant

/-- The localisation functor `C(C^{w,H}) ⥤ D(C^{w,H})`.
See more: frenkel-gaitsgory-local-geometric-langlands, §20.3, unnumbered.
Catalogue: rt-def-dg-derived-category-weakly-equivariant-objects. -/
abbrev derivedQ [a.forget.Additive] : a.ComplexWeaklyEquivariant ⥤ a.DerivedWeaklyEquivariant :=
  DerivedCategory.Q

end AlgebraicGeometry.AffineGroupScheme.WeakAction

namespace CategoryTheory.Functor

variable {R : Type u'} {E : Type v'} [Category.{t} R] [Category.{t} E] (act : R ⥤ E ⥤ E)

/-- For an action `act : R ⥤ E ⥤ E`, `V ∗ X := (act.obj V).obj X`, the contravariant functor
`V ↦ Hom_E(V ∗ X₁, X₂)` on `R` (cohomological when `act` is triangulated in `V`). At
`R = D(pt/H)` acting on `E = D(C)^H` (FG §20.9), its representing object is `RHom_{D(C)}(X₁•, X₂•)`.
See more: frenkel-gaitsgory-local-geometric-langlands, §20.9, unnumbered.
Catalogue: rt-def-derived-internal-hom-rhom-d-d-h. -/
def actionIHomFunctor (X₁ X₂ : E) : Rᵒᵖ ⥤ Type t :=
  (act.flip.obj X₁).op ⋙ yoneda.obj X₂

/-- The internal `RHom(X₁, X₂) ∈ R` for an action `act : R ⥤ E ⥤ E`: the (chosen) representing
object of `V ↦ Hom_E(V ∗ X₁, X₂)`, when that functor is representable. At `R = D(pt/H)`,
`E = D(C)^H` this is `RHom_{D(C)}(X₁•, X₂•)` of FG §20.9.
See more: frenkel-gaitsgory-local-geometric-langlands, §20.9, unnumbered.
Catalogue: rt-def-derived-internal-hom-rhom-d-d-h. -/
def actionIHom (X₁ X₂ : E) [(act.actionIHomFunctor X₁ X₂).IsRepresentable] : R :=
  (act.actionIHomFunctor X₁ X₂).reprX

/-- The universal property of `actionIHom`: `Hom_R(V, RHom(X₁, X₂)) ≃ Hom_E(V ∗ X₁, X₂)`,
naturally in `V`.
See more: frenkel-gaitsgory-local-geometric-langlands, §20.9, unnumbered.
Catalogue: rt-def-derived-internal-hom-rhom-d-d-h. -/
def actionIHomRepr (X₁ X₂ : E) [(act.actionIHomFunctor X₁ X₂).IsRepresentable] :
    (act.actionIHomFunctor X₁ X₂).RepresentableBy (act.actionIHom X₁ X₂) :=
  (act.actionIHomFunctor X₁ X₂).representableBy

end CategoryTheory.Functor

namespace AlgebraicGeometry.AffineGroupScheme.WeakAction

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {F : CommAlgCat.{u} k ⥤ Cat.{v, w}} (a : WeakAction k A F)
  [Preadditive (F.obj (pt k))] [Abelian a.WeaklyEquivariant] [a.forget.Additive]
  [HasDerivedCategory.{t} a.WeaklyEquivariant]
  {V : Type u'} [Category.{v'} V] [Abelian V] [HasDerivedCategory.{t} V]

/-- The derived Hom `RHom_{D(C)}(X₁•, X₂•) ∈ D(Rep H)` of `X₁•, X₂• ∈ D(C^{w,H})`: the object
representing the contravariant functor `V• ↦ Hom_{D(C^{w,H})}(V• ∗ X₁•, X₂•)` on `D(Rep H)`.
Here `V` is `Rep(H)` and `act` the action `(V•, X•) ↦ V• ∗ X•` of `D(Rep H)` on `D(C^{w,H})`.
See more: frenkel-gaitsgory-local-geometric-langlands, §20.3, unnumbered.
Catalogue: rt-def-derived-hom-functor-rhom-d-d. -/
def rHom (act : DerivedCategory V ⥤ a.DerivedWeaklyEquivariant ⥤ a.DerivedWeaklyEquivariant)
    (X₁ X₂ : a.DerivedWeaklyEquivariant)
    [(act.actionIHomFunctor X₁ X₂).IsRepresentable] : DerivedCategory V :=
  act.actionIHom X₁ X₂

end AlgebraicGeometry.AffineGroupScheme.WeakAction

namespace DerivedCategory

variable {C : Type u'} [Category.{v'} C] [Abelian C] [HasDerivedCategory.{t} C]

/-- The `I'`-equivariant bounded derived category `D^b(C)^{I'}` of an abelian category `C`
(`C = C_tame`) for a pro-unipotent group `I'` (the pro-unipotent radical of the Iwahori
subgroup), as a property of objects of `D(C)`: `K` has bounded cohomology and every cohomology
object `Hⁿ(K)` lies in the class `equivariant` of `I'`-equivariant objects of `C`.
See more: frenkel-langlands-loop-groups, p. 354, unnumbered.
Catalogue: rt-con-i-equivariant-derived-category-ctame. -/
def boundedEquivariant (equivariant : ObjectProperty C) : ObjectProperty (DerivedCategory C) :=
  fun K => TStructure.t.bounded K ∧ ∀ n : ℤ, equivariant ((homologyFunctor C n).obj K)

/-- The category `D^b(C)^{I'}`: the full subcategory of `D(C)` on `boundedEquivariant`.
See more: frenkel-langlands-loop-groups, p. 354, unnumbered.
Catalogue: rt-con-i-equivariant-derived-category-ctame. -/
abbrev BoundedEquivariant (equivariant : ObjectProperty C) : Type _ :=
  (boundedEquivariant equivariant).FullSubcategory

end DerivedCategory
