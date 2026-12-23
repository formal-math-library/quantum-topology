import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Topology.Sheaves.Presheaf

universe u v w

open CategoryTheory Limits TopologicalSpace Opposite

namespace TopCat

variable (C : Type u) [Category.{v} C] {X : TopCat.{w}}

/-- A presheaf on a family `B` of open sets of `X` with values in `C`: a contravariant functor on
`B` ordered by inclusion, that is, objects `F(U)` for `U ∈ B` and restriction morphisms
`F(V) ⟶ F(U)` for `U ⊆ V` in `B`, satisfying `ρ_U^U = id` and `ρ_U^W = ρ_U^V ∘ ρ_V^W`. In the
source `B` is a basis of the topology; the notion does not use it.

See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered (p. 60).
Catalogue: rt-def-presheaf-basis-topology. -/
abbrev BasisPresheaf (B : Set (Opens X)) : Type _ :=
  (ObjectProperty.FullSubcategory (· ∈ B))ᵒᵖ ⥤ C

namespace BasisPresheaf

variable {C} {B : Set (Opens X)}

/-- The extension `F'` of a presheaf `F` on a family `B` of open sets to a presheaf on all of
`X`: `F'(U)` is the limit of the `F(V)` over `V ∈ B` with `V ⊆ U`, the restriction maps being
induced by the universal property. It is the pointwise right Kan extension of `F` along the
inclusion of `B` into the open sets; for `U ∈ B` it is canonically `F(U)`. The hypothesis
`HasLimitsOfSize.{w, w} C` stands in for the source's assumption that these limits exist in
the target category.

See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered (p. 60).
Catalogue: rt-def-presheaf-basis-topology. -/
noncomputable def extend [HasLimitsOfSize.{w, w} C]
    (F : (ObjectProperty.FullSubcategory (· ∈ B))ᵒᵖ ⥤ C) :
    X.Presheaf C :=
  Functor.pointwiseRightKanExtension (ObjectProperty.ι (· ∈ B)).op F

/-- Condition (F) for a presheaf `F` on a family `B` of open sets: for every `U ∈ B`, every
family `(Vᵢ)_{i ∈ ι}` of members of `B` with `⋃ᵢ Vᵢ = U` (the empty family included) and every
object `T`, each family `fᵢ : T ⟶ F(Vᵢ)` whose restrictions agree on every `W ∈ B` with
`W ⊆ Vᵢ ∩ Vⱼ` is the family of restrictions of exactly one `f : T ⟶ F(U)`.

See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered, condition (F)
(p. 60).
Catalogue: rt-def-sheaf-condition-relative-basis. -/
def IsSheaf (F : (ObjectProperty.FullSubcategory (· ∈ B))ᵒᵖ ⥤ C) :
    Prop :=
  ∀ (U : ObjectProperty.FullSubcategory (· ∈ B)) ⦃ι : Type w⦄
    (V : ι → ObjectProperty.FullSubcategory (· ∈ B))
    (hV : ⨆ i, (V i).obj = U.obj) (T : C) (f : ∀ i, T ⟶ F.obj (op (V i))),
    (∀ (i j : ι) (W : ObjectProperty.FullSubcategory (· ∈ B))
        (hi : W.obj ≤ (V i).obj) (hj : W.obj ≤ (V j).obj),
        f i ≫ F.map (ObjectProperty.homMk (homOfLE hi)).op =
          f j ≫ F.map (ObjectProperty.homMk (homOfLE hj)).op) →
    ∃! g : T ⟶ F.obj (op U), ∀ i : ι,
      g ≫ F.map (ObjectProperty.homMk
        (homOfLE ((le_iSup (fun k => (V k).obj) i).trans hV.le))).op = f i

end BasisPresheaf

end TopCat
