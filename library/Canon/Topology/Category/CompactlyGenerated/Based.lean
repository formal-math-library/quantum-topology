import Canon.Topology.Category.CompactlyGenerated.Pointed
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

universe u w v₁ u₁

open CategoryTheory Topology TopologicalSpace Limits MonoidalCategory

/-- The category `wU` of weak Hausdorff spaces: the full subcategory of `TopCat.{w}` on the spaces
in which the image of every compact Hausdorff space (in universe `u`) is closed. Morphisms are all
continuous maps. No k-space condition is imposed.
See more: May, A concise course in algebraic topology, §5.2, unnumbered, prose (p. 40).
Catalogue: ht-con-k-ification-functor-and-forgetful-embedding-between-weak-hau. -/
abbrev WeakHausdorffTop : Type (w + 1) :=
  ObjectProperty.FullSubcategory fun X : TopCat.{w} => WeakHausdorffSpace.{u} X

/-- The k-ification functor `k : wU ⥤ U`. A weak Hausdorff space `X` is sent to `kX`, its
underlying set with the compactly generated topology (`TopCat.toCompactlyGenerated`), which is
finer than that of `X`; `kX` is a k-space and is again weak Hausdorff (the image of a compact
Hausdorff space is closed in `X`, hence in the finer topology), so an object of `CGWHTop`. On
maps, `k` is the identity on underlying functions.
See more: May, A concise course in algebraic topology, §5.2, unnumbered, prose (p. 40).
Catalogue: ht-con-k-ification-functor-and-forgetful-embedding-between-weak-hau. -/
def WeakHausdorffTop.kification : WeakHausdorffTop.{u, w} ⥤ CGWHTop.{u, w} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ TopCat.toCompactlyGenerated.{u, w}) fun X =>
    ⟨fun K g => by
      have hle : compactlyGenerated.{u} X.obj ≤ X.obj.str := by
        simp only [compactlyGenerated, ← continuous_iff_coinduced_le, continuous_sigma_iff,
          Sigma.forall]
        exact fun _ f => f.2
      exact IsClosed.mono (X.property.isClosed_range K ⟨g, continuous_le_rng hle g.continuous⟩)
        hle⟩

/-- The forgetful functor `j : U ⥤ wU` from compactly generated (weak Hausdorff k-)spaces to weak
Hausdorff spaces, forgetting that the space is a k-space. It is fully faithful: `U` is a full
subcategory of `wU`.
See more: May, A concise course in algebraic topology, §5.2, unnumbered, prose (p. 40).
Catalogue: ht-con-k-ification-functor-and-forgetful-embedding-between-weak-hau. -/
def CGWHTop.toWeakHausdorffTop : CGWHTop.{u, w} ⥤ WeakHausdorffTop.{u, w} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ CompactlyGenerated.compactlyGeneratedToTop)
    fun X => X.property

namespace CategoryTheory.BasedObject

variable (V : Type u₁) [Category.{v₁} V]

/-- The category `V_* = ∗/V` of based objects of a category `V` with terminal object `∗`: objects
are maps `i : ∗ → X` (base maps), morphisms are maps `X → Y` commuting with the base maps. The
source takes `V` cartesian closed; only the terminal object is used.
Original citation: May, Ponto, More Concise Algebraic Topology, Example 16.3.2.
See more: Elmendorf–Mandell, Permutative categories, multicategories, and algebraic K-theory,
arXiv:0710.0082, Construction 4.19.
Catalogue: ht-con-category-of-based-objects. -/
abbrev _root_.CategoryTheory.BasedObject [HasTerminal V] : Type (max u₁ v₁) :=
  Under (⊤_ V)

/-- The based object `S⁰ = ∗₊ = ∗ ⨿ ∗`, the coproduct of two copies of the terminal object, with
base map the inclusion of the left summand. It is the unit of the smash product on `V_*`.
Original citation: May, Ponto, More Concise Algebraic Topology, Example 16.3.2.
See more: Elmendorf–Mandell, Permutative categories, multicategories, and algebraic K-theory,
arXiv:0710.0082, Construction 4.19, Lemma 4.20.
Catalogue: ht-def-s. -/
noncomputable def sphereZero [HasTerminal V] [HasBinaryCoproduct (⊤_ V) (⊤_ V)] :
    Under (⊤_ V) :=
  Under.mk (coprod.inl : ⊤_ V ⟶ (⊤_ V) ⨿ (⊤_ V))

variable {V}

section Smash

variable [HasTerminal V] [HasBinaryProducts V] [HasPushouts V]

/-- The canonical map `X ∨ Y → X × Y` from the wedge (the pushout of `X ← ∗ → Y`) of based objects
to their product: `(id, i)` on `X` and `(i, id)` on `Y`.
See more: Elmendorf–Mandell, Permutative categories, multicategories, and algebraic K-theory,
arXiv:0710.0082, Construction 4.19.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Elmendorf–Mandell, Permutative categories, multicategories, and algebraic K-theory,
arXiv:0710.0082, Construction 4.19.
Original citation: May, Ponto, More Concise Algebraic Topology, Example 16.3.2.
See more: Elmendorf–Mandell, Permutative categories, multicategories, and algebraic K-theory,
arXiv:0710.0082, Construction 4.19.
Catalogue: ht-con-smash-product-of-based-objects-in-a-cartesian-closed-categor. -/
noncomputable def wedgeToProd (X Y : Under (⊤_ V)) : pushout X.hom Y.hom ⟶ X.right ⨯ Y.right :=
  pushout.desc (prod.lift (𝟙 _) (terminal.from _ ≫ Y.hom))
    (prod.lift (terminal.from _ ≫ X.hom) (𝟙 _)) (by
      have hX : X.hom ≫ terminal.from X.right = 𝟙 _ := terminal.hom_ext _ _
      have hY : Y.hom ≫ terminal.from Y.right = 𝟙 _ := terminal.hom_ext _ _
      apply prod.hom_ext <;>
        simp only [Category.assoc, prod.lift_fst, prod.lift_snd, Category.comp_id,
          reassoc_of% hX, reassoc_of% hY])

/-- The smash product `X ∧ Y` of based objects: the pushout in `V` of `∗ ← X ∨ Y → X × Y` (the
quotient of `X × Y` collapsing the wedge), based at the image of `∗`.
See more: Elmendorf–Mandell, Permutative categories, multicategories, and algebraic K-theory,
arXiv:0710.0082, Construction 4.19, Lemma 4.20.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Elmendorf–Mandell, Permutative categories, multicategories, and algebraic K-theory,
arXiv:0710.0082, Construction 4.19.
Original citation: May, Ponto, More Concise Algebraic Topology, Example 16.3.2.
See more: Elmendorf–Mandell, Permutative categories, multicategories, and algebraic K-theory,
arXiv:0710.0082, Construction 4.19, Lemma 4.20.
Catalogue: ht-con-smash-product-of-based-objects-in-a-cartesian-closed-categor. -/
noncomputable def smash (X Y : Under (⊤_ V)) : Under (⊤_ V) :=
  Under.mk (pushout.inl (terminal.from (pushout X.hom Y.hom)) (wedgeToProd X Y))

end Smash

section FunctionObject

variable [HasTerminal V] [CartesianMonoidalCategory V] [MonoidalClosed V] [HasPullbacks V]

/-- The based function object `F(X, Y)`, defined as the
pullback in `V` of `V(X, Y) → V(∗, Y) ← V(∗, ∗)`, the first map restriction along the base map of
`X`, the second composition with the base map of `Y`. Its base map `∗ → F(X, Y)` is the constant
map at the base point of `Y` together with the identity `∗ ≅ V(∗, ∗)`.
Original citation: May, Ponto, More Concise Algebraic Topology, Example 16.3.2.
See more: Elmendorf–Mandell, Permutative categories, multicategories, and algebraic K-theory,
arXiv:0710.0082, Construction 4.19, Lemma 4.20.
Catalogue: ht-con-based-mapping-object. -/
noncomputable def basedMap (X Y : Under (⊤_ V)) : Under (⊤_ V) :=
  Under.mk (pullback.lift (f := (MonoidalClosed.pre X.hom).app Y.right)
    (g := (ihom (⊤_ V)).map Y.hom)
    (MonoidalClosed.curry (terminal.from _ ≫ Y.hom))
    (MonoidalClosed.curry (terminal.from ((⊤_ V) ⊗ (⊤_ V)))) (by
      rw [MonoidalClosed.curry_pre_app, ← MonoidalClosed.curry_natural_right, ← Category.assoc]
      congr 2
      exact terminal.hom_ext _ _))

end FunctionObject

end CategoryTheory.BasedObject
