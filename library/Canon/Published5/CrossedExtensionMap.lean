/-
The maps of classifying spaces that classify a braided G-crossed extension.
-/
import Canon.AlgebraicTopology.BasedRealization
import Canon.Lemmas.AlgebraicTopology.KanRealization.Point
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CrossedToGraded
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ExtensionModel
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Swap
import Canon.Lemmas.TensorCat.Picard.Nerve.Classes
import Mathlib.Analysis.Convex.StdSimplex

/-!
# The classifying maps of a braided G-crossed extension

The homogeneous components of a braided `G`-crossed extension of a braided fusion category `C`, with
their tensor products and associators, form a map from the nerve of `G` to the nerve of the Picard
2-group of `C`. Based maps `BG → BPic(C)` homotopic to it classify the extension.

* `Published5.crossedExtensionMap X`: the map of nerves built from the components of `X`.
* `Published5.IsCrossedClassifyingClass X c`: the pointed homotopy class `c` of maps `BG → BPic(C)`
  classifies `X`.
-/

noncomputable section

namespace Published5

open AlgebraicTopology CategoryTheory MonoidalCategory Simplicial TensorCat

open FurtherTheory.PicardClosure

universe w t

section Components

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] (X : BraidedGCrossedExtension k G C.carrier)

/-- The component of degree `g`, a module category over `C` by `c ⊗ x`. -/
abbrev crossedComponent (g : G) : SemisimpleModuleCat k C :=
  X.gradedExtension.componentModule g

/-- The crossed braiding `c ⊗ y ≅ y ⊗ c` of an object `c` of `C`, which has degree `1`, with an
object of the extension. -/
abbrev crossedPass (c : C.carrier) (y : X.total.carrier) :
    (X.emb.obj c).obj ⊗ y ≅ y ⊗ (X.emb.obj c).obj :=
  X.total.crossed.trivialBraiding _ (X.emb.obj c).property y

/-- The tensor product of two components as a product through the reversed braiding, with the
factors exchanged. -/
abbrev exchangedProduct {f g h : G} (p : g * f = h) :
    FinBimodCat.Composite (crossedComponent X f).toBimod (crossedComponent X g).toBimod
      (crossedComponent X h).toBimod :=
  @SemisimpleModuleCat.swapComposite k _ C (reverseBraiding C.carrier) _ _ _
    (X.centralStructure.product p)

/-- The component of degree `g * f` as the product over `C` of the components of degrees `f` and
`g`, by `(x, y) ↦ y ⊗ x`. An object of `C` passes from `x` to `y`, and out of the product, by its
crossed braiding with `y`. -/
def crossedComposite {f g h : G} (p : g * f = h) :
    FinBimodCat.Composite (crossedComponent X f).toBimod (crossedComponent X g).toBimod
      (crossedComponent X h).toBimod where
  functor :=
    { functor :=
        { obj x :=
            { obj y :=
                ⟨y.obj ⊗ x.obj, (((exchangedProduct X p).functor.functor.obj x).obj y).property⟩
              map v := ObjectProperty.homMk (v.hom ▷ x.obj)
              map_id := ((exchangedProduct X p).functor.functor.obj x).map_id
              map_comp := ((exchangedProduct X p).functor.functor.obj x).map_comp }
          map u :=
            { app y := ObjectProperty.homMk (y.obj ◁ u.hom)
              naturality := ((exchangedProduct X p).functor.functor.map u).naturality }
          map_id := (exchangedProduct X p).functor.functor.map_id
          map_comp := (exchangedProduct X p).functor.functor.map_comp }
      isRightExactBilinear := (exchangedProduct X p).functor.isRightExactBilinear
      balancing x c y := ObjectProperty.isoMk _
        ((α_ y.obj (X.emb.obj c).obj x.obj).symm ≪≫
          whiskerRightIso (crossedPass X c y.obj).symm x.obj)
      balancing_naturality := (exchangedProduct X p).functor.balancing_naturality
      pentagon := (exchangedProduct X p).functor.pentagon
      triangle := (exchangedProduct X p).functor.triangle }
  isRelativeDeligneProduct := (exchangedProduct X p).isRelativeDeligneProduct
  leftLinear y :=
    { δₗ c x := ObjectProperty.homMk
        (((α_ y.obj (X.emb.obj c).obj x.obj).inv ≫ (crossedPass X c y.obj).inv ▷ x.obj) ≫
          (α_ (X.emb.obj c).obj y.obj x.obj).hom)
      μₗ c x := ObjectProperty.homMk
        ((α_ (X.emb.obj c).obj y.obj x.obj).inv ≫ (crossedPass X c y.obj).hom ▷ x.obj ≫
          (α_ y.obj (X.emb.obj c).obj x.obj).hom)
      δₗ_naturality_left := ((exchangedProduct X p).leftLinear y).δₗ_naturality_left
      δₗ_naturality_right := ((exchangedProduct X p).leftLinear y).δₗ_naturality_right
      δₗ_associativity := ((exchangedProduct X p).leftLinear y).δₗ_associativity
      δₗ_unitality_inv := ((exchangedProduct X p).leftLinear y).δₗ_unitality_inv
      μₗ_naturality_left := ((exchangedProduct X p).leftLinear y).μₗ_naturality_left
      μₗ_naturality_right := ((exchangedProduct X p).leftLinear y).μₗ_naturality_right
      μₗ_associativity := ((exchangedProduct X p).leftLinear y).μₗ_associativity
      μₗ_unitality := ((exchangedProduct X p).leftLinear y).μₗ_unitality
      μₗ_comp_δₗ := ((exchangedProduct X p).leftLinear y).μₗ_comp_δₗ
      δₗ_comp_μₗ := ((exchangedProduct X p).leftLinear y).δₗ_comp_μₗ }
  rightLinear x :=
    { δᵣ y c := ObjectProperty.homMk (α_ (X.emb.obj c).obj y.obj x.obj).hom
      μᵣ y c := ObjectProperty.homMk (α_ (X.emb.obj c).obj y.obj x.obj).inv
      δᵣ_naturality_left := ((exchangedProduct X p).rightLinear x).δᵣ_naturality_left
      δᵣ_naturality_right := ((exchangedProduct X p).rightLinear x).δᵣ_naturality_right
      δᵣ_associativity := ((exchangedProduct X p).rightLinear x).δᵣ_associativity
      δᵣ_unitality_inv := ((exchangedProduct X p).rightLinear x).δᵣ_unitality_inv
      μᵣ_naturality_left := ((exchangedProduct X p).rightLinear x).μᵣ_naturality_left
      μᵣ_naturality_right := ((exchangedProduct X p).rightLinear x).μᵣ_naturality_right
      μᵣ_associativity := ((exchangedProduct X p).rightLinear x).μᵣ_associativity
      μᵣ_unitality := ((exchangedProduct X p).rightLinear x).μᵣ_unitality
      μᵣ_comp_δᵣ := ((exchangedProduct X p).rightLinear x).μᵣ_comp_δᵣ
      δᵣ_comp_μᵣ := ((exchangedProduct X p).rightLinear x).δᵣ_comp_μᵣ }
  isBimoduleBalanced := (exchangedProduct X p).isBimoduleBalanced

/-- An object of `C` passes a tensor product by passing one factor after the other. -/
theorem crossedPass_tensor_inv (c : C.carrier) (x y : X.total.carrier) :
    (crossedPass X c (x ⊗ y)).inv = (α_ x y _).hom ≫ x ◁ (crossedPass X c y).inv ≫
      (α_ x _ y).inv ≫ (crossedPass X c x).inv ▷ y ≫ (α_ _ x y).hom :=
  X.centralStructure.tensor x y _ _

/-- The inverse associator `z ⊗ (y ⊗ x) ≅ (z ⊗ y) ⊗ x` of the extension on three components. -/
def crossedAssocIso {f g l a b m : G} (ha : g * f = a) (hb : l * g = b) (hl : l * a = m)
    (hr : b * f = m) :
    BimodClass.AssocIso (crossedComposite X ha) (crossedComposite X hl) (crossedComposite X hb)
      (crossedComposite X hr) where
  iso x y z := ObjectProperty.isoMk _ (α_ z.obj y.obj x.obj).symm
  iso_naturality {x x' y y' z z'} u v w := by
    apply ObjectProperty.hom_ext
    change z.obj ◁ (y.obj ◁ u.hom ≫ v.hom ▷ x'.obj) ≫ w.hom ▷ (y'.obj ⊗ x'.obj) ≫
        (α_ z'.obj y'.obj x'.obj).inv =
      (α_ z.obj y.obj x.obj).inv ≫ (z.obj ⊗ y.obj) ◁ u.hom ≫
        (z.obj ◁ v.hom ≫ w.hom ▷ y'.obj) ▷ x'.obj
    simp
  iso_balancing_left x c y z := by
    apply ObjectProperty.hom_ext
    change z.obj ◁ ((α_ y.obj (X.emb.obj c).obj x.obj).inv ≫ (crossedPass X c y.obj).inv ▷ x.obj) ≫
        (α_ z.obj ((X.emb.obj c).obj ⊗ y.obj) x.obj).inv ≫
          (((α_ z.obj (X.emb.obj c).obj y.obj).inv ≫ (crossedPass X c z.obj).inv ▷ y.obj) ≫
            (α_ (X.emb.obj c).obj z.obj y.obj).hom) ▷ x.obj =
      (α_ z.obj y.obj ((X.emb.obj c).obj ⊗ x.obj)).inv ≫
        (α_ (z.obj ⊗ y.obj) (X.emb.obj c).obj x.obj).inv ≫
          (crossedPass X c (z.obj ⊗ y.obj)).inv ▷ x.obj
    rw [crossedPass_tensor_inv]
    simp
  iso_balancing_right x y c z := by
    apply ObjectProperty.hom_ext
    change z.obj ◁ (α_ (X.emb.obj c).obj y.obj x.obj).hom ≫
        ((α_ z.obj (X.emb.obj c).obj (y.obj ⊗ x.obj)).inv ≫
          (crossedPass X c z.obj).inv ▷ (y.obj ⊗ x.obj)) ≫
            (α_ ((X.emb.obj c).obj ⊗ z.obj) y.obj x.obj).inv =
      (α_ z.obj ((X.emb.obj c).obj ⊗ y.obj) x.obj).inv ≫
        ((α_ z.obj (X.emb.obj c).obj y.obj).inv ≫ (crossedPass X c z.obj).inv ▷ y.obj) ▷ x.obj
    simp
  iso_left c x y z := by
    apply ObjectProperty.hom_ext
    change z.obj ◁ (((α_ y.obj (X.emb.obj c).obj x.obj).inv ≫
          (crossedPass X c y.obj).inv ▷ x.obj) ≫ (α_ (X.emb.obj c).obj y.obj x.obj).hom) ≫
        (((α_ z.obj (X.emb.obj c).obj (y.obj ⊗ x.obj)).inv ≫
          (crossedPass X c z.obj).inv ▷ (y.obj ⊗ x.obj)) ≫
            (α_ (X.emb.obj c).obj z.obj (y.obj ⊗ x.obj)).hom) ≫
          (X.emb.obj c).obj ◁ (α_ z.obj y.obj x.obj).inv =
      (α_ z.obj y.obj ((X.emb.obj c).obj ⊗ x.obj)).inv ≫
        ((α_ (z.obj ⊗ y.obj) (X.emb.obj c).obj x.obj).inv ≫
          (crossedPass X c (z.obj ⊗ y.obj)).inv ▷ x.obj) ≫
            (α_ (X.emb.obj c).obj (z.obj ⊗ y.obj) x.obj).hom
    rw [crossedPass_tensor_inv]
    simp
  iso_right x y z c := by
    apply ObjectProperty.hom_ext
    change (α_ (X.emb.obj c).obj z.obj (y.obj ⊗ x.obj)).hom ≫
        (X.emb.obj c).obj ◁ (α_ z.obj y.obj x.obj).inv =
      (α_ ((X.emb.obj c).obj ⊗ z.obj) y.obj x.obj).inv ≫
        (α_ (X.emb.obj c).obj z.obj y.obj).hom ▷ x.obj ≫
          (α_ (X.emb.obj c).obj (z.obj ⊗ y.obj) x.obj).hom
    simp

end Components

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] {G : Type (w + 2)} [Group G]
  (X : BraidedGCrossedExtension k G C.carrier)

/-- The **map of nerves built from the homogeneous components** of a braided `G`-crossed extension
`X` of `C`, from the nerve of `G` to the nerve of the Picard 2-group of `C`: an edge goes to the
component of its degree, an invertible module category, a triangle to the tensor product of two
components and a tetrahedron to the associator. It is the classifying map of the extension: the
braided `G`-crossed extensions of `C` up to equivalence are the pointed homotopy classes of maps
`BG → BPic(C)`, and `X` stands for that of the realisation of this map
(`TensorCat.exists_equiv_crossedExtensionMap`).

See more: standard notion (Etingof, Nikshych and Ostrik, Fusion categories and homotopy theory, Theorem 7.12)
Convention: in Mathlib's category with one object the loop `f` followed by `g` is `g * f`, so the product of components is `(x, y) ↦ y ⊗ x`, of degree `g * f`; in this order the objects of `C` pass from one factor to the other by the braiding of `C`, in the opposite order they would by its reverse. -/
def crossedExtensionMap : nerve (SingleObj G) ⟶ picardNerve C where
  app n := ↾fun σ : ComposableArrows (SingleObj G) n.unop.len =>
    { edge _ _ p := ⟨crossedComponent X (σ.map (homOfLE p)),
        isInvertible_reverse_iff_of_fusion.1 (X.centralStructure.isInvertible_componentModule _)⟩
      triangle p q := crossedComposite X (σ.map_comp (homOfLE p) (homOfLE q)).symm
      triangle_isComposite _ _ := fun _ _ _ => (Iso.inv_hom_id_assoc _ _).symm
      tetrahedron p q r := crossedAssocIso X (σ.map_comp (homOfLE p) (homOfLE q)).symm
        (σ.map_comp (homOfLE q) (homOfLE r)).symm
        (σ.map_comp (homOfLE (p.trans q)) (homOfLE r)).symm
        (σ.map_comp (homOfLE p) (homOfLE (q.trans r))).symm
      exists_unit _ := (picardTwoGroup k C).exists_unit_of_composite _
      pentagon _ _ _ _ x y z z' := ObjectProperty.hom_ext _
        (pentagon_inv (W := z'.obj) (X := z.obj) (Y := y.obj) (Z := x.obj)).symm }
  naturality _ _ _ := rfl

/-- The pointed homotopy class `c` of maps `BG → BPic(C)` **classifies** the braided `G`-crossed
extension `X`: the realisation of the map built from the homogeneous components of `X` is homotopic
to a based map `f` in the class `c`. The realised map sends the base point of `BG` to the vertex of
the trivial component `X_1`, which is `C` under the identification of the two, so during the
homotopy the base point moves along an edge of the nerve that carries the module category `C`. The
crossed extensions up to equivalence are these classes
(`TensorCat.exists_equiv_isCrossedClassifyingClass`).

See more: standard notion (Etingof, Nikshych and Ostrik, Fusion categories and homotopy theory, Theorem 7.12)
Convention: the module category on that edge is `C` up to equivalence, which fixes the edge up to homotopy with fixed ends. -/
def IsCrossedClassifyingClass
    (c : PointedHomotopyClasses (nerveClassifyingSpace G)
      (SSet.pointedRealization (picardPoint C))) : Prop :=
  let φ : (nerveClassifyingSpace G).right ⟶ (SSet.pointedRealization (picardPoint C)).right :=
    SSet.toTop.map (crossedExtensionMap X)
  ∃ (f : nerveClassifyingSpace G ⟶ SSet.pointedRealization (picardPoint C))
    (H : φ.hom.Homotopy f.right.hom) (e : (picardNerve C) _⦋1⦌),
    (Quotient.functor PointedTopCat.homotopic).map f = c ∧
      (e.edge 0 1 (Fin.zero_le 1)).1.IsEquivalent (SemisimpleModuleCat.self C) ∧
        ∀ t, H (t, (nerveClassifyingSpace G).pt) =
          SSet.simplexMap e (stdSimplexHomeomorphUnitInterval.symm t)

end Published5

end
