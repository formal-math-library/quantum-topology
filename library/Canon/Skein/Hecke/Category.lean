/-
The Hecke category of Andersen and Ueno: special ribbon graphs modulo the sl_N skein relations,
with stacking, juxtaposition, braiding, twist and duality.
-/
import Canon.BraidRep.Basic
import Canon.Lemmas.RibbonDiagram.RowRibbon
import Canon.Skein.Hecke.Basic
import Canon.TensorCat.FreeLinear
import Canon.TensorCat.GeneratedIdeal
import Canon.TensorCat.QuotientBraided
import Canon.TensorCat.QuotientPivotal
import Mathlib.CategoryTheory.Monoidal.Widesubcategory

/-!
# The Hecke category

A special ribbon graph is a ribbon graph whose only coupons have `N` bands on one base, all
coming in or all going out. Special ribbon graphs between rows of signed points, up to isotopy,
form a ribbon category `Homfly.SpecialGraphCat N` under stacking and juxtaposition. Its linear
extension, divided by the tensor ideal of the local relations of the `sl_N` skein (crossing,
framing, circle and the two coupon relations), is the Hecke category `Homfly.HeckeCategory x N`.

* `Homfly.HeckeCategory x N`: the category, with `Homfly.HeckeCategory.braidedCategory`,
  `Homfly.HeckeCategory.rightRigidCategory` and `Homfly.HeckeCategory.twist`.
* `Homfly.HeckeCategory.closureTrace`, `Homfly.HeckeCategory.tracePairing`: the closure of an
  endomorphism and the pairing `⟨f, g⟩` of opposite morphisms by it.
-/

open CategoryTheory MonoidalCategory RibbonDiagramB HeckeAlgebra

universe w

noncomputable section

namespace Homfly

/-- The colours of the bands of a special ribbon graph: there is one colour, and one morphism to
label a coupon with, the label `1_N`, which has no content of its own. -/
def BandColour : Type := PUnit.{1}

/-- The one colour. -/
def bandColour : BandColour := PUnit.unit

instance : Category BandColour where
  Hom _ _ := PUnit.{1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance : MonoidalCategory BandColour where
  tensorObj _ _ := bandColour
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  tensorUnit := bandColour
  associator _ _ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  leftUnitor _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  rightUnitor _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

/-- The one colour is its own dual. -/
instance bandColourRightRigid : RightRigidCategory BandColour where
  rightDual _ :=
    { rightDual := bandColour
      exact :=
        { coevaluation' := PUnit.unit
          evaluation' := PUnit.unit
          coevaluation_evaluation' := rfl
          evaluation_coevaluation' := rfl } }

/-- The signs of a bracketed row, read from left to right: `true` is `+`. -/
def rowSigns : FreeMonoidalCategory (BandColour × Bool) → List Bool
  | .of a => [a.2]
  | .unit => []
  | .tensor X Y => rowSigns X ++ rowSigns Y

/-- A diagram is special for `N` when each of its coupons either has `N` bands coming in from
below and none above, or `N` bands going out above and none below. Turned in the plane by cups
and caps, these give the coupons with their bands on the other side. -/
def IsSpecialDiagram (N : ℕ) : {X Y : FreeMonoidalCategory (BandColour × Bool)} →
    RibbonDiagramB BandColour X Y → Prop
  | _, _, RibbonDiagramB.comp f g => IsSpecialDiagram N f ∧ IsSpecialDiagram N g
  | _, _, RibbonDiagramB.tensor f g => IsSpecialDiagram N f ∧ IsSpecialDiagram N g
  | _, _, RibbonDiagramB.coupon X Y _ =>
      (rowSigns X = List.replicate N true ∧ rowSigns Y = []) ∨
        (rowSigns X = [] ∧ rowSigns Y = List.replicate N true)
  | _, _, _ => True

/-- The special ribbon graphs among the ribbon graphs up to isotopy: the classes of the diagrams
each of whose coupons has its `N` bands on one base, all coming in or all going out.

See more: andersen-ueno-rt-from-cft p.9
Convention: a coupon has its `N` incoming bands below or its `N` outgoing bands above; the label `1_N` being immaterial, the other positions are these turned in the plane by cups and caps. -/
def specialGraphs (N : ℕ) : MorphismProperty (Row BandColour) := fun X Y f =>
  ∃ T : RibbonDiagramB BandColour X Y, IsSpecialDiagram N T ∧ Row.mk T = f

variable {N : ℕ}

/-- Parallel bands are a special ribbon graph. -/
theorem specialGraphs_id (X : Row BandColour) : specialGraphs N (𝟙 X) :=
  ⟨RibbonDiagramB.id X, trivial, rfl⟩

/-- A stack of two special ribbon graphs is special. -/
theorem specialGraphs_comp {X Y Z : Row BandColour} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : specialGraphs N f) (hg : specialGraphs N g) : specialGraphs N (f ≫ g) := by
  obtain ⟨T, hT, rfl⟩ := hf
  obtain ⟨T', hT', rfl⟩ := hg
  exact ⟨T.comp T', ⟨hT, hT'⟩, rfl⟩

/-- Two special ribbon graphs side by side are special. -/
theorem specialGraphs_tensorHom {X₁ Y₁ X₂ Y₂ : Row BandColour} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
    (hf : specialGraphs N f) (hg : specialGraphs N g) : specialGraphs N (f ⊗ₘ g) := by
  obtain ⟨T, hT, rfl⟩ := hf
  obtain ⟨T', hT', rfl⟩ := hg
  exact ⟨T.tensor T', ⟨hT, hT'⟩, rfl⟩

/-- A rebracketing of a row is special. -/
theorem specialGraphs_ofStruct {X Y : FreeMonoidalCategory (BandColour × Bool)} (s : X ⟶ Y) :
    specialGraphs N (Row.ofStruct s) :=
  ⟨RibbonDiagramB.struct s, trivial, rfl⟩

instance specialGraphs_isMultiplicative : (specialGraphs N).IsMultiplicative where
  id_mem := specialGraphs_id
  comp_mem _ _ := specialGraphs_comp

instance specialGraphs_isMonoidalStable : (specialGraphs N).IsMonoidalStable where
  whiskerLeft X _ _ _ hg := specialGraphs_tensorHom (specialGraphs_id X) hg
  whiskerRight _ hf Y := specialGraphs_tensorHom hf (specialGraphs_id Y)
  associator_hom_mem _ _ _ := specialGraphs_ofStruct _
  associator_inv_mem _ _ _ := specialGraphs_ofStruct _
  leftUnitor_hom_mem _ := specialGraphs_ofStruct _
  leftUnitor_inv_mem _ := specialGraphs_ofStruct _
  rightUnitor_hom_mem _ := specialGraphs_ofStruct _
  rightUnitor_inv_mem _ := specialGraphs_ofStruct _

instance specialGraphs_isStableUnderBraiding : (specialGraphs N).IsStableUnderBraiding where
  braiding_hom_mem X Y := ⟨RibbonDiagramB.crossing X Y, trivial, rfl⟩
  braiding_inv_mem X Y := ⟨RibbonDiagramB.crossingInv X Y, trivial, rfl⟩

/-- The nested cups over a row have no coupon. -/
theorem isSpecialDiagram_nestedCup :
    ∀ X : FreeMonoidalCategory (BandColour × Bool), IsSpecialDiagram N (nestedCup X)
  | .of (_, true) => trivial
  | .of (_, false) => ⟨⟨trivial, trivial⟩, trivial, trivial⟩
  | .unit => trivial
  | .tensor X Y => ⟨isSpecialDiagram_nestedCup X,
      ⟨⟨trivial, ⟨trivial, isSpecialDiagram_nestedCup Y⟩, trivial⟩, trivial⟩, trivial⟩

/-- The nested caps over a row have no coupon. -/
theorem isSpecialDiagram_nestedCap :
    ∀ X : FreeMonoidalCategory (BandColour × Bool), IsSpecialDiagram N (nestedCap X)
  | .of (_, true) => trivial
  | .of (_, false) => ⟨⟨trivial, trivial⟩, trivial, trivial⟩
  | .unit => trivial
  | .tensor X Y => ⟨⟨trivial, trivial, trivial,
      ⟨isSpecialDiagram_nestedCap X, trivial⟩, trivial⟩, isSpecialDiagram_nestedCap Y⟩

variable (N) in
/-- The category of special ribbon graphs: rows of signed points and isotopy classes of special
ribbon graphs, composed by stacking, with juxtaposition and crossings. -/
abbrev SpecialGraphCat : Type := WideSubcategory (specialGraphs N)

/-- The dual of a row is the reversed row of opposite signs, with nested cups and caps. -/
instance specialGraphCatRightRigid : RightRigidCategory (SpecialGraphCat N) where
  rightDual X :=
    { rightDual := ⟨Row.dual X.obj⟩
      exact :=
        { coevaluation' :=
            ⟨Row.mk (nestedCup X.obj), _, isSpecialDiagram_nestedCup X.obj, rfl⟩
          evaluation' :=
            ⟨Row.mk (nestedCap X.obj), _, isSpecialDiagram_nestedCap X.obj, rfl⟩
          coevaluation_evaluation' :=
            WideSubcategory.hom_ext _ (Row.dualRowPairing X.obj).coevaluation_evaluation'
          evaluation_coevaluation' :=
            WideSubcategory.hom_ext _ (Row.dualRowPairing X.obj).evaluation_coevaluation' } }

variable (N) in
/-- The full twists of the rows, on special ribbon graphs. -/
def specialTwist : 𝟭 (SpecialGraphCat N) ≅ 𝟭 (SpecialGraphCat N) :=
  NatIso.ofComponents
    (fun X => WideSubcategory.isoMk (Row.twist.app X.obj)
      ⟨RibbonDiagramB.twist X.obj, trivial, rfl⟩ ⟨RibbonDiagramB.twistInv X.obj, trivial, rfl⟩)
    (fun f => WideSubcategory.hom_ext _ (Row.twist.hom.naturality f.hom))

variable (N) in
/-- The object with one point, of sign `+`. -/
abbrev positivePoint : SpecialGraphCat N := ⟨FreeMonoidalCategory.of (bandColour, true)⟩

/-- The row of `m` positive points has the signs `+, …, +`. -/
theorem rowSigns_tensorPow (m : ℕ) :
    rowSigns (BraidRep.tensorPow (positivePoint N) m).obj = List.replicate m true := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (true :: ·) ih

variable (N) in
/-- The two coupons in a line: `N` upward bands enter a coupon, and `N` leave another one above
it. -/
def couponCut : BraidRep.tensorPow (positivePoint N) N ⟶ BraidRep.tensorPow (positivePoint N) N :=
  (⟨Row.mk (RibbonDiagramB.coupon _ FreeMonoidalCategory.unit PUnit.unit),
      RibbonDiagramB.coupon (BraidRep.tensorPow (positivePoint N) N).obj FreeMonoidalCategory.unit
        PUnit.unit, Or.inl ⟨rowSigns_tensorPow N, rfl⟩, rfl⟩ :
    BraidRep.tensorPow (positivePoint N) N ⟶ 𝟙_ (SpecialGraphCat N)) ≫
  (⟨Row.mk (RibbonDiagramB.coupon FreeMonoidalCategory.unit _ PUnit.unit),
      RibbonDiagramB.coupon FreeMonoidalCategory.unit (BraidRep.tensorPow (positivePoint N) N).obj
        PUnit.unit, Or.inr ⟨rfl, rowSigns_tensorPow N⟩, rfl⟩ :
    𝟙_ (SpecialGraphCat N) ⟶ BraidRep.tensorPow (positivePoint N) N)

/-- The positive braid of a word in the Artin generators, on upward bands. -/
def positiveBraid (w : List (Fin (N - 1))) :
    BraidRep.tensorPow (positivePoint N) N ⟶ BraidRep.tensorPow (positivePoint N) N :=
  (BraidRep.rep (positivePoint N) N (w.map Braid.BraidGroup.σ).prod).hom

variable (k : Type w) [Field k]

/-- A row as an object of the linear category on special ribbon graphs. -/
abbrev graphObj (X : SpecialGraphCat N) : FreeLinear k (SpecialGraphCat N) := ⟨X⟩

variable {k}

/-- A positive point beside itself, as an object of the linear category. -/
abbrev twoPoints (N : ℕ) : SpecialGraphCat N := positivePoint N ⊗ positivePoint N

/-- The `N`-th Jones–Wenzl combination `g_N` of positive permutation braids on upward bands. -/
def symmetriser (x : kˣ) (N : ℕ) :
    graphObj k (BraidRep.tensorPow (positivePoint N) N) ⟶
      graphObj k (BraidRep.tensorPow (positivePoint N) N) :=
  ∑ π, jonesWenzlCoeff x N N π • FreeLinear.single (positiveBraid (reducedWord π))

/-- The local relations of the `sl_N` skein with `x = q^{1/2N}`: the crossing relation
`x L₊ − x⁻¹ L₋ = (x^N − x^{−N}) L₀`, the two framing relations, the circle relation and the two
coupon relations, the second being the first turned by a half turn, so with all bands reversed. -/
def heckeRelators (x : kˣ) (N : ℕ) : Set (Σ X Y : FreeLinear k (SpecialGraphCat N), (X ⟶ Y)) :=
  {⟨graphObj k (twoPoints N), graphObj k (twoPoints N),
      (x : k) • FreeLinear.single (β_ (positivePoint N) (positivePoint N)).hom -
        (↑x⁻¹ : k) • FreeLinear.single (β_ (positivePoint N) (positivePoint N)).inv -
        ((x : k) ^ N - ((x : k) ^ N)⁻¹) • 𝟙 _⟩,
    ⟨graphObj k (positivePoint N), graphObj k (positivePoint N),
      FreeLinear.single ((specialTwist N).hom.app (positivePoint N)) -
        ((x ^ ((N : ℤ) ^ 2 - 1) : kˣ) : k) • 𝟙 _⟩,
    ⟨graphObj k (positivePoint N), graphObj k (positivePoint N),
      FreeLinear.single ((specialTwist N).inv.app (positivePoint N)) -
        ((x ^ (1 - (N : ℤ) ^ 2) : kˣ) : k) • 𝟙 _⟩,
    ⟨graphObj k (𝟙_ (SpecialGraphCat N)), graphObj k (𝟙_ (SpecialGraphCat N)),
      FreeLinear.single (TensorCat.ribbonDim (specialTwist N) (positivePoint N)) -
        quantumInt x N N • 𝟙 _⟩,
    ⟨graphObj k (BraidRep.tensorPow (positivePoint N) N),
      graphObj k (BraidRep.tensorPow (positivePoint N) N),
      FreeLinear.single (couponCut N) - symmetriser x N⟩,
    ⟨_, _, rightAdjointMate (FreeLinear.single (couponCut N) - symmetriser x N :
      graphObj k (BraidRep.tensorPow (positivePoint N) N) ⟶
        graphObj k (BraidRep.tensorPow (positivePoint N) N))⟩}

/-- The tensor ideal of the local relations: the relations may be applied with any special
ribbon graphs below, above and on either side.

See more: andersen-ueno-rt-from-cft p.9
Convention: `g_N` is the combination `jonesWenzlCoeff` of positive permutation braids, zero where the quantum factorial vanishes, which it does not at the source's parameters. -/
def heckeIdeal (x : kˣ) (N : ℕ) : TensorIdeal k (FreeLinear k (SpecialGraphCat N)) :=
  TensorIdeal.generate fun X Y => {f | ⟨X, Y, f⟩ ∈ heckeRelators x N}

/-- The **Hecke category** `H` of Andersen and Ueno. An object is a row of signed points, that is
a framed set of points of the disc in standard position. A morphism is a linear combination of
special ribbon graphs up to isotopy, modulo the skein, framing, circle and coupon relations
applied locally. The composite `f ≫ g` stacks `g` on `f`, the identity is the class of the
parallel bands, and the tensor product puts rows and graphs side by side.

See more: andersen-ueno-rt-from-cft p.10
See more: andersen-ueno-rt-from-cft p.10
Convention: rows in standard position replace framed sets of points, every one of which is isotopic to a row; isotopy is by the moves `RibbonDiagramB.IsotopicB`; `x`, for `q^{1/2N}`, is any unit of a field and `N` any natural, the source's being `andersenUenoParameter N K`, `N ≥ 2`; `+` is upward. -/
def HeckeCategory (x : kˣ) (N : ℕ) : LinearMonoidalCat.{w, w, 0} k :=
  (heckeIdeal x N).Quotient

namespace HeckeCategory

variable (x : kˣ) (N : ℕ)

/-- The braiding of the Hecke category: the class of the crossing in which the bands of the
first row cross those of the second positively.

See more: andersen-ueno-rt-from-cft p.10 -/
instance braidedCategory : BraidedCategory (HeckeCategory x N) :=
  inferInstanceAs (BraidedCategory (heckeIdeal x N).Quotient)

/-- The duality of the Hecke category: the dual of a row is the reversed row with opposite
signs, with the classes of the nested cups and caps.

See more: andersen-ueno-rt-from-cft p.10 -/
instance rightRigidCategory : RightRigidCategory (HeckeCategory x N) :=
  (heckeIdeal x N).quotientRightRigid

/-- A row of signed points as an object of the Hecke category. -/
def obj (X : SpecialGraphCat N) : HeckeCategory x N :=
  (heckeIdeal x N).quotientFunctor.obj (graphObj k X)

/-- The class of a special ribbon graph in the Hecke category. -/
def mk {X Y : SpecialGraphCat N} (f : X ⟶ Y) : obj x N X ⟶ obj x N Y :=
  (heckeIdeal x N).quotientFunctor.map (FreeLinear.single f)

/-- The twist of the Hecke category: on a row, the class of the full positive turn of all its
bands.

See more: andersen-ueno-rt-from-cft p.10 -/
def twist : 𝟭 (HeckeCategory x N) ≅ 𝟭 (HeckeCategory x N) :=
  TensorIdeal.Quotient.natIsoId (heckeIdeal x N) (FreeLinear.twist (specialTwist N))

variable {x N}

/-- The trace `H_α → H(S³)`: an endomorphism is closed up by bands that join its top to its
bottom round one side, giving an element of the skein module of closed graphs `End 𝟙`.

See more: andersen-ueno-rt-from-cft p.10
Convention: the value is left in `End 𝟙`, the skein of closed graphs in the ball, that is `H(S³)`; the source follows this by the isomorphism with the scalars given by the framed Homfly polynomial, whose existence is its Theorem 3.1. -/
def closureTrace {X : HeckeCategory x N} :
    (X ⟶ X) →ₗ[k] (𝟙_ (HeckeCategory x N) ⟶ 𝟙_ (HeckeCategory x N)) where
  toFun f := TensorCat.ribbonTrace (twist x N) f
  map_add' f g := by
    simp [TensorCat.ribbonTrace, quantumTraceB, MonoidalPreadditive.add_whiskerRight]
  map_smul' r f := by
    simp [TensorCat.ribbonTrace, quantumTraceB]

/-- The pairing `H(α, β) × H(β, α) → H(S³)`, `⟨f, g⟩ = tr_α (f g)`.

See more: andersen-ueno-rt-from-cft p.10
Convention: `f g` is `f ≫ g`, with `g` stacked on `f`; the values lie in `End 𝟙`, as for `Homfly.HeckeCategory.closureTrace`. -/
def tracePairing (X Y : HeckeCategory x N) :
    (X ⟶ Y) →ₗ[k] (Y ⟶ X) →ₗ[k] (𝟙_ (HeckeCategory x N) ⟶ 𝟙_ (HeckeCategory x N)) :=
  (CategoryTheory.Linear.comp (S := k) X Y X).compr₂ closureTrace

end HeckeCategory

end Homfly

end
