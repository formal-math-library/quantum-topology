import Canon.Lemmas.CategoryTheory.Monoidal.OfTensor
import Canon.Lemmas.Checks.TensorCat.ProductConstraints
import Canon.Lemmas.Checks.TensorCat.TensorSquares
import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.ContractibleBase
import Canon.Lemmas.HigherCat.DeloopGammaHoCat
import Canon.Lemmas.HigherCat.DeloopGammaMonoidal
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.Lemmas.HigherCat.HoCatMonoid
import Canon.Lemmas.HigherCat.IntervalVertices
import Canon.Lemmas.HigherCat.LoopToRelNatural
import Canon.Lemmas.HigherCat.NerveNotDiscrete
import Canon.Lemmas.HigherCat.OrderedMonoidNerve
import Canon.Lemmas.HigherCat.ParityNat
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.PiComponents
import Canon.Lemmas.TensorCat.BraidedFamily
import Canon.Lemmas.TensorCat.CommModules.Product
import Canon.Lemmas.TensorCat.DeligneFlip
import Canon.Lemmas.TensorCat.Dual.Assembly
import Canon.Lemmas.TensorCat.Dual.ImperfectProduct
import Canon.Lemmas.TensorCat.Dual.ProductRigid
import Canon.Lemmas.TensorCat.FiberDual
import Canon.Lemmas.TensorCat.InducedDiagramUniverse
import Canon.Lemmas.TensorCat.ProductDiagram
import Canon.Lemmas.TensorCat.ProductZero
import Canon.Lemmas.HigherCat.Contractible
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.HigherCat.Gamma.Sanity
import Canon.HigherCat.Gamma.Witnesses.IsoNerveHoCat
import Canon.HigherCat.Gamma.Witnesses.VectGamma
import Canon.HigherCat.HoMonoidal
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.HigherCat.SegalSpace.Sanity
import Canon.HigherCat.SymmMonoidalStructure
import Canon.Models.CobordismLow.DimensionOne.Vect
import Canon.TensorCat.TC.Presentation
import Canon.TensorCat.TC.Presentation.Witnesses.SymmetricCocycle
import Canon.TensorCat.TC.Subcategory.Sanity
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.SingleObj
import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.TensorCat.TwistedGroupCategory
import Canon.Lemmas.TensorCat.ConstantTensorFamily
import Canon.Lemmas.TensorCat.ZeroLabels
import Canon.Lemmas.Links5.ReverseCenter
import Canon.Lemmas.TensorCat.Dual.ProductSwap
import Canon.Lemmas.TensorCat.TC.Comparison
import Canon.Lemmas.TensorCat.TC.Witnesses.Recognition
import Canon.Lemmas.TensorCat.TC.Coherence
import Canon.Lemmas.TensorCat.TC.Witnesses.Unique

/-!
# Tests for presentations of the 3-category of finite tensor categories

No presentation is constructed here: that one exists is the theorem of
Johnson-Freyd and Scheimbauer. The tests are consequences of the definitions.

* In a presentation (`TensorCat.TCPresentation`) every 3-morphism between labelled 2-morphisms
  comes from exactly one bimodule transformation, a transformation whose 3-morphism is
  equivalent to an identity 3-morphism is an identity transformation; every object and every
  2-morphism between labelled 1-morphisms is joined by an invertible arrow to a labelled one,
  every space of 3-morphisms between labelled 2-morphisms is weakly equivalent to a set, and an
  invertible 1-morphism between labelled objects is equivalent to that of a bimodule category
  with an inverse.
* Of two connected simplicial sets, the interval and the nerve of a non-trivial group, the first
  is homotopy discrete and the second is not.
* Composition: in the nerve of a category an arrow is a composite of two arrows exactly
  when the morphism is the composite of the two morphisms.
* Composition along a 1-morphism: an invertible arrow makes its source and its target
  equivalent and identity arrows are invertible; a natural composite in the sense of
  `TensorCat.TCPresentation.IsNaturalComposite` makes each `K τ` a composite of `F τ` and
  `G τ`, so in a presentation the 2-morphism of a composite of bimodule functors is a
  composite of their 2-morphisms, and the composition witnesses of the presentation have that
  2-morphism as their composite; a natural composite restricts along maps of indices, so
  whiskering bimodule transformations by a bimodule functor, on either side, is whiskering
  in the labelled space.
* A computed example of a natural composite: in the nerve of a category, with the identity
  map in the three places, an arrow is invertible exactly when the morphism is an
  isomorphism, a square of arrows commutes exactly when the square of morphisms does, and
  three families of objects and morphisms form a natural composite exactly when they are
  isomorphic, naturally, to one family; in the multiplicative monoid of the natural numbers
  an endomorphism taken three times forms a natural composite and `2`, `2`, `3` do not.
* Composition along an object: by the composition law of a presentation the 1-morphism of a
  composite of bimodule categories is a composite of their 1-morphisms, and the composition
  witnesses of the presentation have that 1-morphism as their composite; restricted to the
  unit laws of bimodule categories, the composition law says that composition with an
  identity 1-morphism, on either side, is the identity on 2-morphisms, naturally.
* Composition of 3-morphisms along an object: by the law of a presentation for diagrams
  induced on composites, every 2-morphism of such a diagram is, in the spaces of
  2-morphisms between two objects, a composite along an object of the 2-morphisms of the
  two diagrams that induce it; restricted to the unit laws of bimodule categories, the law
  says that composition with an identity 1-morphism on the left is the identity on
  3-morphisms, naturally; and the 3-morphism of a bimodule transformation that is induced
  on composites by two bimodule transformations, through some isomorphisms, is a composite
  along an object of their 3-morphisms: an arrow between two composition witnesses of
  2-morphisms has their 3-morphisms as its sides and that 3-morphism as its composite, up
  to invertible arrows at the sources and at the targets. The law is not empty: composition
  along an object is a functor of the pair of 2-morphisms, and the law labels this functor,
  on all 2-morphisms and all 3-morphisms between two pairs of composable 1-morphisms at
  once (`TensorCat.TCPresentation.exists_isNaturalComposite_three_prod`).
* The labels are in bijection on equivalence classes in each dimension: isomorphic
  bimodule functors have equivalent 2-morphisms, because the 3-morphisms of the two
  transformations of an isomorphism are inverse to each other, and equivalent bimodule
  categories have equivalent 1-morphisms. In a complete fold Segal space composites are
  unique up to equivalence, so when a presentation exists two relative Deligne tensor products
  of the same bimodule categories are equivalent.
* Equivalent objects are Morita equivalent tensor categories. In a complete fold Segal
  space equivalent objects are joined by an invertible arrow, and being a composite only
  depends on the arrows up to equivalence; so in a presentation the objects of `C` and `D` are
  equivalent exactly when bimodule categories between them, one in each direction, give
  1-morphisms that compose to the identity 1-morphisms in both orders; every relative
  Deligne tensor product of two such bimodule categories is then equivalent to the
  identity bimodule category; conversely bimodule categories with the identity bimodule
  categories as composites in both orders give an invertible 1-morphism, by the laws for
  1-morphisms alone (`TensorCat.TCPresentation.isInvertibleArrow_one_of_composite`).
* A functor whose value at `⟨1⟩` has all its spaces of 3-morphisms path connected has no
  presentation: the zero
  transformation and the identity transformation of the identity functor of the
  finite-dimensional vector spaces would give one 3-morphism.
* Monoidal products: in a presentation (`TensorCat.TCPresentation`) the functor `A` is a
  symmetric monoidal structure on `A⟨1⟩` (`HigherCat.SymmMonoidalStructure`), all its values
  are complete 3-fold Segal spaces, and the object of the category of finite-dimensional
  vector spaces is a unit object; the three families of products give, at each of their
  members, the monoidal product of objects, of 1-morphisms and of 2-morphisms
  (`TensorCat.IsSymmetricTensorFamily.isTensorObj`), and for every Deligne tensor product of
  bimodule transformations a morphism over `⟨2⟩` whose images are their 3-morphisms; the
  identity bimodule category of a Deligne tensor product gives a monoidal product of the
  identity 1-morphisms of the factors, and identity functors one of 2-morphisms.
* The symmetry: the exchange of `1` and `2` in `⟨2⟩` carries an object of `A⟨2⟩` that
  presents `z` as a monoidal product of `x` and `y` to one that presents `z` as a monoidal
  product of `y` and `x`, so a monoidal product of `x` and `y` read off a functor from `Γ`
  is a monoidal product of `y` and `x`; so in a presentation the object of a Deligne tensor
  product of `C` and `D` is also a monoidal product of the objects of `D` and `C`.
* The symmetry law. The relation between categories and functors
  (`TensorCat.TCPresentation.IsSymmetricProduct`), computed: in the category with one object
  of the multiplicative monoid of the natural numbers, with the identity functor in the four
  places, the morphisms `x`, `y`, `z` of an exchange form a symmetric product only when
  they are equal, so `1`, `2`, `2` do not, nor do `2`, `1`, `2` or `2`, `2`, `1`. Being the
  exchange of the factors (`TensorCat.FinTensorCat.Product.IsFlip`) is symmetric, and the
  tensor product of finite-dimensional vector spaces is its own exchange, through the
  symmetry of vector spaces. In a presentation the symmetry law, with its indices written
  out, gives one family of objects of the homotopy category of `A⟨2⟩` with isomorphisms
  from their images to the objects of the factors and of the Deligne tensor product,
  morphisms between them for the Deligne tensor products of bimodule categories, and for an
  exchange of factors a braiding whose images are carried to identities.
* Families of monoidal products (`TensorCat.IsSymmetricTensorFamily`): a monoidal product of
  objects in the sense of `TensorCat.IsTensorObj` is a family with one member; in the
  `Γ`-object of a commutative monoid labelled objects form a family exactly when every
  `K τ` is the sum of `F τ` and `G τ`, so for the natural numbers `1`, `2`, `3` form one and
  `1`, `2`, `4` do not.
* Symmetric monoidal functors from `Γ`: there is a unit object, any two objects of `A⟨1⟩`
  are, up to paths in the space of objects, the two Segal images of an object of `A⟨2⟩`,
  and when the space of objects of `A⟨1⟩` is a Kan complex any two objects have a monoidal
  product.
* The distinguished object of every `A⟨m⟩` is an equivalence class: when `A⟨m⟩` is a complete
  fold Segal space an object equivalent to a distinguished one is distinguished, which a relation
  asking for equality with the image of an object of `A⟨0⟩` would not give; when moreover `A` is
  symmetric monoidal any two distinguished objects are equivalent, the space of objects of `A⟨0⟩`
  being weakly contractible, so they are the objects equivalent to any one of them; and an object
  of `A⟨m⟩` is distinguished exactly when its `m` Segal images are unit objects of `A⟨1⟩`.
* Duals: in a presentation the monoidal opposite of any finite tensor category is a
  dual of it, both zigzags holding (`TensorCat.TCPresentation.exists_mop_zigzags`).
* The unit law: every object `x` of `A⟨1⟩` is a monoidal product of a unit object and `x`,
  and of `x` and that unit object, through the map `⟨1⟩ ⟶ ⟨2⟩` that sends `1` to `2`.
* The monoidal product is an equivalence class: when `A` is symmetric monoidal and `A⟨1⟩`
  is a complete fold Segal space, an object of `A⟨2⟩` is determined up to paths by its two
  Segal images, so any two monoidal products of the same two objects are equivalent, an
  object equivalent to a monoidal product is one, and the monoidal products of two objects
  are the objects equivalent to a given one; a relation that compared the product only
  through a morphism would not have this property. In a presentation the monoidal products
  of the objects of `C` and `D` are the objects equivalent to the object of a Deligne tensor
  product of `C` and `D`, and two Deligne tensor products of `C` and `D` have equivalent
  objects.
* Associativity: through the four maps `⟨3⟩ ⟶ ⟨2⟩` that merge or forget a label, an object
  of `A⟨3⟩` over three objects `x`, `y`, `z` gives products of `x` and `y`, of `y` and `z`,
  and one object that is a product of the first with `z` and of `x` with the second; so a
  product of `x ⊗ y` and `z` is equivalent to a product of `x` and `y ⊗ z`.
* A computed example: in the `Γ`-object of a commutative monoid (`HigherCat.gammaConst`) two
  objects are equivalent only when they are equal, `z` is a monoidal product of `x` and `y`
  exactly when `z = x + y`, the unit objects are the zero element alone, and the same
  holds in the spaces of arrows; for the natural numbers `3` is a monoidal product of `1`
  and `2`, `4` is not, and `1` is not a unit object. Labelling every finite tensor category by
  one element, and the other cells by identities, satisfies `TensorCat.IsDeligneMonoidal` exactly
  when the element is zero.
* The source's Example 3.11, the classification diagram of a symmetric monoidal category:
  for a functor `G` from `Γ` to categories an object of `G⟨1⟩` is a monoidal product of two
  objects exactly when it is isomorphic to the image of an object of `G⟨2⟩` with these two
  Segal images up to isomorphism, and it is a unit object exactly when it is isomorphic to
  the image of an object of `G⟨0⟩`. For the vector spaces over a field
  (`HigherCat.vectGamma`), where objects have automorphisms and there are morphisms that
  are not invertible, the monoidal product is the tensor product and the unit objects are
  the lines: `z` is a monoidal product of `x` and `y` exactly when its space is linearly
  equivalent to the tensor product of the spaces of `x` and `y`; the space of coordinate
  vectors of length `c` is a product of those of lengths `a` and `b` exactly when
  `c = a * b`, so the one of length `6` is a product of the plane and the space and the one
  of length `5` is not; the field is a unit object and the plane is not.
* In a presentation the unit objects are the objects equivalent to the object of the category of
  finite-dimensional vector spaces, any two objects have a monoidal product, and for any two
  finite tensor categories the object of some finite tensor category is one of their objects.
* Families of monoidal products with arrows that are not identities: in the `Γ`-object of a
  commutative monoid `M` regarded as a symmetric monoidal category with one object
  (`HigherCat.deloopGamma`), whose arrows are the elements of `M`, the arrows of three
  elements form a family in the sense of `TensorCat.IsSymmetricTensorFamily` exactly when
  the third element is the sum of the first two, for the labelled arrows and for the arrows
  of the exchanges, up to one family of identifications: the product of arrows is the sum
  and the braiding is the identity. So the arrows of `x`, `y` and `x + y` form a family, as
  labelled arrows and as arrows of an exchange; for the integers `1`, `2` and `4` form none,
  in either place; and labelled exchanges of pairs form a family exactly when the labels are
  differences of identifications that differ from pair to pair, which those of the rule of
  signs of graded lines are not.
* The product of morphisms is the product of objects one level up: in the `Γ`-object of a
  commutative monoid with one object the arrow `z`, read in the space of all arrows as the
  presentations read their morphisms (`TensorCat.TCPresentation.homSpaceArrow`), is a monoidal
  product of `x` and `y` exactly when `z = x + y`.
* The clauses on the monoidal product (`TensorCat.TCPresentation.IsDeligneSymmetric`,
  `TensorCat.TCPresentation.IsDeligneProductTwo`, `TensorCat.TCPresentation.IsDeligneProductThree`)
  see the products of morphisms at every level: in the `Γ`-object of a group with one object,
  labelling every bimodule category, functor or transformation by one element `x` satisfies
  them exactly when `x = 0`. They ask nothing of cells that are not products: in the `Γ`-object
  of a monoid with one object and an element `t = t + t`, labelling the zero bimodule
  categories, functors or transformations by `t` and the others by `0` satisfies them.
* An example with labels in every dimension. Over a perfect field some symmetric monoidal complete
  3-fold Segal space has cells labelled by the finite tensor categories, the bimodule categories,
  their functors and their transformations with the Deligne tensor product as monoidal product,
  where labels are equivalent exactly when both cells are zero or none is
  (`TensorCat.AbsorbingLabels.exists_isDeligneMonoidal`). That distinct transformations can get
  distinct labels is the theorem on the existence of presentations.
* Exchanges of Deligne factors (`TensorCat.FinTensorCat.Product.IsFlip`): every presentation
  of `E` as a Deligne tensor product of `C` and `D` has one, the presentation as a product
  of `D` and `C` by the functor `(d, c) ↦ c ⊠ d`, so the symmetry law of a presentation is
  never empty: for every Deligne tensor product the braiding of `A` is carried to the
  identification of the two presentations. For modules over commutative algebras, with the
  modules over `S₃` as product through `e : S₁ ⊗ S₂ ≃ S₃` and `e' : S₂ ⊗ S₁ ≃ S₃`, the two
  presentations are exchanges exactly when `e' (b ⊗ a) = e (a ⊗ b)`. So for the modules over
  `k × k`, as the product of these modules and the vector spaces, the standard presentation
  with the factors in the other order is an exchange of the factors, and the presentation
  twisted by the exchange of the two factors of `k × k` is not.
  Two presentations are exchanges of each other exactly when their functors are isomorphic as
  monoidal functors, for which it is enough that an isomorphism respects the tensorators; for the
  vector spaces graded by the Klein four group a sign in the tensorator makes two presentations
  with the same functor that are not.
* The symmetry law is the tensor product and the braiding. In a braided monoidal category
  `TensorCat.IsBraidedTensorFamily` says that one family of isomorphisms `φ x` from
  `F x ⊗ G x` to `K x` makes every `Km s` the tensor product of `Fm s` and `Gm s` and every
  `Kb β` the braiding followed by the tensor product of `Fb β` and `Gb β`. In the tensor
  product diagrams of a braided monoidal category (`TensorCat.ProductDiagram`), with their
  three functors and the exchange of the factors, a symmetric product is exactly such a
  family. So for sets, with the truth values as both factors and their square as the
  product, the exchange of the two entries of a pair labels the exchange, with identities
  on the factors, and the identity of the square does not: a symmetry that is not an
  identity.
* The source's Example 3.8: in a symmetric monoidal structure induced on the homotopy
  category (`HigherCat.InducedComparisons`) the classes of a family of monoidal products
  form a family of tensor products, with the braiding. So in a presentation the object of a
  Deligne tensor product of `C` and `D` is isomorphic to the tensor product of the objects
  of `C` and `D`, by isomorphisms under which the 1-morphism of a Deligne tensor product of
  bimodule categories is the tensor product of their 1-morphisms and the braiding of the
  objects of `C` and `D` is the exchange of the two Deligne factors
  (`TensorCat.TCPresentation.exists_isTensorIso`).
* The map of the source's Example 3.8, given back: labelled objects and arrows of `A⟨1⟩` form a
  family of monoidal products exactly when their classes are tensor products and braidings in the
  symmetric monoidal structure that `A` induces on the homotopy category. So all labelled arrows
  have products; these are unique up to isomorphism, depend on the classes of the factors only and
  keep composites, so the tensor product of morphisms is well defined; it is commutative and
  associative, and exchanging two factors twice is the identity.
* The source's Example 3.11 with its maps and its symmetry: for vector spaces the product of linear
  maps is their tensor product and the symmetry is `u ⊗ v ↦ v ⊗ u`. It is not an identity: the
  plane has a tensor square with an exchange of the two factors, and no identity is one; the
  exchange is the identity exactly for the spaces of dimension at most one.
* Further values: in the symmetric monoidal Segal space of vector spaces of the source's
  Example 3.11 the objects of `U`, `V` and of a space linearly equivalent to their tensor
  product form a family of monoidal products with one member; monoidal products and unit
  objects pass along natural transformations of functors from `Γ`, the symmetric monoidal
  functors of this setting, such as the inclusion of the finite-dimensional vector spaces
  among all vector spaces.
* The hypothesis on the field: for every finite inseparable extension `l` of the field,
  vector spaces over `l` have no Deligne tensor square among finite tensor categories, and in
  every characteristic `p` some field that is not perfect has two semisimple finite tensor
  categories with no Deligne tensor product.
* Duals: in a presentation the monoidal opposite of any finite tensor category
  labels a dual of its object, by evaluation and coevaluation bimodule categories and both
  zigzags.
-/

namespace TensorCat

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open MonoidalCategory CartesianMonoidalCategory
open TCPresentation (IsInvertibleArrow IsCommutingSquare IsNaturalComposite arrowsFunctor
  homSpaceArrow doubleArrowMap IsSymmetricProduct)

universe w

variable {k : Type w} [Field k]

/-- An invertible arrow makes its source and its target equivalent. -/
theorem isEquivalentObj_of_isInvertibleArrow {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 1)}
    {x y : X.Obj} {f : (X.homSpace x y).Obj} (h : IsInvertibleArrow X f) :
    IsEquivalentObj X x y := by
  obtain ⟨g, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩ := h
  exact ⟨Quot.mk _ f, Quot.mk _ g, ⟨t, Quot.sound h1, Quot.sound h2, Quot.sound h3⟩,
    ⟨t', Quot.sound h1', Quot.sound h2', Quot.sound h3'⟩⟩

/-- The identity arrow of an object is a composite of itself with itself. -/
theorem isCompositeArrow_idHom {n : ℕ} (X : NUpleSimplicialSpace.{w} (n + 1)) (x : X.Obj) :
    IsCompositeArrow X (X.idHom x) (X.idHom x) (X.idHom x) :=
  ⟨X.idComp x, (compFirst_idComp X x) ▸ IsEquivalentObj.refl _ _,
    (compSecond_idComp X x) ▸ IsEquivalentObj.refl _ _,
    (compComposite_idComp X x) ▸ IsEquivalentObj.refl _ _⟩

/-- In a complete (n+1)-fold Segal space two composites of the same two arrows are
equivalent: composition of arrows is an operation, up to equivalence. -/
theorem isEquivalentObj_of_isCompositeArrow_of_complete {n : ℕ}
    {X : NUpleSimplicialSpace.{w} (n + 1)}
    (h : IsCompleteNFoldSegal X) {x y z : X.Obj} {a : (X.homSpace x y).Obj}
    {b : (X.homSpace y z).Obj} {c c' : (X.homSpace x z).Obj} (hc : IsCompositeArrow X a b c)
    (hc' : IsCompositeArrow X a b c') : IsEquivalentObj (X.homSpace x z) c c' := by
  have hxy := isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h x y)
  have hyz := isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h y z)
  have hxz := isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h x z)
  obtain ⟨t, h1, h2, h3⟩ := hc
  obtain ⟨t', h1', h2', h3'⟩ := hc'
  have k : IsComposite X.zeroSlice (x := X.objZero x) (y := X.objZero y) (z := X.objZero z)
      (SSet.π₀.mk a) (SSet.π₀.mk b) (SSet.π₀.mk c) :=
    ⟨t, (hxy _ _).1 h1, (hyz _ _).1 h2, (hxz _ _).1 h3⟩
  have k' : IsComposite X.zeroSlice (x := X.objZero x) (y := X.objZero y) (z := X.objZero z)
      (SSet.π₀.mk a) (SSet.π₀.mk b) (SSet.π₀.mk c') :=
    ⟨t', (hxy _ _).1 h1', (hyz _ _).1 h2', (hxz _ _).1 h3'⟩
  exact (hxz c c').2 ((existsUnique_isComposite_of_isSegalSpace X.zeroSlice
    (isCompleteSegalSpace_zeroSlice h).1 _ _).unique k k')

/-- In a complete (n+1)-fold Segal space every arrow `b` from `x` to `y` is a composite of
the identity arrow of `x` and `b`: identity arrows are left units. -/
theorem isCompositeArrow_idHom_left {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 1)}
    (h : IsCompleteNFoldSegal X) {x y : X.Obj} (b : (X.homSpace x y).Obj) :
    IsCompositeArrow X (X.idHom x) b b := by
  have hxx := isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h x x)
  have hxy := isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h x y)
  have hK : SSet.KanComplex (X.zeroSlice _⦋0⦌) := h.2.1 _
  obtain ⟨t, h1, h2, h3⟩ := isComposite_idPoint_left X.zeroSlice hK (x := X.objZero x)
    (y := X.objZero y) (SSet.π₀.mk b)
  exact ⟨t, (hxx _ _).2 (h1.trans (congrArg SSet.π₀.mk (X.idHom_eq_idPoint x)).symm),
    (hxy _ _).2 h2, (hxy _ _).2 h3⟩

/-- In a complete (n+1)-fold Segal space equivalent objects are joined by an invertible
arrow. -/
theorem exists_isInvertibleArrow_of_isEquivalentObj {n : ℕ}
    {X : NUpleSimplicialSpace.{w} (n + 1)} (h : IsCompleteNFoldSegal X) {x y : X.Obj}
    (hxy : IsEquivalentObj X x y) : ∃ f : (X.homSpace x y).Obj, IsInvertibleArrow X f := by
  have e : ∀ {a b : X.Obj} {f g : (X.homSpace a b).Obj},
      Quot.mk (IsEquivalentObj (X.homSpace a b)) f = Quot.mk _ g →
        IsEquivalentObj (X.homSpace a b) f g := fun {a b f g} hfg =>
    (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h a b) f g).2
      (congrArg (Quot.lift (fun c : (X.homSpace a b).Obj => SSet.π₀.mk c) fun c d hcd =>
        (isEquivalentObj_iff_of_isCompleteNFoldSegal
          (isCompleteNFoldSegal_homSpace h a b) c d).1 hcd) hfg)
  obtain ⟨u, v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩ := hxy
  obtain ⟨f, rfl⟩ := Quot.exists_rep u
  obtain ⟨g, rfl⟩ := Quot.exists_rep v
  exact ⟨f, g, ⟨t, e h1, e h2, e h3⟩, ⟨t', e h1', e h2', e h3'⟩⟩

/-- In a complete (n+1)-fold Segal space being a composite only depends on the three arrows
up to equivalence. -/
theorem IsCompositeArrow.of_isEquivalentObj {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 1)}
    (h : IsCompleteNFoldSegal X) {x y z : X.Obj} {f f' : (X.homSpace x y).Obj}
    {g g' : (X.homSpace y z).Obj} {c c' : (X.homSpace x z).Obj} (hc : IsCompositeArrow X f g c)
    (hf : IsEquivalentObj (X.homSpace x y) f f') (hg : IsEquivalentObj (X.homSpace y z) g g')
    (hc' : IsEquivalentObj (X.homSpace x z) c c') : IsCompositeArrow X f' g' c' := by
  have hxy := isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h x y)
  have hyz := isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h y z)
  have hxz := isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h x z)
  obtain ⟨t, h1, h2, h3⟩ := hc
  exact ⟨t, (hxy _ _).2 (((hxy _ _).1 h1).trans ((hxy _ _).1 hf)),
    (hyz _ _).2 (((hyz _ _).1 h2).trans ((hyz _ _).1 hg)),
    (hxz _ _).2 (((hxz _ _).1 h3).trans ((hxz _ _).1 hc'))⟩

/-- In the nerve of a category, viewed as a 1-uple simplicial space with discrete levels, an
arrow is a composite of two arrows exactly when the corresponding morphism is the composite
of the corresponding morphisms. -/
theorem isCompositeArrow_nerve_iff {C : Type w} [Category.{w} C] {x y z : C}
    (f : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x) (nerveEquiv.symm y)).Obj)
    (g : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm y) (nerveEquiv.symm z)).Obj)
    (h : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x) (nerveEquiv.symm z)).Obj) :
    IsCompositeArrow (discreteSpace.obj (nerve C)) f g h ↔
      discreteSpace.nerveHomEquiv x y f ≫ discreteSpace.nerveHomEquiv y z g =
        discreteSpace.nerveHomEquiv x z h :=
  discreteSpace.nerve_exists_comp_iff f g h

/-- Identity arrows are invertible. -/
theorem isInvertibleArrow_idHom {n : ℕ} (X : NUpleSimplicialSpace.{w} (n + 1)) (x : X.Obj) :
    IsInvertibleArrow X (X.idHom x) :=
  ⟨X.idHom x, isCompositeArrow_idHom X x, isCompositeArrow_idHom X x⟩

/-- A square with identity arrows on two opposite sides and the same arrow on the other two
commutes when that arrow is a composite of the identity and itself. -/
theorem isCommutingSquare_of_isCompositeArrow {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 1)}
    {a b c d : X.Obj} {f : (X.homSpace a b).Obj} {g : (X.homSpace b d).Obj}
    {f' : (X.homSpace a c).Obj} {g' : (X.homSpace c d).Obj} {h : (X.homSpace a d).Obj}
    (h₁ : IsCompositeArrow X f g h) (h₂ : IsCompositeArrow X f' g' h) :
    IsCommutingSquare X f g f' g' :=
  ⟨h, h₁, h₂⟩

/-- In the nerve of a category an arrow is invertible exactly when the corresponding morphism
is an isomorphism. -/
theorem isInvertibleArrow_nerve_iff {C : Type w} [Category.{w} C] {x y : C}
    (f : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x) (nerveEquiv.symm y)).Obj) :
    IsInvertibleArrow (discreteSpace.obj (nerve C)) f ↔
      IsIso (discreteSpace.nerveHomEquiv x y f) := by
  constructor
  · rintro ⟨g, h₁, h₂⟩
    rw [isCompositeArrow_nerve_iff, discreteSpace.nerveHomEquiv_idHom] at h₁ h₂
    exact ⟨discreteSpace.nerveHomEquiv y x g, h₁, h₂⟩
  · rintro ⟨g, h₁, h₂⟩
    refine ⟨(discreteSpace.nerveHomEquiv y x).symm g, ?_, ?_⟩
    · rw [isCompositeArrow_nerve_iff, discreteSpace.nerveHomEquiv_idHom,
        Equiv.apply_symm_apply]
      exact h₁
    · rw [isCompositeArrow_nerve_iff, discreteSpace.nerveHomEquiv_idHom,
        Equiv.apply_symm_apply]
      exact h₂

/-- In the nerve of a category a square of arrows commutes exactly when the corresponding
square of morphisms commutes. -/
theorem isCommutingSquare_nerve_iff {C : Type w} [Category.{w} C] {a b c d : C}
    (f : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm a) (nerveEquiv.symm b)).Obj)
    (g : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm b) (nerveEquiv.symm d)).Obj)
    (f' : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm a) (nerveEquiv.symm c)).Obj)
    (g' : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm c) (nerveEquiv.symm d)).Obj) :
    IsCommutingSquare (discreteSpace.obj (nerve C)) f g f' g' ↔
      discreteSpace.nerveHomEquiv a b f ≫ discreteSpace.nerveHomEquiv b d g =
        discreteSpace.nerveHomEquiv a c f' ≫ discreteSpace.nerveHomEquiv c d g' := by
  constructor
  · rintro ⟨h, h₁, h₂⟩
    rw [isCompositeArrow_nerve_iff] at h₁ h₂
    rw [h₁, h₂]
  · intro e
    refine ⟨(discreteSpace.nerveHomEquiv a d).symm
      (discreteSpace.nerveHomEquiv a b f ≫ discreteSpace.nerveHomEquiv b d g), ?_, ?_⟩
    · rw [isCompositeArrow_nerve_iff, Equiv.apply_symm_apply]
    · rw [isCompositeArrow_nerve_iff, Equiv.apply_symm_apply, e]

/-- A natural composite makes each labelled arrow `K τ` a composite of `F τ` and `G τ`:
some object of `W` has its three images equivalent to them, through the invertible arrows.
When the three maps send a composition witness to its two sides and to its composite, this
object is a composition witness with sides `F τ` and `G τ` and composite `K τ`. -/
theorem TCPresentation.IsNaturalComposite.exists_isEquivalentObj {n : ℕ}
    {W V₁ V₂ V₃ : NUpleSimplicialSpace.{w} (n + 1)} {φ₁ : W ⟶ V₁} {φ₂ : W ⟶ V₂} {φ₃ : W ⟶ V₃}
    {T : Type*} {S : T → T → Type*} {F : T → V₁.Obj} {G : T → V₂.Obj} {K : T → V₃.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (K τ) (K τ')).Obj}
    (h : IsNaturalComposite φ₁ φ₂ φ₃ F G K Fm Gm Km) (τ : T) :
    ∃ t : W.Obj, IsEquivalentObj V₁ (objMap φ₁ t) (F τ) ∧
      IsEquivalentObj V₂ (objMap φ₂ t) (G τ) ∧ IsEquivalentObj V₃ (objMap φ₃ t) (K τ) := by
  obtain ⟨t, a, b, c, hinv, -⟩ := h
  exact ⟨t τ, isEquivalentObj_of_isInvertibleArrow (hinv τ).1,
    isEquivalentObj_of_isInvertibleArrow (hinv τ).2.1,
    isEquivalentObj_of_isInvertibleArrow (hinv τ).2.2⟩

/-- A natural composite restricts along a map of index types and a map of the types of
arrows between indices. -/
theorem TCPresentation.IsNaturalComposite.comap {n : ℕ}
    {W V₁ V₂ V₃ : NUpleSimplicialSpace.{w} (n + 1)} {φ₁ : W ⟶ V₁} {φ₂ : W ⟶ V₂} {φ₃ : W ⟶ V₃}
    {T : Type*} {S : T → T → Type*} {F : T → V₁.Obj} {G : T → V₂.Obj} {K : T → V₃.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (K τ) (K τ')).Obj}
    (h : IsNaturalComposite φ₁ φ₂ φ₃ F G K Fm Gm Km) {T' : Type*} {S' : T' → T' → Type*}
    (φ : T' → T) (ψ : ∀ {σ σ' : T'}, S' σ σ' → S (φ σ) (φ σ')) :
    IsNaturalComposite φ₁ φ₂ φ₃ (S := S') (fun σ => F (φ σ)) (fun σ => G (φ σ))
      (fun σ => K (φ σ)) (fun s => Fm (ψ s)) (fun s => Gm (ψ s)) (fun s => Km (ψ s)) := by
  obtain ⟨t, a, b, c, hinv, hnat⟩ := h
  exact ⟨fun σ => t (φ σ), fun σ => a (φ σ), fun σ => b (φ σ), fun σ => c (φ σ),
    fun σ => hinv (φ σ), fun s => hnat (ψ s)⟩

/-- Labelled objects without a common object of `W` above them do not form a natural
composite: when the three maps send a composition witness to its sides and its composite,
labelled arrows one of which is not a composite of the other two do not form one. -/
theorem not_isNaturalComposite_of_not_exists {n : ℕ}
    {W V₁ V₂ V₃ : NUpleSimplicialSpace.{w} (n + 1)} {φ₁ : W ⟶ V₁} {φ₂ : W ⟶ V₂} {φ₃ : W ⟶ V₃}
    {T : Type*} {S : T → T → Type*} {F : T → V₁.Obj} {G : T → V₂.Obj} {K : T → V₃.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (K τ) (K τ')).Obj} {τ : T}
    (h : ¬ ∃ t : W.Obj, IsEquivalentObj V₁ (objMap φ₁ t) (F τ) ∧
      IsEquivalentObj V₂ (objMap φ₂ t) (G τ) ∧ IsEquivalentObj V₃ (objMap φ₃ t) (K τ)) :
    ¬ IsNaturalComposite φ₁ φ₂ φ₃ F G K Fm Gm Km :=
  fun hn => h (hn.exists_isEquivalentObj τ)

/-- The identity map of a multiple simplicial space acts as the identity on the arrows
between two objects. -/
theorem objMap_homSpaceMap_id {n : ℕ} (X : NUpleSimplicialSpace.{w} (n + 1)) (x y : X.Obj)
    (u : (X.homSpace x y).Obj) : objMap (homSpaceMap (𝟙 X) x y) u = u :=
  congrArg (fun φ : X.homSpace x y ⟶ X.homSpace x y => objMap φ u) (homSpaceMap_id X x y)

/-- A computed example of a natural composite: in the nerve of a category, with the identity
map in the three places. -/
theorem isNaturalComposite_id_nerve_iff {C : Type w} [Category.{w} C] {T : Type*}
    {S : T → T → Type*} (F G K : T → C)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (F τ ⟶ F τ')) (Gm : ∀ {τ τ' : T}, S τ τ' → (G τ ⟶ G τ'))
    (Km : ∀ {τ τ' : T}, S τ τ' → (K τ ⟶ K τ')) :
    IsNaturalComposite (𝟙 (discreteSpace.obj (nerve C))) (𝟙 (discreteSpace.obj (nerve C)))
        (𝟙 (discreteSpace.obj (nerve C))) (S := S)
        (fun τ => nerveEquiv.symm (F τ)) (fun τ => nerveEquiv.symm (G τ))
        (fun τ => nerveEquiv.symm (K τ))
        (fun {τ τ'} s => (discreteSpace.nerveHomEquiv (F τ) (F τ')).symm (Fm s))
        (fun {τ τ'} s => (discreteSpace.nerveHomEquiv (G τ) (G τ')).symm (Gm s))
        (fun {τ τ'} s => (discreteSpace.nerveHomEquiv (K τ) (K τ')).symm (Km s)) ↔
      ∃ (t : T → C) (a : ∀ τ, t τ ≅ F τ) (b : ∀ τ, t τ ≅ G τ) (c : ∀ τ, t τ ≅ K τ),
        ∀ {τ τ' : T} (s : S τ τ'), ∃ u : t τ ⟶ t τ',
          u ≫ (a τ').hom = (a τ).hom ≫ Fm s ∧ u ≫ (b τ').hom = (b τ).hom ≫ Gm s ∧
            u ≫ (c τ').hom = (c τ).hom ≫ Km s := by
  constructor
  · rintro ⟨t, a, b, c, hinv, hnat⟩
    obtain ⟨t', rfl⟩ : ∃ t' : T → C, t = fun τ => nerveEquiv.symm (t' τ) :=
      ⟨fun τ => nerveEquiv (t τ), by funext τ; exact (nerveEquiv.symm_apply_apply _).symm⟩
    have ha := fun τ => (isInvertibleArrow_nerve_iff (x := t' τ) (a τ)).1 (hinv τ).1
    have hb := fun τ => (isInvertibleArrow_nerve_iff (x := t' τ) (b τ)).1 (hinv τ).2.1
    have hc := fun τ => (isInvertibleArrow_nerve_iff (x := t' τ) (c τ)).1 (hinv τ).2.2
    refine ⟨t', fun τ => @asIso _ _ _ _ _ (ha τ), fun τ => @asIso _ _ _ _ _ (hb τ),
      fun τ => @asIso _ _ _ _ _ (hc τ), fun {τ τ'} s => ?_⟩
    obtain ⟨u, h₁, h₂, h₃⟩ := hnat s
    have e := objMap_homSpaceMap_id (discreteSpace.obj (nerve C)) (nerveEquiv.symm (t' τ))
      (nerveEquiv.symm (t' τ')) u
    beta_reduce at h₁ h₂ h₃
    rw [e] at h₁ h₂ h₃
    refine ⟨discreteSpace.nerveHomEquiv (t' τ) (t' τ') u, ?_, ?_, ?_⟩
    · have := (isCommutingSquare_nerve_iff (a := t' τ) (b := t' τ') u (a τ') (a τ) _).1 h₁
      rw [Equiv.apply_symm_apply] at this
      exact this
    · have := (isCommutingSquare_nerve_iff (a := t' τ) (b := t' τ') u (b τ') (b τ) _).1 h₂
      rw [Equiv.apply_symm_apply] at this
      exact this
    · have := (isCommutingSquare_nerve_iff (a := t' τ) (b := t' τ') u (c τ') (c τ) _).1 h₃
      rw [Equiv.apply_symm_apply] at this
      exact this
  · rintro ⟨t, a, b, c, h⟩
    refine ⟨fun τ => nerveEquiv.symm (t τ),
      fun τ => (discreteSpace.nerveHomEquiv (t τ) (F τ)).symm (a τ).hom,
      fun τ => (discreteSpace.nerveHomEquiv (t τ) (G τ)).symm (b τ).hom,
      fun τ => (discreteSpace.nerveHomEquiv (t τ) (K τ)).symm (c τ).hom, fun τ => ⟨?_, ?_, ?_⟩,
      fun {τ τ'} s => ?_⟩
    · refine (isInvertibleArrow_nerve_iff (x := t τ) _).2 ?_
      rw [Equiv.apply_symm_apply]
      infer_instance
    · refine (isInvertibleArrow_nerve_iff (x := t τ) _).2 ?_
      rw [Equiv.apply_symm_apply]
      infer_instance
    · refine (isInvertibleArrow_nerve_iff (x := t τ) _).2 ?_
      rw [Equiv.apply_symm_apply]
      infer_instance
    · obtain ⟨u, h₁, h₂, h₃⟩ := h s
      have e := objMap_homSpaceMap_id (discreteSpace.obj (nerve C)) (nerveEquiv.symm (t τ))
        (nerveEquiv.symm (t τ')) ((discreteSpace.nerveHomEquiv (t τ) (t τ')).symm u)
      refine ⟨(discreteSpace.nerveHomEquiv (t τ) (t τ')).symm u, ?_, ?_, ?_⟩
      · beta_reduce
        rw [e]
        refine (isCommutingSquare_nerve_iff (a := t τ) (b := t τ') _ _ _ _).2 ?_
        simp only [Equiv.apply_symm_apply]
        exact h₁
      · beta_reduce
        rw [e]
        refine (isCommutingSquare_nerve_iff (a := t τ) (b := t τ') _ _ _ _).2 ?_
        simp only [Equiv.apply_symm_apply]
        exact h₂
      · beta_reduce
        rw [e]
        refine (isCommutingSquare_nerve_iff (a := t τ) (b := t τ') _ _ _ _).2 ?_
        simp only [Equiv.apply_symm_apply]
        exact h₃

/-- In the nerve of the multiplicative monoid of the natural numbers, with the identity map in
the three places, the endomorphisms `2`, `2` and `3` do not form a natural composite. -/
theorem not_isNaturalComposite_id_nerve_nat :
    ¬ IsNaturalComposite (𝟙 (discreteSpace.obj (nerve (SingleObj ℕ))))
      (𝟙 (discreteSpace.obj (nerve (SingleObj ℕ)))) (𝟙 (discreteSpace.obj (nerve (SingleObj ℕ))))
      (T := PUnit.{1}) (S := fun _ _ => PUnit.{1})
      (fun _ => nerveEquiv.symm (SingleObj.star ℕ)) (fun _ => nerveEquiv.symm (SingleObj.star ℕ))
      (fun _ => nerveEquiv.symm (SingleObj.star ℕ))
      (fun _ => (discreteSpace.nerveHomEquiv (SingleObj.star ℕ) (SingleObj.star ℕ)).symm (2 : ℕ))
      (fun _ => (discreteSpace.nerveHomEquiv (SingleObj.star ℕ) (SingleObj.star ℕ)).symm (2 : ℕ))
      (fun _ =>
        (discreteSpace.nerveHomEquiv (SingleObj.star ℕ) (SingleObj.star ℕ)).symm (3 : ℕ)) := by
  intro h
  obtain ⟨t, a, b, c, hu⟩ := (isNaturalComposite_id_nerve_iff (C := SingleObj ℕ) (T := PUnit.{1})
    (S := fun _ _ => PUnit.{1}) (fun _ => SingleObj.star ℕ) (fun _ => SingleObj.star ℕ)
    (fun _ => SingleObj.star ℕ) (fun _ => (2 : ℕ)) (fun _ => (2 : ℕ)) (fun _ => (3 : ℕ))).1 h
  obtain ⟨u, -, h₂, h₃⟩ := hu (τ := PUnit.unit) (τ' := PUnit.unit) PUnit.unit
  have hb : @id ℕ (b PUnit.unit).inv * @id ℕ (b PUnit.unit).hom = 1 := (b PUnit.unit).hom_inv_id
  have hc : @id ℕ (c PUnit.unit).inv * @id ℕ (c PUnit.unit).hom = 1 := (c PUnit.unit).hom_inv_id
  have h₂' : @id ℕ (b PUnit.unit).hom * @id ℕ u = 2 * @id ℕ (b PUnit.unit).hom := h₂
  have h₃' : @id ℕ (c PUnit.unit).hom * @id ℕ u = 3 * @id ℕ (c PUnit.unit).hom := h₃
  rw [Nat.eq_one_of_mul_eq_one_left hb] at h₂'
  rw [Nat.eq_one_of_mul_eq_one_left hc] at h₃'
  omega

/-- In the nerve of the multiplicative monoid of the natural numbers, with the identity map in
the three places, an endomorphism `m` taken three times forms a natural composite. -/
theorem isNaturalComposite_id_nerve_nat (m : ℕ) :
    IsNaturalComposite (𝟙 (discreteSpace.obj (nerve (SingleObj ℕ))))
      (𝟙 (discreteSpace.obj (nerve (SingleObj ℕ)))) (𝟙 (discreteSpace.obj (nerve (SingleObj ℕ))))
      (T := PUnit.{1}) (S := fun _ _ => PUnit.{1})
      (fun _ => nerveEquiv.symm (SingleObj.star ℕ)) (fun _ => nerveEquiv.symm (SingleObj.star ℕ))
      (fun _ => nerveEquiv.symm (SingleObj.star ℕ))
      (fun _ => (discreteSpace.nerveHomEquiv (SingleObj.star ℕ) (SingleObj.star ℕ)).symm m)
      (fun _ => (discreteSpace.nerveHomEquiv (SingleObj.star ℕ) (SingleObj.star ℕ)).symm m)
      (fun _ => (discreteSpace.nerveHomEquiv (SingleObj.star ℕ) (SingleObj.star ℕ)).symm m) :=
  (isNaturalComposite_id_nerve_iff (C := SingleObj ℕ) (T := PUnit.{1})
    (S := fun _ _ => PUnit.{1}) (fun _ => SingleObj.star ℕ) (fun _ => SingleObj.star ℕ)
    (fun _ => SingleObj.star ℕ) (fun _ => m) (fun _ => m) (fun _ => m)).2
    ⟨fun _ => SingleObj.star ℕ, fun _ => Iso.refl _, fun _ => Iso.refl _, fun _ => Iso.refl _,
      fun _ => ⟨m, by simp, by simp, by simp⟩⟩

section SymmetricProduct

/-- In the category with one object of the multiplicative monoid of the natural numbers,
with the identity functor in the four places and no labelled morphisms, the morphisms `x`,
`y` and `z` of an exchange form a symmetric product only when they are equal: one morphism
has to be carried to the three of them, by isomorphisms, and the only isomorphism is `1`.
So `1`, `2`, `2` do not form one, nor do `2`, `1`, `2` or `2`, `2`, `1`. -/
theorem isSymmetricProduct_id_singleObj_nat_iff (x y z : ℕ) :
    IsSymmetricProduct (𝟭 (SingleObj ℕ)) (𝟭 (SingleObj ℕ)) (𝟭 (SingleObj ℕ)) (𝟭 (SingleObj ℕ))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (T := PUnit.{1}) (S := fun _ _ => PEmpty.{1}) (B := PUnit.{1}) id id
      (fun _ => SingleObj.star ℕ) (fun _ => SingleObj.star ℕ) (fun _ => SingleObj.star ℕ)
      (fun s => s.elim) (fun s => s.elim) (fun s => s.elim)
      (fun _ => x) (fun _ => y) (fun _ => z) ↔ x = y ∧ y = z := by
  constructor
  · rintro ⟨t, a, b, c, -, hf⟩
    obtain ⟨e, h₁, h₂, h₃⟩ := hf PUnit.unit
    have ha : @id ℕ (a PUnit.unit).inv * @id ℕ (a PUnit.unit).hom = 1 := (a PUnit.unit).hom_inv_id
    have hb : @id ℕ (b PUnit.unit).inv * @id ℕ (b PUnit.unit).hom = 1 := (b PUnit.unit).hom_inv_id
    have hc : @id ℕ (c PUnit.unit).inv * @id ℕ (c PUnit.unit).hom = 1 := (c PUnit.unit).hom_inv_id
    simp only [eqToHom_refl, Category.id_comp, Functor.id_map] at h₁ h₂ h₃
    have h₁' : @id ℕ (a PUnit.unit).hom * @id ℕ e = x * @id ℕ (b PUnit.unit).hom := h₁
    have h₂' : @id ℕ (b PUnit.unit).hom * @id ℕ e = y * @id ℕ (a PUnit.unit).hom := h₂
    have h₃' : @id ℕ (c PUnit.unit).hom * @id ℕ e = z * @id ℕ (c PUnit.unit).hom := h₃
    rw [Nat.eq_one_of_mul_eq_one_left ha, Nat.eq_one_of_mul_eq_one_left hb] at h₁' h₂'
    rw [Nat.eq_one_of_mul_eq_one_left hc] at h₃'
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun _ => SingleObj.star ℕ, fun _ => Iso.refl _, fun _ => Iso.refl _,
      fun _ => Iso.refl _, fun s => s.elim, fun _ => ⟨x, by simp, by simp, by simp⟩⟩

/-- In the category with one object of the multiplicative monoid of the natural numbers the
morphisms `1`, `2`, `2` of an exchange do not form a symmetric product, nor do `2`, `1`, `2`
or `2`, `2`, `1`: each of the three squares of the exchange is needed, with one morphism
for the three of them and with isomorphisms at the ends. -/
theorem not_isSymmetricProduct_id_singleObj_nat :
    (¬ IsSymmetricProduct (𝟭 (SingleObj ℕ)) (𝟭 (SingleObj ℕ)) (𝟭 (SingleObj ℕ))
      (𝟭 (SingleObj ℕ)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (T := PUnit.{1}) (S := fun _ _ => PEmpty.{1}) (B := PUnit.{1}) id id
      (fun _ => SingleObj.star ℕ) (fun _ => SingleObj.star ℕ) (fun _ => SingleObj.star ℕ)
      (fun s => s.elim) (fun s => s.elim) (fun s => s.elim)
      (fun _ => (1 : ℕ)) (fun _ => (2 : ℕ)) (fun _ => (2 : ℕ))) ∧
    (¬ IsSymmetricProduct (𝟭 (SingleObj ℕ)) (𝟭 (SingleObj ℕ)) (𝟭 (SingleObj ℕ))
      (𝟭 (SingleObj ℕ)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (T := PUnit.{1}) (S := fun _ _ => PEmpty.{1}) (B := PUnit.{1}) id id
      (fun _ => SingleObj.star ℕ) (fun _ => SingleObj.star ℕ) (fun _ => SingleObj.star ℕ)
      (fun s => s.elim) (fun s => s.elim) (fun s => s.elim)
      (fun _ => (2 : ℕ)) (fun _ => (1 : ℕ)) (fun _ => (2 : ℕ))) ∧
    ¬ IsSymmetricProduct (𝟭 (SingleObj ℕ)) (𝟭 (SingleObj ℕ)) (𝟭 (SingleObj ℕ))
      (𝟭 (SingleObj ℕ)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (T := PUnit.{1}) (S := fun _ _ => PEmpty.{1}) (B := PUnit.{1}) id id
      (fun _ => SingleObj.star ℕ) (fun _ => SingleObj.star ℕ) (fun _ => SingleObj.star ℕ)
      (fun s => s.elim) (fun s => s.elim) (fun s => s.elim)
      (fun _ => (2 : ℕ)) (fun _ => (2 : ℕ)) (fun _ => (1 : ℕ)) :=
  ⟨fun h => absurd ((isSymmetricProduct_id_singleObj_nat_iff 1 2 2).1 h) (by decide),
    fun h => absurd ((isSymmetricProduct_id_singleObj_nat_iff 2 1 2).1 h) (by decide),
    fun h => absurd ((isSymmetricProduct_id_singleObj_nat_iff 2 2 1).1 h) (by decide)⟩

end SymmetricProduct

section SymmetricProductBraided

variable {V : Type*} [Category V] [MonoidalCategory V] [BraidedCategory V]

/-- A family of tensor products in a braided monoidal category, with the braiding: the
statement that tests compare the relation `TensorCat.TCPresentation.IsSymmetricProduct`
with. There is one family of isomorphisms `φ x` from `F x ⊗ G x` to `K x` under which every
`Km s` is the tensor product of `Fm s` and `Gm s`, and every `Kb β` is the braiding of
`F (l β)` and `G (l β)` followed by the tensor product of `Fb β` and `Gb β`. -/
def IsBraidedTensorFamily {T : Type*} {S : T → T → Type*} {B : Type*} (l r : B → T)
    (F G K : T → V) (Fm : ∀ {x x' : T}, S x x' → (F x ⟶ F x'))
    (Gm : ∀ {x x' : T}, S x x' → (G x ⟶ G x')) (Km : ∀ {x x' : T}, S x x' → (K x ⟶ K x'))
    (Fb : ∀ β : B, G (l β) ⟶ F (r β)) (Gb : ∀ β : B, F (l β) ⟶ G (r β))
    (Kb : ∀ β : B, K (l β) ⟶ K (r β)) : Prop :=
  ∃ φ : ∀ x, F x ⊗ G x ≅ K x,
    (∀ {x x' : T} (s : S x x'), (Fm s ⊗ₘ Gm s) ≫ (φ x').hom = (φ x).hom ≫ Km s) ∧
      ∀ β : B, (β_ (F (l β)) (G (l β))).hom ≫ (Fb β ⊗ₘ Gb β) ≫ (φ (r β)).hom =
        (φ (l β)).hom ≫ Kb β

/-- The relation in a braided monoidal category `V`. The tensor product diagrams of `V`
(`TensorCat.ProductDiagram`: two objects, a third object and an isomorphism from the tensor
product of the first two to the third) have three functors to `V` and the exchange of the
first two objects, which composes the isomorphism with the braiding. With these functors,
labelled objects and morphisms form a symmetric product exactly when they form a family of
tensor products, with the braiding: every `K x` is the tensor product of `F x` and `G x`,
every `Km s` the tensor product of `Fm s` and `Gm s`, and every `Kb β` the braiding followed
by the tensor product of `Fb β` and `Gb β`, through one family of isomorphisms. -/
theorem isSymmetricProduct_productDiagram_iff {T : Type*} {S : T → T → Type*} {B : Type*}
    (l r : B → T) (F G K : T → V) (Fm : ∀ {x x' : T}, S x x' → (F x ⟶ F x'))
    (Gm : ∀ {x x' : T}, S x x' → (G x ⟶ G x')) (Km : ∀ {x x' : T}, S x x' → (K x ⟶ K x'))
    (Fb : ∀ β : B, G (l β) ⟶ F (r β)) (Gb : ∀ β : B, F (l β) ⟶ G (r β))
    (Kb : ∀ β : B, K (l β) ⟶ K (r β)) :
    IsSymmetricProduct (ProductDiagram.fstFunctor V) (ProductDiagram.sndFunctor V)
        (ProductDiagram.prodFunctor V) (ProductDiagram.swapFunctor V) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) l r F G K Fm Gm Km Fb Gb Kb ↔
      IsBraidedTensorFamily l r F G K Fm Gm Km Fb Gb Kb := by
  constructor
  · rintro ⟨t, a, b, c, hnat, hflip⟩
    refine exists_iso_tensor_of_squares (h₁ := fun _ => rfl) (h₂ := fun _ => rfl)
      (h₃ := fun _ => rfl)
      (NatIso.ofComponents (fun p => p.iso) (fun u => (ProductDiagram.Hom.comm u).symm))
      (fun p => ?_) t a b c hnat hflip
    change (β_ p.fst p.snd).hom ≫ (eqToHom rfl ⊗ₘ eqToHom rfl) ≫
      ((β_ p.fst p.snd).inv ≫ p.iso.hom) ≫ eqToHom rfl = p.iso.hom
    simp
  · rintro ⟨φ, hnat, hflip⟩
    refine ⟨fun x => ⟨F x, G x, K x, φ x⟩, fun x => Iso.refl _, fun x => Iso.refl _,
      fun x => Iso.refl _, fun {x x'} s => ⟨⟨Fm s, Gm s, Km s, (hnat s).symm⟩, ?_, ?_, ?_⟩,
      fun β => ⟨⟨Fb β, Gb β, Kb β, ?_⟩, ?_, ?_, ?_⟩⟩
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 (hflip β).symm)
    · exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm
    · exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm
    · exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm

/-- A symmetry that is not an identity. In the tensor product diagrams of sets, with the set
of truth values as both factors and its square as the product, the exchange labelled by
identities on the factors and by the exchange of the two entries of a pair is a symmetric
product, and the exchange labelled by the identity of the square is not: the relation sees
the braiding. -/
theorem isSymmetricProduct_productDiagram_bool :
    IsSymmetricProduct (ProductDiagram.fstFunctor (Type)) (ProductDiagram.sndFunctor (Type))
        (ProductDiagram.prodFunctor (Type)) (ProductDiagram.swapFunctor (Type)) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (T := PUnit.{1}) (S := fun _ _ => PEmpty.{1})
        (B := PUnit.{1}) id id (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool)
        (fun s => s.elim) (fun s => s.elim) (fun s => s.elim) (fun _ => 𝟙 Bool)
        (fun _ => 𝟙 Bool) (fun _ => ↾fun p : Bool × Bool => (p.2, p.1)) ∧
      ¬ IsSymmetricProduct (ProductDiagram.fstFunctor (Type)) (ProductDiagram.sndFunctor (Type))
        (ProductDiagram.prodFunctor (Type)) (ProductDiagram.swapFunctor (Type)) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (T := PUnit.{1}) (S := fun _ _ => PEmpty.{1})
        (B := PUnit.{1}) id id (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool)
        (fun s => s.elim) (fun s => s.elim) (fun s => s.elim) (fun _ => 𝟙 Bool)
        (fun _ => 𝟙 Bool) (fun _ => 𝟙 (Bool × Bool)) := by
  constructor
  · refine (isSymmetricProduct_productDiagram_iff (V := Type) (T := PUnit.{1})
      (S := fun _ _ => PEmpty.{1}) (B := PUnit.{1}) id id (fun _ => Bool) (fun _ => Bool)
      (fun _ => Bool × Bool) (fun s => s.elim) (fun s => s.elim) (fun s => s.elim)
      (fun _ => 𝟙 Bool) (fun _ => 𝟙 Bool) (fun _ => ↾fun p : Bool × Bool => (p.2, p.1))).2
      ⟨fun _ => Iso.refl _, fun s => s.elim, fun _ => ?_⟩
    ext ⟨x, y⟩ <;> rfl
  · intro h
    obtain ⟨φ, -, hflip⟩ := (isSymmetricProduct_productDiagram_iff (V := Type) (T := PUnit.{1})
      (S := fun _ _ => PEmpty.{1}) (B := PUnit.{1}) id id (fun _ => Bool) (fun _ => Bool)
      (fun _ => Bool × Bool) (fun s => s.elim) (fun s => s.elim) (fun s => s.elim)
      (fun _ => 𝟙 Bool) (fun _ => 𝟙 Bool) (fun _ => 𝟙 (Bool × Bool))).1 h
    have h₀ := hflip PUnit.unit
    rw [tensorHom_id, MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id] at h₀
    have h₁ : (β_ Bool Bool).hom = 𝟙 _ :=
      (cancel_mono (φ PUnit.unit).hom).1 (h₀.trans (Category.id_comp _).symm)
    have h₂ : (β_ Bool Bool).hom (true, false) = (𝟙 (Bool ⊗ Bool : Type)) (true, false) := by
      rw [h₁]
    have h₃ : ((false, true) : Bool × Bool) = (true, false) := h₂
    exact absurd h₃ (by decide)

end SymmetricProductBraided

section FamilyMember

/-- The space of arrows in the first direction of a complete fold Segal space is complete. -/
theorem isCompleteNFoldSegal_arrows {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 1)}
    (h : IsCompleteNFoldSegal X) : IsCompleteNFoldSegal (X.curry.obj (op ⦋1⦌)) :=
  ⟨h.1.curry_obj _, fun _ => h.2.1 _, fun i => (h.2.2 i.succ).curry_obj _⟩

/-- In a family of monoidal products every member is a monoidal product: when the value at
`⟨1⟩` is a complete fold Segal space, the three isomorphisms of the homotopy category make the
three images of an object over `⟨2⟩` equivalent to the labelled objects. -/
theorem IsSymmetricTensorFamily.isTensorObj {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)} {T : Type*} {S : T → T → Type*}
    {B : Type*} {l r : B → T} {F G K : T → (A.obj (1 : ℕ)).Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj}
    {Fb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (G (l β)) (F (r β))).Obj}
    {Gb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (F (l β)) (G (r β))).Obj}
    {Kb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (K (l β)) (K (r β))).Obj}
    (h : IsSymmetricTensorFamily A l r F G K Fm Gm Km Fb Gb Kb)
    (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ))) (τ : T) : IsTensorObj A (F τ) (G τ) (K τ) := by
  obtain ⟨-, t, a, b, c, -⟩ := h
  exact ⟨(t τ).as, isEquivalentObj_of_hoCat_iso hA (a τ), isEquivalentObj_of_hoCat_iso hA (b τ),
    isEquivalentObj_of_hoCat_iso hA (c τ)⟩

end FamilyMember

/-- Homotopy discreteness sees more than path components: of two connected simplicial sets, the
interval is homotopy discrete and the nerve of a non-trivial group is not. -/
theorem isHomotopyDiscrete_stdSimplex_one_and_not_nerve (G : Type w) [Group G] [Nontrivial G] :
    IsHomotopyDiscrete (Δ[1] : SSet.{w}) ∧ ¬ IsHomotopyDiscrete (nerve (SingleObj G)) := by
  constructor
  · have hpt : Limits.IsTerminal ((SimplicialObject.const (Type w)).obj PUnit.{w + 1}) :=
      Limits.IsTerminal.ofUniqueHom (fun X => discreteHomEquiv.symm fun _ => PUnit.unit)
        fun X m => discreteHomEquiv.injective (Subsingleton.elim _ _)
    exact ⟨PUnit, _, isWeakEquivalence_stdSimplex_one_from.comp
      (isWeakEquivalence_of_isIso (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso hpt).hom)⟩
  · rintro ⟨S, a, ha⟩
    exact not_isWeakEquivalence_nerve_singleObj_to_discrete G a ha

namespace TCPresentation

variable [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (L : TCPresentation k A)

/-- In a presentation, every 3-morphism between the 2-morphisms of two bimodule functors lies
in the path component of the 3-morphism of exactly one bimodule transformation. -/
theorem existsUnique_three {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D}
    {f g : M ⟶ N}
    (x : ((twoHom (A.obj (1 : ℕ)) (L.one M) (L.one N)).homSpace
      (L.two f) (L.two g)).Obj) :
    ∃! η : f ⟶ g,
      IsEquivalentObj
        ((twoHom (A.obj (1 : ℕ)) (L.one M) (L.one N)).homSpace
          (L.two f) (L.two g)) (L.three η) x := by
  obtain ⟨η, hη⟩ := L.three_surjective x
  refine ⟨η, hη, fun θ hθ => L.three_injective θ η ?_⟩
  exact Eq.trans hθ (Eq.symm hη)

/-- In a presentation every object of `(A.obj (1 : ℕ))` is joined by an invertible arrow to the object of
some finite tensor category. -/
theorem exists_isInvertibleArrow_obj (x : (A.obj (1 : ℕ)).Obj) :
    ∃ (C : FinTensorCat.{w, w, w + 1} k) (u : ((A.obj (1 : ℕ)).homSpace (L.obj C) x).Obj),
      IsInvertibleArrow (A.obj (1 : ℕ)) u := by
  obtain ⟨C, hC⟩ := L.obj_essSurj x
  exact ⟨C, exists_isInvertibleArrow_of_isEquivalentObj L.complete hC⟩

/-- In a presentation, bimodule categories with equivalent 1-morphisms are joined by a bimodule
functor whose 2-morphism is invertible. -/
theorem exists_isInvertibleArrow_two {C D : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k C D}
    (h : IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (L.obj C) (L.obj D)) (L.one M) (L.one N)) :
    ∃ f : M ⟶ N, IsInvertibleArrow (oneHom (A.obj (1 : ℕ)) (L.obj C) (L.obj D)) (L.two f) := by
  have hX := isCompleteNFoldSegal_homSpace L.complete (L.obj C) (L.obj D)
  obtain ⟨u, v, h1, h2⟩ := exists_isInvertibleArrow_of_isEquivalentObj hX h
  obtain ⟨f, hf⟩ := L.two_essSurj u
  exact ⟨f, v, h1.of_isEquivalentObj hX hf.symm (IsEquivalentObj.refl _ _)
      (IsEquivalentObj.refl _ _),
    h2.of_isEquivalentObj hX (IsEquivalentObj.refl _ _) hf.symm (IsEquivalentObj.refl _ _)⟩

/-- In a presentation the space of 3-morphisms between the 2-morphisms of two bimodule functors
is weakly equivalent to the discrete set of bimodule transformations between them: it is
homotopy discrete and its path components are labelled by them bijectively. -/
theorem exists_isWeakEquivalence_three {C D : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k C D} (f g : M ⟶ N) :
    ∃ (S : Type w)
      (φ : ((twoHom (A.obj (1 : ℕ)) (L.one M) (L.one N)).homSpace (L.two f) (L.two g)).core ⟶ discrete.obj S),
      IsWeakEquivalence φ ∧ Nonempty ((f ⟶ g) ≃ S) := by
  obtain ⟨S, φ, hφ⟩ := L.three_discrete f g
  refine ⟨S, φ, hφ, ⟨Equiv.ofBijective
    (fun η : f ⟶ g => π₀DiscreteEquiv S (SSet.mapπ₀ φ (SSet.π₀.mk (L.three η)))) ?_⟩⟩
  refine ((π₀DiscreteEquiv S).bijective.comp
    (IsWeakEquivalence.bijective_mapπ₀ hφ)).comp ⟨fun η θ h => ?_, fun c => ?_⟩
  · exact L.three_injective η θ h
  · induction c with
    | _ x => exact L.three_surjective x

/-- In a presentation, the 2-morphism of a composite of bimodule functors is a composite of
their 2-morphisms. -/
theorem two_comp {C D : FinTensorCat.{w, w, w + 1} k} {M N Q : FinBimodCat k C D} (f : M ⟶ N)
    (g : N ⟶ Q) :
    IsCompositeArrow (oneHom (A.obj (1 : ℕ)) (L.obj C) (L.obj D)) (L.two f) (L.two g) (L.two (f ≫ g)) :=
  TCPresentation.IsNaturalComposite.exists_isEquivalentObj (L.three_hcomp M N Q) (f, g)

/-- In a presentation a transformation whose 3-morphism is equivalent to the identity
3-morphism of the 2-morphism of a bimodule functor `f` is the identity transformation of
`f`. -/
theorem eq_id_of_isEquivalentObj_idHom {C D : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k C D} {f : M ⟶ N} (η : f ⟶ f)
    (h : IsEquivalentObj
      ((twoHom (A.obj (1 : ℕ)) (L.one M) (L.one N)).homSpace
        (L.two f) (L.two f)) (L.three η)
      ((twoHom (A.obj (1 : ℕ)) (L.one M) (L.one N)).idHom (L.two f))) :
    η = 𝟙 f :=
  L.three_injective η (𝟙 f) (Eq.trans h (Eq.symm (L.three_id f)))

/-- In a presentation isomorphic bimodule functors have equivalent 2-morphisms: the
3-morphisms of the two transformations of an isomorphism are inverse to each other. -/
theorem isEquivalentObj_two_of_iso {C D : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k C D} {f g : M ⟶ N} (e : f ≅ g) :
    IsEquivalentObj (twoHom (A.obj (1 : ℕ)) (L.one M) (L.one N))
      (L.two f) (L.two g) := by
  have hX := isCompleteNFoldSegal_homSpace
    (isCompleteNFoldSegal_homSpace L.complete (L.obj C) (L.obj D)) (L.one M) (L.one N)
  refine isEquivalentObj_of_isInvertibleArrow (f := L.three e.hom) ⟨L.three e.inv, ?_, ?_⟩
  · have h := L.three_comp e.hom e.inv
    rw [e.hom_inv_id] at h
    obtain ⟨t, h1, h2, h3⟩ := h
    exact ⟨t, h1, h2, isEquivalentObj_trans_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hX _ _) h3 (L.three_id f)⟩
  · have h := L.three_comp e.inv e.hom
    rw [e.inv_hom_id] at h
    obtain ⟨t, h1, h2, h3⟩ := h
    exact ⟨t, h1, h2, isEquivalentObj_trans_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hX _ _) h3 (L.three_id g)⟩

/-- Conversely bimodule functors with equivalent 2-morphisms are isomorphic: an invertible 3-morphism
between the 2-morphisms and its inverse come from transformations that are inverse to each other.
So the law `TensorCat.TCPresentation.two_equiv_iff` follows from the laws for 3-morphisms. -/
theorem nonempty_iso_of_isEquivalentObj_two {C D : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k C D} {f g : M ⟶ N}
    (h : IsEquivalentObj (twoHom (A.obj (1 : ℕ)) (L.one M) (L.one N)) (L.two f) (L.two g)) :
    Nonempty (f ≅ g) := by
  have hX := isCompleteNFoldSegal_homSpace
    (isCompleteNFoldSegal_homSpace L.complete (L.obj C) (L.obj D)) (L.one M) (L.one N)
  obtain ⟨u, v, h₁, h₂⟩ := exists_isInvertibleArrow_of_isEquivalentObj hX h
  obtain ⟨η, hη⟩ := L.three_surjective u
  obtain ⟨θ, hθ⟩ := L.three_surjective v
  exact ⟨⟨η, θ, L.eq_id_of_isEquivalentObj_idHom _ (isEquivalentObj_of_isCompositeArrow_of_complete
      hX (L.three_comp η θ) (h₁.of_isEquivalentObj hX hη.symm hθ.symm (.refl _ _))),
    L.eq_id_of_isEquivalentObj_idHom _ (isEquivalentObj_of_isCompositeArrow_of_complete hX
      (L.three_comp θ η) (h₂.of_isEquivalentObj hX hθ.symm hη.symm (.refl _ _)))⟩⟩

/-- In a presentation equivalent bimodule categories have equivalent 1-morphisms: the
2-morphisms of the two functors of an equivalence are inverse to each other, because the
2-morphisms of their composites are those of functors isomorphic to identity functors. -/
theorem isEquivalentObj_one_of_equivalence {C D : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k C D} (e : Bicategory.Equivalence M N) :
    IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (L.obj C) (L.obj D)) (L.one M) (L.one N) := by
  have hX := isCompleteNFoldSegal_homSpace L.complete (L.obj C) (L.obj D)
  refine isEquivalentObj_of_isInvertibleArrow (f := L.two e.hom) ⟨L.two e.inv, ?_, ?_⟩
  · obtain ⟨t, h1, h2, h3⟩ := L.two_comp e.hom e.inv
    refine ⟨t, h1, h2, isEquivalentObj_trans_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hX _ _) h3 ?_⟩
    exact isEquivalentObj_trans_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX _ _)
      (L.isEquivalentObj_two_of_iso e.unit.symm) (L.two_id M)
  · obtain ⟨t, h1, h2, h3⟩ := L.two_comp e.inv e.hom
    refine ⟨t, h1, h2, isEquivalentObj_trans_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hX _ _) h3 ?_⟩
    exact isEquivalentObj_trans_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX _ _)
      (L.isEquivalentObj_two_of_iso e.counit) (L.two_id N)

/-- In a presentation, composition with the identity bimodule category of the source labels
composition with an identity arrow: `one M` is a composite of the 1-morphism of the identity
bimodule category and `one M`. -/
theorem isCompositeArrow_one_regular_left {C D : FinTensorCat.{w, w, w + 1} k}
    (M : FinBimodCat k C D) :
    IsCompositeArrow (A.obj (1 : ℕ)) (L.one (FinBimodCat.regular C)) (L.one M) (L.one M) :=
  (isCompositeArrow_idHom_left L.complete (L.one M)).of_isEquivalentObj L.complete
    (L.one_regular C).symm (IsEquivalentObj.refl _ _) (IsEquivalentObj.refl _ _)

/-- In a presentation, whiskering bimodule transformations on the right by a bimodule functor
`g` is whiskering in `(A.obj (1 : ℕ))`: the 2-morphisms of the functors `f ≫ g` with the 3-morphisms of
the whiskered transformations `η ▷ g` are natural composites of the 2-morphisms of the
functors `f`, with the 3-morphisms of the transformations `η`, and the 2-morphism of `g`,
with the 3-morphism of its identity transformation. -/
theorem isNaturalComposite_whiskerRight {C D : FinTensorCat.{w, w, w + 1} k}
    (M : FinBimodCat k C D) {N Q : FinBimodCat k C D} (g : N ⟶ Q) :
    IsNaturalComposite
      ((oneHom (A.obj (1 : ℕ)) (L.obj C) (L.obj D)).compFirst (L.one M) (L.one N) (L.one Q))
      ((oneHom (A.obj (1 : ℕ)) (L.obj C) (L.obj D)).compSecond (L.one M) (L.one N) (L.one Q))
      ((oneHom (A.obj (1 : ℕ)) (L.obj C) (L.obj D)).compComposite (L.one M) (L.one N) (L.one Q))
      (T := M ⟶ N) (S := fun f f' => f ⟶ f')
      (fun f => L.two f) (fun _ => L.two g) (fun f => L.two (f ≫ g))
      (fun η => L.three η) (fun _ => L.three (𝟙 g)) (fun η => L.three (η ▷ g)) := by
  have h := TCPresentation.IsNaturalComposite.comap (L.three_hcomp M N Q) (fun f => (f, g)) (fun η => (η, 𝟙 g))
  have e : ∀ {f f' : M ⟶ N} (η : f ⟶ f'), (η ▷ g) ≫ (f' ◁ 𝟙 g) = η ▷ g := fun η => by
    rw [Bicategory.whiskerLeft_id, Category.comp_id]
  simp only [e] at h
  exact h

/-- In a presentation, whiskering bimodule transformations on the left by a bimodule functor
`f` is whiskering in `(A.obj (1 : ℕ))`: the 2-morphisms of the functors `f ≫ g` with the 3-morphisms of
the whiskered transformations `f ◁ θ` are natural composites of the 2-morphism of `f`, with
the 3-morphism of its identity transformation, and the 2-morphisms of the functors `g`,
with the 3-morphisms of the transformations `θ`. -/
theorem isNaturalComposite_whiskerLeft {C D : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k C D} (f : M ⟶ N) (Q : FinBimodCat k C D) :
    IsNaturalComposite
      ((oneHom (A.obj (1 : ℕ)) (L.obj C) (L.obj D)).compFirst (L.one M) (L.one N) (L.one Q))
      ((oneHom (A.obj (1 : ℕ)) (L.obj C) (L.obj D)).compSecond (L.one M) (L.one N) (L.one Q))
      ((oneHom (A.obj (1 : ℕ)) (L.obj C) (L.obj D)).compComposite (L.one M) (L.one N) (L.one Q))
      (T := N ⟶ Q) (S := fun g g' => g ⟶ g')
      (fun _ => L.two f) (fun g => L.two g) (fun g => L.two (f ≫ g))
      (fun _ => L.three (𝟙 f)) (fun θ => L.three θ) (fun θ => L.three (f ◁ θ)) := by
  have h := TCPresentation.IsNaturalComposite.comap (L.three_hcomp M N Q) (fun g => (f, g)) (fun θ => (𝟙 f, θ))
  have e : ∀ {g g' : N ⟶ Q} (θ : g ⟶ g'), (𝟙 f ▷ g) ≫ (f ◁ θ) = f ◁ θ := fun θ => by
    rw [Bicategory.id_whiskerRight, Category.id_comp]
  simp only [e] at h
  exact h

/-- In a presentation, the 1-morphism of a composite of bimodule categories, their relative
Deligne tensor product, is a composite of their 1-morphisms. -/
theorem one_composite {B C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k B C}
    {N : FinBimodCat k C D} {Q : FinBimodCat k B D} (c : FinBimodCat.Composite M N Q) :
    IsCompositeArrow (A.obj (1 : ℕ)) (L.one M) (L.one N) (L.one Q) :=
  (L.composite B C D).exists_isEquivalentObj ⟨M, N, Q, c⟩

include L in
/-- When a presentation exists, any two composites of the same bimodule categories, two relative
Deligne tensor products of them, are equivalent bimodule categories: their 1-morphisms are
composites of the same two arrows of a complete 3-fold Segal space, so they are equivalent,
and the presentation reflects equivalences. -/
theorem nonempty_equivalence_of_composite {B C D : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k B C} {N : FinBimodCat k C D} {Q Q' : FinBimodCat k B D}
    (c : FinBimodCat.Composite M N Q) (c' : FinBimodCat.Composite M N Q') :
    Nonempty (Bicategory.Equivalence Q Q') :=
  L.one_equiv_iff.1 (isEquivalentObj_of_isCompositeArrow_of_complete L.complete (L.one_composite c)
    (L.one_composite c'))

include L in
/-- The coherence of a presentation is that of a complete 3-fold Segal space, and it makes the
relative Deligne tensor product associative: if `P` and `R` are composites of `M`, `N` and of
`P`, `S`, and `Q` and `R'` composites of `N`, `S` and of `M`, `Q`, then `R` and `R'` are
equivalent bimodule categories. -/
theorem nonempty_equivalence_of_composite_assoc {B C D E : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k B C} {N : FinBimodCat k C D} {S : FinBimodCat k D E}
    {P : FinBimodCat k B D} {Q : FinBimodCat k C E} {R R' : FinBimodCat k B E}
    (hP : FinBimodCat.Composite M N P) (hR : FinBimodCat.Composite P S R)
    (hQ : FinBimodCat.Composite N S Q) (hR' : FinBimodCat.Composite M Q R') :
    Nonempty (Bicategory.Equivalence R R') := by
  have hX := L.complete
  have e : ∀ {a b : (A.obj (1 : ℕ)).Obj} (f g : ((A.obj (1 : ℕ)).homSpace a b).Obj), _ := fun
    {a b} => isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX a b)
  obtain ⟨tP, p1, p2, p3⟩ := L.one_composite hP
  obtain ⟨tR, r1, r2, r3⟩ := L.one_composite hR
  obtain ⟨tQ, q1, q2, q3⟩ := L.one_composite hQ
  obtain ⟨tR', r1', r2', r3'⟩ := L.one_composite hR'
  refine L.one_equiv_iff.1 ((e _ _).2 ?_)
  have := π₀_mk_compComposite_assoc hX.1 tP tR tQ tR'
    (((e _ _).1 r1).trans ((e _ _).1 p3).symm) (((e _ _).1 p2).trans ((e _ _).1 q1).symm)
    (((e _ _).1 r2).trans ((e _ _).1 q2).symm) (((e _ _).1 r1').trans ((e _ _).1 p1).symm)
    (((e _ _).1 r2').trans ((e _ _).1 q3).symm)
  exact ((e _ _).1 r3).symm.trans (this.symm.trans ((e _ _).1 r3'))

/-- In a presentation, the invertible arrow that the completeness of `(A.obj (1 : ℕ))` gives between the
objects of two finite tensor categories with equivalent objects is, up to equivalence, the
1-morphism of a bimodule category `M`, and a bimodule category `N` in the other direction
gives a 1-morphism that composes with that of `M`, in both orders, to the identity
1-morphisms. -/
theorem exists_one_isEquivalentObj {C D : FinTensorCat.{w, w, w + 1} k}
    (h : IsEquivalentObj (A.obj (1 : ℕ)) (L.obj C) (L.obj D)) :
    ∃ (M : FinBimodCat k C D) (N : FinBimodCat k D C),
      IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (L.obj C) (L.obj D)) (L.one M)
          (exists_isInvertibleArrow_of_isEquivalentObj L.complete h).choose ∧
        IsCompositeArrow (A.obj (1 : ℕ)) (L.one M) (L.one N) ((A.obj (1 : ℕ)).idHom (L.obj C)) ∧
          IsCompositeArrow (A.obj (1 : ℕ)) (L.one N) (L.one M)
            ((A.obj (1 : ℕ)).idHom (L.obj D)) := by
  obtain ⟨g, h1, h2⟩ := (exists_isInvertibleArrow_of_isEquivalentObj L.complete h).choose_spec
  obtain ⟨M, hM⟩ := L.one_essSurj (exists_isInvertibleArrow_of_isEquivalentObj L.complete h).choose
  obtain ⟨N, hN⟩ := L.one_essSurj g
  exact ⟨M, N, hM, h1.of_isEquivalentObj L.complete hM.symm hN.symm (IsEquivalentObj.refl _ _),
    h2.of_isEquivalentObj L.complete hN.symm hM.symm (IsEquivalentObj.refl _ _)⟩

/-- In a presentation, finite tensor categories with equivalent objects are Morita equivalent
already by the identity and composition laws and the law for 1-morphisms: these give
bimodule categories `M` and `N` between them, one in each direction, such that every
composite of `M` and `N`, a relative Deligne tensor product of them, is equivalent to the
identity bimodule category of the first, and every composite of `N` and `M` to that of the
second. -/
theorem exists_forall_composite_equivalence_regular {C D : FinTensorCat.{w, w, w + 1} k}
    (h : IsEquivalentObj (A.obj (1 : ℕ)) (L.obj C) (L.obj D)) :
    ∃ (M : FinBimodCat k C D) (N : FinBimodCat k D C),
      (∀ P : FinBimodCat k C C, FinBimodCat.Composite M N P →
        Nonempty (Bicategory.Equivalence P (FinBimodCat.regular C))) ∧
        ∀ Q : FinBimodCat k D D, FinBimodCat.Composite N M Q →
          Nonempty (Bicategory.Equivalence Q (FinBimodCat.regular D)) := by
  obtain ⟨M, N, -, h1, h2⟩ := L.exists_one_isEquivalentObj h
  replace h1 := h1.of_isEquivalentObj L.complete (IsEquivalentObj.refl _ _)
    (IsEquivalentObj.refl _ _) (L.one_regular C).symm
  replace h2 := h2.of_isEquivalentObj L.complete (IsEquivalentObj.refl _ _)
    (IsEquivalentObj.refl _ _) (L.one_regular D).symm
  exact ⟨M, N, fun P c => L.one_equiv_iff.1 (isEquivalentObj_of_isCompositeArrow_of_complete
      L.complete (L.one_composite c) h1),
    fun Q c => L.one_equiv_iff.1 (isEquivalentObj_of_isCompositeArrow_of_complete
      L.complete (L.one_composite c) h2)⟩

/-- In a presentation the identity and composition laws alone make the 1-morphisms of inverse
bimodule categories inverse arrows, so that Morita equivalent tensor categories have
equivalent objects. -/
theorem isInvertibleArrow_one_of_composite {C D : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k C D} {N : FinBimodCat k D C}
    (c : FinBimodCat.Composite M N (FinBimodCat.regular C))
    (c' : FinBimodCat.Composite N M (FinBimodCat.regular D)) :
    IsInvertibleArrow (A.obj (1 : ℕ)) (L.one M) :=
  ⟨L.one N,
    (L.one_composite c).of_isEquivalentObj L.complete (IsEquivalentObj.refl _ _)
      (IsEquivalentObj.refl _ _) (L.one_regular C),
    (L.one_composite c').of_isEquivalentObj L.complete (IsEquivalentObj.refl _ _)
      (IsEquivalentObj.refl _ _) (L.one_regular D)⟩

/-- In a presentation the 1-morphism of a bimodule category that is inverse on both sides joins
the objects of two finite tensor categories with equivalent objects. -/
theorem exists_isInvertibleArrow_one {C D : FinTensorCat.{w, w, w + 1} k}
    (h : IsEquivalentObj (A.obj (1 : ℕ)) (L.obj C) (L.obj D)) :
    ∃ M : FinBimodCat k C D, IsInvertibleArrow (A.obj (1 : ℕ)) (L.one M) := by
  obtain ⟨M, N, ⟨c⟩, ⟨c'⟩⟩ := L.obj_equiv_iff.1 h
  exact ⟨M, L.isInvertibleArrow_one_of_composite c c'⟩

/-- The Morita criterion for objects is what completeness gives: without using that law, the
objects of two finite tensor categories are equivalent exactly when the 1-morphism of some
bimodule category between them is invertible. -/
theorem isEquivalentObj_obj_iff_exists_isInvertibleArrow_one {C D : FinTensorCat.{w, w, w + 1} k} :
    IsEquivalentObj (A.obj (1 : ℕ)) (L.obj C) (L.obj D) ↔
      ∃ M : FinBimodCat k C D, IsInvertibleArrow (A.obj (1 : ℕ)) (L.one M) :=
  ⟨fun h =>
    let ⟨M, N, _, h1, h2⟩ := L.exists_one_isEquivalentObj h
    ⟨M, L.one N, h1, h2⟩,
    fun ⟨_, hM⟩ => isEquivalentObj_of_isInvertibleArrow hM⟩

/-- The law for composites of 3-morphisms along objects is stated for diagrams of one size and
holds for diagrams of any size: composites are natural for every induced diagram in the universes
`u₁` and `v₁`. -/
theorem three_composite_any_universe.{v₁, u₁} {B C D : FinTensorCat.{w, w, w + 1} k}
    {M M' : FinBimodCat k B C} {N N' : FinBimodCat k C D} {P P' : FinBimodCat k B D}
    {c : FinBimodCat.Composite M N P} {c' : FinBimodCat.Composite M' N' P'}
    {J : Type u₁} [Category.{v₁} J] {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')} {Φ₃ : J ⥤ (P ⟶ P')}
    (h : SubThreeCat.IsInducedDiagram c c' Φ₁ Φ₂ Φ₃) :
    IsNaturalComposite
      ((curryMap ((A.obj (1 : ℕ)).compFirst (L.obj B) (L.obj C) (L.obj D))).app (op ⦋1⦌))
      ((curryMap ((A.obj (1 : ℕ)).compSecond (L.obj B) (L.obj C) (L.obj D))).app (op ⦋1⦌))
      ((curryMap ((A.obj (1 : ℕ)).compComposite (L.obj B) (L.obj C) (L.obj D))).app (op ⦋1⦌))
      (T := J) (S := fun i j => i ⟶ j)
      (fun j => objMap (homSpaceArrow _ (L.one M) (L.one M')) (L.two (Φ₁.obj j)))
      (fun j => objMap (homSpaceArrow _ (L.one N) (L.one N')) (L.two (Φ₂.obj j)))
      (fun j => objMap (homSpaceArrow _ (L.one P) (L.one P')) (L.two (Φ₃.obj j)))
      (fun s => objMap (homSpaceMap (homSpaceArrow _ (L.one M) (L.one M')) _ _)
        (L.three (Φ₁.map s)))
      (fun s => objMap (homSpaceMap (homSpaceArrow _ (L.one N) (L.one N')) _ _)
        (L.three (Φ₂.map s)))
      (fun s => objMap (homSpaceMap (homSpaceArrow _ (L.one P) (L.one P')) _ _)
        (L.three (Φ₃.map s))) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨t, a, b, d, hinv, hnat⟩ :=
    L.three_composite (SubThreeCat.InducedTriple.isInducedDiagram (c := c) (c' := c'))
  let Ψ : J → SubThreeCat.InducedTriple c c' := fun j =>
    ⟨Φ₁.obj j, Φ₂.obj j, Φ₃.obj j, e j, (he (𝟙 j)).1⟩
  exact ⟨fun j => t (Ψ j), fun j => a (Ψ j), fun j => b (Ψ j), fun j => d (Ψ j),
    fun j => hinv (Ψ j), fun {i j} s =>
      hnat (τ := Ψ i) (τ' := Ψ j) ⟨Φ₁.map s, Φ₂.map s, Φ₃.map s, he s⟩⟩

/-- In a presentation, composition with an identity 1-morphism on the left is the identity on
2-morphisms, naturally: with the composites given by the left unit laws, the 1-morphisms of
the bimodule categories `M` from `B` to `C`, with the 2-morphisms of the bimodule functors
`f`, are natural composites of the 1-morphism of the identity bimodule category of `B`,
with the 2-morphism of its identity functor, and themselves. -/
theorem isNaturalComposite_leftUnit (B C : FinTensorCat.{w, w, w + 1} k) :
    IsNaturalComposite ((A.obj (1 : ℕ)).compFirst (L.obj B) (L.obj B) (L.obj C))
      ((A.obj (1 : ℕ)).compSecond (L.obj B) (L.obj B) (L.obj C))
      ((A.obj (1 : ℕ)).compComposite (L.obj B) (L.obj B) (L.obj C))
      (T := FinBimodCat k B C) (S := fun M M' => M ⟶ M')
      (fun _ => L.one (FinBimodCat.regular B)) (fun M => L.one M) (fun M => L.one M)
      (fun _ => L.two (𝟙 (FinBimodCat.regular B))) (fun f => L.two f) (fun f => L.two f) :=
  (L.composite B B C).comap
    (fun M => ⟨FinBimodCat.regular B, M, M, FinBimodCat.Composite.leftUnit M⟩)
    (fun f => ⟨(𝟙 (FinBimodCat.regular B), f, f), FinBimodCat.Composite.isInduced_leftUnit f⟩)

/-- In a presentation, composition with an identity 1-morphism on the right is the identity
on 2-morphisms, naturally: with the composites given by the right unit laws, the
1-morphisms of the bimodule categories `M` from `B` to `C`, with the 2-morphisms of the
bimodule functors `f`, are natural composites of themselves and the 1-morphism of the
identity bimodule category of `C`, with the 2-morphism of its identity functor. -/
theorem isNaturalComposite_rightUnit (B C : FinTensorCat.{w, w, w + 1} k) :
    IsNaturalComposite ((A.obj (1 : ℕ)).compFirst (L.obj B) (L.obj C) (L.obj C))
      ((A.obj (1 : ℕ)).compSecond (L.obj B) (L.obj C) (L.obj C))
      ((A.obj (1 : ℕ)).compComposite (L.obj B) (L.obj C) (L.obj C))
      (T := FinBimodCat k B C) (S := fun M M' => M ⟶ M')
      (fun M => L.one M) (fun _ => L.one (FinBimodCat.regular C)) (fun M => L.one M)
      (fun f => L.two f) (fun _ => L.two (𝟙 (FinBimodCat.regular C))) (fun f => L.two f) :=
  (L.composite B C C).comap
    (fun M => ⟨M, FinBimodCat.regular C, M, FinBimodCat.Composite.rightUnit M⟩)
    (fun f => ⟨(f, 𝟙 (FinBimodCat.regular C), f), FinBimodCat.Composite.isInduced_rightUnit f⟩)

/-- In a presentation, every 2-morphism of a diagram induced on composites is, in the spaces of
2-morphisms between two objects, a composite along an object of the 2-morphisms of the two
diagrams that induce it: some composition witness of 2-morphisms has the arrows under these
as its two sides and the arrow under it as its composite, up to equivalence. -/
theorem exists_isEquivalentObj_three_composite {B C D : FinTensorCat.{w, w, w + 1} k}
    {M M' : FinBimodCat k B C} {N N' : FinBimodCat k C D} {P P' : FinBimodCat k B D}
    {c : FinBimodCat.Composite M N P} {c' : FinBimodCat.Composite M' N' P'}
    {J : Type (w + 1)} [Category.{w + 1} J] {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')}
    {Φ₃ : J ⥤ (P ⟶ P')} (h : SubThreeCat.IsInducedDiagram c c' Φ₁ Φ₂ Φ₃) (j : J) :
    ∃ t : (((A.obj (1 : ℕ)).compSpace (L.obj B) (L.obj C) (L.obj D)).curry _⦋1⦌).Obj,
      IsEquivalentObj ((oneHom (A.obj (1 : ℕ)) (L.obj B) (L.obj C)).curry _⦋1⦌)
          (objMap ((curryMap ((A.obj (1 : ℕ)).compFirst (L.obj B) (L.obj C) (L.obj D))).app (op ⦋1⦌)) t)
          (objMap (homSpaceArrow _ (L.one M) (L.one M')) (L.two (Φ₁.obj j))) ∧
        IsEquivalentObj ((oneHom (A.obj (1 : ℕ)) (L.obj C) (L.obj D)).curry _⦋1⦌)
            (objMap ((curryMap ((A.obj (1 : ℕ)).compSecond (L.obj B) (L.obj C) (L.obj D))).app (op ⦋1⦌)) t)
            (objMap (homSpaceArrow _ (L.one N) (L.one N')) (L.two (Φ₂.obj j))) ∧
          IsEquivalentObj ((oneHom (A.obj (1 : ℕ)) (L.obj B) (L.obj D)).curry _⦋1⦌)
            (objMap ((curryMap ((A.obj (1 : ℕ)).compComposite (L.obj B) (L.obj C) (L.obj D))).app (op ⦋1⦌)) t)
            (objMap (homSpaceArrow _ (L.one P) (L.one P')) (L.two (Φ₃.obj j))) :=
  (L.three_composite h).exists_isEquivalentObj j

/-- In a presentation, composition with an identity 1-morphism on the left is the identity on
3-morphisms, naturally: with the composites given by the left unit laws, the 2-morphisms of
the bimodule functors `f` from `M` to `M'`, with the 3-morphisms of the bimodule
transformations between them, are natural composites, in the spaces of 2-morphisms between
two objects, of the identity 2-morphism of the identity 1-morphism of `B`, with its
identity 3-morphism, and themselves. -/
theorem isNaturalComposite_three_leftUnit {B C : FinTensorCat.{w, w, w + 1} k}
    (M M' : FinBimodCat k B C) :
    IsNaturalComposite ((curryMap ((A.obj (1 : ℕ)).compFirst (L.obj B) (L.obj B) (L.obj C))).app (op ⦋1⦌))
      ((curryMap ((A.obj (1 : ℕ)).compSecond (L.obj B) (L.obj B) (L.obj C))).app (op ⦋1⦌))
      ((curryMap ((A.obj (1 : ℕ)).compComposite (L.obj B) (L.obj B) (L.obj C))).app (op ⦋1⦌))
      (T := M ⟶ M') (S := fun f g => f ⟶ g)
      (fun _ => objMap (homSpaceArrow _ (L.one (FinBimodCat.regular B))
        (L.one (FinBimodCat.regular B))) (L.two (𝟙 (FinBimodCat.regular B))))
      (fun f => objMap (homSpaceArrow _ (L.one M) (L.one M')) (L.two f))
      (fun f => objMap (homSpaceArrow _ (L.one M) (L.one M')) (L.two f))
      (fun _ => objMap (homSpaceMap (homSpaceArrow _ (L.one (FinBimodCat.regular B))
        (L.one (FinBimodCat.regular B))) _ _) (L.three (𝟙 (𝟙 (FinBimodCat.regular B)))))
      (fun η => objMap (homSpaceMap (homSpaceArrow _ (L.one M) (L.one M')) _ _) (L.three η))
      (fun η => objMap (homSpaceMap (homSpaceArrow _ (L.one M) (L.one M')) _ _) (L.three η)) := by
  have h := L.three_composite (SubThreeCat.isInducedDiagram_leftUnit M M')
  dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.id_obj, Functor.id_map] at h
  exact h

/-- In a presentation, the 3-morphism of a bimodule transformation `γ` that is induced on
composites by `α` and `β`, through some isomorphisms, is a composite along an object of the
3-morphisms of `α` and `β`: in the spaces of 2-morphisms between two objects there are two
composition witnesses of 2-morphisms `t` and `t'`, invertible arrows from their sides and
composites to the 2-morphisms at the sources and at the targets of `α`, `β` and `γ`, and an
arrow from `t` to `t'` whose two sides and whose composite are carried by these invertible
arrows to the 3-morphisms of `α`, of `β` and of `γ`. -/
theorem exists_isCommutingSquare_three_composite {B C D : FinTensorCat.{w, w, w + 1} k}
    {M M' : FinBimodCat k B C} {N N' : FinBimodCat k C D} {P P' : FinBimodCat k B D}
    {c : FinBimodCat.Composite M N P} {c' : FinBimodCat.Composite M' N' P'}
    {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : P ⟶ P'} {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'}
    (h : ∃ e e', SubThreeCat.IsInducedTransformation c c' e e' α β γ) :
    ∃ (t t' : (((A.obj (1 : ℕ)).compSpace (L.obj B) (L.obj C) (L.obj D)).curry _⦋1⦌).Obj)
      (u : ((((A.obj (1 : ℕ)).compSpace (L.obj B) (L.obj C) (L.obj D)).curry _⦋1⦌).homSpace t t').Obj)
      (a : (((oneHom (A.obj (1 : ℕ)) (L.obj B) (L.obj C)).curry _⦋1⦌).homSpace
        (objMap ((curryMap ((A.obj (1 : ℕ)).compFirst (L.obj B) (L.obj C) (L.obj D))).app (op ⦋1⦌)) t)
        (objMap (homSpaceArrow _ (L.one M) (L.one M')) (L.two F))).Obj)
      (a' : (((oneHom (A.obj (1 : ℕ)) (L.obj B) (L.obj C)).curry _⦋1⦌).homSpace
        (objMap ((curryMap ((A.obj (1 : ℕ)).compFirst (L.obj B) (L.obj C) (L.obj D))).app (op ⦋1⦌)) t')
        (objMap (homSpaceArrow _ (L.one M) (L.one M')) (L.two F'))).Obj)
      (b : (((oneHom (A.obj (1 : ℕ)) (L.obj C) (L.obj D)).curry _⦋1⦌).homSpace
        (objMap ((curryMap ((A.obj (1 : ℕ)).compSecond (L.obj B) (L.obj C) (L.obj D))).app (op ⦋1⦌)) t)
        (objMap (homSpaceArrow _ (L.one N) (L.one N')) (L.two G))).Obj)
      (b' : (((oneHom (A.obj (1 : ℕ)) (L.obj C) (L.obj D)).curry _⦋1⦌).homSpace
        (objMap ((curryMap ((A.obj (1 : ℕ)).compSecond (L.obj B) (L.obj C) (L.obj D))).app (op ⦋1⦌)) t')
        (objMap (homSpaceArrow _ (L.one N) (L.one N')) (L.two G'))).Obj)
      (d : (((oneHom (A.obj (1 : ℕ)) (L.obj B) (L.obj D)).curry _⦋1⦌).homSpace
        (objMap ((curryMap ((A.obj (1 : ℕ)).compComposite (L.obj B) (L.obj C) (L.obj D))).app (op ⦋1⦌)) t)
        (objMap (homSpaceArrow _ (L.one P) (L.one P')) (L.two H))).Obj)
      (d' : (((oneHom (A.obj (1 : ℕ)) (L.obj B) (L.obj D)).curry _⦋1⦌).homSpace
        (objMap ((curryMap ((A.obj (1 : ℕ)).compComposite (L.obj B) (L.obj C) (L.obj D))).app (op ⦋1⦌)) t')
        (objMap (homSpaceArrow _ (L.one P) (L.one P')) (L.two H'))).Obj),
      (IsInvertibleArrow _ a ∧ IsInvertibleArrow _ a' ∧ IsInvertibleArrow _ b ∧
        IsInvertibleArrow _ b' ∧ IsInvertibleArrow _ d ∧ IsInvertibleArrow _ d') ∧
      IsCommutingSquare _ (objMap (homSpaceMap _ t t') u) a' a
        (objMap (homSpaceMap (homSpaceArrow _ (L.one M) (L.one M')) _ _) (L.three α)) ∧
      IsCommutingSquare _ (objMap (homSpaceMap _ t t') u) b' b
        (objMap (homSpaceMap (homSpaceArrow _ (L.one N) (L.one N')) _ _) (L.three β)) ∧
      IsCommutingSquare _ (objMap (homSpaceMap _ t t') u) d' d
        (objMap (homSpaceMap (homSpaceArrow _ (L.one P) (L.one P')) _ _) (L.three γ)) := by
  have hd := (SubThreeCat.isInducedDiagram_mk₁_iff (c := c) (c' := c') α β γ).2 h
  have hn := L.three_composite
    (hd.comp (ULiftHomULiftCategory.equiv.{w + 1, w + 1} (Fin 2)).inverse)
  obtain ⟨t, a, b, d, hinv, hnat⟩ := hn
  obtain ⟨u, h1, h2, h3⟩ := hnat
    ((ULiftHomULiftCategory.equiv.{w + 1, w + 1} (Fin 2)).functor.map
      (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  exact ⟨_, _, u, a _, a _, b _, b _, d _, d _,
    ⟨(hinv _).1, (hinv _).1, (hinv _).2.1, (hinv _).2.1, (hinv _).2.2, (hinv _).2.2⟩,
    h1, h2, h3⟩

/-- In a presentation, composition along an object is labelled for all 2-morphisms and all
3-morphisms between two pairs of composable 1-morphisms at once: for presentations `c` and
`c'` of two composites there is a functor `Φ₃` from the pairs of a 2-morphism `M ⟶ M'` and a
2-morphism `N ⟶ N'` to the 2-morphisms `P ⟶ P'`, induced on composites by the two
projections, so that composition along an object is a functor of the pair; and in the spaces
of 2-morphisms between two objects, the 2-morphisms of the functors `Φ₃ (F, G)`, with the
3-morphisms of the transformations `Φ₃ (α, β)`, are natural composites of the 2-morphisms of
the functors `F`, with the 3-morphisms of the transformations `α`, and the 2-morphisms of
the functors `G`, with the 3-morphisms of the transformations `β`. -/
theorem exists_isNaturalComposite_three_prod {B C D : FinTensorCat.{w, w, w + 1} k}
    {M M' : FinBimodCat k B C} {N N' : FinBimodCat k C D} {P P' : FinBimodCat k B D}
    (c : FinBimodCat.Composite M N P) (c' : FinBimodCat.Composite M' N' P') :
    ∃ Φ₃ : (M ⟶ M') × (N ⟶ N') ⥤ (P ⟶ P'),
      SubThreeCat.IsInducedDiagram c c' (CategoryTheory.Prod.fst (M ⟶ M') (N ⟶ N'))
          (CategoryTheory.Prod.snd (M ⟶ M') (N ⟶ N')) Φ₃ ∧
        IsNaturalComposite
          ((curryMap ((A.obj (1 : ℕ)).compFirst (L.obj B) (L.obj C) (L.obj D))).app (op ⦋1⦌))
          ((curryMap ((A.obj (1 : ℕ)).compSecond (L.obj B) (L.obj C) (L.obj D))).app (op ⦋1⦌))
          ((curryMap ((A.obj (1 : ℕ)).compComposite (L.obj B) (L.obj C) (L.obj D))).app (op ⦋1⦌))
          (T := (M ⟶ M') × (N ⟶ N')) (S := fun p q => p ⟶ q)
          (fun p => objMap (homSpaceArrow _ (L.one M) (L.one M')) (L.two p.1))
          (fun p => objMap (homSpaceArrow _ (L.one N) (L.one N')) (L.two p.2))
          (fun p => objMap (homSpaceArrow _ (L.one P) (L.one P')) (L.two (Φ₃.obj p)))
          (fun s => objMap (homSpaceMap (homSpaceArrow _ (L.one M) (L.one M')) _ _)
            (L.three s.1))
          (fun s => objMap (homSpaceMap (homSpaceArrow _ (L.one N) (L.one N')) _ _)
            (L.three s.2))
          (fun s => objMap (homSpaceMap (homSpaceArrow _ (L.one P) (L.one P')) _ _)
            (L.three (Φ₃.map s))) := by
  obtain ⟨Φ₃, h, -⟩ := SubThreeCat.exists_isInducedDiagram_fst_snd c c'
  refine ⟨Φ₃, h, ?_⟩
  have h' := L.three_composite h
  dsimp only [CategoryTheory.Prod.fst_obj, CategoryTheory.Prod.snd_obj,
    CategoryTheory.Prod.fst_map, CategoryTheory.Prod.snd_map] at h'
  exact h'

end TCPresentation

namespace TCPresentation

variable [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (P : TCPresentation k A)

include P in
/-- A functor with a presentation is a symmetric monoidal 3-fold Segal space. -/
theorem symmetricMonoidal : IsSymmetricMonoidal A :=
  P.monoidal.1

include P in
/-- Every value of a functor with a presentation is a complete 3-fold Segal space. -/
theorem isCompleteNFoldSegal_obj (m : SegalGamma) : IsCompleteNFoldSegal (A.obj m) :=
  P.monoidal.2 m

/-- The symmetric monoidal structure that a presentation of `A` gives on the 3-fold Segal
space `A⟨1⟩`: the functor `A` itself. -/
def symmMonoidalStructure : SymmMonoidalStructure (A.obj (1 : ℕ)) where
  gamma := A
  isSymmetricMonoidalComplete := P.monoidal
  underlyingIso := Iso.refl _

/-- The symmetric monoidal structure that a presentation of `A` gives on `A⟨1⟩` has `A` as
its functor from `Γ`. -/
theorem symmMonoidalStructure_gamma : P.symmMonoidalStructure.gamma = A :=
  rfl

/-- The family of products of transformations gives the monoidal product of 3-morphisms,
with their sources and targets: when `γ` is a Deligne tensor product of `α` and `β`, some
morphism between two objects of the homotopy category of the space of 2-morphisms of `A⟨2⟩`
has images isomorphic, as morphisms, to the classes of `three α`, `three β` and `three γ`. -/
theorem exists_hom_three_product {C₁ C₂ C D₁ D₂ D : FinTensorCat.{w, w, w + 1} k}
    {M M' : FinBimodCat k C₁ D₁} {N N' : FinBimodCat k C₂ D₂}
    {TC : FinTensorCat.Product C₁ C₂ C} {TD : FinTensorCat.Product D₁ D₂ D}
    {Q Q' : FinBimodCat k C D} (E : FinBimodCat.ExternalProduct M N TC TD Q)
    (E' : FinBimodCat.ExternalProduct M' N' TC TD Q') {f f' : M ⟶ M'} {g g' : N ⟶ N'}
    {h h' : Q ⟶ Q'} {α : f ⟶ f'} {β : g ⟶ g'} {γ : h ⟶ h'}
    {i : SubThreeCat.ProductComparison E E' f g h}
    {i' : SubThreeCat.ProductComparison E E' f' g' h'}
    (hp : SubThreeCat.IsProductTransformation E E' i i' α β γ) :
    ∃ (p p' : hoCat ((A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj (2 : ℕ))) (u : p ⟶ p'),
      let Φ₁ := hoCat.map ((A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).map
        (SegalGamma.segalMorphism 2 0))
      let Φ₂ := hoCat.map ((A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).map
        (SegalGamma.segalMorphism 2 1))
      let Φ₃ := hoCat.map ((A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).map foldMorphism)
      Nonempty (Arrow.mk (Φ₁.map u) ≅ Arrow.mk (hoCat.homMk (objMap (homSpaceMap
          (doubleArrowMap (A.obj (1 : ℕ)) (P.one M) (P.one M')) _ _) (P.three α)))) ∧
        Nonempty (Arrow.mk (Φ₂.map u) ≅ Arrow.mk (hoCat.homMk (objMap (homSpaceMap
          (doubleArrowMap (A.obj (1 : ℕ)) (P.one N) (P.one N')) _ _) (P.three β)))) ∧
        Nonempty (Arrow.mk (Φ₃.map u) ≅ Arrow.mk (hoCat.homMk (objMap (homSpaceMap
          (doubleArrowMap (A.obj (1 : ℕ)) (P.one Q) (P.one Q')) _ _) (P.three γ)))) := by
  obtain ⟨-, t, a, b, c, hnat, -⟩ := P.product_three E E'
  obtain ⟨u, h₁, h₂, h₃⟩ := hnat
    (τ := ⟨f, g, h, i, SubThreeCat.isProductTransformation_id hp.1⟩)
    (τ' := ⟨f', g', h', i', SubThreeCat.isProductTransformation_id hp.2.1⟩) ⟨(α, β, γ), hp⟩
  exact ⟨_, _, u, ⟨Arrow.isoMk (a _) (a _) h₁.symm⟩, ⟨Arrow.isoMk (b _) (b _) h₂.symm⟩,
    ⟨Arrow.isoMk (c _) (c _) h₃.symm⟩⟩

/-- In a presentation the monoidal product of 2-morphisms is the Deligne product: the
2-morphism of a Deligne tensor product `h` of the bimodule functors `f` and `g` is a
monoidal product of their 2-morphisms, in the space of all 2-morphisms, as a member of the
family of the products of transformations. -/
theorem two_product {C₁ C₂ C D₁ D₂ D : FinTensorCat.{w, w, w + 1} k}
    {M M' : FinBimodCat k C₁ D₁} {N N' : FinBimodCat k C₂ D₂}
    {TC : FinTensorCat.Product C₁ C₂ C} {TD : FinTensorCat.Product D₁ D₂ D}
    {Q Q' : FinBimodCat k C D} (E : FinBimodCat.ExternalProduct M N TC TD Q)
    (E' : FinBimodCat.ExternalProduct M' N' TC TD Q') {f : M ⟶ M'} {g : N ⟶ N'} {h : Q ⟶ Q'}
    (hp : SubThreeCat.IsProductFunctor E E' f g h) :
    IsTensorObj (A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)
      (objMap (doubleArrowMap (A.obj (1 : ℕ)) _ _) (P.two f))
      (objMap (doubleArrowMap (A.obj (1 : ℕ)) _ _) (P.two g))
      (objMap (doubleArrowMap (A.obj (1 : ℕ)) _ _) (P.two h)) :=
  hp.elim fun i hi =>
    (P.product_three E E').isTensorObj
      (isCompleteNFoldSegal_arrows (isCompleteNFoldSegal_arrows P.complete))
      ⟨f, g, h, i, SubThreeCat.isProductTransformation_id hi⟩

/-- In a presentation the monoidal product of 1-morphisms is the Deligne product: the
1-morphism of a Deligne tensor product `Q` of the bimodule categories `M` and `N` is a
monoidal product of their 1-morphisms, in the space of all 1-morphisms, as a member of the
family of the products of functors. -/
theorem one_product {C₁ C₂ C D₁ D₂ D : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k C₁ D₁} {N : FinBimodCat k C₂ D₂} {TC : FinTensorCat.Product C₁ C₂ C}
    {TD : FinTensorCat.Product D₁ D₂ D} {Q : FinBimodCat k C D}
    (E : FinBimodCat.ExternalProduct M N TC TD Q) :
    IsTensorObj (A ⋙ arrowsFunctor 2)
      (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one M))
      (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one N))
      (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one Q)) :=
  (P.product_two TC TD).isTensorObj (isCompleteNFoldSegal_arrows P.complete)
    ⟨M, N, Q, E⟩

/-- The symmetry law of a presentation gives the monoidal product of objects: the object of a
Deligne tensor product `C` of `C₁` and `C₂` is a monoidal product of the objects of `C₁` and
`C₂`. -/
theorem obj_product {C₁ C₂ C : FinTensorCat.{w, w, w + 1} k}
    (T : FinTensorCat.Product C₁ C₂ C) : IsTensorObj A (P.obj C₁) (P.obj C₂) (P.obj C) :=
  P.symmetry.isTensorObj P.complete ⟨C₁, C₂, C, T⟩

/-- In a presentation, an object of `A⟨2⟩` that the symmetry law provides for a Deligne
tensor product `E` of `C` and `D` has the object of `E` as its product, up to
equivalence. -/
theorem isEquivalentObj_obj_product_choose {C D E : FinTensorCat.{w, w, w + 1} k}
    (T : FinTensorCat.Product C D E) :
    IsEquivalentObj (A.obj (1 : ℕ)) (objMap (A.map foldMorphism) (P.obj_product T).choose)
      (P.obj E) :=
  (P.obj_product T).choose_spec.2.2

/-- In a presentation, the identity bimodule category of a Deligne tensor product of `C₁`
and `C₂` gives a monoidal product of the 1-morphisms of the identity bimodule categories
of `C₁` and `C₂`, in the space of all 1-morphisms. -/
theorem isTensorObj_one_regular {C₁ C₂ C : FinTensorCat.{w, w, w + 1} k}
    (T : FinTensorCat.Product C₁ C₂ C) :
    IsTensorObj (A ⋙ arrowsFunctor 2)
      (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one (FinBimodCat.regular C₁)))
      (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one (FinBimodCat.regular C₂)))
      (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one (FinBimodCat.regular C))) :=
  P.one_product (FinBimodCat.ExternalProduct.regular T)

/-- In a presentation the monoidal opposite of a finite tensor category `C`, semisimple or not,
labels a dual of its object: the unit object and the products of the two objects in both orders are
present, and for each zigzag two 1-morphisms, monoidal products of an identity with the
coevaluation and of the evaluation with an identity, compose to an identity. -/
theorem exists_mop_zigzags (C : FinTensorCat.{w, w, w + 1} k) :
    ∃ (E E' W W' : FinTensorCat.{w, w, w + 1} k) (ev : FinBimodCat k E (FinTensorCat.vect k))
      (coev : FinBimodCat k (FinTensorCat.vect k) E') (I : FinBimodCat k C W)
      (J : FinBimodCat k W C) (I' : FinBimodCat k C.mop W') (J' : FinBimodCat k W' C.mop),
      IsUnitObj A (P.obj (FinTensorCat.vect k)) ∧
        IsTensorObj A (P.obj C) (P.obj C.mop) (P.obj E) ∧
        IsTensorObj A (P.obj C.mop) (P.obj C) (P.obj E') ∧
        IsTensorObj (A ⋙ arrowsFunctor 2)
          (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one (FinBimodCat.regular C)))
          (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one coev))
          (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one I)) ∧
        IsTensorObj (A ⋙ arrowsFunctor 2)
          (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one ev))
          (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one (FinBimodCat.regular C)))
          (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one J)) ∧
        IsCompositeArrow (A.obj (1 : ℕ)) (P.one I) (P.one J)
          (P.one (FinBimodCat.regular C)) ∧
        IsTensorObj (A ⋙ arrowsFunctor 2)
          (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one coev))
          (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one (FinBimodCat.regular C.mop)))
          (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one I')) ∧
        IsTensorObj (A ⋙ arrowsFunctor 2)
          (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one (FinBimodCat.regular C.mop)))
          (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one ev))
          (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one J')) ∧
        IsCompositeArrow (A.obj (1 : ℕ)) (P.one I') (P.one J')
          (P.one (FinBimodCat.regular C.mop)) := by
  obtain ⟨E, ⟨Q⟩⟩ := FinTensorCat.exists_product C C.mop
  obtain ⟨E', ⟨Q'⟩⟩ := FinTensorCat.exists_product C.mop C
  obtain ⟨W, ⟨T⟩⟩ := FinTensorCat.exists_product C E'
  obtain ⟨T', hT⟩ := FinTensorCat.Product.exists_isAssociative Q Q' T
  obtain ⟨U, hU⟩ := C.exists_product_isRightUnit
  obtain ⟨U', hU'⟩ := C.exists_product_isLeftUnit
  obtain ⟨I, ⟨eI⟩⟩ :=
    FinBimodCat.exists_externalProduct (FinBimodCat.regular C) Q'.coevaluation U T
  obtain ⟨J, ⟨eJ⟩⟩ :=
    FinBimodCat.exists_externalProduct Q.evaluation (FinBimodCat.regular C) T' U'
  obtain ⟨hZ⟩ := FinTensorCat.nonempty_composite_zigzag hT hU hU' eI eJ
  obtain ⟨W₂, ⟨S⟩⟩ := FinTensorCat.exists_product C.mop E
  obtain ⟨S', hS⟩ := FinTensorCat.Product.exists_isAssociative Q' Q S
  obtain ⟨V, hV⟩ := C.mop.exists_product_isRightUnit
  obtain ⟨V', hV'⟩ := C.mop.exists_product_isLeftUnit
  obtain ⟨I₂, ⟨eI₂⟩⟩ :=
    FinBimodCat.exists_externalProduct Q'.coevaluation (FinBimodCat.regular C.mop) V' S'
  obtain ⟨J₂, ⟨eJ₂⟩⟩ :=
    FinBimodCat.exists_externalProduct (FinBimodCat.regular C.mop) Q.evaluation S V
  obtain ⟨hZ₂⟩ := FinTensorCat.nonempty_composite_zigzagMirror hS hV hV' eI₂ eJ₂
  exact ⟨E, E', W, W₂, Q.evaluation, Q'.coevaluation, I, J, I₂, J₂, P.obj_vect, P.obj_product Q, P.obj_product Q',
    P.one_product eI, P.one_product eJ, P.one_composite hZ, P.one_product eI₂, P.one_product eJ₂,
    P.one_composite hZ₂⟩

/-- In a presentation, a 1-morphism of `A⟨2⟩` that `product_two` provides for a Deligne
tensor product `Q` of bimodule categories has the 1-morphism of `Q` as its product, up to
equivalence in the space of all 1-morphisms. -/
theorem isEquivalentObj_one_product_choose {C₁ C₂ C D₁ D₂ D : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k C₁ D₁} {N : FinBimodCat k C₂ D₂} {TC : FinTensorCat.Product C₁ C₂ C}
    {TD : FinTensorCat.Product D₁ D₂ D} {Q : FinBimodCat k C D}
    (E : FinBimodCat.ExternalProduct M N TC TD Q) :
    IsEquivalentObj ((A ⋙ arrowsFunctor 2).obj (1 : ℕ))
      (objMap ((A ⋙ arrowsFunctor 2).map foldMorphism) (P.one_product E).choose)
      (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one Q)) :=
  (P.one_product E).choose_spec.2.2

/-- In a presentation, the identity functor of a Deligne tensor product `Q` of the bimodule
categories `M` and `N` gives a monoidal product of the 2-morphisms of the identity functors
of `M` and `N`, in the space of all 2-morphisms. -/
theorem isTensorObj_two_id {C₁ C₂ C D₁ D₂ D : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k C₁ D₁} {N : FinBimodCat k C₂ D₂} {TC : FinTensorCat.Product C₁ C₂ C}
    {TD : FinTensorCat.Product D₁ D₂ D} {Q : FinBimodCat k C D}
    (E : FinBimodCat.ExternalProduct M N TC TD Q) :
    IsTensorObj (A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)
      (objMap (doubleArrowMap (A.obj (1 : ℕ)) _ _) (P.two (𝟙 M)))
      (objMap (doubleArrowMap (A.obj (1 : ℕ)) _ _) (P.two (𝟙 N)))
      (objMap (doubleArrowMap (A.obj (1 : ℕ)) _ _) (P.two (𝟙 Q))) :=
  P.two_product E E (SubThreeCat.isProductFunctor_id E)

/-- In a presentation, a 2-morphism of `A⟨2⟩` that `product_three` provides for a Deligne
tensor product `h` of bimodule functors has the 2-morphism of `h` as its product, up to
equivalence in the space of all 2-morphisms. -/
theorem isEquivalentObj_two_product_choose {C₁ C₂ C D₁ D₂ D : FinTensorCat.{w, w, w + 1} k}
    {M M' : FinBimodCat k C₁ D₁} {N N' : FinBimodCat k C₂ D₂}
    {TC : FinTensorCat.Product C₁ C₂ C} {TD : FinTensorCat.Product D₁ D₂ D}
    {Q Q' : FinBimodCat k C D} (E : FinBimodCat.ExternalProduct M N TC TD Q)
    (E' : FinBimodCat.ExternalProduct M' N' TC TD Q') {f : M ⟶ M'} {g : N ⟶ N'} {h : Q ⟶ Q'}
    (hp : SubThreeCat.IsProductFunctor E E' f g h) :
    IsEquivalentObj ((A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj (1 : ℕ))
      (objMap ((A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).map foldMorphism)
        (P.two_product E E' hp).choose)
      (objMap (doubleArrowMap (A.obj (1 : ℕ)) _ _) (P.two h)) :=
  (P.two_product E E' hp).choose_spec.2.2

end TCPresentation

open scoped MonoidalLeftAction MonoidalRightAction in
/-- On finite-dimensional vector spaces the identity functor of the identity bimodule
category has a bimodule transformation other than the identity: the zero transformation. -/
theorem exists_ne_id_hom_regular_vect :
    ∃ η : (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)) :
        FinBimodCat.regular (FinTensorCat.vect k) ⟶ _) ⟶
      𝟙 (FinBimodCat.regular (FinTensorCat.vect k)), η ≠ 𝟙 _ := by
  let M := FinBimodCat.regular (FinTensorCat.vect k)
  have hl := fun c : (FinTensorCat.vect k).carrier => (M.leftAction_bilinear.1 c).2.1
  have hr := fun d : (FinTensorCat.vect k).carrier => (M.rightAction_bilinear.1 d).2.1
  refine ⟨⟨(0 : k) • 𝟙 (𝟭 M.carrier), ?_, ?_⟩, fun h => ?_⟩
  · intro c m
    have h := (hl c).map_smul (𝟙 m) (0 : k)
    change 𝟙 (c ⊙ₗ m) ≫ (c ⊴ₗ ((0 : k) • 𝟙 m)) = ((0 : k) • 𝟙 (c ⊙ₗ m)) ≫ 𝟙 (c ⊙ₗ m)
    rw [Category.id_comp, Category.comp_id]
    refine h.trans ?_
    congr 1
    exact MonoidalLeftAction.actionHomRight_id c m
  · intro m d
    have h := (hr d).map_smul (𝟙 m) (0 : k)
    change 𝟙 (m ⊙ᵣ d) ≫ (((0 : k) • 𝟙 m) ⊵ᵣ d) = ((0 : k) • 𝟙 (m ⊙ᵣ d)) ≫ 𝟙 (m ⊙ᵣ d)
    rw [Category.id_comp, Category.comp_id]
    refine h.trans ?_
    congr 1
    exact MonoidalRightAction.id_actionHomLeft d m
  · have h1 : (0 : k) • 𝟙 (𝟙_ (FGModuleCat.{w} k)) = 𝟙 (𝟙_ (FGModuleCat.{w} k)) :=
      congrArg (fun η => η.1.app (𝟙_ (FGModuleCat.{w} k))) h
    exact one_ne_zero (α := k)
      (fgModuleCat_smul_id_unit_eq_zero 1 (by rw [one_smul, ← h1, zero_smul]))

/-- No labels by finite tensor categories match the cells of a 3-uple simplicial space all of whose
spaces of 3-morphisms are path connected: the zero transformation and the identity transformation of
the identity functor of the finite-dimensional vector spaces would give the same 3-morphism. -/
theorem TCPresentation.not_matchesCells_of_forall_isEquivalentObj (X : NUpleSimplicialSpace.{w} 3)
    (h : ∀ (a b : X.Obj) (f g : (oneHom X a b).Obj) (u v : (twoHom X f g).Obj)
      (x y : ((twoHom X f g).homSpace u v).Obj),
      IsEquivalentObj ((twoHom X f g).homSpace u v) x y)
    (obj : FinTensorCat.{w, w, w + 1} k → X.Obj)
    (one : ∀ {C D : FinTensorCat.{w, w, w + 1} k},
      FinBimodCat k C D → (oneHom X (obj C) (obj D)).Obj)
    (two : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D},
      (M ⟶ N) → (twoHom X (one M) (one N)).Obj)
    (three : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N},
      (f ⟶ g) → ((twoHom X (one M) (one N)).homSpace (two f) (two g)).Obj) :
    ¬ TCPresentation.MatchesCells X obj one two three := by
  rintro ⟨-, -, -, -, -, -, -, hinj, -⟩
  obtain ⟨η, hη⟩ := exists_ne_id_hom_regular_vect (k := k)
  exact hη (hinj _ _ (h _ _ _ _ _ _ _ _))

/-- A functor from Segal's category all of whose spaces of 3-morphisms at `⟨1⟩` are path
connected has no presentation as the 3-category of finite tensor categories. -/
theorem isEmpty_tcPresentation_of_forall_isEquivalentObj [PerfectField k]
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3)
    (h : ∀ (a b : (A.obj (1 : ℕ)).Obj) (f g : (oneHom (A.obj (1 : ℕ)) a b).Obj)
      (u v : (twoHom (A.obj (1 : ℕ)) f g).Obj)
      (x y : ((twoHom (A.obj (1 : ℕ)) f g).homSpace u v).Obj),
      IsEquivalentObj ((twoHom (A.obj (1 : ℕ)) f g).homSpace u v) x y) :
    IsEmpty (TCPresentation k A) :=
  ⟨fun P => TCPresentation.not_matchesCells_of_forall_isEquivalentObj _ h P.obj P.one P.two P.three
    P.cells⟩

/-- A witness for the source's footnote on the hypothesis, with vector spaces over `l` in the
place of the footnote's `l`-bimodules: whenever `l` is an inseparable finite field extension of
`k`, vector spaces over `l`, a finite tensor category over `k`, have no Deligne tensor square
that is a finite tensor category, so there is no object for their monoidal product to be. -/
theorem isEmpty_product_of_not_isSeparable (k l : Type w) [Field k] [Field l] [Algebra k l]
    [Module.Finite k l] (hl : ¬ Algebra.IsSeparable k l) (E : FinTensorCat.{w, w, w + 1} k) :
    IsEmpty (FinTensorCat.Product (CommModules.commAlg k l) (CommModules.commAlg k l) E) :=
  isEmpty_product_commAlg_of_not_isSeparable k l hl E

/-- The hypothesis that the field be perfect is needed: in every characteristic `p` some field
has two semisimple finite tensor categories with no Deligne tensor product among finite tensor
categories, so that the monoidal product of the 3-category is missing at this pair. -/
theorem exists_semisimple_isEmpty_product (p : ℕ) [Fact p.Prime] :
    ∃ (K : Type) (_ : Field K), CharP K p ∧ ¬ PerfectField K ∧
      ∃ C D : FinTensorCat.{0, 0, 1} K, IsSemisimple C.carrier ∧ IsSemisimple D.carrier ∧
        ∀ E : FinTensorCat.{0, 0, 1} K, IsEmpty (FinTensorCat.Product C D E) :=
  ⟨RatFunc (ZMod p), inferInstance,
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p,
    RatFunc.not_perfectField_zmod p,
    exists_isEmpty_product_of_not_perfectField _ (RatFunc.not_perfectField_zmod p)⟩

section Symmetry

/-- The exchange of `1` and `2` in `⟨2⟩` exchanges the factors of a product: if the object
`p` of `A⟨2⟩` presents `z` as a monoidal product of `x` and `y`, its image under the
exchange presents `z` as a monoidal product of `y` and `x`. -/
theorem IsTensorWitness.swap {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    {p : (A.obj (2 : ℕ)).Obj} {x y z : (A.obj (1 : ℕ)).Obj} (h : IsTensorWitness A p x y z) :
    IsTensorWitness A (objMap (A.map swapMorphism) p) y x z := by
  obtain ⟨hx, hy, hz⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [objMap_swapMorphism_segalMorphism_zero]; exact hy
  · rw [objMap_swapMorphism_segalMorphism_one]; exact hx
  · rw [objMap_swapMorphism_foldMorphism]; exact hz

/-- The monoidal product read off a functor from `Γ` is symmetric: a monoidal product of `x`
and `y` is a monoidal product of `y` and `x`, through the exchange of `1` and `2` in `⟨2⟩`. -/
theorem IsTensorObj.symm {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    {x y z : (A.obj (1 : ℕ)).Obj} (h : IsTensorObj A x y z) : IsTensorObj A y x z := by
  obtain ⟨p, hp⟩ := h
  exact ⟨_, hp.swap⟩

/-- In a presentation, the object of a Deligne tensor product `E` of `C` and `D` is also a
monoidal product of the objects of `D` and `C`: the monoidal product of `A` is symmetric,
as the Deligne tensor product is. -/
theorem TCPresentation.isTensorObj_obj_symm [PerfectField k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (P : TCPresentation k A)
    {C D E : FinTensorCat.{w, w, w + 1} k} (T : FinTensorCat.Product C D E) :
    IsTensorObj A (P.obj D) (P.obj C) (P.obj E) :=
  (P.obj_product T).symm

/-- Being the exchange of the factors is symmetric: if the presentation `T'` of `E` as
`D ⊠ C` is the exchange of the presentation `T` as `C ⊠ D`, then `T` is the exchange of
`T'`, through the inverse isomorphisms. -/
theorem FinTensorCat.Product.IsFlip.symm {C D E : FinTensorCat.{w, w, w + 1} k}
    {T : FinTensorCat.Product C D E} {T' : FinTensorCat.Product D C E} (h : T.IsFlip T') :
    T'.IsFlip T := by
  obtain ⟨φ, hnat, hμ, hε⟩ := h
  refine ⟨fun d c => (φ c d).symm, fun {d d' c c'} g f => ?_, fun d d' c c' => ?_, ?_⟩
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (hnat f g).symm
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hμ c c' d d',
      ← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id, tensorHom_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp]
  · rw [Iso.symm_hom, Iso.comp_inv_eq]
    exact hε.symm

variable (k) in
/-- The tensor strength of finite-dimensional vector spaces commutes with the symmetry: on
pure tensors both composites send `(x ⊗ y) ⊗ (x' ⊗ y')` to `(y ⊗ y') ⊗ (x ⊗ x')`. -/
theorem tensorμ_comp_braiding_fgModuleCat (c d c' d' : FGModuleCat.{w} k) :
    tensorμ c d c' d' ≫ (β_ (c ⊗ c') (d ⊗ d')).hom =
      ((β_ c d).hom ⊗ₘ (β_ c' d').hom) ≫ tensorμ d c d' c' := by
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul x' y' => rfl
    | add b₁ b₂ h₁ h₂ => rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂]
  | add a₁ a₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]

variable (k) in
attribute [local instance] FinTensorCat.vectBraided in
/-- A real exchange of factors: the tensor product of finite-dimensional vector spaces,
which presents `Vect` as `Vect ⊠ Vect`, is its own exchange, through the symmetry
`v ⊗ w ↦ w ⊗ v`. -/
theorem FinTensorCat.vectProduct_isFlip :
    (FinTensorCat.vectProduct k).IsFlip (FinTensorCat.vectProduct k) := by
  refine ⟨fun c d => β_ c d, fun f g => ?_, fun c c' d d' => ?_, ?_⟩
  · exact BraidedCategory.braiding_naturality f g
  · exact tensorμ_comp_braiding_fgModuleCat k c d c' d'
  · change (MonoidalCategory.leftUnitor (𝟙_ (FinTensorCat.vect k).carrier)).inv ≫ (β_ _ _).hom =
      (MonoidalCategory.leftUnitor _).inv
    rw [braiding_tensorUnit_left, MonoidalCategory.unitors_equal]
    simp

/-- In a presentation the monoidal product of objects and of 1-morphisms is the Deligne
tensor product through one family of identifications, and the braiding is the exchange of
the Deligne factors: the symmetry law, with its indices written out. Every presentation `T`
of `E` as a Deligne tensor product of `C` and `D` has an object `t T` of the homotopy
category of `A⟨2⟩` with isomorphisms `a T`, `b T` and `c T` from its three images to the
objects of `C`, `D` and `E`, such that
* for every Deligne tensor product `Q` of bimodule categories `M` and `N`, over presentations
  `TC` and `TD`, some morphism from `t TC` to `t TD` has its three images carried to the
  classes of the 1-morphisms of `M`, `N` and `Q`;
* when `T'` presents `E` as the product of `D` and `C` with the two factors exchanged, some
  morphism from the exchange of `t T` to `t T'`, the braiding, has its three images carried
  to identities: its image under the functor of the monoidal product is the composite of
  `c T` with the inverse of `c T'`, up to the equality of the two objects. -/
theorem TCPresentation.exists_product_family [PerfectField k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (P : TCPresentation k A) :
    ∃ (t : ∀ {C D E : FinTensorCat.{w, w, w + 1} k}, FinTensorCat.Product C D E →
        hoCat (A.obj (2 : ℕ)))
      (a : ∀ {C D E : FinTensorCat.{w, w, w + 1} k} (T : FinTensorCat.Product C D E),
        (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj (t T) ≅ hoCat.mk (P.obj C))
      (b : ∀ {C D E : FinTensorCat.{w, w, w + 1} k} (T : FinTensorCat.Product C D E),
        (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj (t T) ≅ hoCat.mk (P.obj D))
      (c : ∀ {C D E : FinTensorCat.{w, w, w + 1} k} (T : FinTensorCat.Product C D E),
        (hoCat.map (A.map foldMorphism)).obj (t T) ≅ hoCat.mk (P.obj E)),
      (∀ {C₁ C₂ C D₁ D₂ D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C₁ D₁}
        {N : FinBimodCat k C₂ D₂} {TC : FinTensorCat.Product C₁ C₂ C}
        {TD : FinTensorCat.Product D₁ D₂ D} {Q : FinBimodCat k C D}
        (_ : FinBimodCat.ExternalProduct M N TC TD Q), ∃ u : t TC ⟶ t TD,
          (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).map u ≫ (a TD).hom =
              (a TC).hom ≫ hoCat.homMk (P.one M) ∧
            (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).map u ≫ (b TD).hom =
                (b TC).hom ≫ hoCat.homMk (P.one N) ∧
              (hoCat.map (A.map foldMorphism)).map u ≫ (c TD).hom =
                (c TC).hom ≫ hoCat.homMk (P.one Q)) ∧
        ∀ {C D E : FinTensorCat.{w, w, w + 1} k} {T : FinTensorCat.Product C D E}
          {T' : FinTensorCat.Product D C E}, T.IsFlip T' →
          ∃ e : (hoCat.map (A.map swapMorphism)).obj (t T) ⟶ t T',
            (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).map e ≫ (a T').hom =
                eqToHom (hoCat_map_swapMorphism_segalMorphism_zero A (t T)) ≫ (b T).hom ∧
              (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).map e ≫ (b T').hom =
                  eqToHom (hoCat_map_swapMorphism_segalMorphism_one A (t T)) ≫ (a T).hom ∧
                (hoCat.map (A.map foldMorphism)).map e ≫ (c T').hom =
                  eqToHom (hoCat_map_swapMorphism_foldMorphism A (t T)) ≫ (c T).hom := by
  obtain ⟨-, t, a, b, c, hnat, hflip⟩ := P.symmetry
  refine ⟨fun {C D E} T => t ⟨C, D, E, T⟩, fun {C D E} T => a ⟨C, D, E, T⟩,
    fun {C D E} T => b ⟨C, D, E, T⟩, fun {C D E} T => c ⟨C, D, E, T⟩, ?_, ?_⟩
  · intro C₁ C₂ C D₁ D₂ D M N TC TD Q E
    exact hnat (τ := ⟨C₁, C₂, C, TC⟩) (τ' := ⟨D₁, D₂, D, TD⟩) ⟨M, N, Q, E⟩
  · intro C D E T T' h
    obtain ⟨e, h₁, h₂, h₃⟩ := hflip ⟨C, D, E, T, T', ⟨h⟩⟩
    beta_reduce at h₁ h₂ h₃
    rw [hoCat.homMk_idHom, Category.comp_id] at h₁ h₂ h₃
    exact ⟨e, h₁, h₂, h₃⟩

end Symmetry

section Flip

open Functor.LaxMonoidal

attribute [local instance] Published5Lemmas.swapMonoidal

variable {C D E : FinTensorCat.{w, w, w + 1} k}

/-- Two presentations are exchanges of each other exactly when their functors are isomorphic as
monoidal functors. -/
theorem FinTensorCat.Product.isFlip_iff (T : FinTensorCat.Product C D E)
    (T' : FinTensorCat.Product D C E) :
    T.IsFlip T' ↔ ∃ e : T.functor ≅ CategoryTheory.Prod.swap C.carrier D.carrier ⋙ T'.functor,
      NatTrans.IsMonoidal e.hom := by
  let F := CategoryTheory.Prod.swap C.carrier D.carrier ⋙ T'.functor
  have hε : Functor.LaxMonoidal.ε F = Functor.LaxMonoidal.ε T'.functor :=
    (comp_ε _ _).trans ((congrArg _ (T'.functor.map_id _)).trans (Category.comp_id _))
  have hμ (X Y : C.carrier × D.carrier) : μ F X Y = μ T'.functor (X.2, X.1) (Y.2, Y.1) :=
    (comp_μ _ _ X Y).trans ((congrArg _ (T'.functor.map_id _)).trans (Category.comp_id _))
  constructor
  · rintro ⟨φ, hn, h, h'⟩
    exact ⟨NatIso.ofComponents (fun X => φ X.1 X.2) fun f => hn f.1 f.2, h'.trans hε.symm,
      fun X Y => (h X.1 Y.1 X.2 Y.2).trans (congrArg _ (hμ X Y).symm)⟩
  · rintro ⟨e, he⟩
    exact ⟨fun c d => e.app (c, d), fun f g => e.hom.naturality (Prod.mkHom f g),
      fun c c' d d' => (he.tensor (c, d) (c', d')).trans (congrArg _ (hμ _ _)), he.unit.trans hε⟩

/-- For two presentations to be exchanges of each other it is enough that an isomorphism of their
functors respects the tensor products. -/
theorem FinTensorCat.Product.isFlip_iff_tensor (T : FinTensorCat.Product C D E)
    (T' : FinTensorCat.Product D C E) :
    T.IsFlip T' ↔ ∃ e : T.functor ≅ CategoryTheory.Prod.swap C.carrier D.carrier ⋙ T'.functor,
      ∀ X Y, μ T.functor X Y ≫ e.hom.app (X ⊗ Y) = (e.hom.app X ⊗ₘ e.hom.app Y) ≫
        μ (CategoryTheory.Prod.swap C.carrier D.carrier ⋙ T'.functor) X Y :=
  (isFlip_iff T T').trans (exists_congr fun e => ⟨fun h => h.tensor, isMonoidal_of_tensor e⟩)

/-- Every presentation of `E` as a Deligne tensor product of `C` and `D` has an exchange of its
factors, the presentation of `E` as a Deligne tensor product of `D` and `C` by the functor
`(d, c) ↦ c ⊠ d`: the symmetry law of a presentation of the 3-category of finite tensor categories
is never empty. -/
theorem FinTensorCat.Product.exists_isFlip (T : FinTensorCat.Product C D E) :
    ∃ T' : FinTensorCat.Product D C E,
      T'.functor = CategoryTheory.Prod.swap D.carrier C.carrier ⋙ T.functor ∧ T.IsFlip T' := by
  let T' : FinTensorCat.Product D C E :=
    { functor := CategoryTheory.Prod.swap D.carrier C.carrier ⋙ T.functor
      isDeligneTensorProduct := T.isDeligneTensorProduct.flip }
  have hμ (X Y : D.carrier × C.carrier) :
      μ T'.functor X Y = μ T.functor (X.2, X.1) (Y.2, Y.1) :=
    (comp_μ _ _ X Y).trans ((congrArg _ (T.functor.map_id _)).trans (Category.comp_id _))
  have hε : Functor.LaxMonoidal.ε T'.functor = Functor.LaxMonoidal.ε T.functor :=
    (comp_ε (CategoryTheory.Prod.swap D.carrier C.carrier) T.functor).trans
      ((congrArg _ (T.functor.map_id _)).trans (Category.comp_id _))
  refine ⟨T', rfl, fun c d => Iso.refl (T.functor.obj (c, d)),
    fun f g => (Category.comp_id _).trans (Category.id_comp _).symm, fun c c' d d' => ?_,
    (Category.comp_id _).trans hε.symm⟩
  refine (Category.comp_id _).trans (Eq.trans ?_ (congrArg _ (hμ (d, c) (d', c')).symm))
  rw [Iso.refl_hom, Iso.refl_hom, id_tensorHom_id, Category.id_comp]

open Checks.ProductConstraints in
/-- An isomorphism of functors is not enough: for the vector spaces graded by the Klein four group a
sign in the tensorator makes two presentations with the same functor that are not exchanges. -/
theorem exists_iso_and_not_isFlip {k : Type w} [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ (C : FinTensorCat.{w, w, w + 1} k) (T : FinTensorCat.Product C (FinTensorCat.vect k) C)
      (T' : FinTensorCat.Product (FinTensorCat.vect k) C C),
      Nonempty (T.functor ≅ CategoryTheory.Prod.swap _ _ ⋙ T'.functor) ∧ ¬ T.IsFlip T' := by
  let G := ULift.{w + 1} (Multiplicative (ZMod 2 × ZMod 2))
  let ω : groupCohomology.mulCocycles₃ G kˣ := 1
  let s : ZMod 2 → kˣ := ![1, -1]
  have hs (x y : ZMod 2) : s (x + y) = s x * s y := by
    fin_cases x <;> fin_cases y
    · exact (one_mul _).symm
    · exact (one_mul _).symm
    · exact (mul_one _).symm
    · exact ((neg_mul_neg (1 : kˣ) 1).trans (one_mul 1)).symm
  let ψ (a b : G) : kˣ := s (a.down.toAdd.1 * b.down.toAdd.2)
  have hψ (a b c : G) : ω.1 a b c * ψ b c * ψ a (b * c) = ω.1 a b c * ψ a b * ψ (a * b) c := by
    rw [mul_assoc, mul_assoc]
    change _ * (_ * s (a.down.toAdd.1 * (b.down.toAdd.2 + c.down.toAdd.2))) =
      _ * (_ * s ((a.down.toAdd.1 + b.down.toAdd.1) * c.down.toAdd.2))
    rw [mul_add, add_mul, hs, hs, mul_comm (ψ b c), mul_assoc]
  let C : FinTensorCat.{w, w, w + 1} k := FinTensorCat.vecG k ω
  let F : C.carrier ⥤ C.carrier := VecG.relabel ω
  let _ : F.Monoidal := VecG.relabelMonoidal ψ hψ
  have : F.IsEquivalence := VecG.relabel_isEquivalence
  have hF : IsRightExactLinear k F :=
    ⟨VecG.relabel_additive, VecG.relabel_linear, inferInstance⟩
  let T := C.rightUnitProduct
  let T₁ : FinTensorCat.Product C (FinTensorCat.vect k) C :=
    Checks.ProductConstraints.postcomp T F hF
  obtain ⟨T', -, hT'⟩ := T₁.exists_isFlip
  obtain ⟨e₁, he₁⟩ := (T₁.isFlip_iff T').1 hT'
  refine ⟨C, T, T', ⟨T.functor.rightUnitor.symm ≪≫
    Functor.isoWhiskerLeft T.functor (VecG.relabelSelfIso ω).symm ≪≫ e₁⟩, fun hT => ?_⟩
  obtain ⟨e, he⟩ := (T.isFlip_iff T').1 hT
  let S := Prod.sectL C.carrier (𝟙_ (FinTensorCat.vect k).carrier)
  let _ : S.Monoidal := sectLMonoidal _ _
  obtain ⟨e₀, he₀⟩ := (isRightUnit_iff T).1 C.rightUnitProduct_isRightUnit
  have hT₁ : T₁.IsRightUnit := (isRightUnit_iff T₁).2
    ⟨Functor.isoWhiskerLeft S (e₁ ≪≫ e.symm) ≪≫ e₀, inferInstanceAs (NatTrans.IsMonoidal
      (Functor.whiskerLeft S (e₁.hom ≫ e.inv) ≫ e₀.hom))⟩
  obtain ⟨i, hi⟩ := (isRightUnit_postcomp_iff C.rightUnitProduct_isRightUnit F hF).1 hT₁
  have h : s (1 * 1) = s (0 * 0) := VecG.eq_of_isMonoidal_relabel ψ hψ i hi
    (g := ⟨.ofAdd (1, 0)⟩) (g' := ⟨.ofAdd (0, 1)⟩) (mul_comm _ _)
  exact h2 (one_add_one_eq_two.symm.trans (neg_eq_iff_add_eq_zero.1 (congrArg Units.val h)))

end Flip

/-- An exchange of the factors carries the left unit constraint to the right one. -/
theorem FinTensorCat.Product.IsFlip.isRightUnit {k : Type w} [Field k]
    {C : FinTensorCat.{w, w, w + 1} k} {T : FinTensorCat.Product C (FinTensorCat.vect k) C}
    {T' : FinTensorCat.Product (FinTensorCat.vect k) C C} (h : T.IsFlip T') (hT' : T'.IsLeftUnit) :
    T.IsRightUnit := by
  obtain ⟨φ, hn, hμ, hε⟩ := h
  obtain ⟨ψ, hn', hμ', hε'⟩ := hT'
  refine ⟨fun c => φ c _ ≪≫ ψ c, fun {c c'} f => ?_, fun c c' => ?_, ?_⟩
  · rw [Iso.trans_hom, Iso.trans_hom, reassoc_of% hn f (𝟙 _), hn', Category.assoc]
  · rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
      reassoc_of% hn (𝟙 (c ⊗ c')) (MonoidalCategory.leftUnitor _).hom,
      reassoc_of% (hμ c c' (𝟙_ _) (𝟙_ _)), hμ', tensorHom_comp_tensorHom]
  · rw [Iso.trans_hom, reassoc_of% hε, hε']

section FlipModules

open CommModules ModuleCat
open scoped TensorProduct

/-- For commutative semisimple algebras `S₁`, `S₂` and `S₃`, the presentations of the modules over
`S₃` as products of the modules over `S₁` and over `S₂`, through identifications `e` of `S₁ ⊗ S₂`
and `e'` of `S₂ ⊗ S₁` with `S₃`, are exchanges of each other exactly when `e'` is `e` with the two
factors exchanged; the isomorphisms are then `x ⊗ y ↦ y ⊗ x`. -/
theorem isFlip_commProduct_iff {S₁ S₂ S₃ : Type w} [CommRing S₁] [CommRing S₂] [CommRing S₃]
    [Algebra k S₁] [Algebra k S₂] [Algebra k S₃] [Module.Finite k S₁] [Module.Finite k S₂]
    [Module.Finite k S₃] [IsSemisimpleRing S₁] [IsSemisimpleRing S₂] [IsSemisimpleRing S₃]
    (e : S₁ ⊗[k] S₂ ≃ₐ[k] S₃) (e' : S₂ ⊗[k] S₁ ≃ₐ[k] S₃) :
    (commProduct e).IsFlip (commProduct e') ↔ ∀ a b, e' (b ⊗ₜ a) = e (a ⊗ₜ b) := by
  constructor
  · rintro ⟨φ, hn, -⟩ a b
    let X : FGModuleCat S₁ := FGModuleCat.of S₁ S₁
    let Y : FGModuleCat S₂ := FGModuleCat.of S₂ S₂
    let f : X ⟶ X := homOfLinearMap (a • LinearMap.id)
    let g : Y ⟶ Y := homOfLinearMap (b • LinearMap.id)
    let i : prodObj e X Y ≅ prodObj e' Y X := φ X Y
    let z : prodObj e' Y X := prodObj.tmul e' (1 : S₂) (1 : S₁)
    have hf : prodHom e f g = homOfLinearMap (e (a ⊗ₜ b) • LinearMap.id) :=
      prodObj_hom_ext e fun x y => (map_tmul_smul_prodObj_tmul e a b x y).symm
    have hg : prodHom e' g f = homOfLinearMap (e' (b ⊗ₜ a) • LinearMap.id) :=
      prodObj_hom_ext e' fun y x => (map_tmul_smul_prodObj_tmul e' b a y x).symm
    have hz : i.hom.hom.hom (i.inv.hom.hom z) = z :=
      congrArg (fun t : prodObj e' Y X ⟶ prodObj e' Y X => t.hom.hom z) i.inv_hom_id
    have h : prodHom e f g ≫ i.hom = i.hom ≫ prodHom e' g f := hn f g
    rw [hf, hg] at h
    have h₁ : e (a ⊗ₜ b) • z = e' (b ⊗ₜ a) • z := by
      rw [← hz, ← map_smul]
      exact congrArg (fun t : prodObj e X Y ⟶ prodObj e' Y X => t.hom.hom (i.inv.hom.hom z)) h
    let j : prodObj e' Y X ≅ FGModuleCat.of S₃ S₃ := prodObjIsoRing e' (.refl S₂ S₂) (.refl S₁ S₁)
    have hj : j.hom.hom.hom z = (1 : S₃) := map_one e'
    have h₂ := congrArg j.hom.hom.hom h₁
    rw [map_smul, map_smul, hj] at h₂
    exact ((mul_one _).symm.trans (h₂.trans (mul_one _))).symm
  · intro h
    let φ (X : FGModuleCat.{w} S₁) (Y : FGModuleCat.{w} S₂) : prodObj e X Y ≅ prodObj e' Y X :=
      let c : prodObj e X Y ≃+ prodObj e' Y X := (TensorProduct.comm k X Y).toAddEquiv
      isoOfLinearEquiv { c with
        map_smul' := map_smul_of_prodObj_tmul e c.toAddMonoidHom fun a b x y => by
          rw [← h]
          exact (map_tmul_smul_prodObj_tmul e' b a y x).symm }
    refine ⟨φ, fun f g => prodObj_hom_ext e fun x y => rfl,
      fun X X' Y Y' => tensor_prodObj_hom_ext e fun x y x' y' => rfl,
      FiniteModules.hom_ring_ext ?_⟩
    change (φ _ _).hom.hom.hom ((prodεIso e).hom.hom.hom 1) = (prodεIso e').hom.hom.hom 1
    rw [prodεIso_hom_one, prodεIso_hom_one]
    rfl

/-- Not every presentation of the product with the factors in the other order is an exchange of the
factors: the presentation of the modules over `k × k` as `Vect ⊠ Mod(k × k)` that is twisted by the
exchange of the two factors of `k × k` is not an exchange of the standard presentation as
`Mod(k × k) ⊠ Vect`. -/
theorem not_isFlip_pairVectProduct_twisted (k : Type w) [Field k] :
    ¬ (commProduct (Algebra.TensorProduct.rid k k (k × k))).IsFlip
      (commProduct ((Algebra.TensorProduct.lid k (k × k)).trans
        (AlgEquiv.ofRingEquiv (f := (RingEquiv.prodComm : k × k ≃+* k × k)) fun _ => rfl))) := by
  rw [isFlip_commProduct_iff]
  intro h
  simpa using show (1 : k) • (0 : k) = (1 : k) • (1 : k) from congrArg Prod.fst (h (1, 0) 1)

end FlipModules

section SymmetricMonoidal

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- A symmetric monoidal functor from `Γ` has an object over `⟨0⟩`: its space of objects
there is weakly equivalent to a point. -/
theorem nonempty_obj_zero_of_isSymmetricMonoidal (hA : IsSymmetricMonoidal A) :
    Nonempty (A.obj (0 : ℕ)).Obj := by
  have hb := (IsWeakEquivalence.bijective_mapπ₀ (hA.2 0 (op (zeroIndex n)))).2
  obtain ⟨c, -⟩ := hb (SSet.π₀.mk (SSet.yonedaEquiv (Limits.Pi.lift fun β => β.elim0)))
  obtain ⟨e, -⟩ := SSet.π₀.mk_surjective c
  exact ⟨e⟩

/-- A symmetric monoidal functor from `Γ` has a unit object. -/
theorem exists_isUnitObj_of_isSymmetricMonoidal (hA : IsSymmetricMonoidal A) :
    ∃ x : (A.obj (1 : ℕ)).Obj, IsUnitObj A x := by
  obtain ⟨e⟩ := nonempty_obj_zero_of_isSymmetricMonoidal hA
  exact ⟨objMap (A.map unitMorphism) e, hA, e, IsEquivalentObj.refl _ _⟩

/-- In a symmetric monoidal functor from `Γ`, any `m` objects of `A⟨1⟩` are, up to paths in the
space of objects, the Segal images of an object of `A⟨m⟩`. -/
theorem exists_π₀_mk_segalMorphism_eq (hA : IsSymmetricMonoidal A) {m : ℕ}
    (x : Fin m → (A.obj (1 : ℕ)).Obj) :
    ∃ q : (A.obj m).Obj, ∀ β : Fin m,
      SSet.π₀.mk (objMap (A.map (SegalGamma.segalMorphism m β)) q) = SSet.π₀.mk (x β) := by
  have hb := (IsWeakEquivalence.bijective_mapπ₀ (hA.2 m (op (zeroIndex n)))).2
  let F : Fin m → SSet.{w} := fun _ => (A.obj (1 : ℕ)).obj (op (zeroIndex n))
  let φ : Δ[0] ⟶ ∏ᶜ F := Limits.Pi.lift fun β => SSet.yonedaEquiv.symm (x β)
  obtain ⟨c, hc⟩ := hb (SSet.π₀.mk (SSet.yonedaEquiv φ))
  obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective c
  refine ⟨q, fun β => ?_⟩
  have h := congrArg (SSet.mapπ₀ (Limits.Pi.π F β)) hc
  rw [← SSet.mapπ₀_comp_apply, Limits.Pi.lift_π, SSet.mapπ₀_mk, SSet.mapπ₀_mk,
    ← SSet.yonedaEquiv_comp, Limits.Pi.lift_π, Equiv.apply_symm_apply] at h
  exact h

/-- In a symmetric monoidal functor from `Γ` whose space of objects of `A⟨1⟩` is a Kan
complex, any two objects have a monoidal product. -/
theorem exists_isTensorObj_of_isSymmetricMonoidal (hA : IsSymmetricMonoidal A)
    [SSet.KanComplex ((A.obj (1 : ℕ)).obj (op (zeroIndex n)))] (x y : (A.obj (1 : ℕ)).Obj) :
    ∃ z, IsTensorObj A x y z := by
  obtain ⟨p, hp⟩ := exists_π₀_mk_segalMorphism_eq hA ![x, y]
  obtain ⟨ex⟩ := nonempty_edge_of_π₀_mk_eq _ (hp 0)
  obtain ⟨ey⟩ := nonempty_edge_of_π₀_mk_eq _ (hp 1)
  exact ⟨objMap (A.map foldMorphism) p, p, isEquivalentObj_of_edge _ ex,
    isEquivalentObj_of_edge _ ey, IsEquivalentObj.refl _ _⟩

end SymmetricMonoidal

section UnitObj

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- A distinguished object of `A⟨m⟩` moved along an equivalence is one, when `A⟨m⟩` is a complete
n-fold Segal space: being distinguished is a property of the equivalence class of an object,
which a relation asking for equality with the image of an object of `A⟨0⟩` would not be. -/
theorem IsUnitObj.of_isEquivalentObj {m : SegalGamma} (hm : IsCompleteNFoldSegal (A.obj m))
    {x y : (A.obj m).Obj} (hx : IsUnitObj A x) (hxy : IsEquivalentObj (A.obj m) x y) :
    IsUnitObj A y := by
  obtain ⟨hA, e, he⟩ := hx
  exact ⟨hA, e, isEquivalentObj_trans_of_isCompleteNFoldSegal hm he hxy⟩

/-- In a symmetric monoidal functor from `Γ` any two objects of `A⟨0⟩` have images in one
path component of the space of objects of `A⟨m⟩`: the space of objects of `A⟨0⟩` is weakly
contractible. -/
theorem π₀_mk_objMap_unitHom_eq (hA : IsSymmetricMonoidal A) (m : SegalGamma)
    (e e' : (A.obj (0 : ℕ)).Obj) :
    SSet.π₀.mk (objMap (A.map (SegalGamma.unitHom m)) e) =
      SSet.π₀.mk (objMap (A.map (SegalGamma.unitHom m)) e') :=
  congrArg (SSet.mapπ₀ ((A.map (SegalGamma.unitHom m)).app (op (zeroIndex n))))
    (π₀_mk_eq_of_isWeakEquivalence_toUnit (hA.isWeakEquivalence_toUnit_obj_zero _) e e')

/-- The distinguished object of `A⟨m⟩` is unique up to equivalence: in a symmetric monoidal functor
from `Γ` whose value `A⟨m⟩` is a complete n-fold Segal space, any two are equivalent. -/
theorem IsUnitObj.isEquivalentObj (hA : IsSymmetricMonoidal A) {m : SegalGamma}
    (hm : IsCompleteNFoldSegal (A.obj m)) {x y : (A.obj m).Obj}
    (hx : IsUnitObj A x) (hy : IsUnitObj A y) : IsEquivalentObj (A.obj m) x y := by
  obtain ⟨-, e, he⟩ := hx
  obtain ⟨-, e', he'⟩ := hy
  rw [isEquivalentObj_iff_of_isCompleteNFoldSegal hm] at he he' ⊢
  exact he.symm.trans ((π₀_mk_objMap_unitHom_eq hA m e e').trans he')

/-- In a symmetric monoidal functor from `Γ` whose value `A⟨m⟩` is a complete n-fold Segal
space, the distinguished objects of `A⟨m⟩` are the objects equivalent to a given one: they form one
equivalence class. -/
theorem IsUnitObj.iff_isEquivalentObj (hA : IsSymmetricMonoidal A) {m : SegalGamma}
    (hm : IsCompleteNFoldSegal (A.obj m)) {x : (A.obj m).Obj} (hx : IsUnitObj A x)
    (y : (A.obj m).Obj) : IsUnitObj A y ↔ IsEquivalentObj (A.obj m) x y :=
  ⟨fun hy => hx.isEquivalentObj hA hm hy, fun h => hx.of_isEquivalentObj hm h⟩

end UnitObj

section OrderedUnit

/-- Vertices of the nerve of a preorder whose elements are below one another are equivalent
objects. -/
private theorem isEquivalentObj_orderNerve_vertices {P : Type} [Preorder P]
    (x y : (orderNerve P) _⦋0⦌) (h : orderNerve.pt x ≤ orderNerve.pt y)
    (h' : orderNerve.pt y ≤ orderNerve.pt x) :
    IsEquivalentObj (discreteSpace.obj (orderNerve P)) x y := by
  refine (isEquivalentObj_discreteSpace_iff (orderNerve P) x y).2 ?_
  have e0 : ∀ (a b : P) (hab : a ≤ b),
      (orderNerve P).δ 1 (orderNerve.edge a b hab) = orderNerve.vertex a := by
    intro a b hab
    apply OrderHom.ext
    funext i
    fin_cases i
    rfl
  have e1 : ∀ (a b : P) (hab : a ≤ b),
      (orderNerve P).δ 0 (orderNerve.edge a b hab) = orderNerve.vertex b := by
    intro a b hab
    apply OrderHom.ext
    funext i
    fin_cases i
    rfl
  refine ⟨SSet.Edge.mk (orderNerve.edge _ _ h) ((e0 _ _ h).trans (orderNerve.vertex_pt x))
      ((e1 _ _ h).trans (orderNerve.vertex_pt y)),
    SSet.Edge.mk (orderNerve.edge _ _ h') ((e0 _ _ h').trans (orderNerve.vertex_pt y))
      ((e1 _ _ h').trans (orderNerve.vertex_pt x)),
    ⟨SSet.Edge.CompStruct.mk (orderNerve.triangle _ _ _ h h') ?_ ?_ ?_⟩,
    ⟨SSet.Edge.CompStruct.mk (orderNerve.triangle _ _ _ h' h) ?_ ?_ ?_⟩⟩
  all_goals
    apply OrderHom.ext
    funext i
    fin_cases i <;> rfl

/-- Units are taken up to equivalence: among the natural numbers up to parity `2` is a unit
object, being isomorphic to `0`, though it is no image of an object over `⟨0⟩`. -/
theorem isUnitObj_orderedGamma_parityNat_two :
    IsUnitObj (orderedGamma ParityNat) (orderedGamma.object ⟨2⟩) := by
  have hS := isSymmetricMonoidal_orderedGamma (M := ParityNat)
  obtain ⟨e⟩ := nonempty_obj_zero_of_isSymmetricMonoidal hS
  have h : orderedGamma.element
      (objMap ((orderedGamma ParityNat).map (SegalGamma.unitHom (1 : ℕ))) e) = 1 := by
    refine (MonoidChain.push_step _ (orderNerve.pt (P := MonoidChain ParityNat 0) e)
      (0 : Fin 1)).trans ?_
    simp
  refine ⟨hS, e, isEquivalentObj_orderNerve_vertices (P := MonoidChain ParityNat 1) _ _
    ((MonoidChain.le_iff_one _ _).2 ?_) ((MonoidChain.le_iff_one _ _).2 ?_)⟩ <;>
  · change orderedGamma.element _ ≤ orderedGamma.element _
    rw [h, orderedGamma.element_object]
    exact rfl

variable {M : Type} [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- Equivalent vertices of the nerve of a preorder are below one another. -/
private theorem pt_le_of_isEquivalentObj {P : Type} [Preorder P] {x y : (orderNerve P) _⦋0⦌}
    (h : IsEquivalentObj (discreteSpace.obj (orderNerve P)) x y) :
    orderNerve.pt x ≤ orderNerve.pt y := by
  obtain ⟨f, -⟩ := (isEquivalentObj_discreteSpace_iff (orderNerve P) x y).1 h
  exact (congrArg orderNerve.pt f.src_eq).ge.trans
    (((show Fin 2 →o P from f.edge).monotone (Fin.zero_le 1)).trans
      (congrArg orderNerve.pt f.tgt_eq).le)

/-- In the functor of a preordered commutative monoid two objects are equivalent exactly when
their elements are below one another. -/
theorem isEquivalentObj_orderedGamma_iff (c c' : ((orderedGamma M).obj (1 : ℕ)).Obj) :
    IsEquivalentObj ((orderedGamma M).obj (1 : ℕ)) c c' ↔
      orderedGamma.element c ≤ orderedGamma.element c' ∧
        orderedGamma.element c' ≤ orderedGamma.element c :=
  ⟨fun h => ⟨(MonoidChain.le_iff_one _ _).1 (pt_le_of_isEquivalentObj (P := MonoidChain M 1) h),
    (MonoidChain.le_iff_one _ _).1 (pt_le_of_isEquivalentObj (P := MonoidChain M 1) h.symm)⟩,
    fun h => isEquivalentObj_orderNerve_vertices (P := MonoidChain M 1) _ _
      ((MonoidChain.le_iff_one _ _).2 h.1) ((MonoidChain.le_iff_one _ _).2 h.2)⟩

/-- In the functor of a preordered commutative monoid the monoidal product is multiplication, up to
the equivalence of the order: `z` is a product of `x` and `y` exactly when `x * y` and `z` are
below one another. -/
theorem isTensorObj_orderedGamma_iff (x y z : M) :
    IsTensorObj (orderedGamma M) (orderedGamma.object x) (orderedGamma.object y)
      (orderedGamma.object z) ↔ x * y ≤ z ∧ z ≤ x * y := by
  have hs (p : ((orderedGamma M).obj (2 : ℕ)).Obj) (j : Fin 2) :
      orderedGamma.element (objMap ((orderedGamma M).map (SegalGamma.segalMorphism 2 j)) p) =
        (orderNerve.pt (P := MonoidChain M 2) p).1 j.castSucc j.succ :=
    MonoidChain.push_segalMorphism j (orderNerve.pt (P := MonoidChain M 2) p)
  have hf (p : ((orderedGamma M).obj (2 : ℕ)).Obj) :
      orderedGamma.element (objMap ((orderedGamma M).map foldMorphism) p) =
        (orderNerve.pt (P := MonoidChain M 2) p).1 (0 : Fin 2).castSucc (0 : Fin 2).succ *
          (orderNerve.pt (P := MonoidChain M 2) p).1 (1 : Fin 2).castSucc (1 : Fin 2).succ :=
    (MonoidChain.push_step _ (orderNerve.pt (P := MonoidChain M 2) p) (0 : Fin 1)).trans
      (Fin.prod_univ_two _)
  have mono {a b c d : M} (h : a ≤ b) (h' : c ≤ d) : a * c ≤ b * d :=
    ((mul_le_mul_right h' a).trans_eq (mul_comm a d)).trans
      ((mul_le_mul_right h d).trans_eq (mul_comm d b))
  constructor
  · rintro ⟨p, h1, h2, h3⟩
    rw [isEquivalentObj_orderedGamma_iff, orderedGamma.element_object] at h1 h2 h3
    rw [hs] at h1 h2
    rw [hf] at h3
    exact ⟨(mono h1.2 h2.2).trans h3.1, h3.2.trans (mono h1.1 h2.1)⟩
  · intro h
    obtain ⟨p, hp⟩ : ∃ p : ((orderedGamma M).obj (2 : ℕ)).Obj, ∀ j : Fin 2,
        (orderNerve.pt (P := MonoidChain M 2) p).1 j.castSucc j.succ = ![x, y] j :=
      ⟨orderNerve.vertex (P := MonoidChain M 2) (MonoidChain.ofList (List.ofFn ![x, y]) 2),
        MonoidChain.ofList_ofFn_step ![x, y]⟩
    refine ⟨p, ?_, ?_, ?_⟩ <;>
      rw [isEquivalentObj_orderedGamma_iff, orderedGamma.element_object]
    · rw [hs, hp]
      exact ⟨le_rfl, le_rfl⟩
    · rw [hs, hp]
      exact ⟨le_rfl, le_rfl⟩
    · rw [hf, hp, hp]
      exact h

/-- Products are taken up to equivalence: among the natural numbers up to parity `0` is a product
of `1` with itself and `1` is none, though `1 + 1` is `2`. -/
theorem isTensorObj_orderedGamma_parityNat :
    IsTensorObj (orderedGamma ParityNat) (orderedGamma.object ⟨1⟩) (orderedGamma.object ⟨1⟩)
        (orderedGamma.object ⟨0⟩) ∧
      ¬ IsTensorObj (orderedGamma ParityNat) (orderedGamma.object ⟨1⟩) (orderedGamma.object ⟨1⟩)
        (orderedGamma.object ⟨1⟩) := by
  rw [isTensorObj_orderedGamma_iff, isTensorObj_orderedGamma_iff]
  exact ⟨⟨rfl, rfl⟩, fun h => absurd ((ParityNat.le_iff _ _).1 h.1) (by decide)⟩

end OrderedUnit

section UnitLaw

/-- The morphism `⟨1⟩ ⟶ ⟨2⟩` of Segal's category `Γ` that sends `1` to `2`. -/
def secondMorphism : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun j : Fin 2 => if j = 0 then (0 : Fin 3) else 2
      map_point := rfl }

/-- The morphism `⟨1⟩ ⟶ ⟨0⟩` of Segal's category `Γ`. -/
def toZeroMorphism : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun _ : Fin 2 => (0 : Fin 1)
      map_point := rfl }

/-- Sending `1` to `2` and then keeping `1` only sends everything to the base point: the
composite is `⟨1⟩ ⟶ ⟨0⟩ ⟶ ⟨1⟩`. -/
theorem secondMorphism_comp_segalMorphism_zero :
    secondMorphism ≫ SegalGamma.segalMorphism 2 0 = toZeroMorphism ≫ unitMorphism := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  fin_cases j <;> rfl

/-- Sending `1` to `2` and then keeping `2` only is the identity of `⟨1⟩`. -/
theorem secondMorphism_comp_segalMorphism_one :
    secondMorphism ≫ SegalGamma.segalMorphism 2 1 = 𝟙 _ := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  fin_cases j <;> rfl

/-- Sending `1` to `2` and then both `1` and `2` to `1` is the identity of `⟨1⟩`. -/
theorem secondMorphism_comp_foldMorphism : secondMorphism ≫ foldMorphism = 𝟙 _ := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  fin_cases j <;> rfl

/-- The unit law of the monoidal product read off a functor from `Γ`: every object `x` of
`A⟨1⟩` is a monoidal product of a unit object and `x`, and of `x` and that unit object, for a
symmetric monoidal `A`. The
unit object is the image of `x` under `⟨1⟩ ⟶ ⟨0⟩ ⟶ ⟨1⟩`. -/
theorem exists_isUnitObj_and_isTensorObj {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (hA : IsSymmetricMonoidal A) (x : (A.obj (1 : ℕ)).Obj) :
    ∃ u, IsUnitObj A u ∧ IsTensorObj A u x x ∧ IsTensorObj A x u x := by
  have key : IsTensorObj A (objMap (A.map (toZeroMorphism ≫ unitMorphism)) x) x x := by
    refine ⟨objMap (A.map secondMorphism) x, ?_, ?_, ?_⟩
    · have : objMap (A.map (SegalGamma.segalMorphism 2 0)) (objMap (A.map secondMorphism) x) =
          objMap (A.map (toZeroMorphism ≫ unitMorphism)) x := by
        rw [← secondMorphism_comp_segalMorphism_zero, A.map_comp]; rfl
      rw [this]; exact IsEquivalentObj.refl _ _
    · have : objMap (A.map (SegalGamma.segalMorphism 2 1)) (objMap (A.map secondMorphism) x) =
          x :=
        congrArg (fun φ => objMap φ x)
          ((A.map_comp secondMorphism (SegalGamma.segalMorphism 2 1)).symm.trans
            ((congrArg A.map secondMorphism_comp_segalMorphism_one).trans (A.map_id _)))
      rw [this]; exact IsEquivalentObj.refl _ _
    · have : objMap (A.map foldMorphism) (objMap (A.map secondMorphism) x) = x :=
        congrArg (fun φ => objMap φ x)
          ((A.map_comp secondMorphism foldMorphism).symm.trans
            ((congrArg A.map secondMorphism_comp_foldMorphism).trans (A.map_id _)))
      rw [this]; exact IsEquivalentObj.refl _ _
  refine ⟨objMap (A.map (toZeroMorphism ≫ unitMorphism)) x,
    ⟨hA, objMap (A.map toZeroMorphism) x, ?_⟩, key, key.symm⟩
  have : objMap (A.map unitMorphism) (objMap (A.map toZeroMorphism) x) =
      objMap (A.map (toZeroMorphism ≫ unitMorphism)) x := by
    rw [A.map_comp]; rfl
  exact this ▸ IsEquivalentObj.refl _ _

end UnitLaw

section Unique

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- In a symmetric monoidal functor from `Γ`, two objects of `A⟨m⟩` whose images under the Segal
morphisms lie in the same path components of the space of objects of `A⟨1⟩` lie in one path
component of the space of objects of `A⟨m⟩`. -/
theorem π₀_mk_eq_of_segalMorphism_eq (hA : IsSymmetricMonoidal A) {m : ℕ} {p p' : (A.obj m).Obj}
    (h : ∀ β : Fin m, SSet.π₀.mk (objMap (A.map (SegalGamma.segalMorphism m β)) p) =
      SSet.π₀.mk (objMap (A.map (SegalGamma.segalMorphism m β)) p')) :
    SSet.π₀.mk p = SSet.π₀.mk p' := by
  refine (IsWeakEquivalence.bijective_mapπ₀ (hA.2 m (op (zeroIndex n)))).1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine π₀_mk_eq_of_forall_pi_π fun β => ?_
  have key : ∀ q : (A.obj m).Obj,
      (Limits.Pi.π (fun _ : Fin m => (A.obj (1 : ℕ)).obj (op (zeroIndex n))) β).app (op ⦋0⦌)
        ((Limits.Pi.lift fun β : Fin m =>
          (A.map (SegalGamma.segalMorphism m β)).app (op (zeroIndex n))).app (op ⦋0⦌) q) =
        objMap (A.map (SegalGamma.segalMorphism m β)) q := by
    intro q
    have := congrArg (fun φ => φ.app (op ⦋0⦌) q)
      (Limits.Pi.lift_π
        (fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app (op (zeroIndex n))) β)
    exact this
  rw [key, key]
  exact h β

/-- The distinguished object of every level is the tuple of units: in a symmetric monoidal complete
n-fold Segal space an object of `A⟨m⟩` is distinguished exactly when its `m` Segal images are unit
objects of `A⟨1⟩`. -/
theorem isUnitObj_iff_forall_segalMorphism (hA : IsSymmetricMonoidalComplete A) {m : ℕ}
    (x : (A.obj m).Obj) :
    IsUnitObj A x ↔
      ∀ β : Fin m, IsUnitObj A (objMap (A.map (SegalGamma.segalMorphism m β)) x) := by
  have key : ∀ (β : Fin m) (e : (A.obj (0 : ℕ)).Obj),
      objMap (A.map (SegalGamma.segalMorphism m β)) (objMap (A.map (SegalGamma.unitHom m)) e) =
        objMap (A.map (SegalGamma.unitHom (1 : ℕ))) e := fun β e => by
    rw [← SegalGamma.hom_zero_ext (SegalGamma.unitHom m ≫ SegalGamma.segalMorphism m β)
      (SegalGamma.unitHom (1 : ℕ)), A.map_comp]
    rfl
  constructor
  · rintro ⟨-, e, he⟩ β
    exact ⟨hA.1, e, key β e ▸ isEquivalentObj_objMap (A.map (SegalGamma.segalMorphism m β)) he⟩
  · intro h
    obtain ⟨e⟩ := nonempty_obj_zero_of_isSymmetricMonoidal hA.1
    refine ⟨hA.1, e, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 _) _ _).2
      (π₀_mk_eq_of_segalMorphism_eq hA.1 fun β => ?_)⟩
    rw [key]
    exact (isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 _) _ _).1
      (IsUnitObj.isEquivalentObj hA.1 (hA.2 _) ⟨hA.1, e, IsEquivalentObj.refl _ _⟩ (h β))

/-- The monoidal product is unique up to equivalence: in a symmetric monoidal functor from
`Γ` whose value `A⟨1⟩` is a complete n-fold Segal space, any two monoidal products of the same
two objects are equivalent. -/
theorem IsTensorObj.isEquivalentObj (hA : IsSymmetricMonoidal A)
    (h1 : IsCompleteNFoldSegal (A.obj (1 : ℕ))) {x y z z' : (A.obj (1 : ℕ)).Obj}
    (h : IsTensorObj A x y z) (h' : IsTensorObj A x y z') :
    IsEquivalentObj (A.obj (1 : ℕ)) z z' := by
  obtain ⟨p, hx, hy, hz⟩ := h
  obtain ⟨p', hx', hy', hz'⟩ := h'
  rw [isEquivalentObj_iff_of_isCompleteNFoldSegal h1] at hx hy hz hx' hy' hz' ⊢
  have hp : SSet.π₀.mk p = SSet.π₀.mk p' := by
    refine π₀_mk_eq_of_segalMorphism_eq hA fun β => ?_
    fin_cases β
    · exact hx.trans hx'.symm
    · exact hy.trans hy'.symm
  have := congrArg (SSet.mapπ₀ ((A.map foldMorphism).app (op (zeroIndex n)))) hp
  exact hz.symm.trans (this.trans hz')

/-- A monoidal product moved along equivalences of its factors and of itself is a monoidal
product, when `A⟨1⟩` is a complete n-fold Segal space: the relation is one of equivalence
classes of objects. -/
theorem IsTensorObj.of_isEquivalentObj (h1 : IsCompleteNFoldSegal (A.obj (1 : ℕ)))
    {x y z x' y' z' : (A.obj (1 : ℕ)).Obj} (h : IsTensorObj A x y z)
    (hx : IsEquivalentObj (A.obj (1 : ℕ)) x x') (hy : IsEquivalentObj (A.obj (1 : ℕ)) y y')
    (hz : IsEquivalentObj (A.obj (1 : ℕ)) z z') : IsTensorObj A x' y' z' := by
  obtain ⟨p, h₁, h₂, h₃⟩ := h
  exact ⟨p, isEquivalentObj_trans_of_isCompleteNFoldSegal h1 h₁ hx,
    isEquivalentObj_trans_of_isCompleteNFoldSegal h1 h₂ hy,
    isEquivalentObj_trans_of_isCompleteNFoldSegal h1 h₃ hz⟩

/-- In a symmetric monoidal functor from `Γ` whose value `A⟨1⟩` is a complete n-fold Segal
space, the monoidal products of two objects are the objects equivalent to a given one: they
form one equivalence class. -/
theorem IsTensorObj.iff_isEquivalentObj (hA : IsSymmetricMonoidal A)
    (h1 : IsCompleteNFoldSegal (A.obj (1 : ℕ))) {x y z : (A.obj (1 : ℕ)).Obj}
    (hz : IsTensorObj A x y z) (z' : (A.obj (1 : ℕ)).Obj) :
    IsTensorObj A x y z' ↔ IsEquivalentObj (A.obj (1 : ℕ)) z z' :=
  ⟨fun h => hz.isEquivalentObj hA h1 h, fun h =>
    hz.of_isEquivalentObj h1 (IsEquivalentObj.refl _ _) (IsEquivalentObj.refl _ _) h⟩

end Unique

section NatTrans

variable {n : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- Monoidal products pass along maps of functors from `Γ`: a natural transformation `φ`
from `A` to `B`, a symmetric monoidal functor in this setting, carries a monoidal product of
`x` and `y` to a monoidal product of their images. The inclusion of the finite-dimensional
vector spaces among all vector spaces (`HigherCat.fdVectIncl`) is such a map. -/
theorem IsTensorObj.map (φ : A ⟶ B) {x y z : (A.obj (1 : ℕ)).Obj} (h : IsTensorObj A x y z) :
    IsTensorObj B (objMap (φ.app (1 : ℕ)) x) (objMap (φ.app (1 : ℕ)) y)
      (objMap (φ.app (1 : ℕ)) z) := by
  obtain ⟨p, h₁, h₂, h₃⟩ := h
  have key : ∀ f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
      objMap (B.map f) (objMap (φ.app (2 : ℕ)) p) =
        objMap (φ.app (1 : ℕ)) (objMap (A.map f) p) := fun f =>
    congrArg (fun ψ => objMap ψ p) (φ.naturality f).symm
  refine ⟨objMap (φ.app (2 : ℕ)) p, ?_, ?_, ?_⟩
  · rw [key]
    exact isEquivalentObj_objMap _ h₁
  · rw [key]
    exact isEquivalentObj_objMap _ h₂
  · rw [key]
    exact isEquivalentObj_objMap _ h₃

/-- Distinguished objects pass along maps of functors from `Γ`: a natural transformation from `A` to
`B` carries the distinguished objects of `A⟨m⟩` to those of `B⟨m⟩`, when `B` is symmetric
monoidal. -/
theorem IsUnitObj.map (φ : A ⟶ B) (hB : IsSymmetricMonoidal B) {m : SegalGamma} {x : (A.obj m).Obj}
    (h : IsUnitObj A x) : IsUnitObj B (objMap (φ.app m) x) := by
  obtain ⟨-, e, he⟩ := h
  refine ⟨hB, objMap (φ.app (0 : ℕ)) e, ?_⟩
  have key : objMap (B.map (SegalGamma.unitHom m)) (objMap (φ.app (0 : ℕ)) e) =
      objMap (φ.app m) (objMap (A.map (SegalGamma.unitHom m)) e) :=
    congrArg (fun ψ => objMap ψ e) (φ.naturality (SegalGamma.unitHom m)).symm
  exact key.symm ▸ isEquivalentObj_objMap _ he

end NatTrans

section Associativity

/-- The morphism `⟨3⟩ ⟶ ⟨2⟩` of Segal's category `Γ` that sends `1` and `2` to `1` and `3`
to `2`. -/
def mergeFirstMorphism : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun j : Fin 4 => if j = 0 then (0 : Fin 3) else if j = 3 then 2 else 1
      map_point := by decide }

/-- The morphism `⟨3⟩ ⟶ ⟨2⟩` of Segal's category `Γ` that sends `1` to `1` and `2` and `3`
to `2`. -/
def mergeLastMorphism : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun j : Fin 4 => if j = 0 then (0 : Fin 3) else if j = 1 then 1 else 2
      map_point := by decide }

/-- The morphism `⟨3⟩ ⟶ ⟨2⟩` of Segal's category `Γ` that keeps `1` and `2` and sends `3` to
the base point. -/
def forgetLastMorphism : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun j : Fin 4 => if j = 1 then (1 : Fin 3) else if j = 2 then 2 else 0
      map_point := by decide }

/-- The morphism `⟨3⟩ ⟶ ⟨2⟩` of Segal's category `Γ` that sends `2` to `1`, `3` to `2` and
`1` to the base point. -/
def forgetFirstMorphism : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun j : Fin 4 => if j = 2 then (1 : Fin 3) else if j = 3 then 2 else 0
      map_point := by decide }

/-- The identities between the morphisms from `⟨3⟩` to `⟨1⟩` of Segal's category through
which the monoidal product of three objects is formed in the two ways. -/
theorem segalGamma_three_identities :
    forgetLastMorphism ≫ SegalGamma.segalMorphism 2 0 = SegalGamma.segalMorphism 3 0 ∧
    forgetLastMorphism ≫ SegalGamma.segalMorphism 2 1 = SegalGamma.segalMorphism 3 1 ∧
    forgetFirstMorphism ≫ SegalGamma.segalMorphism 2 0 = SegalGamma.segalMorphism 3 1 ∧
    forgetFirstMorphism ≫ SegalGamma.segalMorphism 2 1 = SegalGamma.segalMorphism 3 2 ∧
    mergeFirstMorphism ≫ SegalGamma.segalMorphism 2 0 = forgetLastMorphism ≫ foldMorphism ∧
    mergeFirstMorphism ≫ SegalGamma.segalMorphism 2 1 = SegalGamma.segalMorphism 3 2 ∧
    mergeLastMorphism ≫ SegalGamma.segalMorphism 2 0 = SegalGamma.segalMorphism 3 0 ∧
    mergeLastMorphism ≫ SegalGamma.segalMorphism 2 1 = forgetFirstMorphism ≫ foldMorphism ∧
    mergeFirstMorphism ≫ foldMorphism = mergeLastMorphism ≫ foldMorphism := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext j
    fin_cases j <;> rfl

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- The monoidal product read off a symmetric monoidal functor from `Γ` is associative up to
equivalence, when `A⟨1⟩` is a complete n-fold Segal space: if `u` is a product of `x` and `y`
and `w` one of `y` and `z`, then a product of `u` and `z` is equivalent to a product of `x`
and `w`. Both are the image of one object of `A⟨3⟩` under the map `⟨3⟩ ⟶ ⟨1⟩` that sends
`1`, `2` and `3` to `1`. -/
theorem IsTensorObj.assoc (hA : IsSymmetricMonoidal A)
    (h1 : IsCompleteNFoldSegal (A.obj (1 : ℕ))) {x y z u w t t' : (A.obj (1 : ℕ)).Obj}
    (hxy : IsTensorObj A x y u) (huz : IsTensorObj A u z t) (hyz : IsTensorObj A y z w)
    (hxw : IsTensorObj A x w t') : IsEquivalentObj (A.obj (1 : ℕ)) t t' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := segalGamma_three_identities
  have comp : ∀ {a b c : SegalGamma} (f : a ⟶ b) (g : b ⟶ c) (q : (A.obj a).Obj),
      objMap (A.map g) (objMap (A.map f) q) = objMap (A.map (f ≫ g)) q := by
    intro a b c f g q
    rw [A.map_comp]
    rfl
  have sy : ∀ {a b : (A.obj (1 : ℕ)).Obj}, IsEquivalentObj (A.obj (1 : ℕ)) a b →
      IsEquivalentObj (A.obj (1 : ℕ)) b a := fun h =>
    (isEquivalentObj_iff_of_isCompleteNFoldSegal h1 _ _).2
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal h1 _ _).1 h).symm
  obtain ⟨q, hq⟩ := exists_π₀_mk_segalMorphism_eq hA ![x, y, z]
  have hq' : ∀ β : Fin 3, IsEquivalentObj (A.obj (1 : ℕ))
      (objMap (A.map (SegalGamma.segalMorphism 3 β)) q) (![x, y, z] β) := fun β =>
    (isEquivalentObj_iff_of_isCompleteNFoldSegal h1 _ _).2 (hq β)
  -- the product of `x` and `y` inside `q`
  have hu : IsEquivalentObj (A.obj (1 : ℕ)) u
      (objMap (A.map (forgetLastMorphism ≫ foldMorphism)) q) := by
    refine hxy.isEquivalentObj hA h1 ⟨objMap (A.map forgetLastMorphism) q, ?_, ?_, ?_⟩
    · rw [comp, h₁]
      exact hq' 0
    · rw [comp, h₂]
      exact hq' 1
    · rw [comp]
      exact IsEquivalentObj.refl _ _
  -- the product of `y` and `z` inside `q`
  have hw : IsEquivalentObj (A.obj (1 : ℕ)) w
      (objMap (A.map (forgetFirstMorphism ≫ foldMorphism)) q) := by
    refine hyz.isEquivalentObj hA h1 ⟨objMap (A.map forgetFirstMorphism) q, ?_, ?_, ?_⟩
    · rw [comp, h₃]
      exact hq' 1
    · rw [comp, h₄]
      exact hq' 2
    · rw [comp]
      exact IsEquivalentObj.refl _ _
  have ht : IsEquivalentObj (A.obj (1 : ℕ)) t
      (objMap (A.map (mergeFirstMorphism ≫ foldMorphism)) q) := by
    refine huz.isEquivalentObj hA h1 ⟨objMap (A.map mergeFirstMorphism) q, ?_, ?_, ?_⟩
    · rw [comp, h₅]
      exact sy hu
    · rw [comp, h₆]
      exact hq' 2
    · rw [comp]
      exact IsEquivalentObj.refl _ _
  have ht' : IsEquivalentObj (A.obj (1 : ℕ)) t'
      (objMap (A.map (mergeFirstMorphism ≫ foldMorphism)) q) := by
    refine hxw.isEquivalentObj hA h1 ⟨objMap (A.map mergeLastMorphism) q, ?_, ?_, ?_⟩
    · rw [comp, h₇]
      exact hq' 0
    · rw [comp, h₈]
      exact sy hw
    · rw [comp, h₉]
      exact IsEquivalentObj.refl _ _
  exact isEquivalentObj_trans_of_isCompleteNFoldSegal h1 ht (sy ht')

end Associativity

section GammaMonoid

variable {n : ℕ} {M : Type w} [AddCommMonoid M]

/-- The morphism `⟨2⟩ ⟶ ⟨1⟩` that gives the monoidal product is the fold map of
`Canon.Lemmas.HigherCat.GammaMonoid`. -/
theorem foldMorphism_eq_fold : foldMorphism = SegalGamma.fold :=
  rfl

/-- The morphism `⟨0⟩ ⟶ ⟨1⟩` that gives the unit object is the one of
`Canon.Lemmas.HigherCat.GammaMonoid`. -/
theorem unitMorphism_eq_fromZero : unitMorphism = SegalGamma.fromZero :=
  rfl

/-- In the `Γ`-object of a commutative monoid, the symmetric monoidal category whose objects
are the elements of the monoid with only identity morphisms, two objects are equivalent only
when they are the same element. -/
theorem isEquivalentObj_gammaConst_iff (x y : M) :
    IsEquivalentObj (((gammaConst n).obj (AddCommMonCat.of M)).obj (1 : ℕ))
        (gammaConst.ofElement n _ x) (gammaConst.ofElement n _ y) ↔ x = y := by
  refine (isEquivalentObj_const_discrete_iff n (Fin 1 → M) _ _).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact congrFun h 0
  · rw [h]

/-- In the `Γ`-object of a commutative monoid the monoidal product of objects is the sum:
`z` is a monoidal product of `x` and `y` exactly when `z = x + y`. -/
theorem isTensorObj_gammaConst_iff (x y z : M) :
    IsTensorObj ((gammaConst n).obj (AddCommMonCat.of M)) (gammaConst.ofElement n _ x)
        (gammaConst.ofElement n _ y) (gammaConst.ofElement n _ z) ↔ z = x + y := by
  constructor
  · rintro ⟨p, h₀, h₁, h₂⟩
    have e₀ := (isEquivalentObj_const_discrete_iff n (Fin 1 → M) _ _).1 h₀
    have e₁ := (isEquivalentObj_const_discrete_iff n (Fin 1 → M) _ _).1 h₁
    have e₂ := (isEquivalentObj_const_discrete_iff n (Fin 1 → M) _ _).1 h₂
    have a₀ := congrFun ((gammaConst_map_segalMorphism 2 0 p _ _).symm.trans e₀) 0
    have a₁ := congrFun ((gammaConst_map_segalMorphism 2 1 p _ _).symm.trans e₁) 0
    have a₂ := congrFun ((gammaConst_map_fold p _ _).symm.trans e₂) 0
    change p 0 = x at a₀
    change p 1 = y at a₁
    change p 0 + p 1 = z at a₂
    rw [← a₂, a₀, a₁]
  · rintro rfl
    refine ⟨![x, y], ?_, ?_, ?_⟩
    · refine (isEquivalentObj_const_discrete_iff n (Fin 1 → M) _ _).2 ?_
      exact gammaConst_map_segalMorphism 2 0 ![x, y] _ _
    · refine (isEquivalentObj_const_discrete_iff n (Fin 1 → M) _ _).2 ?_
      exact gammaConst_map_segalMorphism 2 1 ![x, y] _ _
    · refine (isEquivalentObj_const_discrete_iff n (Fin 1 → M) _ _).2 ?_
      exact gammaConst_map_fold ![x, y] _ _

/-- In the `Γ`-object of a commutative monoid the unit object is the zero element. -/
theorem isUnitObj_gammaConst_iff (x : M) :
    IsUnitObj ((gammaConst n).obj (AddCommMonCat.of M)) (gammaConst.ofElement n _ x) ↔
      x = 0 := by
  constructor
  · rintro ⟨-, e, h⟩
    have e₀ := (isEquivalentObj_const_discrete_iff n (Fin 1 → M) _ _).1 h
    exact (congrFun ((gammaConst_map_fromZero e _ _).symm.trans e₀) 0).symm
  · rintro rfl
    exact ⟨(isSymmetricMonoidalComplete_gammaConst n M).1, Fin.elim0,
      (isEquivalentObj_const_discrete_iff n (Fin 1 → M) _ _).2
      (gammaConst_map_fromZero _ _ _)⟩

/-- The distinguished object of every level: in the `Γ`-object of a commutative monoid an
`m`-tuple is a distinguished object of the value at `⟨m⟩` exactly when all its entries are
zero. -/
theorem isUnitObj_gammaConst_tuple_iff (m : ℕ) (x : Fin m → M) :
    IsUnitObj ((gammaConst n).obj (AddCommMonCat.of M)) (m := m) x ↔ x = 0 := by
  have key : ∀ e : (((gammaConst n).obj (AddCommMonCat.of M)).obj (0 : ℕ)).Obj,
      objMap (((gammaConst n).obj (AddCommMonCat.of M)).map (SegalGamma.unitHom m)) e =
        (0 : Fin m → M) := fun e => funext fun j => by
    change gammaPush (SegalGamma.unitHom m).hom.toFun e j = 0
    exact Fintype.sum_empty _
  constructor
  · rintro ⟨-, e, h⟩
    exact ((isEquivalentObj_const_discrete_iff n (Fin m → M) _ _).1 h).symm.trans (key e)
  · rintro rfl
    exact ⟨(isSymmetricMonoidalComplete_gammaConst n M).1, Fin.elim0,
      (isEquivalentObj_const_discrete_iff n (Fin m → M) _ _).2 (key _)⟩

/-- The constant `Γ`-object on two points is not symmetric monoidal, its value at `⟨0⟩` having
two components, and has no unit object, although each of its objects is the image of an object
over `⟨0⟩`: the two would be inequivalent units. -/
theorem not_isUnitObj_const_discrete_bool (b : Bool) :
    ¬ IsUnitObj ((Functor.const SegalGamma).obj ((Functor.const (Fin 0 → SimplexCategory)ᵒᵖ).obj
      ((SimplicialObject.const Type).obj Bool))) (m := (1 : ℕ)) b := by
  rintro ⟨h, -⟩
  obtain ⟨u⟩ := (isSymmetricMonoidal_const_discrete_iff 0 Bool).1 h
  exact Bool.false_ne_true ((u.uniq false).trans (u.uniq true).symm)

/-- The arrows of the `Γ`-object of a commutative monoid form the `Γ`-object of the same
monoid, one dimension down: every arrow is an identity. -/
theorem gammaConst_comp_arrowsFunctor :
    (gammaConst (n + 1)).obj (AddCommMonCat.of M) ⋙ arrowsFunctor n =
      (gammaConst n).obj (AddCommMonCat.of M) :=
  rfl

/-- In the `Γ`-object of a commutative monoid the monoidal product of arrows, read in the
space of all arrows as the presentations read the Deligne tensor product of bimodule
categories, is again the sum. -/
theorem isTensorObj_gammaConst_comp_arrowsFunctor_iff (x y z : M) :
    IsTensorObj ((gammaConst (n + 1)).obj (AddCommMonCat.of M) ⋙ arrowsFunctor n)
        (gammaConst.ofElement n _ x) (gammaConst.ofElement n _ y)
        (gammaConst.ofElement n _ z) ↔ z = x + y :=
  isTensorObj_gammaConst_iff x y z

/-- In the symmetric monoidal 3-category of the natural numbers under addition, `3` is a
monoidal product of `1` and `2` and `4` is not, and `1` is not a unit object. -/
theorem isTensorObj_gammaConst_nat :
    IsTensorObj ((gammaConst 3).obj (AddCommMonCat.of ℕ)) (gammaConst.ofElement 3 _ 1)
        (gammaConst.ofElement 3 _ 2) (gammaConst.ofElement 3 _ 3) ∧
      ¬ IsTensorObj ((gammaConst 3).obj (AddCommMonCat.of ℕ)) (gammaConst.ofElement 3 _ 1)
        (gammaConst.ofElement 3 _ 2) (gammaConst.ofElement 3 _ 4) ∧
        ¬ IsUnitObj ((gammaConst 3).obj (AddCommMonCat.of ℕ)) (gammaConst.ofElement 3 _ 1) :=
  ⟨(isTensorObj_gammaConst_iff 1 2 3).2 rfl,
    fun h => absurd ((isTensorObj_gammaConst_iff 1 2 4).1 h) (by decide),
    fun h => absurd ((isUnitObj_gammaConst_iff 1).1 h) (by decide)⟩

end GammaMonoid

section TensorFamily

/-- Equivalent objects of an (n+1)-uple simplicial space are isomorphic in its homotopy
category. -/
theorem nonempty_iso_hoCat_mk_of_isEquivalentObj {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 1)}
    {x y : X.Obj} (h : IsEquivalentObj X x y) : Nonempty (hoCat.mk x ≅ hoCat.mk y) := by
  obtain ⟨u, v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩ := h
  refine ⟨⟨hoCat.homMk (objMap (X.compFirst x y x) t),
    hoCat.homMk (objMap (X.compSecond x y x) t), ?_, ?_⟩⟩
  · rw [hoCat.homMk_comp, hoCat.homMk_congr h3, hoCat.homMk_idHom]
  · rw [hoCat.homMk_congr (h2.trans h1'.symm), hoCat.homMk_congr (h1.trans h2'.symm),
      hoCat.homMk_comp, hoCat.homMk_congr h3', hoCat.homMk_idHom]

/-- A monoidal product of objects is a family of monoidal products with one member, no
labelled arrows and no exchanges: if `z` is a monoidal product of `x` and `y` in the sense
of `TensorCat.IsTensorObj`, the three objects form a family in the sense of
`TensorCat.IsSymmetricTensorFamily`. -/
theorem IsTensorObj.isSymmetricTensorFamily {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)} {x y z : (A.obj (1 : ℕ)).Obj}
    (hA : IsSymmetricMonoidal A) (h : IsTensorObj A x y z) :
    IsSymmetricTensorFamily A (T := PUnit.{1}) (S := fun _ _ => PEmpty.{1}) (B := PEmpty.{1})
      PEmpty.elim PEmpty.elim (fun _ => x) (fun _ => y) (fun _ => z)
      (fun s => s.elim) (fun s => s.elim) (fun s => s.elim)
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim) := by
  obtain ⟨p, h₀, h₁, h₂⟩ := h
  obtain ⟨a⟩ := nonempty_iso_hoCat_mk_of_isEquivalentObj h₀
  obtain ⟨b⟩ := nonempty_iso_hoCat_mk_of_isEquivalentObj h₁
  obtain ⟨c⟩ := nonempty_iso_hoCat_mk_of_isEquivalentObj h₂
  exact ⟨hA, fun _ => hoCat.mk p, fun _ => a, fun _ => b, fun _ => c, fun s => s.elim,
    fun β => β.elim⟩

variable {M : Type w} [AddCommMonoid M]

/-- In the homotopy category of a value of the `Γ`-object of a commutative monoid, two
objects joined by a morphism are the same tuple. -/
theorem eq_of_hom_hoCat_gammaOne {m : ℕ} {p q : Fin m → M}
    (f : hoCat.mk (X := (gammaOne M).obj m) p ⟶ hoCat.mk (X := (gammaOne M).obj m) q) :
    p = q := by
  obtain ⟨h, -⟩ := hoCat.exists_eq_eqToHom_of_discrete (Fin m → M) f
  exact hoCat.mk_bijective.1 h

/-- In the `Γ`-object of a commutative monoid, the symmetric monoidal category whose objects
are the elements of the monoid with only identity morphisms, labelled objects form a family
of monoidal products exactly when every `K τ` is the sum of `F τ` and `G τ`: the labelled
arrows and the arrows of the exchanges, which are identities, impose nothing more. -/
theorem isSymmetricTensorFamily_gammaOne_iff {T : Type*} {S : T → T → Type*} {B : Type*}
    (l r : B → T) (F G K : T → M)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (((gammaOne M).obj (1 : ℕ)).homSpace
      (gammaConst.ofElement 1 _ (F τ)) (gammaConst.ofElement 1 _ (F τ'))).Obj)
    (Gm : ∀ {τ τ' : T}, S τ τ' → (((gammaOne M).obj (1 : ℕ)).homSpace
      (gammaConst.ofElement 1 _ (G τ)) (gammaConst.ofElement 1 _ (G τ'))).Obj)
    (Km : ∀ {τ τ' : T}, S τ τ' → (((gammaOne M).obj (1 : ℕ)).homSpace
      (gammaConst.ofElement 1 _ (K τ)) (gammaConst.ofElement 1 _ (K τ'))).Obj)
    (Fb : ∀ β : B, (((gammaOne M).obj (1 : ℕ)).homSpace
      (gammaConst.ofElement 1 _ (G (l β))) (gammaConst.ofElement 1 _ (F (r β)))).Obj)
    (Gb : ∀ β : B, (((gammaOne M).obj (1 : ℕ)).homSpace
      (gammaConst.ofElement 1 _ (F (l β))) (gammaConst.ofElement 1 _ (G (r β)))).Obj)
    (Kb : ∀ β : B, (((gammaOne M).obj (1 : ℕ)).homSpace
      (gammaConst.ofElement 1 _ (K (l β))) (gammaConst.ofElement 1 _ (K (r β)))).Obj) :
    IsSymmetricTensorFamily (gammaOne M) l r (fun τ => gammaConst.ofElement 1 _ (F τ))
        (fun τ => gammaConst.ofElement 1 _ (G τ)) (fun τ => gammaConst.ofElement 1 _ (K τ))
        Fm Gm Km Fb Gb Kb ↔ ∀ τ, K τ = F τ + G τ := by
  have hthin : ∀ p q : hoCat ((gammaOne M).obj (1 : ℕ)), Subsingleton (p ⟶ q) :=
    hoCat.subsingleton_hom_of_discrete (Fin 1 → M)
  constructor
  · rintro ⟨-, t, a, b, c, -, -⟩ τ
    obtain ⟨p, hp⟩ := hoCat.mk_bijective.2 (t τ)
    have ha := eq_of_hom_hoCat_gammaOne (hp ▸ (a τ).hom)
    have hb := eq_of_hom_hoCat_gammaOne (hp ▸ (b τ).hom)
    have hc := eq_of_hom_hoCat_gammaOne (hp ▸ (c τ).hom)
    have a₀ := congrFun ((gammaConst_map_segalMorphism 2 0 p _ _).symm.trans ha) 0
    have a₁ := congrFun ((gammaConst_map_segalMorphism 2 1 p _ _).symm.trans hb) 0
    have a₂ := congrFun ((gammaConst_map_fold p _ _).symm.trans hc) 0
    change p 0 = F τ at a₀
    change p 1 = G τ at a₁
    change p 0 + p 1 = K τ at a₂
    rw [← a₂, a₀, a₁]
  · intro h
    have hF : ∀ {τ τ' : T}, S τ τ' → F τ = F τ' := fun s =>
      congrFun (eq_of_hom_hoCat_gammaOne (hoCat.homMk (Fm s))) 0
    have hG : ∀ {τ τ' : T}, S τ τ' → G τ = G τ' := fun s =>
      congrFun (eq_of_hom_hoCat_gammaOne (hoCat.homMk (Gm s))) 0
    have hFb : ∀ β, G (l β) = F (r β) := fun β =>
      congrFun (eq_of_hom_hoCat_gammaOne (hoCat.homMk (Fb β))) 0
    have hGb : ∀ β, F (l β) = G (r β) := fun β =>
      congrFun (eq_of_hom_hoCat_gammaOne (hoCat.homMk (Gb β))) 0
    have key : ∀ x x' y y' : M, x = x' → y = y' →
        hoCat.mk (X := (gammaOne M).obj (2 : ℕ)) ![x, y] = hoCat.mk ![x', y'] := by
      rintro _ _ _ _ rfl rfl
      rfl
    refine ⟨(isSymmetricMonoidalComplete_gammaConst 1 M).1,
      fun τ => hoCat.mk (X := (gammaOne M).obj (2 : ℕ)) ![F τ, G τ],
      fun τ => eqToIso (congrArg hoCat.mk (gammaConst_map_segalMorphism 2 0 ![F τ, G τ] _ _)),
      fun τ => eqToIso (congrArg hoCat.mk (gammaConst_map_segalMorphism 2 1 ![F τ, G τ] _ _)),
      fun τ => eqToIso (congrArg hoCat.mk ((gammaConst_map_fold ![F τ, G τ] _ _).trans
        (funext fun _ => (h τ).symm))), fun {τ τ'} s => ?_, fun β => ?_⟩
    · exact ⟨eqToHom (key _ _ _ _ (hF s) (hG s)), (hthin _ _).elim _ _, (hthin _ _).elim _ _,
        (hthin _ _).elim _ _⟩
    · refine ⟨eqToHom ?_, (hthin _ _).elim _ _, (hthin _ _).elim _ _, (hthin _ _).elim _ _⟩
      refine (hoCat_map_gammaOne_obj_mk M swapMorphism ![F (l β), G (l β)]).trans ?_
      rw [gammaPush_swapMorphism]
      exact key _ _ _ _ (hFb β) (hGb β)

/-- In the symmetric monoidal category of the natural numbers under addition, with only
identity morphisms, the objects `1`, `2` and `3` form a family of monoidal products with one
member, and `1`, `2` and `4` do not. -/
theorem isSymmetricTensorFamily_gammaOne_nat :
    IsSymmetricTensorFamily (gammaOne ℕ) (T := PUnit.{1}) (S := fun _ _ => PEmpty.{1})
        (B := PEmpty.{1}) PEmpty.elim PEmpty.elim (fun _ => gammaConst.ofElement 1 _ 1)
        (fun _ => gammaConst.ofElement 1 _ 2) (fun _ => gammaConst.ofElement 1 _ 3)
        (fun s => s.elim) (fun s => s.elim) (fun s => s.elim)
        (fun β => β.elim) (fun β => β.elim) (fun β => β.elim) ∧
      ¬ IsSymmetricTensorFamily (gammaOne ℕ) (T := PUnit.{1}) (S := fun _ _ => PEmpty.{1})
        (B := PEmpty.{1}) PEmpty.elim PEmpty.elim (fun _ => gammaConst.ofElement 1 _ 1)
        (fun _ => gammaConst.ofElement 1 _ 2) (fun _ => gammaConst.ofElement 1 _ 4)
        (fun s => s.elim) (fun s => s.elim) (fun s => s.elim)
        (fun β => β.elim) (fun β => β.elim) (fun β => β.elim) :=
  ⟨(isSymmetricTensorFamily_gammaOne_iff (M := ℕ) (T := PUnit.{1})
      (S := fun _ _ => PEmpty.{1}) (B := PEmpty.{1}) PEmpty.elim PEmpty.elim (fun _ => 1)
      (fun _ => 2) (fun _ => 3) (fun s => s.elim) (fun s => s.elim) (fun s => s.elim)
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim)).2 fun _ => rfl,
    fun h => absurd ((isSymmetricTensorFamily_gammaOne_iff (M := ℕ) (T := PUnit.{1})
      (S := fun _ _ => PEmpty.{1}) (B := PEmpty.{1}) PEmpty.elim PEmpty.elim (fun _ => 1)
      (fun _ => 2) (fun _ => 4) (fun s => s.elim) (fun s => s.elim) (fun s => s.elim)
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim)).1 h PUnit.unit) (by decide)⟩

/-- Non-example. Only a symmetric monoidal Segal space has monoidal products: in the constant
functor at the category with two objects and one arrow between any two of them, each object is
carried to itself by the whole span, but it is not its own product. -/
theorem not_isSymmetricTensorFamily_const :
    ∃ (X : NUpleSimplicialSpace.{0} 1) (x : X.Obj),
      ¬ IsSymmetricTensorFamily ((Functor.const SegalGamma).obj X) (T := PUnit.{1})
        (S := fun _ _ => PEmpty.{1}) (B := PEmpty.{1}) PEmpty.elim PEmpty.elim (fun _ => x)
        (fun _ => x) (fun _ => x) (fun s => s.elim) (fun s => s.elim) (fun s => s.elim)
        (fun β => β.elim) (fun β => β.elim) (fun β => β.elim) :=
  ⟨_, ComposableArrows.mk₀ (C := Codiscrete Bool) ⟨true⟩, fun h =>
    isDwyerKanEquivalence_pi_lift_and_not_isSymmetricMonoidal_const_discreteSpace.2.2 h.1⟩

end TensorFamily

section InducedMonoidal

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)}

/-- The symmetry law read in a symmetric monoidal structure that the functor induces on its
homotopy category: the structure of the source's Example 3.8. Let the homotopy category of
`A⟨1⟩` carry a symmetric monoidal structure induced by `A`, in the sense of
`HigherCat.InducedComparisons`. Labelled objects and morphisms of the homotopy category that
form a symmetric product through the span and the exchange of `1` and `2`, the relation by
which `TensorCat.IsSymmetricTensorFamily` is defined, form a family of tensor products, with
the braiding: there is one family of isomorphisms `φ x` from the tensor product of `F x` and
`G x` to `K x` under which every `Km s` is the tensor product of `Fm s` and `Gm s`, and every
`Kb β` is the braiding of `F (l β)` and `G (l β)` followed by the tensor product of `Fb β`
and `Gb β`. -/
theorem TCPresentation.IsSymmetricProduct.isBraidedTensorFamily
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    (hA : Nonempty (InducedComparisons A)) {T : Type*} {S : T → T → Type*} {B : Type*}
    {l r : B → T}
    {F G K : T → hoCat (A.obj (1 : ℕ))} {Fm : ∀ {x x' : T}, S x x' → (F x ⟶ F x')}
    {Gm : ∀ {x x' : T}, S x x' → (G x ⟶ G x')} {Km : ∀ {x x' : T}, S x x' → (K x ⟶ K x')}
    {Fb : ∀ β : B, G (l β) ⟶ F (r β)} {Gb : ∀ β : B, F (l β) ⟶ G (r β)}
    {Kb : ∀ β : B, K (l β) ⟶ K (r β)}
    (h : IsSymmetricProduct (hoCat.map (A.map (SegalGamma.segalMorphism 2 0)))
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))) (hoCat.map (A.map foldMorphism))
      (hoCat.map (A.map swapMorphism)) (hoCat_map_swapMorphism_segalMorphism_zero A)
      (hoCat_map_swapMorphism_segalMorphism_one A) (hoCat_map_swapMorphism_foldMorphism A) l r
      F G K Fm Gm Km Fb Gb Kb) :
    IsBraidedTensorFamily l r F G K Fm Gm Km Fb Gb Kb := by
  obtain ⟨⟨-, τ, -, -, hbraid, -⟩⟩ := hA
  have key : ∀ (f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ))
      (s : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ)), foldMorphism = f → swapMorphism = s →
      ∃ (h₁ : ∀ p, (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj
          ((hoCat.map (A.map s)).obj p) = (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj p)
        (h₂ : ∀ p, (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj
          ((hoCat.map (A.map s)).obj p) = (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj p)
        (h₃ : ∀ p, (hoCat.map (A.map f)).obj ((hoCat.map (A.map s)).obj p) =
          (hoCat.map (A.map f)).obj p),
        IsSymmetricProduct (hoCat.map (A.map (SegalGamma.segalMorphism 2 0)))
          (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))) (hoCat.map (A.map f))
          (hoCat.map (A.map s)) h₁ h₂ h₃ l r F G K Fm Gm Km Fb Gb Kb := by
    rintro _ _ rfl rfl
    exact ⟨_, _, _, h⟩
  obtain ⟨h₁, h₂, h₃, t, a, b, c, hnat, hflip⟩ :=
    key (SegalGamma.ofFun ![1, 1]) (SegalGamma.ofFun ![2, 1]) (SegalGamma.hom_ext (by decide))
      (SegalGamma.hom_ext (by decide))
  exact exists_iso_tensor_of_squares (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) τ (fun p => hbraid p) t a b
    c hnat hflip

/-- Isomorphisms `φ T`, one for each presentation `T` of `E` as the Deligne tensor product
of `C` and `D`, from the tensor product of the objects of `C` and `D` to the object of `E`
in a symmetric monoidal structure on the homotopy category of `A⟨1⟩`, carry the Deligne
tensor product to the tensor product: the class of `P.one Q` is the tensor product of the
classes of `P.one M` and `P.one N` whenever the bimodule category `Q` is the Deligne tensor
product of `M` and `N`, and when `T'` presents `E` as the product of `D` and `C` with the
two factors exchanged, the braiding of the objects of `C` and `D` followed by `φ T'` is
`φ T`. -/
def TCPresentation.IsTensorIso [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
    (P : TCPresentation k A) [MonoidalCategory (hoCat (A.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    (φ : ∀ {C D E : FinTensorCat.{w, w, w + 1} k}, FinTensorCat.Product C D E →
      (hoCat.mk (P.obj C) ⊗ hoCat.mk (P.obj D) ≅ hoCat.mk (P.obj E))) : Prop :=
  (∀ {C₁ C₂ C D₁ D₂ D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C₁ D₁}
      {N : FinBimodCat k C₂ D₂} {TC : FinTensorCat.Product C₁ C₂ C}
      {TD : FinTensorCat.Product D₁ D₂ D} {Q : FinBimodCat k C D}
      (_ : FinBimodCat.ExternalProduct M N TC TD Q),
      (hoCat.homMk (P.one M) ⊗ₘ hoCat.homMk (P.one N)) ≫ (φ TD).hom =
        (φ TC).hom ≫ hoCat.homMk (P.one Q)) ∧
    ∀ {C D E : FinTensorCat.{w, w, w + 1} k} {T : FinTensorCat.Product C D E}
      {T' : FinTensorCat.Product D C E}, T.IsFlip T' →
      (β_ (hoCat.mk (P.obj C)) (hoCat.mk (P.obj D))).hom ≫ (φ T').hom = (φ T).hom

/-- The monoidal product of `TC` in a symmetric monoidal structure induced on the homotopy
category. Let the homotopy category of `A⟨1⟩` carry a symmetric monoidal structure induced
by `A`, in the sense of `HigherCat.InducedComparisons`, and let `P` present `TC` on `A`.
Then the object of a Deligne tensor product of `C` and `D` is isomorphic to the tensor
product of the objects of `C` and `D`, by isomorphisms under which the 1-morphism of a
Deligne tensor product of bimodule categories is the tensor product of their 1-morphisms
and the braiding is the exchange of the two Deligne factors. -/
theorem TCPresentation.exists_isTensorIso [PerfectField k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
    (P : TCPresentation k A) [MonoidalCategory (hoCat (A.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] (hA : Nonempty (InducedComparisons A)) :
    ∃ φ : ∀ {C D E : FinTensorCat.{w, w, w + 1} k}, FinTensorCat.Product C D E →
        (hoCat.mk (P.obj C) ⊗ hoCat.mk (P.obj D) ≅ hoCat.mk (P.obj E)),
      P.IsTensorIso φ := by
  obtain ⟨φ, hnat, hflip⟩ :=
    TCPresentation.IsSymmetricProduct.isBraidedTensorFamily hA P.symmetry.2
  refine ⟨fun {C D E} T => φ ⟨C, D, E, T⟩, ?_, ?_⟩
  · intro C₁ C₂ C D₁ D₂ D M N TC TD Q E
    exact hnat (x := ⟨C₁, C₂, C, TC⟩) (x' := ⟨D₁, D₂, D, TD⟩) ⟨M, N, Q, E⟩
  · intro C D E T T' h
    have h₀ := hflip ⟨C, D, E, T, T', ⟨h⟩⟩
    dsimp only at h₀
    rw [hoCat.homMk_idHom, hoCat.homMk_idHom, hoCat.homMk_idHom, Category.comp_id,
      tensorHom_id, MonoidalCategory.id_whiskerRight, Category.id_comp] at h₀
    exact h₀

end InducedMonoidal

/-- Pushing a pair forward along the map `⟨2⟩ ⟶ ⟨1⟩` that sends `1` and `2` to `1` adds its
two entries. -/
theorem gammaPush_foldMorphism {N : Type w} [AddCommMonoid N] (T : Fin 2 → N) (j : Fin 1) :
    gammaPush foldMorphism.hom.toFun T j = T 0 + T 1 := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [gammaPush, Fin.sum_univ_two, foldMorphism]

/-- The monoidal product of arrows is the monoidal product of objects one level up. In the
`Γ`-object of a commutative monoid `M` regarded as a category with one object all objects are
equal, and the arrow `z` is, in the space of all arrows, a monoidal product of the arrows `x`
and `y` exactly when `z` is their sum: passing from an arrow to the space of all arrows
forgets nothing. -/
theorem isTensorObj_deloopGamma_homSpaceArrow_iff (M : Type w) [AddCommMonoid M] (x y z : M) :
    IsTensorObj (deloopGamma.obj (AddCommMonCat.of M) ⋙ arrowsFunctor 0)
        (objMap (homSpaceArrow ((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)) _ _)
          (deloopGamma.arrow M x))
        (objMap (homSpaceArrow ((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)) _ _)
          (deloopGamma.arrow M y))
        (objMap (homSpaceArrow ((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)) _ _)
          (deloopGamma.arrow M z)) ↔ z = x + y := by
  let A := deloopGamma.obj (AddCommMonCat.of M)
  let N := nerve (SingleObj (Multiplicative (Fin 1 → M)))
  -- an edge of the nerve is the tuple of its morphism
  let tup (m : ℕ) (p : ComposableArrows (SingleObj (Multiplicative (Fin m → M))) 1) : Fin m → M :=
    Multiplicative.toAdd (α := Fin m → M) p.hom
  have harrow (a : M) :
      tup 1 (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (deloopGamma.arrow M a)) = fun _ => a :=
    congrArg (fun e : N.Edge (deloopGamma.point M 1) (deloopGamma.point M 1) => tup 1 e.edge)
      ((discreteSpace.homObjEquiv N _ _).apply_symm_apply
        (nerve.homEquiv.symm (Multiplicative.ofAdd fun _ : Fin 1 => a)))
  have htup (a : M) (q : ComposableArrows (SingleObj (Multiplicative (Fin 1 → M))) 1) :
      IsEquivalentObj ((A ⋙ arrowsFunctor 0).obj (1 : ℕ)) q
        (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (deloopGamma.arrow M a)) ↔ tup 1 q 0 = a := by
    let r : ComposableArrows (SingleObj (Multiplicative (Fin 1 → M))) 1 :=
      objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (deloopGamma.arrow M a)
    refine ⟨fun h => (congrArg (tup 1 · 0) (congrArg (π₀DiscreteEquiv _) h)).trans
      (congrFun (harrow a) 0), fun h => congrArg SSet.π₀.mk (ComposableArrows.ext₁ rfl rfl
        (Eq.trans (b := r.hom) (Multiplicative.toAdd.injective (α := Fin 1 → M) ?_)
          ((Category.id_comp (r.hom ≫ 𝟙 r.right)).trans (Category.comp_id r.hom)).symm))⟩
    exact (funext fun j => (congrArg _ (Subsingleton.elim j 0)).trans h).trans (harrow a).symm
  refine (exists_congr fun p =>
    and_congr (htup x _) (and_congr (htup y _) (htup z _))).trans ⟨?_, ?_⟩
  · rintro ⟨p, rfl, rfl, rfl⟩
    exact (gammaPush_foldMorphism (tup 2 p) 0).trans (congrArg₂ (· + ·)
      (gammaPush_segalMorphism 2 0 (tup 2 p) 0).symm (gammaPush_segalMorphism 2 1 (tup 2 p) 0).symm)
  · rintro rfl
    let p : ComposableArrows (SingleObj (Multiplicative (Fin 2 → M))) 1 :=
      .mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _) (Multiplicative.ofAdd ![x, y])
    exact ⟨p, gammaPush_segalMorphism 2 0 ![x, y] 0, gammaPush_segalMorphism 2 1 ![x, y] 0,
      gammaPush_foldMorphism ![x, y] 0⟩

section ElementArrows

open TCPresentation (IsDeligneSymmetric IsDeligneProductTwo IsDeligneProductThree)

/-- In the `Γ`-object of a commutative monoid with one object, where arrows are elements, labels
form a family of monoidal products exactly when every third arrow is the sum of the first two, up to
one invertible element for every index. -/
theorem isSymmetricTensorFamily_deloopGamma_iff {M : Type w} [AddCommMonoid M] {T : Type*}
    {S : T → T → Type*} {B : Type*} {l r : B → T}
    {F G K : T → ((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' →
      (((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' →
      (((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' →
      (((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj}
    {Fb : ∀ β : B,
      (((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (G (l β)) (F (r β))).Obj}
    {Gb : ∀ β : B,
      (((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (F (l β)) (G (r β))).Obj}
    {Kb : ∀ β : B,
      (((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (K (l β)) (K (r β))).Obj} :
    IsSymmetricTensorFamily (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) l r F G K
        Fm Gm Km Fb Gb Kb ↔
      ∃ c : T → AddUnits M,
        (∀ {τ τ' : T} (s : S τ τ'), c τ' + (deloopGamma.homEquiv M 1 _ _ (Fm s) 0 +
          deloopGamma.homEquiv M 1 _ _ (Gm s) 0) = deloopGamma.homEquiv M 1 _ _ (Km s) 0 + c τ) ∧
        ∀ β : B, c (r β) + (deloopGamma.homEquiv M 1 _ _ (Fb β) 0 +
          deloopGamma.homEquiv M 1 _ _ (Gb β) 0) =
            deloopGamma.homEquiv M 1 _ _ (Kb β) 0 + c (l β) := by
  let A := deloopGamma.obj (AddCommMonCat.of M)
  have hcomp {p q q' r : hoCat (A.obj (1 : ℕ))} {f : p ⟶ q} {a' : q ⟶ r} {a : p ⟶ q'}
      {g : q' ⟶ r} : f ≫ a' = a ≫ g ↔ deloopGamma.hoTuple f 0 + deloopGamma.hoTuple a' 0 =
        deloopGamma.hoTuple a 0 + deloopGamma.hoTuple g 0 := by
    rw [← deloopGamma.hoTuple_injective.eq_iff, deloopGamma.hoTuple_comp, deloopGamma.hoTuple_comp,
      funext_iff, Fin.forall_fin_one, Pi.add_apply, Pi.add_apply]
  have hswap {p q q' : hoCat (A.obj (1 : ℕ))} (e : p = q) (a : q ⟶ q') :
      deloopGamma.hoTuple (eqToHom e ≫ a) 0 = deloopGamma.hoTuple a 0 := by
    rw [deloopGamma.hoTuple_comp, deloopGamma.hoTuple_eqToHom, zero_add]
  have h₁ {p q : hoCat (A.obj (2 : ℕ))} (u : p ⟶ q) : deloopGamma.hoTuple
      ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).map u) 0 = deloopGamma.hoTuple u 0 :=
    (congrFun (deloopGamma.hoTuple_map _ u) 0).trans (gammaPush_segalMorphism 2 0 _ 0)
  have h₂ {p q : hoCat (A.obj (2 : ℕ))} (u : p ⟶ q) : deloopGamma.hoTuple
      ((hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).map u) 0 = deloopGamma.hoTuple u 1 :=
    (congrFun (deloopGamma.hoTuple_map _ u) 0).trans (gammaPush_segalMorphism 2 1 _ 0)
  have h₃ {p q : hoCat (A.obj (2 : ℕ))} (u : p ⟶ q) : deloopGamma.hoTuple
      ((hoCat.map (A.map foldMorphism)).map u) 0 =
        deloopGamma.hoTuple u 0 + deloopGamma.hoTuple u 1 :=
    (congrFun (deloopGamma.hoTuple_map _ u) 0).trans (by
      simp [gammaPush, Fin.sum_univ_two, foldMorphism])
  constructor
  · rintro ⟨-, t, a, b, c, hs, hb⟩
    have hunit {p q : hoCat (A.obj (1 : ℕ))} (e : p ≅ q) :
        ∃ v : AddUnits M, v = deloopGamma.hoTuple e.hom 0 := by
      have h₀ := congrFun (congrArg deloopGamma.hoTuple e.hom_inv_id) 0
      rw [deloopGamma.hoTuple_comp, deloopGamma.hoTuple_id] at h₀
      exact ⟨⟨_, _, h₀, (add_comm _ _).trans h₀⟩, rfl⟩
    choose α hα using fun τ => hunit (a τ)
    choose β hβ using fun τ => hunit (b τ)
    choose γ hγ using fun τ => hunit (c τ)
    have key {a a' b b' c c' : AddUnits M} {x y z u v : M} (e₁ : u + a' = a + x)
        (e₂ : v + b' = b + y) (e₃ : u + v + c' = c + z) :
        ((c' - a' - b' : AddUnits M) : M) + (x + y) = z + (c - a - b : AddUnits M) := by
      simp only [sub_eq_add_neg, AddUnits.val_add]
      calc c' + ↑(-a') + ↑(-b') + (x + y)
          = c' + ↑(-a') + ↑(-b') + (↑(-a) + (u + a') + (↑(-b) + (v + b'))) := by
            rw [e₁, e₂, AddUnits.neg_add_cancel_left, AddUnits.neg_add_cancel_left]
        _ = ↑(-a') + a' + (↑(-b') + b') + (u + v + c' + ↑(-a) + ↑(-b)) := by abel
        _ = z + (c + ↑(-a) + ↑(-b)) := by
            rw [AddUnits.neg_add, AddUnits.neg_add, e₃]
            abel
    refine ⟨fun τ => γ τ - α τ - β τ, fun {τ τ'} s => ?_, fun i => ?_⟩
    · obtain ⟨u, e₁, e₂, e₃⟩ := hs s
      rw [hcomp, deloopGamma.hoTuple_homMk, ← hα, ← hα, h₁] at e₁
      rw [hcomp, deloopGamma.hoTuple_homMk, ← hβ, ← hβ, h₂] at e₂
      rw [hcomp, deloopGamma.hoTuple_homMk, ← hγ, ← hγ, h₃] at e₃
      exact key e₁ e₂ e₃
    · obtain ⟨u, e₁, e₂, e₃⟩ := hb i
      rw [← Category.assoc, hcomp, hswap, deloopGamma.hoTuple_homMk, ← hα, ← hβ, h₁] at e₁
      rw [← Category.assoc, hcomp, hswap, deloopGamma.hoTuple_homMk, ← hβ, ← hα, h₂] at e₂
      rw [← Category.assoc, hcomp, hswap, deloopGamma.hoTuple_homMk, ← hγ, ← hγ, h₃] at e₃
      exact (key e₁ e₂ e₃).trans (congrArg _ (congrArg _ (sub_right_comm _ _ _)))
  · rintro ⟨c, hs, hb⟩
    let p : hoCat (A.obj (2 : ℕ)) := hoCat.mk (deloopGamma.point M 2)
    choose e he using fun (q q' : hoCat (A.obj (1 : ℕ))) (y : AddUnits M) =>
      show ∃ e : q ≅ q', deloopGamma.hoTuple e.hom 0 = y by
        obtain ⟨u, hu⟩ := deloopGamma.exists_hoTuple_eq q q' fun _ => (y : M)
        obtain ⟨v, hv⟩ := deloopGamma.exists_hoTuple_eq q' q fun _ => ((-y : AddUnits M) : M)
        refine ⟨⟨u, v, deloopGamma.hoTuple_injective ?_, deloopGamma.hoTuple_injective ?_⟩,
          congrFun hu 0⟩
        · rw [deloopGamma.hoTuple_comp, deloopGamma.hoTuple_id, hu, hv]
          exact funext fun _ => y.add_neg
        · rw [deloopGamma.hoTuple_comp, deloopGamma.hoTuple_id, hu, hv]
          exact funext fun _ => y.neg_add
    choose u hu using fun (q : hoCat (A.obj (2 : ℕ))) (x y : M) =>
      deloopGamma.exists_hoTuple_eq q p ![x, y]
    refine ⟨isSymmetricMonoidal_deloopGamma M, fun _ => p, fun _ => e _ _ 0, fun _ => e _ _ 0,
      fun τ => e _ _ (c τ), fun {τ τ'} s => ⟨u _ (deloopGamma.homEquiv M 1 _ _ (Fm s) 0)
        (deloopGamma.homEquiv M 1 _ _ (Gm s) 0), hcomp.2 ?_, hcomp.2 ?_, hcomp.2 ?_⟩,
      fun i => ⟨u _ (deloopGamma.homEquiv M 1 _ _ (Fb i) 0)
        (deloopGamma.homEquiv M 1 _ _ (Gb i) 0), ?_, ?_, ?_⟩⟩
    · rw [h₁, hu, he, he, deloopGamma.hoTuple_homMk]
      exact add_comm _ _
    · rw [h₂, hu, he, he, deloopGamma.hoTuple_homMk]
      exact add_comm _ _
    · rw [h₃, hu, he, he, deloopGamma.hoTuple_homMk]
      exact (add_comm _ _).trans ((hs s).trans (add_comm _ _))
    · rw [← Category.assoc, hcomp, hswap, h₁, hu, he, he, deloopGamma.hoTuple_homMk]
      exact add_comm _ _
    · rw [← Category.assoc, hcomp, hswap, h₂, hu, he, he, deloopGamma.hoTuple_homMk]
      exact add_comm _ _
    · rw [← Category.assoc, hcomp, hswap, h₃, hu, he, he, deloopGamma.hoTuple_homMk]
      exact (add_comm _ _).trans ((hb i).trans (add_comm _ _))

/-- In the `Γ`-object of a commutative monoid regarded as a category with one object, the arrows
`x`, `y`, `z` of a label and the arrows `x'`, `y'`, `z'` of an exchange form a family of monoidal
products exactly when `z = x + y` and `z' = x' + y'`: the product of arrows is the sum and the
braiding of the one object with itself is the identity. -/
theorem isSymmetricTensorFamily_deloopGamma_add_iff {M : Type w} [AddCommMonoid M]
    (x y z x' y' z' : M) :
    IsSymmetricTensorFamily (n := 0) (deloopGamma.obj (AddCommMonCat.of M))
        (T := PUnit.{1}) (S := fun _ _ => PUnit.{1}) (B := PUnit.{1}) id id
        (fun _ => deloopGamma.point M 1) (fun _ => deloopGamma.point M 1)
        (fun _ => deloopGamma.point M 1) (fun _ => deloopGamma.arrow M x)
        (fun _ => deloopGamma.arrow M y) (fun _ => deloopGamma.arrow M z)
        (fun _ => deloopGamma.arrow M x') (fun _ => deloopGamma.arrow M y')
        (fun _ => deloopGamma.arrow M z') ↔ z = x + y ∧ z' = x' + y' := by
  rw [isSymmetricTensorFamily_deloopGamma_iff]
  simp only [deloopGamma.homEquiv_arrow]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, h, h'⟩
    exact ⟨(AddUnits.add_right_inj (c ⟨⟩)).1 ((add_comm _ _).trans (h ⟨⟩).symm),
      (AddUnits.add_right_inj (c ⟨⟩)).1 ((add_comm _ _).trans (h' ⟨⟩).symm)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, fun _ => add_comm _ _, fun _ => add_comm _ _⟩

/-- In the `Γ`-object of the integers regarded as a category with one object, the arrows `1`,
`2` and `4` do not form a family of monoidal products, neither as labelled arrows, with
identities as the arrows of an exchange, nor as the arrows of an exchange, with identities as
labelled arrows: the product of the arrows `1` and `2` is the arrow `3`, with or without the
braiding. -/
theorem not_isSymmetricTensorFamily_deloopGamma_int :
    (¬ IsSymmetricTensorFamily (n := 0) (deloopGamma.obj (AddCommMonCat.of ℤ))
        (T := PUnit.{1}) (S := fun _ _ => PUnit.{1}) (B := PUnit.{1}) id id
        (fun _ => deloopGamma.point ℤ 1) (fun _ => deloopGamma.point ℤ 1)
        (fun _ => deloopGamma.point ℤ 1) (fun _ => deloopGamma.arrow ℤ 1)
        (fun _ => deloopGamma.arrow ℤ 2) (fun _ => deloopGamma.arrow ℤ 4)
        (fun _ => deloopGamma.arrow ℤ 0) (fun _ => deloopGamma.arrow ℤ 0)
        (fun _ => deloopGamma.arrow ℤ 0)) ∧
      ¬ IsSymmetricTensorFamily (n := 0) (deloopGamma.obj (AddCommMonCat.of ℤ))
        (T := PUnit.{1}) (S := fun _ _ => PUnit.{1}) (B := PUnit.{1}) id id
        (fun _ => deloopGamma.point ℤ 1) (fun _ => deloopGamma.point ℤ 1)
        (fun _ => deloopGamma.point ℤ 1) (fun _ => deloopGamma.arrow ℤ 0)
        (fun _ => deloopGamma.arrow ℤ 0) (fun _ => deloopGamma.arrow ℤ 0)
        (fun _ => deloopGamma.arrow ℤ 1) (fun _ => deloopGamma.arrow ℤ 2)
        (fun _ => deloopGamma.arrow ℤ 4) := by
  rw [isSymmetricTensorFamily_deloopGamma_add_iff, isSymmetricTensorFamily_deloopGamma_add_iff]
  decide

/-- The identifications of the products may differ from index to index, and the braiding is seen.
In the `Γ`-object of the signs, the group with two elements regarded as a category with one object,
let the indices be the two signs, let the labelled arrow from `a` to `b` have the arrows `0`, `0`
and `a + b`, and let the exchange of the index `a` be the index `a + δ`, with identities as its
arrows. These labels form a family of monoidal products, through the identifications `a`, exactly
when `δ = 0`: the braiding of this `Γ`-object is the identity, so that exchanging two factors does
not change the identification by a sign, the rule of signs of graded lines. -/
theorem isSymmetricTensorFamily_deloopGamma_zmod_two_iff (δ : ZMod 2) :
    IsSymmetricTensorFamily (n := 0) (deloopGamma.obj (AddCommMonCat.of (ZMod 2)))
        (T := ZMod 2) (S := fun _ _ => PUnit.{1}) (B := ZMod 2) id (· + δ)
        (fun _ => deloopGamma.point (ZMod 2) 1) (fun _ => deloopGamma.point (ZMod 2) 1)
        (fun _ => deloopGamma.point (ZMod 2) 1) (fun _ => deloopGamma.arrow (ZMod 2) 0)
        (fun _ => deloopGamma.arrow (ZMod 2) 0)
        (fun {a b} _ => deloopGamma.arrow (ZMod 2) (a + b))
        (fun _ => deloopGamma.arrow (ZMod 2) 0) (fun _ => deloopGamma.arrow (ZMod 2) 0)
        (fun _ => deloopGamma.arrow (ZMod 2) 0) ↔ δ = 0 := by
  rw [isSymmetricTensorFamily_deloopGamma_iff]
  simp only [deloopGamma.homEquiv_arrow]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, h, h'⟩
    simpa using (h (τ := 0) (τ' := 0 + δ) ⟨⟩).symm.trans (h' 0)
  · rintro rfl
    exact ⟨fun a => toAddUnits a, fun {a b} _ => by decide +revert, by decide⟩

/-- The Deligne tensor product of bimodule categories is seen on arrows, not only on objects.
In the `Γ`-object of a commutative group regarded as a category with one object, labelling
every bimodule category by the arrow `x` makes the monoidal product the Deligne tensor product
only for `x = 0`: the identity bimodule categories of a Deligne product of tensor categories
would have `x + x = x`. For the integers and `x = 1` all products of objects are
still right. -/
theorem isDeligneSymmetric_deloopGamma_iff {k : Type w} [Field k] {M : Type w} [AddCommGroup M]
    (x : M) : IsDeligneSymmetric (k := k) (n := 0) (deloopGamma.obj (AddCommMonCat.of M))
      (fun _ => deloopGamma.point M 1) (fun _ => deloopGamma.arrow M x) ↔ x = 0 := by
  rw [IsDeligneSymmetric, isSymmetricTensorFamily_deloopGamma_iff]
  simp only [deloopGamma.homEquiv_arrow, deloopGamma.homEquiv_idHom]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, h, -⟩
    let T := FinTensorCat.vectProduct k
    exact add_eq_left.1 (add_left_cancel ((h (τ := ⟨_, _, _, T⟩) (τ' := ⟨_, _, _, T⟩)
      ⟨_, _, _, FinBimodCat.ExternalProduct.regular T⟩).trans (add_comm _ _)))
  · rintro rfl
    exact ⟨0, by simp, by simp⟩

/-- The same one level up: labelling every bimodule functor by the arrow `x` makes the
monoidal product the Deligne tensor product only for `x = 0`, as the identity functors of a
Deligne product of bimodule categories have the identity functor as their product, through
the identifications that serve every functor with that source or that target. -/
theorem isDeligneProductTwo_deloopGamma_iff {k : Type w} [Field k] {M : Type w} [AddCommGroup M]
    [PerfectField k] (x : M) :
    IsDeligneProductTwo (k := k) (n := 0) (deloopGamma.obj (AddCommMonCat.of M))
      (fun _ => deloopGamma.point M 1) (fun _ => deloopGamma.arrow M x) ↔ x = 0 := by
  refine ⟨fun H => ?_, ?_⟩
  · let T := FinTensorCat.vectProduct k
    let E := FinBimodCat.ExternalProduct.regular T
    obtain ⟨c, h⟩ := (isSymmetricTensorFamily_deloopGamma_const_iff x).1 (H T T)
    exact left_eq_add.1 (h (τ := ⟨_, _, _, E⟩) (τ' := ⟨_, _, _, E⟩) ⟨(𝟙 _, 𝟙 _, 𝟙 _), _,
      SubThreeCat.isProductTransformation_id (SubThreeCat.isProductVia_id E)⟩)
  · rintro rfl C₁ C₂ C D₁ D₂ D TC TD
    exact (isSymmetricTensorFamily_deloopGamma_const_iff 0).2 ⟨0, fun _ => (add_zero _).symm⟩

/-- The same two levels up: labelling every bimodule transformation by the arrow `x` makes
the monoidal product the Deligne tensor product only for `x = 0`, as the identity
transformations of a Deligne product of functors have the identity transformation as their
product. -/
theorem isDeligneProductThree_deloopGamma_iff {k : Type w} [Field k] {M : Type w} [AddCommGroup M]
    [PerfectField k] (x : M) :
    IsDeligneProductThree (k := k) (n := 0) (deloopGamma.obj (AddCommMonCat.of M))
      (fun _ => deloopGamma.point M 1) (fun _ => deloopGamma.arrow M x) ↔ x = 0 := by
  refine ⟨fun H => ?_, ?_⟩
  · let E := FinBimodCat.ExternalProduct.regular (FinTensorCat.vectProduct k)
    have hE := SubThreeCat.isProductTransformation_id (SubThreeCat.isProductVia_id E)
    obtain ⟨c, h⟩ := (isSymmetricTensorFamily_deloopGamma_const_iff x).1 (H E E)
    exact left_eq_add.1 (h (τ := ⟨_, _, _, _, hE⟩) (τ' := ⟨_, _, _, _, hE⟩) ⟨(𝟙 _, 𝟙 _, 𝟙 _), hE⟩)
  · rintro rfl
    exact fun _ _ =>
      (isSymmetricTensorFamily_deloopGamma_const_iff 0).2 ⟨0, fun _ => (add_zero _).symm⟩

open Classical in
/-- Nothing is asked of bimodule categories that are not products. In the `Γ`-object of a
commutative monoid with one object and an element `t` with `t + t = t`, labelling the bimodule
categories with only zero objects by `t` and the others by `0` makes the monoidal product the
Deligne tensor product: a product is zero exactly when one of its factors is. -/
theorem isDeligneSymmetric_deloopGamma_isZero {M : Type w} [AddCommMonoid M] {k : Type w} [Field k]
    {t : M} (ht : t + t = t) :
    IsDeligneSymmetric (k := k) (n := 0) (deloopGamma.obj (AddCommMonCat.of M))
      (fun _ => deloopGamma.point M 1)
      (fun N => deloopGamma.arrow M (if ∀ x : N.carrier, Limits.IsZero x then t else 0)) := by
  rw [IsDeligneSymmetric, isSymmetricTensorFamily_deloopGamma_iff]
  simp only [deloopGamma.homEquiv_arrow, deloopGamma.homEquiv_idHom]
  refine ⟨0, fun s => ?_, by simp⟩
  rw [s.2.2.2.forall_isZero_iff]
  by_cases h₁ : ∀ x : s.1.carrier, Limits.IsZero x <;>
    by_cases h₂ : ∀ x : s.2.1.carrier, Limits.IsZero x <;> simp [h₁, h₂, ht]

open Classical in
/-- The same one level up: the zero bimodule functors are labelled by `t` and the others by `0`. -/
theorem isDeligneProductTwo_deloopGamma_isZero {M : Type w} [AddCommMonoid M] {k : Type w} [Field k]
    [PerfectField k] {t : M} (ht : t + t = t) :
    IsDeligneProductTwo (k := k) (n := 0) (deloopGamma.obj (AddCommMonCat.of M))
      (fun _ => deloopGamma.point M 1) (fun {_ _ N _} f => deloopGamma.arrow M
        (if ∀ x : N.carrier, 𝟙 (f.toFunctor.obj x) = 0 then t else 0)) := by
  intro C₁ C₂ C D₁ D₂ D TC TD
  rw [isSymmetricTensorFamily_deloopGamma_iff]
  simp only [deloopGamma.homEquiv_arrow]
  refine ⟨0, fun {τ τ'} s => ?_, by simp⟩
  have h : (∀ x, 𝟙 (s.1.2.2.toFunctor.obj x) = 0) ↔ (∀ x, 𝟙 (s.1.1.toFunctor.obj x) = 0) ∨
      ∀ x, 𝟙 (s.1.2.1.toFunctor.obj x) = 0 := s.2.choose_spec.eq_zero_iff
  rw [h]
  by_cases h₁ : ∀ x, 𝟙 (s.1.1.toFunctor.obj x) = 0 <;>
    by_cases h₂ : ∀ x, 𝟙 (s.1.2.1.toFunctor.obj x) = 0 <;> simp [h₁, h₂, ht]

open Classical in
/-- The same two levels up: the zero bimodule transformations are labelled by `t` and the others by
`0`. -/
theorem isDeligneProductThree_deloopGamma_isZero {M : Type w} [AddCommMonoid M] {k : Type w}
    [Field k] [PerfectField k] {t : M} (ht : t + t = t) :
    IsDeligneProductThree (k := k) (n := 0) (deloopGamma.obj (AddCommMonCat.of M))
      (fun _ => deloopGamma.point M 1) (fun {_ _ N _ _ _} η => deloopGamma.arrow M
        (if ∀ x : N.carrier, η.1.app x = 0 then t else 0)) := by
  intro C₁ C₂ C D₁ D₂ D N₁ N₁' N₂ N₂' TC TD Q Q' E E'
  rw [isSymmetricTensorFamily_deloopGamma_iff]
  simp only [deloopGamma.homEquiv_arrow]
  refine ⟨0, fun s => ?_, by simp⟩
  rw [s.2.eq_zero_iff]
  by_cases h₁ : ∀ x : N₁.carrier, s.1.1.1.app x = 0 <;>
    by_cases h₂ : ∀ x : N₂.carrier, s.1.2.1.1.app x = 0 <;> simp [h₁, h₂, ht]

open CommModules in
/-- The exchange law asks something of exchanged presentations only: it holds of the labelling of
every bimodule category by the zero arrow, although the presentation of the modules over `k × k` as
`Vect ⊠ Mod(k × k)` twisted by the exchange of the two factors of `k × k` is not an exchange of the
standard one. -/
theorem isDeligneSymmetric_deloopGamma_zero_and_not_isFlip {k : Type w} [Field k] {M : Type w}
    [AddCommGroup M] :
    IsDeligneSymmetric (k := k) (n := 0) (deloopGamma.obj (AddCommMonCat.of M))
        (fun _ => deloopGamma.point M 1) (fun _ => deloopGamma.arrow M 0) ∧
      ¬ (commProduct (Algebra.TensorProduct.rid k k (k × k))).IsFlip
        (commProduct ((Algebra.TensorProduct.lid k (k × k)).trans
          (AlgEquiv.ofRingEquiv (f := (RingEquiv.prodComm : k × k ≃+* k × k)) fun _ => rfl))) :=
  ⟨(isDeligneSymmetric_deloopGamma_iff 0).2 rfl, not_isFlip_pairVectProduct_twisted k⟩

/-- A computed example and non-example: in the symmetric monoidal 3-category of a commutative
monoid, with only identities above the objects, giving every finite tensor category the object `a`
and every other cell an identity makes the monoidal structure the Deligne tensor product exactly
when `a` is the unit `0`. -/
theorem isDeligneMonoidal_gammaConst_iff {M : Type w} [AddCommMonoid M] (k : Type w) [Field k]
    [PerfectField k] (a : M) :
    let A := (gammaConst 3).obj (AddCommMonCat.of M)
    let x : (A.obj (1 : ℕ)).Obj := gammaConst.ofElement 3 _ a
    IsDeligneMonoidal (k := k) A (fun _ => x) (fun _ => (A.obj (1 : ℕ)).idHom x)
      (fun _ => (oneHom (A.obj (1 : ℕ)) x x).idHom ((A.obj (1 : ℕ)).idHom x))
      (fun _ => (twoHom (A.obj (1 : ℕ)) ((A.obj (1 : ℕ)).idHom x)
        ((A.obj (1 : ℕ)).idHom x)).idHom
        ((oneHom (A.obj (1 : ℕ)) x x).idHom ((A.obj (1 : ℕ)).idHom x))) ↔ a = 0 := by
  intro A x
  refine ⟨fun h => (isUnitObj_gammaConst_iff a).1 h.2.1, ?_⟩
  rintro rfl
  have h0 : (0 : M) + 0 = 0 := add_zero 0
  refine ⟨(isSymmetricMonoidalComplete_gammaConst 3 M).1, (isUnitObj_gammaConst_iff 0).2 rfl,
    isSymmetricTensorFamily_gammaConst_const (n := 2) h0 _ _ _ _ _ (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) _ _ _ _ _ _, fun TC TD => ?_, fun E E' => ?_⟩
  · refine isSymmetricTensorFamily_gammaConst_const (M := M) (n := 1) (x := 0) h0 _ _ _ _ _
      ?_ ?_ ?_ _ _ _ _ _ _ <;> exact fun _ => objMap_homSpaceArrow_idHom_eq _ x
  · refine isSymmetricTensorFamily_gammaConst_const (M := M) (n := 0) (x := 0) h0 _ _ _ _ _
      ?_ ?_ ?_ _ _ _ _ _ _ <;> exact fun _ => ((congrArg (objMap _)
        (objMap_homSpaceArrow_idHom_eq _ _)).trans (objMap_idArrow _ _)).trans
          (congrArg _ (objMap_homSpaceArrow_idHom_eq _ x))

end ElementArrows

section GammaNerve

universe v u

variable (G : SegalGamma ⥤ Cat.{v, u})

/-- The image of the point of an object under a morphism of Segal's category is the point of
its image. -/
theorem objMap_gammaNerve_map_isoNervePoint {m k : SegalGamma} (φ : m ⟶ k) (e : G.obj m) :
    objMap ((gammaNerve G).map φ) (isoNervePoint e) =
      isoNervePoint ((G.map φ).toFunctor.obj e) :=
  isoNerveMap_app_isoNervePoint (G.map φ).toFunctor e

/-- The monoidal product in the symmetric monoidal Segal space of a functor `G` from Segal's
category to categories (the source's Example 3.11, the classification diagram of a symmetric
monoidal category): the object `c` of `G⟨1⟩` is a monoidal product of `a` and `b` exactly when
some object of `G⟨2⟩` has images isomorphic to `a` and `b` under the two Segal functors and an
image isomorphic to `c` under the functor of the map that sends `1` and `2` to `1`. -/
theorem isTensorObj_gammaNerve_iff (a b c : G.obj (1 : ℕ)) :
    IsTensorObj (gammaNerve G) (isoNervePoint a) (isoNervePoint b) (isoNervePoint c) ↔
      ∃ p : G.obj (2 : ℕ),
        Nonempty ((G.map (SegalGamma.segalMorphism 2 0)).toFunctor.obj p ≅ a) ∧
          Nonempty ((G.map (SegalGamma.segalMorphism 2 1)).toFunctor.obj p ≅ b) ∧
            Nonempty ((G.map foldMorphism).toFunctor.obj p ≅ c) := by
  have key : ∀ {m : SegalGamma} (φ : m ⟶ (1 : ℕ)) (p : G.obj m) (a : G.obj (1 : ℕ)),
      IsEquivalentObj ((gammaNerve G).obj (1 : ℕ))
          (objMap ((gammaNerve G).map φ) (isoNervePoint p)) (isoNervePoint a) ↔
        Nonempty ((G.map φ).toFunctor.obj p ≅ a) := fun φ p a =>
    (Eq.to_iff (congrArg (fun t => IsEquivalentObj ((gammaNerve G).obj (1 : ℕ)) t
      (isoNervePoint a)) (objMap_gammaNerve_map_isoNervePoint G φ p))).trans
      (isEquivalentObj_isoNervePoint_iff _ a)
  constructor
  · rintro ⟨q, h₁, h₂, h₃⟩
    obtain ⟨p, rfl⟩ : ∃ p : G.obj (2 : ℕ), isoNervePoint p = q :=
      ⟨isoNerveObj q, isoNervePoint_isoNerveObj q⟩
    exact ⟨p, (key _ p a).1 h₁, (key _ p b).1 h₂, (key _ p c).1 h₃⟩
  · rintro ⟨p, h₁, h₂, h₃⟩
    exact ⟨isoNervePoint p, (key _ p a).2 h₁, (key _ p b).2 h₂, (key _ p c).2 h₃⟩

/-- The unit objects of the symmetric monoidal Segal space of a functor `G` from Segal's
category to categories: the objects isomorphic to the image of an object of `G⟨0⟩`. -/
theorem isUnitObj_gammaNerve_iff (hG : IsSymmetricMonoidal (gammaNerve G)) (a : G.obj (1 : ℕ)) :
    IsUnitObj (gammaNerve G) (isoNervePoint a) ↔
      ∃ e : G.obj (0 : ℕ), Nonempty ((G.map unitMorphism).toFunctor.obj e ≅ a) := by
  have key : ∀ (p : G.obj (0 : ℕ)),
      IsEquivalentObj ((gammaNerve G).obj (1 : ℕ))
          (objMap ((gammaNerve G).map unitMorphism) (isoNervePoint p)) (isoNervePoint a) ↔
        Nonempty ((G.map unitMorphism).toFunctor.obj p ≅ a) := fun p =>
    (Eq.to_iff (congrArg (fun t => IsEquivalentObj ((gammaNerve G).obj (1 : ℕ)) t
      (isoNervePoint a)) (objMap_gammaNerve_map_isoNervePoint G unitMorphism p))).trans
      (isEquivalentObj_isoNervePoint_iff _ a)
  constructor
  · rintro ⟨-, q, h⟩
    obtain ⟨e, rfl⟩ : ∃ e : G.obj (0 : ℕ), isoNervePoint e = q :=
      ⟨isoNerveObj q, isoNervePoint_isoNerveObj q⟩
    exact ⟨e, (key e).1 h⟩
  · rintro ⟨e, h⟩
    exact ⟨hG, isoNervePoint e, (key e).2 h⟩

end GammaNerve

section Vect

universe u

open scoped TensorProduct

variable (K : Type u) [Field K]

open TensorFamily

/-- The fibre over `1` of the map `⟨2⟩ ⟶ ⟨1⟩` that sends `1` and `2` to `1` consists of the
two labels. -/
theorem foldMorphism_preimage_one :
    foldMorphism.hom.toFun ⁻¹' ({1} : Set (Fin 2)) = {(0 : Fin 2).succ} ∪ {(1 : Fin 2).succ} := by
  ext j
  fin_cases j <;> simp [foldMorphism, InducedCategory.homMk]

/-- The monoidal product of vector spaces is the tensor product, for tuples: in the symmetric
monoidal Segal space of vector spaces the object of a `1`-tuple `Z` is a monoidal product of
the objects of `X` and `Y` exactly when the space of `Z` is linearly equivalent to the tensor
product of the spaces of `X` and `Y`. -/
theorem isTensorObj_vectGamma_isoNervePoint_iff (X Y Z : TensorFamily K 1) :
    IsTensorObj (vectGamma K) (isoNervePoint X) (isoNervePoint Y) (isoNervePoint Z) ↔
      Nonempty (Z.V {1} ≃ₗ[K] X.V {1} ⊗[K] Y.V {1}) := by
  refine (isTensorObj_gammaNerve_iff (tensorFamilyGamma K) X Y Z).trans ⟨?_, ?_⟩
  · rintro ⟨p, ⟨i₁⟩, ⟨i₂⟩, ⟨i₃⟩⟩
    change TensorFamily K 2 at p
    have e₁ : p.V {(0 : Fin 2).succ} ≃ₗ[K] X.V {1} :=
      (LinearEquiv.ofEq _ _ (congrArg p.V (segalMap_preimage_one 2 0).symm)).trans
        (appEquiv i₁ {1})
    have e₂ : p.V {(1 : Fin 2).succ} ≃ₗ[K] Y.V {1} :=
      (LinearEquiv.ofEq _ _ (congrArg p.V (segalMap_preimage_one 2 1).symm)).trans
        (appEquiv i₂ {1})
    have e₃ : p.V ({(0 : Fin 2).succ} ∪ {(1 : Fin 2).succ}) ≃ₗ[K] Z.V {1} :=
      (LinearEquiv.ofEq _ _ (congrArg p.V foldMorphism_preimage_one.symm)).trans
        (appEquiv i₃ {1})
    exact ⟨e₃.symm.trans ((p.mulEquiv {(0 : Fin 2).succ} {(1 : Fin 2).succ} (by decide)
      (by decide) (Set.disjoint_singleton.2 (by decide))).symm.trans
        (TensorProduct.congr e₁ e₂))⟩
  · rintro ⟨e⟩
    obtain ⟨p, ⟨i⟩⟩ := (essSurj_segalFunctor K 2).mem_essImage
      (Fin.cases X fun _ => Y : ∀ _ : Fin 2, TensorFamily K 1)
    have e₁ : p.V {(0 : Fin 2).succ} ≃ₗ[K] X.V {1} :=
      (LinearEquiv.ofEq _ _ (congrArg p.V (segalMap_preimage_one 2 0).symm)).trans
        (appEquiv (Pi.isoApp i 0) {1})
    have e₂ : p.V {(1 : Fin 2).succ} ≃ₗ[K] Y.V {1} :=
      (LinearEquiv.ofEq _ _ (congrArg p.V (segalMap_preimage_one 2 1).symm)).trans
        (appEquiv (Pi.isoApp i 1) {1})
    obtain ⟨i₃, -⟩ := exists_iso_app_atoms
      (X := (push foldMorphism.hom.toFun foldMorphism.hom.map_point).obj p) (Y := Z)
      (fun _ => {1}) singleton_one_eq fun _ =>
        (LinearEquiv.ofEq _ _ (congrArg p.V foldMorphism_preimage_one)).trans
          ((p.mulEquiv {(0 : Fin 2).succ} {(1 : Fin 2).succ} (by decide) (by decide)
            (Set.disjoint_singleton.2 (by decide))).symm.trans
              ((TensorProduct.congr e₁ e₂).trans e.symm))
    exact ⟨p, ⟨Pi.isoApp i 0⟩, ⟨Pi.isoApp i 1⟩, ⟨i₃⟩⟩

/-- The monoidal product of vector spaces is the tensor product (the source's Example 3.11
for the symmetric monoidal category of vector spaces): in the symmetric monoidal Segal space
of vector spaces over `K`, `z` is a monoidal product of `x` and `y` exactly when the space of
`z` is linearly equivalent to the tensor product of the spaces of `x` and `y`. The spaces of
equivalent objects are only linearly equivalent, not equal. -/
theorem isTensorObj_vectGamma_iff (x y z : ((vectGamma K).obj (1 : ℕ)).Obj) :
    IsTensorObj (vectGamma K) x y z ↔
      Nonempty (vectGamma.space K z ≃ₗ[K] vectGamma.space K x ⊗[K] vectGamma.space K y) := by
  obtain ⟨X, rfl⟩ : ∃ X : TensorFamily K 1, isoNervePoint X = x :=
    ⟨vectGamma.tuple K x, vectGamma.isoNervePoint_tuple K x⟩
  obtain ⟨Y, rfl⟩ : ∃ Y : TensorFamily K 1, isoNervePoint Y = y :=
    ⟨vectGamma.tuple K y, vectGamma.isoNervePoint_tuple K y⟩
  obtain ⟨Z, rfl⟩ : ∃ Z : TensorFamily K 1, isoNervePoint Z = z :=
    ⟨vectGamma.tuple K z, vectGamma.isoNervePoint_tuple K z⟩
  exact isTensorObj_vectGamma_isoNervePoint_iff K X Y Z

/-- The object of a vector space `W` is a monoidal product of the objects of `U` and `V`
exactly when `W` is linearly equivalent to the tensor product of `U` and `V`. -/
theorem isTensorObj_vectGamma_object_iff (U V W : ModuleCat.{u} K) :
    IsTensorObj (vectGamma K) (vectGamma.object K U) (vectGamma.object K V)
        (vectGamma.object K W) ↔
      Nonempty (W ≃ₗ[K] U ⊗[K] V) := by
  rw [isTensorObj_vectGamma_iff]
  exact ⟨fun ⟨e⟩ => ⟨(vectGamma.spaceObjectEquiv K W).symm.trans (e.trans
      (TensorProduct.congr (vectGamma.spaceObjectEquiv K U) (vectGamma.spaceObjectEquiv K V)))⟩,
    fun ⟨e⟩ => ⟨(vectGamma.spaceObjectEquiv K W).trans (e.trans
      (TensorProduct.congr (vectGamma.spaceObjectEquiv K U)
        (vectGamma.spaceObjectEquiv K V)).symm)⟩⟩

/-- The unit objects of the symmetric monoidal Segal space of vector spaces are the lines. -/
theorem isUnitObj_vectGamma_iff (x : ((vectGamma K).obj (1 : ℕ)).Obj) :
    IsUnitObj (vectGamma K) x ↔ Nonempty (vectGamma.space K x ≃ₗ[K] K) := by
  obtain ⟨X, rfl⟩ : ∃ X : TensorFamily K 1, isoNervePoint X = x :=
    ⟨vectGamma.tuple K x, vectGamma.isoNervePoint_tuple K x⟩
  have key : (∅ : Set (Fin 1)) = unitMorphism.hom.toFun ⁻¹' ({1} : Set (Fin 2)) :=
    (Set.eq_empty_of_forall_notMem fun j (h : (0 : Fin 2) = 1) => absurd h (by decide)).symm
  refine (isUnitObj_gammaNerve_iff (tensorFamilyGamma K) (isSymmetricMonoidal_vectGamma K) X).trans
    ⟨?_, ?_⟩
  · rintro ⟨e, ⟨i⟩⟩
    change TensorFamily K 0 at e
    exact ⟨((e.unitEquiv.trans (LinearEquiv.ofEq _ _ (congrArg e.V key))).trans
      (appEquiv i {1})).symm⟩
  · rintro ⟨f⟩
    obtain ⟨e, -⟩ := (essSurj_segalFunctor K 0).mem_essImage fun β => β.elim0
    obtain ⟨i, -⟩ := exists_iso_app_atoms
      (X := (push unitMorphism.hom.toFun unitMorphism.hom.map_point).obj e) (Y := X)
      (fun _ => {1}) singleton_one_eq fun _ =>
        ((LinearEquiv.ofEq _ _ (congrArg e.V key)).symm.trans e.unitEquiv.symm).trans f.symm
    exact ⟨e, ⟨i⟩⟩

/-- The space of coordinate vectors of length `c` is a monoidal product of those of lengths `a` and
`b` exactly when `c = a * b`. -/
theorem isTensorObj_vectGamma_coordinates_iff (a b c : ℕ) :
    IsTensorObj (vectGamma K) (vectGamma.object K (ModuleCat.of K (Fin a → K)))
        (vectGamma.object K (ModuleCat.of K (Fin b → K)))
        (vectGamma.object K (ModuleCat.of K (Fin c → K))) ↔ c = a * b := by
  refine (isTensorObj_vectGamma_object_iff K _ _ _).trans
    (FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq.trans ?_)
  change Module.finrank K (Fin c → K) = Module.finrank K ((Fin a → K) ⊗[K] (Fin b → K)) ↔ _
  simp

end Vect

section InducedProduct

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (0 + 1)}

/-- The product and the braiding of the source's Example 3.8, given back. Let the homotopy
category of `A⟨1⟩` carry the symmetric monoidal structure that `A` induces. Labelled objects and
arrows of `A⟨1⟩` form a family of monoidal products with their symmetry exactly when their
classes are tensor products and braidings of that structure. -/
theorem isSymmetricTensorFamily_iff_isBraidedTensorFamily
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    (hA : Nonempty (InducedComparisons A)) {T : Type*} {S : T → T → Type*} {B : Type*}
    (l r : B → T) (F G K : T → (A.obj (1 : ℕ)).Obj)
    (Fm : ∀ {x x' : T}, S x x' → ((A.obj (1 : ℕ)).homSpace (F x) (F x')).Obj)
    (Gm : ∀ {x x' : T}, S x x' → ((A.obj (1 : ℕ)).homSpace (G x) (G x')).Obj)
    (Km : ∀ {x x' : T}, S x x' → ((A.obj (1 : ℕ)).homSpace (K x) (K x')).Obj)
    (Fb : ∀ b : B, ((A.obj (1 : ℕ)).homSpace (G (l b)) (F (r b))).Obj)
    (Gb : ∀ b : B, ((A.obj (1 : ℕ)).homSpace (F (l b)) (G (r b))).Obj)
    (Kb : ∀ b : B, ((A.obj (1 : ℕ)).homSpace (K (l b)) (K (r b))).Obj) :
    IsSymmetricTensorFamily A l r F G K Fm Gm Km Fb Gb Kb ↔
      IsBraidedTensorFamily l r (fun x => hoCat.mk (F x)) (fun x => hoCat.mk (G x))
        (fun x => hoCat.mk (K x)) (fun s => hoCat.homMk (Fm s)) (fun s => hoCat.homMk (Gm s))
        (fun s => hoCat.homMk (Km s)) (fun b => hoCat.homMk (Fb b)) (fun b => hoCat.homMk (Gb b))
        (fun b => hoCat.homMk (Kb b)) := by
  refine ⟨fun h => TCPresentation.IsSymmetricProduct.isBraidedTensorFamily hA h.2, fun h => ?_⟩
  obtain ⟨⟨hmon, τ, -, -, hbraid, -⟩⟩ := hA
  obtain ⟨φ, hnat, hflip⟩ := h
  have hE := Bridge.isEquivalence_segalPair hmon
  have key : ∀ (f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ))
      (s : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ)), foldMorphism = f → swapMorphism = s →
      ∃ (h₁ : ∀ p, (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj
          ((hoCat.map (A.map s)).obj p) = (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj p)
        (h₂ : ∀ p, (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj
          ((hoCat.map (A.map s)).obj p) = (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj p)
        (h₃ : ∀ p, (hoCat.map (A.map f)).obj ((hoCat.map (A.map s)).obj p) =
          (hoCat.map (A.map f)).obj p),
        IsSymmetricProduct (hoCat.map (A.map (SegalGamma.segalMorphism 2 0)))
          (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))) (hoCat.map (A.map f))
          (hoCat.map (A.map s)) h₁ h₂ h₃ l r (fun x => hoCat.mk (F x)) (fun x => hoCat.mk (G x))
          (fun x => hoCat.mk (K x)) (fun s => hoCat.homMk (Fm s)) (fun s => hoCat.homMk (Gm s))
          (fun s => hoCat.homMk (Km s)) (fun b => hoCat.homMk (Fb b)) (fun b => hoCat.homMk (Gb b))
          (fun b => hoCat.homMk (Kb b)) →
        IsSymmetricTensorFamily A l r F G K Fm Gm Km Fb Gb Kb := by
    rintro _ _ rfl rfl
    exact ⟨_, _, _, fun h => ⟨hmon, h⟩⟩
  obtain ⟨h₁, h₂, h₃, h⟩ :=
    key (SegalGamma.ofFun ![1, 1]) (SegalGamma.ofFun ![2, 1]) (SegalGamma.hom_ext (by decide))
      (SegalGamma.hom_ext (by decide))
  exact h (Checks.exists_squares_of_iso_tensor (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) τ
    (fun p => hbraid p) φ hnat hflip)

end InducedProduct

section LabelledArrows

/-- Objects of a simplicial space labelled by `T` and arrows between them labelled by `S`. -/
structure LabelledArrows (X : NUpleSimplicialSpace.{w} (0 + 1)) {T : Type*}
    (S : T → T → Type*) where
  /-- The labelled objects. -/
  obj : T → X.Obj
  /-- The labelled arrows. -/
  arrow {x y : T} : S x y → (X.homSpace (obj x) (obj y)).Obj

namespace LabelledArrows

variable {T : Type*} {S : T → T → Type*}

/-- Labelled objects are isomorphic in the homotopy category, by isomorphisms that carry the
classes of the labelled arrows of `F` to those of `G`. -/
def IsIsomorphic {X : NUpleSimplicialSpace.{w} (0 + 1)} (F G : LabelledArrows X S) : Prop :=
  ∃ φ : ∀ x, hoCat.mk (F.obj x) ≅ hoCat.mk (G.obj x), ∀ {x y : T} (s : S x y),
    hoCat.homMk (F.arrow s) ≫ (φ y).hom = (φ x).hom ≫ hoCat.homMk (G.arrow s)

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (0 + 1))

/-- The objects and arrows of `K` are the monoidal products of those of `F` and `G`: they form a
family of monoidal products without exchanges. -/
def IsProduct (F G K : LabelledArrows (A.obj (1 : ℕ)) S) : Prop :=
  IsSymmetricTensorFamily A (B := PEmpty.{1}) PEmpty.elim PEmpty.elim F.obj G.obj K.obj F.arrow
    G.arrow K.arrow (fun b => b.elim) (fun b => b.elim) fun b => b.elim

variable {A}

/-- Labelled arrows are products exactly when their classes are tensor products in the symmetric
monoidal structure that `A` induces on the homotopy category. -/
theorem isProduct_iff [MonoidalCategory (hoCat (A.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] (hA : Nonempty (InducedComparisons A))
    (F G K : LabelledArrows (A.obj (1 : ℕ)) S) :
    IsProduct A F G K ↔ ∃ φ : ∀ x, hoCat.mk (F.obj x) ⊗ hoCat.mk (G.obj x) ≅ hoCat.mk (K.obj x),
      ∀ {x y : T} (s : S x y), (hoCat.homMk (F.arrow s) ⊗ₘ hoCat.homMk (G.arrow s)) ≫ (φ y).hom =
        (φ x).hom ≫ hoCat.homMk (K.arrow s) :=
  (isSymmetricTensorFamily_iff_isBraidedTensorFamily hA _ _ _ _ _ _ _ _ _ _ _).trans
    ⟨fun ⟨φ, h, _⟩ => ⟨φ, h⟩, fun ⟨φ, h⟩ => ⟨φ, h, fun b => b.elim⟩⟩

/-- All objects and arrows have monoidal products. -/
theorem exists_isProduct (hA : IsSymmetricMonoidal A) (F G : LabelledArrows (A.obj (1 : ℕ)) S) :
    ∃ K, IsProduct A F G K := by
  obtain ⟨⟨_, _⟩, h⟩ := exists_inducedComparisons hA
  have hS : IsSegalSpace (A.obj (1 : ℕ)).zeroSlice := by
    rw [← slice_first_eq_zeroSlice]
    exact (hA.1 _).1 0 _
  choose K φ using fun x => show ∃ k, Nonempty (hoCat.mk (F.obj x) ⊗ hoCat.mk (G.obj x) ≅
    hoCat.mk k) from ⟨(hoCat.mk (F.obj x) ⊗ hoCat.mk (G.obj x)).as, ⟨Iso.refl _⟩⟩
  choose k hk using fun (x y : T) (s : S x y) => hoCat.exists_homMk_eq hS
    ((φ x).some.inv ≫ (hoCat.homMk (F.arrow s) ⊗ₘ hoCat.homMk (G.arrow s)) ≫ (φ y).some.hom)
  exact ⟨⟨K, k _ _⟩, (isProduct_iff h _ _ _).2 ⟨fun x => (φ x).some, fun s => by
    rw [hk, Iso.hom_inv_id_assoc]⟩⟩

/-- The product of arrows is well defined: it depends on the isomorphism classes of the factors
only, and the products of given factors are those isomorphic to one of them. -/
theorem IsProduct.iff_isIsomorphic {F G K F' G' : LabelledArrows (A.obj (1 : ℕ)) S}
    (h : IsProduct A F G K) (hF : IsIsomorphic F F') (hG : IsIsomorphic G G')
    (K' : LabelledArrows (A.obj (1 : ℕ)) S) : IsProduct A F' G' K' ↔ IsIsomorphic K K' := by
  obtain ⟨⟨_, _⟩, hA⟩ := exists_inducedComparisons h.1
  obtain ⟨φ, hφ⟩ := (isProduct_iff hA F G K).1 h
  obtain ⟨f, hf⟩ := hF
  obtain ⟨g, hg⟩ := hG
  have key : ∀ {x y : T} (s : S x y), hoCat.homMk (K.arrow s) ≫ (φ y).inv ≫ (f y ⊗ᵢ g y).hom =
      ((φ x).inv ≫ (f x ⊗ᵢ g x).hom) ≫ (hoCat.homMk (F'.arrow s) ⊗ₘ hoCat.homMk (G'.arrow s)) := by
    intro x y s
    rw [← cancel_epi (φ x).hom, ← reassoc_of% hφ]
    simp [hf, hg]
  rw [isProduct_iff hA]
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨fun x => (φ x).symm ≪≫ (f x ⊗ᵢ g x) ≪≫ ψ x, fun {x y} s => ?_⟩
    have h₁ := key s =≫ (ψ y).hom
    rw [Category.assoc _ (_ ⊗ₘ _), hψ s] at h₁
    simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc] using h₁
  · rintro ⟨ψ, hψ⟩
    refine ⟨fun x => (f x ⊗ᵢ g x).symm ≪≫ φ x ≪≫ ψ x, fun {x y} s => ?_⟩
    rw [← cancel_epi ((φ x).inv ≫ (f x ⊗ᵢ g x).hom), ← Category.assoc, ← key s]
    simp [hψ]

/-- The product of composites is the composite of the products. -/
theorem IsProduct.homMk_comp {F G K : LabelledArrows (A.obj (1 : ℕ)) S} (h : IsProduct A F G K)
    {x y z : T} {s : S x y} {t : S y z} {u : S x z}
    (hF : hoCat.homMk (F.arrow s) ≫ hoCat.homMk (F.arrow t) = hoCat.homMk (F.arrow u))
    (hG : hoCat.homMk (G.arrow s) ≫ hoCat.homMk (G.arrow t) = hoCat.homMk (G.arrow u)) :
    hoCat.homMk (K.arrow s) ≫ hoCat.homMk (K.arrow t) = hoCat.homMk (K.arrow u) := by
  obtain ⟨⟨_, _⟩, hA⟩ := exists_inducedComparisons h.1
  obtain ⟨φ, hφ⟩ := (isProduct_iff hA F G K).1 h
  rw [← cancel_epi (φ x).hom, ← hφ, ← hF, ← hG, ← tensorHom_comp_tensorHom, Category.assoc, hφ,
    reassoc_of% hφ s]

/-- The product of arrows is commutative: the products of `F` and `G` are those of `G` and `F`. -/
theorem IsProduct.symm {F G K : LabelledArrows (A.obj (1 : ℕ)) S} (h : IsProduct A F G K) :
    IsProduct A G F K := by
  obtain ⟨⟨_, _⟩, hA⟩ := exists_inducedComparisons h.1
  obtain ⟨φ, hφ⟩ := (isProduct_iff hA F G K).1 h
  refine (isProduct_iff hA G F K).2 ⟨fun x => β_ _ _ ≪≫ φ x, fun s => ?_⟩
  simp [← hφ]

/-- The product of arrows is associative: the products of `P`, a product of `F` and `G`, with `H`
are isomorphic to those of `F` with `Q`, a product of `G` and `H`. -/
theorem IsProduct.assoc {F G H P Q L N : LabelledArrows (A.obj (1 : ℕ)) S}
    (hP : IsProduct A F G P) (hL : IsProduct A P H L) (hQ : IsProduct A G H Q)
    (hN : IsProduct A F Q N) : IsIsomorphic L N := by
  obtain ⟨⟨_, _⟩, hA⟩ := exists_inducedComparisons hP.1
  obtain ⟨p, hp⟩ := (isProduct_iff hA F G P).1 hP
  obtain ⟨l, hl⟩ := (isProduct_iff hA P H L).1 hL
  obtain ⟨q, hq⟩ := (isProduct_iff hA G H Q).1 hQ
  obtain ⟨n, hn⟩ := (isProduct_iff hA F Q N).1 hN
  refine ⟨fun x => (whiskerRightIso (p x) _ ≪≫ l x).symm ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (q x) ≪≫ n x, fun {x y} s => ?_⟩
  have hl' : ((hoCat.homMk (F.arrow s) ⊗ₘ hoCat.homMk (G.arrow s)) ⊗ₘ hoCat.homMk (H.arrow s)) ≫
      ((p y).hom ▷ _) ≫ (l y).hom = (((p x).hom ▷ _) ≫ (l x).hom) ≫ hoCat.homMk (L.arrow s) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, hp, Category.assoc, ← hl,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp]
  have hn' : (hoCat.homMk (F.arrow s) ⊗ₘ hoCat.homMk (G.arrow s) ⊗ₘ hoCat.homMk (H.arrow s)) ≫
      (_ ◁ (q y).hom) ≫ (n y).hom = ((_ ◁ (q x).hom) ≫ (n x).hom) ≫ hoCat.homMk (N.arrow s) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, hq, Category.assoc, ← hn,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp]
  rw [← cancel_epi (((p x).hom ▷ _) ≫ (l x).hom), ← Category.assoc, ← hl']
  simp [← hn']

end LabelledArrows

end LabelledArrows

section Exchange

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (0 + 1))

/-- The arrow `c` from a monoidal product `p` of `x` and `y` to one `q` of `y` and `x` exchanges the
factors, and the arrow `d` exchanges them back: with identities on the factors the two form a family
of exchanges. -/
def IsExchange (x y : (A.obj (1 : ℕ)).Obj) {p q : (A.obj (1 : ℕ)).Obj}
    (c : ((A.obj (1 : ℕ)).homSpace p q).Obj) (d : ((A.obj (1 : ℕ)).homSpace q p).Obj) : Prop :=
  IsSymmetricTensorFamily A (T := Bool) (S := fun _ _ => PEmpty.{1}) (B := Bool) id not
    (fun b => bif b then x else y) (fun b => bif b then y else x) (fun b => bif b then p else q)
    (fun s => s.elim) (fun s => s.elim) (fun s => s.elim)
    (fun b => b.rec ((A.obj (1 : ℕ)).idHom x) ((A.obj (1 : ℕ)).idHom y))
    (fun b => b.rec ((A.obj (1 : ℕ)).idHom y) ((A.obj (1 : ℕ)).idHom x)) fun b => b.rec d c

/-- The arrow `c` of a monoidal square `p` of `x` exchanges the two factors: with identities on the
factors it forms a family with one exchange. -/
def IsSwap (x : (A.obj (1 : ℕ)).Obj) {p : (A.obj (1 : ℕ)).Obj}
    (c : ((A.obj (1 : ℕ)).homSpace p p).Obj) : Prop :=
  IsSymmetricTensorFamily A (T := PUnit.{1}) (S := fun _ _ => PEmpty.{1}) (B := PUnit.{1}) id id
    (fun _ => x) (fun _ => x) (fun _ => p) (fun s => s.elim) (fun s => s.elim) (fun s => s.elim)
    (fun _ => (A.obj (1 : ℕ)).idHom x) (fun _ => (A.obj (1 : ℕ)).idHom x) fun _ => c

variable {A}

/-- Exchanges in the symmetric monoidal structure that `A` induces on the homotopy category. -/
theorem isExchange_iff [MonoidalCategory (hoCat (A.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] (hA : Nonempty (InducedComparisons A))
    {x y p q : (A.obj (1 : ℕ)).Obj} (c : ((A.obj (1 : ℕ)).homSpace p q).Obj)
    (d : ((A.obj (1 : ℕ)).homSpace q p).Obj) :
    IsExchange A x y c d ↔ ∃ (φ : hoCat.mk x ⊗ hoCat.mk y ≅ hoCat.mk p)
      (ψ : hoCat.mk y ⊗ hoCat.mk x ≅ hoCat.mk q),
      (β_ (hoCat.mk x) (hoCat.mk y)).hom ≫ ψ.hom = φ.hom ≫ hoCat.homMk c ∧
        (β_ (hoCat.mk y) (hoCat.mk x)).hom ≫ φ.hom = ψ.hom ≫ hoCat.homMk d := by
  have key : ∀ (x y : (A.obj (1 : ℕ)).Obj) {z : hoCat (A.obj (1 : ℕ))}
      (e : hoCat.mk y ⊗ hoCat.mk x ≅ z), (β_ (hoCat.mk x) (hoCat.mk y)).hom ≫
        (hoCat.homMk ((A.obj (1 : ℕ)).idHom y) ⊗ₘ hoCat.homMk ((A.obj (1 : ℕ)).idHom x)) ≫ e.hom =
          (β_ (hoCat.mk x) (hoCat.mk y)).hom ≫ e.hom := fun x y z e => by
    simp [hoCat.homMk_idHom]
  exact (isSymmetricTensorFamily_iff_isBraidedTensorFamily hA _ _ _ _ _ _ _ _ _ _ _).trans
    ⟨fun ⟨φ, _, h⟩ => ⟨φ true, φ false, (key x y (φ false)).symm.trans (h true),
      (key y x (φ true)).symm.trans (h false)⟩, fun ⟨φ, ψ, h, h'⟩ => ⟨fun b => b.rec ψ φ,
        fun s => s.elim, fun b => b.rec ((key y x φ).trans h') ((key x y ψ).trans h)⟩⟩

/-- Any two objects have products in both orders and mutually inverse exchanges between them. -/
theorem exists_isExchange (hA : IsSymmetricMonoidal A) (x y : (A.obj (1 : ℕ)).Obj) :
    ∃ (p q : (A.obj (1 : ℕ)).Obj) (c : ((A.obj (1 : ℕ)).homSpace p q).Obj)
      (d : ((A.obj (1 : ℕ)).homSpace q p).Obj), IsExchange A x y c d := by
  obtain ⟨⟨_, _⟩, h⟩ := exists_inducedComparisons hA
  have hS : IsSegalSpace (A.obj (1 : ℕ)).zeroSlice := by
    rw [← slice_first_eq_zeroSlice]
    exact (hA.1 _).1 0 _
  have key : ∀ z : hoCat (A.obj (1 : ℕ)), ∃ p, Nonempty (z ≅ hoCat.mk p) := fun z =>
    ⟨z.as, ⟨Iso.refl _⟩⟩
  obtain ⟨p, ⟨φ⟩⟩ := key (hoCat.mk x ⊗ hoCat.mk y)
  obtain ⟨q, ⟨ψ⟩⟩ := key (hoCat.mk y ⊗ hoCat.mk x)
  obtain ⟨c, hc⟩ := hoCat.exists_homMk_eq hS (φ.inv ≫ (β_ _ _).hom ≫ ψ.hom)
  obtain ⟨d, hd⟩ := hoCat.exists_homMk_eq hS (ψ.inv ≫ (β_ _ _).hom ≫ φ.hom)
  exact ⟨p, q, c, d, (isExchange_iff h c d).2 ⟨φ, ψ, by rw [hc, Iso.hom_inv_id_assoc],
    by rw [hd, Iso.hom_inv_id_assoc]⟩⟩

/-- Every object has a monoidal square with an exchange of the two factors. -/
theorem exists_isSwap (hA : IsSymmetricMonoidal A) (x : (A.obj (1 : ℕ)).Obj) :
    ∃ (p : (A.obj (1 : ℕ)).Obj) (c : ((A.obj (1 : ℕ)).homSpace p p).Obj), IsSwap A x c := by
  obtain ⟨⟨_, _⟩, h⟩ := exists_inducedComparisons hA
  have hS : IsSegalSpace (A.obj (1 : ℕ)).zeroSlice := by
    rw [← slice_first_eq_zeroSlice]
    exact (hA.1 _).1 0 _
  obtain ⟨p, ⟨φ⟩⟩ : ∃ p, Nonempty (hoCat.mk x ⊗ hoCat.mk x ≅ hoCat.mk p) :=
    ⟨(hoCat.mk x ⊗ hoCat.mk x).as, ⟨Iso.refl _⟩⟩
  obtain ⟨c, hc⟩ := hoCat.exists_homMk_eq hS (φ.inv ≫ (β_ _ _).hom ≫ φ.hom)
  refine ⟨p, c, (isSymmetricTensorFamily_iff_isBraidedTensorFamily h _ _ _ _ _ _ _ _ _ _ _).2
    ⟨fun _ => φ, fun s => s.elim, fun _ => ?_⟩⟩
  simp [hc, hoCat.homMk_idHom]

/-- The symmetry is an involution: exchanging the factors twice is the identity. -/
theorem IsExchange.homMk_comp {x y p q : (A.obj (1 : ℕ)).Obj}
    {c : ((A.obj (1 : ℕ)).homSpace p q).Obj} {d : ((A.obj (1 : ℕ)).homSpace q p).Obj}
    (h : IsExchange A x y c d) : hoCat.homMk c ≫ hoCat.homMk d = 𝟙 (hoCat.mk p) := by
  obtain ⟨⟨_, _⟩, hA⟩ := exists_inducedComparisons h.1
  obtain ⟨φ, ψ, h₁, h₂⟩ := (isExchange_iff hA c d).1 h
  rw [← cancel_epi φ.hom, ← reassoc_of% h₁, ← h₂, SymmetricCategory.symmetry_assoc,
    Category.comp_id]

end Exchange

section VectorSpaces

universe u

open scoped TensorProduct

variable {K : Type u} [Field K]

variable (K) in
/-- The linear map of an arrow of the symmetric monoidal Segal space of vector spaces. -/
noncomputable def vectMap {x y : ((vectGamma K).obj (1 : ℕ)).Obj}
    (a : (((vectGamma K).obj (1 : ℕ)).homSpace x y).Obj) :
    vectGamma.space K x →ₗ[K] vectGamma.space K y :=
  ((CobordismLow.vectSpace K).map (hoCat.homMk a)).hom

/-- The monoidal products and the symmetry of vector spaces: labelled spaces and linear maps form a
family exactly when one family of isomorphisms from `F x ⊗ G x` to `P x` makes every `Pm s` the
tensor product of `Fm s` and `Gm s`, and every `Pb b` the exchange of `u ⊗ v` and `v ⊗ u` followed
by the tensor product of `Fb b` and `Gb b`. -/
theorem isSymmetricTensorFamily_vectGamma_iff {T : Type*} {S : T → T → Type*} {B : Type*}
    (l r : B → T) (F G P : T → ((vectGamma K).obj (1 : ℕ)).Obj)
    (Fm : ∀ {x x' : T}, S x x' → (((vectGamma K).obj (1 : ℕ)).homSpace (F x) (F x')).Obj)
    (Gm : ∀ {x x' : T}, S x x' → (((vectGamma K).obj (1 : ℕ)).homSpace (G x) (G x')).Obj)
    (Pm : ∀ {x x' : T}, S x x' → (((vectGamma K).obj (1 : ℕ)).homSpace (P x) (P x')).Obj)
    (Fb : ∀ b : B, (((vectGamma K).obj (1 : ℕ)).homSpace (G (l b)) (F (r b))).Obj)
    (Gb : ∀ b : B, (((vectGamma K).obj (1 : ℕ)).homSpace (F (l b)) (G (r b))).Obj)
    (Pb : ∀ b : B, (((vectGamma K).obj (1 : ℕ)).homSpace (P (l b)) (P (r b))).Obj) :
    IsSymmetricTensorFamily (vectGamma K) l r F G P Fm Gm Pm Fb Gb Pb ↔
      ∃ φ : ∀ x, vectGamma.space K (F x) ⊗[K] vectGamma.space K (G x) ≃ₗ[K]
          vectGamma.space K (P x),
        (∀ {x x' : T} (s : S x x') (u : vectGamma.space K (F x)) (v : vectGamma.space K (G x)),
          φ x' (vectMap K (Fm s) u ⊗ₜ vectMap K (Gm s) v) = vectMap K (Pm s) (φ x (u ⊗ₜ v))) ∧
        ∀ (b : B) (u : vectGamma.space K (F (l b))) (v : vectGamma.space K (G (l b))),
          φ (r b) (vectMap K (Fb b) v ⊗ₜ vectMap K (Gb b) u) =
            vectMap K (Pb b) (φ (l b) (u ⊗ₜ v)) := by
  obtain ⟨⟨_, _⟩, hA⟩ := exists_inducedComparisons (isSymmetricMonoidal_vectGamma K)
  obtain ⟨_⟩ := CobordismLow.nonempty_braided_vectSpace hA
  rw [isSymmetricTensorFamily_iff_isBraidedTensorFamily hA, IsBraidedTensorFamily,
    Checks.exists_iso_tensor_map_iff (CobordismLow.vectSpace K)]
  constructor
  · rintro ⟨φ, h, h'⟩
    exact ⟨fun x => (φ x).toLinearEquiv,
      fun {x x'} s u v => congrArg (fun f => f.hom (u ⊗ₜ v)) (h s),
      fun b u v => congrArg (fun f => f.hom (u ⊗ₜ v)) (h' b)⟩
  · rintro ⟨φ, h, h'⟩
    refine ⟨fun x => (φ x).toModuleIso, fun {x x'} s => ?_, fun b => ?_⟩
    · exact ModuleCat.MonoidalCategory.tensor_ext fun u v => h s u v
    · exact ModuleCat.MonoidalCategory.tensor_ext fun u v => h' b u v

/-- The product of linear maps is their tensor product. -/
theorem isProduct_vectGamma_iff {T : Type*} {S : T → T → Type*}
    (F G P : LabelledArrows ((vectGamma K).obj (1 : ℕ)) S) :
    LabelledArrows.IsProduct (vectGamma K) F G P ↔
      ∃ φ : ∀ x, vectGamma.space K (F.obj x) ⊗[K] vectGamma.space K (G.obj x) ≃ₗ[K]
          vectGamma.space K (P.obj x),
        ∀ {x y : T} (s : S x y) (u : vectGamma.space K (F.obj x)) (v : vectGamma.space K (G.obj x)),
          φ y (vectMap K (F.arrow s) u ⊗ₜ vectMap K (G.arrow s) v) =
            vectMap K (P.arrow s) (φ x (u ⊗ₜ v)) :=
  (isSymmetricTensorFamily_vectGamma_iff _ _ _ _ _ _ _ _ _ _ _).trans
    ⟨fun ⟨φ, h, _⟩ => ⟨φ, h⟩, fun ⟨φ, h⟩ => ⟨φ, h, fun b => b.elim⟩⟩

/-- An identity arrow is the identity map. -/
theorem vectMap_idHom (x : ((vectGamma K).obj (1 : ℕ)).Obj) (v : vectGamma.space K x) :
    vectMap K (((vectGamma K).obj (1 : ℕ)).idHom x) v = v := by
  rw [vectMap, hoCat.homMk_idHom, CategoryTheory.Functor.map_id]
  rfl

/-- The symmetry of vector spaces is `u ⊗ v ↦ v ⊗ u`. -/
theorem isSwap_vectGamma_iff {x p : ((vectGamma K).obj (1 : ℕ)).Obj}
    (c : (((vectGamma K).obj (1 : ℕ)).homSpace p p).Obj) :
    IsSwap (vectGamma K) x c ↔
      ∃ φ : vectGamma.space K x ⊗[K] vectGamma.space K x ≃ₗ[K] vectGamma.space K p,
        ∀ u v, vectMap K c (φ (u ⊗ₜ v)) = φ (v ⊗ₜ u) := by
  refine (isSymmetricTensorFamily_vectGamma_iff _ _ _ _ _ _ _ _ _ _ _).trans
    ⟨fun ⟨φ, _, h⟩ => ⟨φ PUnit.unit, fun u v => ?_⟩, fun ⟨φ, h⟩ => ⟨fun _ => φ, fun s => s.elim,
      fun _ u v => ?_⟩⟩
  · have := h PUnit.unit u v
    rw [vectMap_idHom, vectMap_idHom] at this
    exact this.symm
  · rw [vectMap_idHom, vectMap_idHom]
    exact (h u v).symm

/-- The exchange of the factors of the tensor square of a vector space is the identity exactly when
the space is at most one-dimensional. -/
theorem exists_isSwap_idHom_iff (x : ((vectGamma K).obj (1 : ℕ)).Obj) :
    (∃ p, IsSwap (vectGamma K) x (((vectGamma K).obj (1 : ℕ)).idHom p)) ↔
      Module.rank K (vectGamma.space K x) ≤ 1 := by
  simp only [isSwap_vectGamma_iff, vectMap_idHom]
  rw [← Checks.tmul_comm_iff_rank_le_one]
  refine ⟨fun ⟨_, φ, h⟩ u v => φ.injective (h v u), fun h => ?_⟩
  let V := ModuleCat.of K (vectGamma.space K x ⊗[K] vectGamma.space K x)
  exact ⟨vectGamma.object K V, (vectGamma.spaceObjectEquiv K V).symm, fun u v => congrArg _ (h v u)⟩

/-- A symmetry that is not an identity: the plane `K²` has a tensor square with an exchange of the
two factors, and no identity arrow is such an exchange. -/
theorem exists_isSwap_plane_and_not_isSwap_idHom :
    (∃ (p : ((vectGamma K).obj (1 : ℕ)).Obj) (c : (((vectGamma K).obj (1 : ℕ)).homSpace p p).Obj),
      IsSwap (vectGamma K) (vectGamma.object K (ModuleCat.of K (Fin 2 → K))) c) ∧
      ∀ p, ¬ IsSwap (vectGamma K) (vectGamma.object K (ModuleCat.of K (Fin 2 → K)))
        (((vectGamma K).obj (1 : ℕ)).idHom p) := by
  refine ⟨exists_isSwap (isSymmetricMonoidal_vectGamma K) _, fun p h => ?_⟩
  have h' := (exists_isSwap_idHom_iff _).1 ⟨p, h⟩
  rw [(vectGamma.spaceObjectEquiv K _).rank_eq] at h'
  have h₂ : Module.rank K (Fin 2 → K) = 2 := by simp
  exact absurd (h₂ ▸ h' : (2 : Cardinal) ≤ 1) (by norm_num)

end VectorSpaces

namespace TCPresentation

variable [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (P : TCPresentation k A)

/-- The unit objects are the objects equivalent to that of the category of finite-dimensional
vector spaces. -/
theorem isUnitObj_iff (x : (A.obj (1 : ℕ)).Obj) :
    IsUnitObj A x ↔ IsEquivalentObj (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k)) x :=
  P.obj_vect.iff_isEquivalentObj P.symmetricMonoidal P.complete x

/-- The monoidal products of the objects of `C` and `D` are the objects equivalent to that of a
Deligne tensor product of `C` and `D`. -/
theorem isTensorObj_obj_iff {C D E : FinTensorCat.{w, w, w + 1} k} (T : FinTensorCat.Product C D E)
    (x : (A.obj (1 : ℕ)).Obj) :
    IsTensorObj A (P.obj C) (P.obj D) x ↔ IsEquivalentObj (A.obj (1 : ℕ)) (P.obj E) x :=
  (P.obj_product T).iff_isEquivalentObj P.symmetricMonoidal P.complete x

/-- Two Deligne tensor products of `C` and `D` have equivalent objects. -/
theorem isEquivalentObj_obj_of_product {C D E E' : FinTensorCat.{w, w, w + 1} k}
    (T : FinTensorCat.Product C D E) (T' : FinTensorCat.Product C D E') :
    IsEquivalentObj (A.obj (1 : ℕ)) (P.obj E) (P.obj E') :=
  (P.isTensorObj_obj_iff T _).1 (P.obj_product T')

include P in
/-- Any two objects have a monoidal product. -/
theorem exists_isTensorObj (x y : (A.obj (1 : ℕ)).Obj) : ∃ z, IsTensorObj A x y z := by
  obtain ⟨p, hp⟩ := exists_π₀_mk_segalMorphism_eq P.symmetricMonoidal ![x, y]
  exact ⟨_, p, (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).2 (hp 0),
    (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).2 (hp 1),
    IsEquivalentObj.refl _ _⟩

/-- Some finite tensor category gives a monoidal product of the objects of `C` and `D`. -/
theorem exists_isTensorObj_obj (C D : FinTensorCat.{w, w, w + 1} k) :
    ∃ E, IsTensorObj A (P.obj C) (P.obj D) (P.obj E) := by
  obtain ⟨z, hz⟩ := P.exists_isTensorObj (P.obj C) (P.obj D)
  obtain ⟨E, hE⟩ := P.obj_essSurj z
  exact ⟨E, hz.of_isEquivalentObj P.complete (IsEquivalentObj.refl _ _) (IsEquivalentObj.refl _ _)
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).2
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 hE).symm)⟩

end TCPresentation

end TensorCat

namespace TensorCat.AbsorbingLabels

open CategoryTheory HigherCat FurtherTheory.AbsorbingCells

universe w

/-- The Deligne tensor product is the monoidal product of a symmetric monoidal complete 3-fold Segal
space in which finite bimodule categories, bimodule functors and bimodule transformations have
equivalent cells exactly when both are zero or none is. -/
theorem exists_isDeligneMonoidal (k : Type w) [Field k] [PerfectField k] :
    ∃ (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3)
      (obj : FinTensorCat.{w, w, w + 1} k → (A.obj (1 : ℕ)).Obj)
      (one : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D →
        (oneHom (A.obj (1 : ℕ)) (obj C) (obj D)).Obj)
      (two : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {N N' : FinBimodCat k C D},
        (N ⟶ N') → (twoHom (A.obj (1 : ℕ)) (one N) (one N')).Obj)
      (three : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {N N' : FinBimodCat k C D} {f g : N ⟶ N'},
        (f ⟶ g) → ((twoHom (A.obj (1 : ℕ)) (one N) (one N')).homSpace (two f) (two g)).Obj),
      IsSymmetricMonoidalComplete A ∧ IsDeligneMonoidal A obj one two three ∧
        (∀ {C D : FinTensorCat.{w, w, w + 1} k} (N N' : FinBimodCat k C D),
          IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (obj C) (obj D)) (one N) (one N') ↔
            ((∀ x : N.carrier, Limits.IsZero x) ↔ ∀ x : N'.carrier, Limits.IsZero x)) ∧
        (∀ {C D : FinTensorCat.{w, w, w + 1} k} {N N' : FinBimodCat k C D} (f g : N ⟶ N'),
          IsEquivalentObj (twoHom (A.obj (1 : ℕ)) (one N) (one N')) (two f) (two g) ↔
            ((∀ x : N.carrier, 𝟙 (f.toFunctor.obj x) = 0) ↔
              ∀ x : N.carrier, 𝟙 (g.toFunctor.obj x) = 0)) ∧
        ∀ {C D : FinTensorCat.{w, w, w + 1} k} {N N' : FinBimodCat k C D} {f g : N ⟶ N'}
          (η θ : f ⟶ g), IsEquivalentObj ((twoHom (A.obj (1 : ℕ)) (one N) (one N')).homSpace
            (two f) (two g)) (three η) (three θ) ↔
              ((∀ x : N.carrier, η.1.app x = 0) ↔ ∀ x : N.carrier, θ.1.app x = 0) := by
  have hM : ∀ x : WithTop PUnit.{w + 1}, x + x = x := by rintro (_ | ⟨⟨⟩⟩) <;> rfl
  have ht : (⊤ : WithTop PUnit.{w + 1}) ≠ 0 := WithTop.top_ne_zero
  exact ⟨gamma 3 (WithTop PUnit.{w + 1}), fun _ => pt _, fun N => labelOne hM ⊤ N,
    fun f => labelTwo hM ⊤ f, fun η => labelThree hM ⊤ η,
    isSymmetricMonoidalComplete_gamma 3 _ hM, isDeligneMonoidal hM ⊤,
    fun N N' => isEquivalentObj_labelOne_iff hM N N' ht,
    fun f g => isEquivalentObj_labelTwo_iff hM ht f g,
    fun η θ => isEquivalentObj_labelThree_iff hM ht η θ⟩

end TensorCat.AbsorbingLabels

namespace TensorCat.TCPresentation

open CategoryTheory HigherCat

universe w

variable {k : Type w} [Field k] [PerfectField k] {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

/-- The labels determine the 3-category: a map between two presented functors on Segal's category
`Γ` that carries the labels of the one presentation to those of the other is a weak homotopy
equivalence at every level. -/
theorem isWeakEquivalence_of_preservesLabels (P : TCPresentation k A) (P' : TCPresentation k A')
    {φ : A ⟶ A'} (h : P.PreservesLabels P' φ) (m : SegalGamma)
    (K : (Fin 3 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((φ.app m).app K) :=
  h.isWeakEquivalence m K

/-- A presented functor on Segal's category `Γ` is determined up to equivalence: any two are equivalent
to completions of one functor. -/
theorem exists_completions (P : TCPresentation k A) (P' : TCPresentation k A') :
    ∃ (W C C' : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} 3) (f : W ⟶ C) (f' : W ⟶ C')
      (a : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w + 2, w} ⟶ C)
      (a' : A' ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w + 2, w} ⟶ C'),
      (∀ m, IsCompletion (f.app m) ∧ IsCompletion (f'.app m)) ∧
        ∀ m K, IsWeakEquivalence ((a.app m).app K) ∧ IsWeakEquivalence ((a'.app m).app K) :=
  P.isTC.exists_completions P'.isTC

/-- Any two presentations have equivalent homotopy categories of objects, by an equivalence that
carries the objects of finite tensor categories and the 1-morphisms of finite bimodule categories to
those with the same labels. -/
theorem exists_equivalence_objects (P : TCPresentation k A) (P' : TCPresentation k A') :
    ∃ (e : hoCat (A.obj (1 : ℕ)) ≌ hoCat (A'.obj (1 : ℕ)))
      (φ : ∀ C, e.functor.obj (hoCat.mk (P.obj C)) ≅ hoCat.mk (P'.obj C)),
      ∀ {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D),
        e.functor.map (hoCat.homMk (P.one M)) ≫ (φ D).hom =
          (φ C).hom ≫ hoCat.homMk (P'.one M) :=
  LabelComparison.exists_equivalence_obj P P'

/-- So it is for the 1-morphisms between two objects and the 2-morphisms between them. -/
theorem exists_equivalence_oneMorphisms (P : TCPresentation k A) (P' : TCPresentation k A')
    (C D : FinTensorCat.{w, w, w + 1} k) :
    ∃ (e : hoCat (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)) ≌
        hoCat (oneHom (A'.obj (1 : ℕ)) (P'.obj C) (P'.obj D)))
      (φ : ∀ M, e.functor.obj (hoCat.mk (P.one M)) ≅ hoCat.mk (P'.one M)),
      ∀ {M N : FinBimodCat k C D} (f : M ⟶ N),
        e.functor.map (hoCat.homMk (P.two f)) ≫ (φ N).hom = (φ M).hom ≫ hoCat.homMk (P'.two f) :=
  LabelComparison.exists_equivalence_one P P' C D

/-- And so it is for the 2-morphisms between two 1-morphisms and the 3-morphisms between them. -/
theorem exists_equivalence_twoMorphisms (P : TCPresentation k A) (P' : TCPresentation k A')
    {C D : FinTensorCat.{w, w, w + 1} k} (M N : FinBimodCat k C D) :
    ∃ (e : hoCat (twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)) ≌
        hoCat (twoHom (A'.obj (1 : ℕ)) (P'.one M) (P'.one N)))
      (φ : ∀ f, e.functor.obj (hoCat.mk (P.two f)) ≅ hoCat.mk (P'.two f)),
      ∀ {f g : M ⟶ N} (η : f ⟶ g),
        e.functor.map (hoCat.homMk (P.three η)) ≫ (φ g).hom =
          (φ f).hom ≫ hoCat.homMk (P'.three η) :=
  LabelComparison.exists_equivalence_two P P' M N

/-- The labels determine the associators: in every presentation the endomorphisms of the regular
module category of `C`, a 1-morphism from `Vect` to `C`, form the monoidal category `C`. -/
theorem nonempty_endComparisons (P : TCPresentation k A) (C : FinTensorCat.{w, w, w + 1} k) :
    Nonempty (HigherFusion.EndComparisons _ (P.one (FusionFieldTheory.vectRegular C)) C.carrier) :=
  LabelComparison.nonempty_endComparisons P C

end TensorCat.TCPresentation
