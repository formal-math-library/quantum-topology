/-
Tests for dualities and dualizability of finite tensor categories.
-/
import Canon.Lemmas.BraidedDualizability.UnitActionProducts
import Canon.Lemmas.BraidedDualizability.UnitEndTransfer
import Canon.Lemmas.TensorCat.CentralUnitEnd
import Canon.Lemmas.TensorCat.CommModules.AdjunctionValues
import Canon.Lemmas.TensorCat.CommModules.CounitUnramified
import Canon.Lemmas.TensorCat.CommModules.DiagonalAction
import Canon.Lemmas.TensorCat.CommModules.SelfDual
import Canon.Lemmas.TensorCat.CommModules.Separable
import Canon.Lemmas.TensorCat.CommModules.UnitUnramified
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.Dual.AdjunctionSwap
import Canon.Lemmas.TensorCat.Dual.DerivationInner
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.Dual.ExternalProduct
import Canon.Lemmas.TensorCat.Dual.MonoidalOppositeCat
import Canon.Lemmas.TensorCat.Dual.ProductAssociative
import Canon.Lemmas.TensorCat.Dual.ProductExistence
import Canon.Lemmas.TensorCat.Dual.SemisimpleAdjoint
import Canon.Lemmas.TensorCat.Dual.SemisimpleVect
import Canon.Lemmas.TensorCat.Dual.SemisimpleProduct
import Canon.Lemmas.TensorCat.Dual.SeparableMop
import Canon.Lemmas.TensorCat.Dual.TwoDualizableAssembly
import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.Lemmas.TensorCat.Dual.UnitProjective
import Canon.Lemmas.TensorCat.Dual.ZigzagCompositeBimodule
import Canon.Lemmas.TensorCat.Dual.ZigzagCompositeBimoduleMirror
import Canon.Lemmas.TensorCat.Dual.ZigzagSemisimple
import Canon.Lemmas.TensorCat.FiniteModules.SeparableOfReduced
import Canon.Lemmas.TensorCat.ProductUnitEnd
import Canon.Lemmas.TensorCat.TCSep.ZigzagSeparable
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.TrivialTwistPivotal
import Canon.Lemmas.TensorCat.ZeroAdjunction
import Canon.Lemmas.TensorCat.ZeroTensorCat
import Canon.TensorCat.Separable.Sanity
import Canon.TensorCat.TC.Adjunction.Sanity
import Canon.TensorCat.TC.Dualizable
import Canon.TensorCat.TC.Product.Sanity

/-!
# Tests for dualizable finite tensor categories

* The finite tensor category `Vect` of finite-dimensional vector spaces, the unit object of
  the 3-category of finite tensor categories, is its own dual
  (`FinTensorCat.vectDuality`): `Vect ⊠ Vect` is `Vect`, the evaluation and the
  coevaluation are the identity bimodule category, and both zigzags are composites of
  identity bimodule categories.
* `Vect` has a 2-dualizability structure and a full dualizability structure: the
  evaluation and the coevaluation sit in the constant chain of adjunctions, whose units
  and counits are identity functors. Other examples, whose chains are not made of
  identities, are the zero category and the modules over a commutative algebra, below.
* A full dualizability structure gives a 2-dualizability structure with the same dual and
  the same duality, and a 2-dualizability structure contains a duality.
* In a 2-dualizability structure the evaluation and the coevaluation have a right and a
  left adjoint, the neighbours in the chains through them.
* In a full dualizability structure the units and the counits of the adjunctions in the
  chains through the evaluation and the coevaluation are part of infinite chains of
  adjunctions, so they are exact functors: besides being right exact, they preserve finite
  limits.
* The two products of a duality are Deligne tensor products of the underlying categories.
* Each zigzag equation is used: by the first, a finite tensor category with a dual all of
  whose objects are zero has only zero objects (`Duality.isZero_of_isZero_dual`); by the
  second, every dual of a finite tensor category with only zero objects has only zero
  objects (`Duality.isZero_dual_of_isZero`). In particular the zero finite tensor category
  and `Vect` are not dual to each other, in either order, and the dual in a dualizability
  structure on `Vect` has a nonzero object.
* The chains meet the zigzag equations: if the evaluation or the coevaluation of a duality
  has only zero objects, then so has `C`; hence in a dualizability structure on a finite
  tensor category with a nonzero object, such as `Vect`, the right adjoints of the
  evaluation and of the coevaluation are not zero bimodule categories.
* A second example, with chains that are not made of identities: the zero finite tensor
  category is its own dual (`FinTensorCat.zeroDuality`), with the zero bimodule categories as
  evaluation and coevaluation, and it is 2-dualizable and fully dualizable. The zero
  1-morphism between any two finite tensor categories sits in the constant chain of zero
  1-morphisms (`FinBimodCat.AdjunctionChain.zero`); its units are the functors to the zero
  bimodule category and its counits the zero functors out of it, which are adjoint to each
  other on both sides although they send every object to a zero object.
* The values on the zero finite tensor category are computed: in every 2-dualizability
  structure on it the dual, the evaluation, the coevaluation and every 1-morphism of every
  chain of adjunctions through them have only zero objects.
* Two finite tensor categories with nonzero objects that are not dual to each other: for a
  finite field extension `K` of `k` other than `k`, the vector spaces over `K` are not a dual
  of `Vect`, and `Vect` is not a dual of them (`FinTensorCat.isEmpty_duality_vect_extension`,
  `FinTensorCat.isEmpty_duality_extension_vect`); over the real numbers this is the case of
  the complex vector spaces. A zigzag would make `K` act on `Vect` by natural endomorphisms
  of the identity functor, through the centre of the triple product, and these are the
  scalars of `k` only. So the dual in a dualizability structure on `Vect` is not the
  category of vector spaces over a proper finite extension.
* The duality of a finite tensor category with its monoidal opposite, for the modules over a
  commutative algebra: let `S` be a commutative finite-dimensional algebra over `k` such that
  `S`, `S ⊗ S` and `S ⊗ S ⊗ S` are semisimple. The finite tensor category `C` of
  `S`-modules, which the symmetry of the tensor product identifies with its monoidal
  opposite, is its own dual (`FinTensorCat.commDuality`): `C ⊠ C` is the category of modules
  over `S ⊗ S`, and the evaluation and the coevaluation are `C` itself, on which the object
  `X ⊠ Y` acts by `M ↦ (M ⊗ X) ⊗ Y` (`FinTensorCat.commDuality_ev_actionObj`,
  `FinTensorCat.commDuality_coev_actionObj`). Here `C` need not be `Vect`: the
  endomorphisms of its unit object have the dimension of `S`, and those of the unit object
  of `C ⊠ C` the square of it. Instances are `S = k × k`, for which `C` is a direct sum of
  two copies of `Vect` (`FinTensorCat.splitDuality`), and a finite separable extension of `k`
  (`FinTensorCat.extensionDuality`), such as the complex numbers over the real numbers.
* The duality with the monoidal opposite where no symmetry is available: every semisimple
  finite tensor category `C` over a perfect field has the dual `Cᵐᵒᵖ`
  (`FinTensorCat.Product.mopDuality`, `FinTensorCat.Duality.nonempty_mop`), with the category
  `C` itself as evaluation and as coevaluation. This applies to the vector spaces graded by
  a finite group `G`, with any 3-cocycle (`FinTensorCat.Duality.nonempty_vecG_mop`); for the
  symmetric group on three letters they have no braiding
  (`FinTensorCat.Duality.nonempty_vecG_perm_mop_and_isEmpty_braidedCategory`). The two sides
  of the evaluation are told apart there: the object `δ_g ⊠ δ_h` of `C ⊠ Cᵐᵒᵖ` takes the line
  `δ_x` to the line `δ_{g x h}` and to no other
  (`FinTensorCat.Product.nonempty_evaluation_actionObj_single_iso`), the first factor acting
  on the left and the second on the right.
* The vector spaces over a finite extension `K` of `k` are their own dual exactly when the
  extension is separable (`FinTensorCat.nonempty_duality_extension_self_iff`).
* The values of the adjoints in the unit object: the evaluation and the coevaluation of the
  2-dualizability structure of `Vect` sit in chains of adjunctions all of whose
  1-morphisms are the identity bimodule category of `Vect`.
* The modules over a commutative algebra `S` as above are 2-dualizable and fully dualizable
  (`FinTensorCat.commTwoDualizability`, `FinTensorCat.commFullDualizability`), with chains
  that are not made of identities: the evaluation and the coevaluation are adjoint to each
  other on both sides, so both chains alternate between them (`FinTensorCat.commEvChain`,
  `FinTensorCat.commCoevChain`). Their values are computed. The composite of the
  coevaluation and the evaluation, the invariant of the circle, is the category of
  `S`-modules as a bimodule category from `Vect` to `Vect`
  (`FinTensorCat.commDuality_exists_composite_coev_ev`). The unit of the adjunction of the
  evaluation with the coevaluation, and the unit and the counit of the adjunction of the
  coevaluation with the evaluation, send the unit object to an object whose endomorphisms
  have the dimension of `S`. For `S = k × k` these dimensions are two, while the
  endomorphisms of the unit objects of `C ⊠ C` and of `Vect` have dimensions four and one:
  these functors are not identity functors.
* The vector spaces over a finite separable extension of `k`, such as the complex numbers
  over the real numbers, are 2-dualizable and fully dualizable; and the vector spaces over
  a finite extension `K` of `k` have a 2-dualizability structure, or a full dualizability
  structure, in which they are their own dual exactly when the extension is separable
  (`FinTensorCat.TwoDualizability.exists_dual_eq_extension_iff`,
  `FinTensorCat.FullDualizability.exists_dual_eq_extension_iff`).
* Finite tensor categories with no dual at all: the vector spaces over a finite extension
  `K` of `k` have a dual, are 2-dualizable, or are fully dualizable, exactly when the
  extension is separable (`FinTensorCat.exists_duality_extension_iff`,
  `FinTensorCat.TwoDualizability.nonempty_extension_iff`,
  `FinTensorCat.FullDualizability.nonempty_extension_iff`). A duality with any dual `D`
  contains a finite tensor category presented as `Vect_K ⊠ (D ⊠ Vect_K)`, the
  endomorphisms of whose unit object form a reduced ring that contains `K ⊗ K`. So over a
  field that is not perfect, such as the rational functions over the field with two
  elements, some finite tensor category with a nonzero unit object has no dual, and is
  neither 2-dualizable nor fully dualizable (`FinTensorCat.exists_forall_isEmpty_duality`,
  `FinTensorCat.exists_forall_isEmpty_duality_ratFunc`).
* The condition of full dualizability on the unit and the counit of one adjunction of
  1-morphisms, `FinTensorCat.FullDualizability.HasAdjointChains`, is computed on adjunctions
  that need not come from a duality. For a commutative finite-dimensional algebra `A`, the
  modules over `A` are a 1-morphism from `Vect` to `Vect` that is adjoint to itself; its
  unit is `V ↦ A ⊗ V` and its counit the coinvariants of the modules over `A ⊗ A`, and
  both are part of infinite chains of adjunctions exactly when `A` is formally unramified
  over `k` (`FinTensorCat.FullDualizability.hasAdjointChains_commAdjunction_iff`). So the
  condition fails for the dual numbers, whose modules are not semisimple
  (`FinTensorCat.FullDualizability.not_hasAdjointChains_commAdjunction_dualNumber`), and
  a chain of adjunctions of 1-morphisms need not satisfy it
  (`FinTensorCat.FullDualizability.exists_adjunctionChain_not_forall_hasAdjointChains`).
  For the vector spaces over a finite extension `K` of `k`, as a 1-morphism from `Vect` to
  the vector spaces over `K`, the condition holds exactly when the extension is separable
  (`FinTensorCat.FullDualizability.hasAdjointChains_commAdjunction_extension_iff`); when it
  is not, the unit is part of an infinite chain of adjunctions and the counit is not
  (`FinTensorCat.FullDualizability.hasAdjointChain_unit_and_not_hasAdjointChains`). For
  the same vector spaces as a 1-morphism in the other direction, from the vector spaces over
  `K` to `Vect`, the condition again holds exactly when the extension is separable
  (`FinTensorCat.FullDualizability.hasAdjointChains_commAdjunction_restriction_iff`), and
  when it is not, the counit is part of an infinite chain of adjunctions and the unit is not
  (`FinTensorCat.FullDualizability.hasAdjointChain_counit_and_not_hasAdjointChains`). So
  neither clause of the condition follows from the other
  (`FinTensorCat.FullDualizability.exists_hasAdjointChain_unit_not_hasAdjointChains`,
  `FinTensorCat.FullDualizability.exists_hasAdjointChain_counit_not_hasAdjointChains`).
  These adjunctions are not evaluations of dualities; a finite tensor category that fails
  full dualizability is given in the last item.
* Full dualizability makes the evaluation and the coevaluation semisimple categories
  (`FinTensorCat.FullDualizability.isSemisimple_ev`,
  `FinTensorCat.FullDualizability.isSemisimple_coev`), and likewise their adjoints in the
  chains. In general, let `L ⊣ M` be an adjunction of 1-morphisms from `A` to `E` and back,
  where the unit object of `A` is projective, as in `Vect`; if the unit of the adjunction is
  part of an infinite chain of adjunctions, then `L` and `M` are semisimple
  (`FinBimodCat.Adjunction.isSemisimple_left_of_hasAdjointChain`,
  `FinBimodCat.Adjunction.isSemisimple_right_of_hasAdjointChain`): the unit then sends the
  unit object to a projective object `ω` of the composite, and the zigzag on `M` exhibits
  every object `g` of `M` as a retract of the action on a projective object of the value of
  the counit, because `g ⊠ ω` is a retract of `g ⊠ (l ⊠ p)` with `p` projective. The
  hypothesis on the unit object is needed: the identity 1-morphism of the representations of
  the group of order two in characteristic two is adjoint to itself with identity unit, and
  is not semisimple. The chains of adjunctions of 1-morphisms alone do not give this: the
  modules over the dual numbers, from `Vect` to `Vect`, are part of such a chain and are not
  semisimple; accordingly the unit of their adjunction with themselves is not part of an
  infinite chain of adjunctions
  (`FinTensorCat.FullDualizability.not_hasAdjointChain_unit_commAdjunction_dualNumber`), and
  for the modules over a commutative algebra `A` such a chain through the unit makes `A` a
  semisimple ring.
* Hence a finite tensor category with a full dualizability structure whose evaluation is
  equivalent to the category itself, as for the duality with the monoidal opposite, is
  semisimple (`FinTensorCat.FullDualizability.isSemisimple_of_equivalence_ev`); the
  representations of the group of order two in characteristic two have no such structure
  (`FinTensorCat.FullDualizability.not_nonempty_equivalence_ev_repCyclicTwo`).
* A finite tensor category that is not fully dualizable, whatever the dual, the evaluation
  and the coevaluation: over a perfect field, a finite tensor category with a full
  dualizability structure is semisimple (by `FinTensorCat.isSemisimple_of_zigzag`, from the
  first zigzag and the adjoints of two units), so one that is not semisimple has none
  (`FinTensorCat.FullDualizability.isEmpty_of_not_isSemisimple`). This is the case of the
  representations of the group of order two over a perfect field of characteristic two,
  such as the field with two elements (`FinTensorCat.FullDualizability.isEmpty_repCyclicTwo`,
  `FinTensorCat.FullDualizability.isEmpty_repCyclicTwo_zmod`).
* A 2-dualizable object that is not fully dualizable. Every finite tensor category `C` over a
  perfect field, semisimple or not, has the dual `Cᵐᵒᵖ`, with the category `C` acted on by
  `C ⊠ Cᵐᵒᵖ` as evaluation and the category `C` acted on by `Cᵐᵒᵖ ⊠ C` as coevaluation
  (`FinTensorCat.Duality.exists_mop_of_perfectField`), and it is 2-dualizable, with the same
  dual and evaluation and an equivalent coevaluation
  (`FinTensorCat.TwoDualizability.exists_dual_eq_mop`,
  `FinTensorCat.TwoDualizability.nonempty_of_perfectField`): projective objects act on the
  evaluation and on the coevaluation by projective objects, and such a bimodule category to
  or from `Vect` is adjoint on both sides to its dual, the opposite category with the actions
  twisted by duals. So the representations of the group of order two over a perfect field of
  characteristic two, such as the field with two elements, have a 2-dualizability structure
  and no full dualizability structure
  (`FinTensorCat.TwoDualizability.nonempty_and_isEmpty_fullDualizability_repCyclicTwo`,
  `FinTensorCat.TwoDualizability.nonempty_and_isEmpty_fullDualizability_repCyclicTwo_zmod`):
  full dualizability is strictly stronger than 2-dualizability
  (`FinTensorCat.TwoDualizability.exists_nonempty_and_isEmpty_fullDualizability`).
* Full dualizability is also strictly stronger than 2-dualizability with semisimplicity. In
  every full dualizability structure on `C`, over any field, each derivation of the identity
  functor of `C` is inner, that is, the difference of the left and right actions of an
  endomorphism of the unit object
  (`FinTensorCat.FullDualizability.exists_unitEnd_eq_derivation`). The vector spaces graded
  by a finite group `G` with an additive map `χ : G → k` that is not zero have the derivation
  that multiplies degree `g` by `χ g`, which is not inner, so they are not fully dualizable
  (`FinTensorCat.FullDualizability.isEmpty_vecG_of_additive`). For the group of order `p` over
  the field with `p` elements they are semisimple and 2-dualizable
  (`FinTensorCat.TwoDualizability.nonempty_and_isSemisimple_and_isEmpty_fullDualizability`):
  this is a fusion category that is not separable, since its global dimension is zero.
* Over a perfect field the fully dualizable finite tensor categories are the separable ones, those
  with a semisimple Drinfeld centre (`FinTensorCat.FullDualizability.nonempty_iff_isSeparable`;
  Theorem 3.4.10 and Corollary 3.4.4 of Douglas, Schommer-Pries and Snyder). So the graded vector
  spaces of a finite group whose order is not zero in a perfect field are fully dualizable, for
  every 3-cocycle (`FinTensorCat.FullDualizability.nonempty_vecG_of_card_ne_zero`), and for the
  group of prime order `p` full dualizability holds exactly when `p` is not zero in the field
  (`FinTensorCat.FullDualizability.nonempty_vecG_cyclic_iff`).
* The values of the adjoints, for every finite tensor category `C` over a perfect field. In
  a 2-dualizability structure with dual `Cᵐᵒᵖ` and the category `C` acted on by `C ⊠ Cᵐᵒᵖ` as
  evaluation, the chain through the evaluation alternates between the evaluation and its
  dual bimodule category: the opposite category of `C`, on which `C ⊠ Cᵐᵒᵖ` acts from the
  right through left duals (`FinTensorCat.TwoDualizability.exists_backward_ev_eq_dualOp`).
  This dual is `evᴿ`, as in Table 2 of Douglas, Schommer-Pries and Snyder, and here it is
  `evᴸ` as well: the two adjoints of the evaluation of a finite tensor category are
  equivalent (Theorems 1.4.3 and 3.3.1 there). Likewise the chain through the coevaluation
  alternates between the coevaluation and the dual bimodule category of the category `C`
  acted on by `Cᵐᵒᵖ ⊠ C`: the opposite category of `C`, on which `Cᵐᵒᵖ ⊠ C` acts from the
  left through right duals
  (`FinTensorCat.TwoDualizability.exists_backward_coev_eq_dualOp'`). This dual is `coevᴸ`,
  as in that table, and here it is `coevᴿ` as well.
* The evaluation and the coevaluation of a duality match the centres of `C` and of its dual
  (`FinTensorCat.Duality.eq_of_unitActLeft_ev_of_unitActMul_coev`): an endomorphism of the unit
  object of `C` that is carried to `D` by the evaluation, and back to `C` by the coevaluation,
  is carried to itself. Both unit constraints and the associativity constraint of the first
  zigzag are needed for this. By the second zigzag the same holds for `D`
  (`FinTensorCat.Duality.eq_of_unitActLeft_ev_of_unitActMul_coev'`).
-/

namespace TensorCat

namespace FinTensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

section AdjointChains

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, w, w + 1} k}

/-- The condition of full dualizability on a chain of adjunctions of 1-morphisms, that the
unit and the counit of each of its adjunctions are part of infinite chains of adjunctions of
2-morphisms, says that all the units and counits of the chain are
(`FinBimodCat.AdjunctionChain.HasAdjointChains`). -/
theorem FullDualizability.forall_hasAdjointChains_iff {F : FinBimodCat k A B}
    (c : FinBimodCat.AdjunctionChain F) :
    (∀ n : ℤ, FullDualizability.HasAdjointChains (c.adjunction n) ∧
        FullDualizability.HasAdjointChains (c.adjunction' n)) ↔ c.HasAdjointChains :=
  forall_congr' fun _ => and_assoc

end AdjointChains

section Vect

variable (k : Type w) [Field k]

/-- The finite tensor category of finite-dimensional vector spaces is its own dual: the
products are `Vect` itself through the tensor product functor, the evaluation and the
coevaluation are the identity bimodule category, and in both zigzags every bimodule
category is the identity bimodule category of `Vect`. -/
noncomputable def vectDuality : Duality (vect k) (vect k) where
  prod := vect k
  prodPresentation := vectProduct k
  prod' := vect k
  prodPresentation' := vectProduct k
  ev := FinBimodCat.regular (vect k)
  coev := FinBimodCat.regular (vect k)
  zigzag :=
    ⟨vect k, vectProduct k, vectProduct k, vectProduct k, vectProduct k,
      FinBimodCat.regular (vect k), FinBimodCat.regular (vect k), FinBimodCat.regular (vect k),
      vectProduct_isAssociative k, vectProduct_isRightUnit k, vectProduct_isLeftUnit k,
      ⟨FinBimodCat.ExternalProduct.regular (vectProduct k)⟩,
      ⟨FinBimodCat.ExternalProduct.regular (vectProduct k)⟩,
      ⟨FinBimodCat.Composite.leftUnit (FinBimodCat.regular (vect k))⟩,
      ⟨Bicategory.Equivalence.id _⟩⟩
  zigzag' :=
    ⟨vect k, vectProduct k, vectProduct k, vectProduct k, vectProduct k,
      FinBimodCat.regular (vect k), FinBimodCat.regular (vect k), FinBimodCat.regular (vect k),
      vectProduct_isAssociative k, vectProduct_isRightUnit k, vectProduct_isLeftUnit k,
      ⟨FinBimodCat.ExternalProduct.regular (vectProduct k)⟩,
      ⟨FinBimodCat.ExternalProduct.regular (vectProduct k)⟩,
      ⟨FinBimodCat.Composite.leftUnit (FinBimodCat.regular (vect k))⟩,
      ⟨Bicategory.Equivalence.id _⟩⟩

/-- The evaluation of the self-duality of `Vect` is the identity bimodule category. -/
theorem vectDuality_ev : (vectDuality k).ev = FinBimodCat.regular (vect k) :=
  rfl

/-- The coevaluation of the self-duality of `Vect` is the identity bimodule category. -/
theorem vectDuality_coev : (vectDuality k).coev = FinBimodCat.regular (vect k) :=
  rfl

/-- The 2-dualizability structure of the unit object `Vect`: it is its own dual, and the
evaluation and the coevaluation of its self-duality sit in the constant chain of
adjunctions. -/
noncomputable def vectTwoDualizability : (vect k).TwoDualizability where
  dual := vect k
  duality := vectDuality k
  ev_chain := ⟨FinBimodCat.AdjunctionChain.refl (vect k)⟩
  coev_chain := ⟨FinBimodCat.AdjunctionChain.refl (vect k)⟩

/-- The full dualizability structure of the unit object `Vect`: the units and the counits
of the constant chains of adjunctions are identity functors, which have all adjoints. -/
noncomputable def vectFullDualizability : (vect k).FullDualizability where
  dual := vect k
  duality := vectDuality k
  ev_chain := ⟨FinBimodCat.AdjunctionChain.refl (vect k),
    (FullDualizability.forall_hasAdjointChains_iff _).2
      (FinBimodCat.AdjunctionChain.refl_hasAdjointChains (vect k))⟩
  coev_chain := ⟨FinBimodCat.AdjunctionChain.refl (vect k),
    (FullDualizability.forall_hasAdjointChains_iff _).2
      (FinBimodCat.AdjunctionChain.refl_hasAdjointChains (vect k))⟩

/-- The dual in the 2-dualizability structure of `Vect` is `Vect`. -/
theorem vectTwoDualizability_dual : (vectTwoDualizability k).dual = vect k :=
  rfl

/-- The dual in the full dualizability structure of `Vect` is `Vect`. -/
theorem vectFullDualizability_dual : (vectFullDualizability k).dual = vect k :=
  rfl

/-- The unit object `Vect` is 2-dualizable. -/
theorem TwoDualizability.nonempty_vect : Nonempty (vect k).TwoDualizability :=
  ⟨vectTwoDualizability k⟩

/-- The unit object `Vect` is fully dualizable. -/
theorem FullDualizability.nonempty_vect : Nonempty (vect k).FullDualizability :=
  ⟨vectFullDualizability k⟩

/-- The values of the adjoints in the unit object: in the 2-dualizability structure of
`Vect` the evaluation and the coevaluation sit in chains of adjunctions all of whose
1-morphisms, among them `evᴸ`, `evᴿ`, `coevᴸ` and `coevᴿ`, are the identity bimodule
category of `Vect`. -/
theorem vectTwoDualizability_exists_adjunctionChain :
    (∃ e : FinBimodCat.AdjunctionChain (vectTwoDualizability k).duality.ev,
      ∀ n : ℤ, e.forward n = FinBimodCat.regular (vect k) ∧
        e.backward n = FinBimodCat.regular (vect k)) ∧
      ∃ c : FinBimodCat.AdjunctionChain (vectTwoDualizability k).duality.coev,
        ∀ n : ℤ, c.forward n = FinBimodCat.regular (vect k) ∧
          c.backward n = FinBimodCat.regular (vect k) :=
  ⟨⟨FinBimodCat.AdjunctionChain.refl (vect k), fun _ => ⟨rfl, rfl⟩⟩,
    ⟨FinBimodCat.AdjunctionChain.refl (vect k), fun _ => ⟨rfl, rfl⟩⟩⟩

end Vect

section Implications

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, w, w + 1} k}

/-- A full dualizability structure gives a 2-dualizability structure, with the same dual,
evaluation and coevaluation: the chains of adjunctions are kept and the condition on their
units and counits is forgotten. -/
def FullDualizability.toTwoDualizability (t : C.FullDualizability) : C.TwoDualizability where
  dual := t.dual
  duality := t.duality
  ev_chain := t.ev_chain.elim fun e _ => ⟨e⟩
  coev_chain := t.coev_chain.elim fun c _ => ⟨c⟩

/-- The 2-dualizability structure of a full dualizability structure has the same dual. -/
theorem FullDualizability.toTwoDualizability_dual (t : C.FullDualizability) :
    t.toTwoDualizability.dual = t.dual :=
  rfl

/-- The 2-dualizability structure of a full dualizability structure has the same
duality. -/
theorem FullDualizability.toTwoDualizability_duality (t : C.FullDualizability) :
    t.toTwoDualizability.duality = t.duality :=
  rfl

/-- A fully dualizable, that is 3-dualizable, finite tensor category is 2-dualizable. -/
theorem TwoDualizability.nonempty_of_fullDualizability (h : Nonempty C.FullDualizability) :
    Nonempty C.TwoDualizability :=
  h.map FullDualizability.toTwoDualizability

/-- A 2-dualizable finite tensor category is 1-dualizable: it has a dual. -/
theorem TwoDualizability.exists_duality (h : Nonempty C.TwoDualizability) :
    ∃ D : FinTensorCat.{w, w, w + 1} k, Nonempty (Duality C D) :=
  h.elim fun t => ⟨t.dual, ⟨t.duality⟩⟩

/-- In a 2-dualizability structure the evaluation has a right and a left adjoint: its two
neighbours in a chain of adjunctions through it. -/
theorem TwoDualizability.exists_adjoints_ev (t : C.TwoDualizability) :
    ∃ R L : FinBimodCat k (vect k) t.duality.prod,
      Nonempty (FinBimodCat.Adjunction t.duality.ev R) ∧
        Nonempty (FinBimodCat.Adjunction L t.duality.ev) := by
  obtain ⟨e⟩ := t.ev_chain
  refine ⟨e.backward 0, e.backward (-1), ?_, ?_⟩
  · have adj := e.adjunction 0
    rw [e.forward_zero] at adj
    exact ⟨adj⟩
  · have adj := e.adjunction' (-1)
    rw [show (-1 : ℤ) + 1 = 0 from rfl, e.forward_zero] at adj
    exact ⟨adj⟩

/-- In a 2-dualizability structure the coevaluation has a right and a left adjoint: its two
neighbours in a chain of adjunctions through it. -/
theorem TwoDualizability.exists_adjoints_coev (t : C.TwoDualizability) :
    ∃ R L : FinBimodCat k t.duality.prod' (vect k),
      Nonempty (FinBimodCat.Adjunction t.duality.coev R) ∧
        Nonempty (FinBimodCat.Adjunction L t.duality.coev) := by
  obtain ⟨c⟩ := t.coev_chain
  refine ⟨c.backward 0, c.backward (-1), ?_, ?_⟩
  · have adj := c.adjunction 0
    rw [c.forward_zero] at adj
    exact ⟨adj⟩
  · have adj := c.adjunction' (-1)
    rw [show (-1 : ℤ) + 1 = 0 from rfl, c.forward_zero] at adj
    exact ⟨adj⟩

/-- In a full dualizability structure the evaluation has a right adjoint, and the unit and
the counit of the adjunction are part of infinite chains of adjunctions. -/
theorem FullDualizability.exists_adjunction_ev (t : C.FullDualizability) :
    ∃ (G : FinBimodCat k (vect k) t.duality.prod) (a : FinBimodCat.Adjunction t.duality.ev G),
      FinBimodCat.HasAdjointChain a.unit ∧ FinBimodCat.HasAdjointChain a.counit := by
  obtain ⟨e, he⟩ := t.ev_chain
  generalize t.duality.ev = F at e he
  obtain ⟨fwd, bwd, rfl, adj, adj'⟩ := e
  exact ⟨bwd 0, adj 0, (he 0).1⟩

/-- In a full dualizability structure the units of the adjunctions of the chain through
the evaluation are part of infinite chains of adjunctions. -/
theorem FullDualizability.hasAdjointChain_unit_ev (t : C.FullDualizability) (n : ℤ) :
    FinBimodCat.HasAdjointChain (t.ev_chain.choose.adjunction n).unit :=
  (t.ev_chain.choose_spec n).1.1

/-- In a full dualizability structure the counits of the adjunctions of the chain through
the evaluation are exact: they preserve finite limits. -/
theorem FullDualizability.preservesFiniteLimits_counit_ev (t : C.FullDualizability) (n : ℤ) :
    Limits.PreservesFiniteLimits (t.ev_chain.choose.adjunction n).counit.toFunctor :=
  (t.ev_chain.choose_spec n).1.2.preservesFiniteLimits

/-- In a full dualizability structure the units of the adjunctions of the chain through
the coevaluation are part of infinite chains of adjunctions. -/
theorem FullDualizability.hasAdjointChain_unit_coev (t : C.FullDualizability) (n : ℤ) :
    FinBimodCat.HasAdjointChain (t.coev_chain.choose.adjunction n).unit :=
  (t.coev_chain.choose_spec n).1.1

/-- In a full dualizability structure the counits of the adjunctions of the chain through
the coevaluation are exact: they preserve finite limits. -/
theorem FullDualizability.preservesFiniteLimits_counit_coev (t : C.FullDualizability)
    (n : ℤ) :
    Limits.PreservesFiniteLimits (t.coev_chain.choose.adjunction n).counit.toFunctor :=
  (t.coev_chain.choose_spec n).1.2.preservesFiniteLimits

/-- In a full dualizability structure the units of the second adjunctions of the chain
through the coevaluation, with the backward member on the left, are exact. -/
theorem FullDualizability.preservesFiniteLimits_unit_coev' (t : C.FullDualizability)
    (n : ℤ) :
    Limits.PreservesFiniteLimits (t.coev_chain.choose.adjunction' n).unit.toFunctor :=
  (t.coev_chain.choose_spec n).2.1.preservesFiniteLimits

/-- The first product of a duality is a Deligne tensor product of the underlying linear
categories of the two finite tensor categories. -/
theorem Duality.isDeligneTensorProduct_prod (d : Duality C D) :
    IsDeligneTensorProduct k (Functor.curry.obj d.prodPresentation.functor) :=
  d.prodPresentation.isDeligneTensorProduct

/-- The evaluation of a duality is a finite abelian category on which the product `C ⊠ D`
acts from the left and `Vect` acts from the right. -/
theorem Duality.ev_isFiniteAbelian (d : Duality C D) : IsFiniteAbelian k d.ev.carrier :=
  d.ev.isFiniteAbelian

end Implications

section ZeroDual

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, w, w + 1} k}

/-- If the identity bimodule category of `C` is equivalent, as a 1-morphism, to a bimodule
category all of whose objects are zero objects, then all objects of `C` are zero objects:
an equivalence consists of additive functors. -/
theorem isZero_of_equivalence_regular {Z : FinBimodCat k C C}
    (e : Bicategory.Equivalence Z (FinBimodCat.regular C)) (hZ : ∀ z : Z.carrier, IsZero z)
    (c : C.carrier) : IsZero c := by
  have hz : IsZero ((e.inv ≫ e.hom).toFunctor.obj c) := by
    have := e.hom.isRightExactLinear.1
    exact e.hom.toFunctor.map_isZero (hZ (e.inv.toFunctor.obj c))
  rw [IsZero.iff_id_eq_zero]
  have h : e.counit.inv.1.app c ≫ e.counit.hom.1.app c = 𝟙 c :=
    congrArg (fun η => η.1.app c) e.counit.inv_hom_id
  have h0 : e.counit.inv.1.app c = 0 := hz.eq_of_tgt _ _
  rw [h0, zero_comp] at h
  exact h.symm

/-- If the coevaluation of a duality has only zero objects, then all objects of `C` are
zero objects. By the first zigzag equation the identity bimodule category of `C` is
equivalent to a composite of `id_C ⊠ coev` with another bimodule category, and the product
`id_C ⊠ coev` and the composite have only zero objects. -/
theorem Duality.isZero_of_isZero_coev (d : Duality C D)
    (hcoev : ∀ m : d.coev.carrier, IsZero m) (c : C.carrier) : IsZero c := by
  obtain ⟨W, T, T', U, U', I, J, Z, -, -, -, ⟨E₁⟩, -, ⟨comp⟩, ⟨e⟩⟩ := d.zigzag
  have hI : ∀ x : I.carrier, IsZero x :=
    E₁.isDeligneTensorProduct.isZero_of_isZero_obj fun m n => by
      have hadd := (E₁.isDeligneTensorProduct.isRightExactBilinear.1 m).1
      exact (E₁.functor.obj m).map_isZero (hcoev n)
  have hZ : ∀ z : Z.carrier, IsZero z :=
    comp.isRelativeDeligneProduct.isZero_of_isZero_obj fun m n => by
      have hadd := (comp.functor.isRightExactBilinear.2 n).1
      exact (comp.functor.functor.flip.obj n).map_isZero (hI m)
  exact isZero_of_equivalence_regular e hZ c

/-- If the evaluation of a duality has only zero objects, then all objects of `C` are zero
objects. By the first zigzag equation the identity bimodule category of `C` is equivalent
to a composite of a bimodule category with `ev ⊠ id_C`, and the product `ev ⊠ id_C` and
the composite have only zero objects. -/
theorem Duality.isZero_of_isZero_ev (d : Duality C D) (hev : ∀ m : d.ev.carrier, IsZero m)
    (c : C.carrier) : IsZero c := by
  obtain ⟨W, T, T', U, U', I, J, Z, -, -, -, -, ⟨E₂⟩, ⟨comp⟩, ⟨e⟩⟩ := d.zigzag
  have hJ : ∀ x : J.carrier, IsZero x :=
    E₂.isDeligneTensorProduct.isZero_of_isZero_obj fun m n => by
      have hadd := (E₂.isDeligneTensorProduct.isRightExactBilinear.2 n).1
      exact (E₂.functor.flip.obj n).map_isZero (hev m)
  have hZ : ∀ z : Z.carrier, IsZero z :=
    comp.isRelativeDeligneProduct.isZero_of_isZero_obj fun m n => by
      have hadd := (comp.functor.isRightExactBilinear.1 m).1
      exact (comp.functor.functor.obj m).map_isZero (hJ n)
  exact isZero_of_equivalence_regular e hZ c

/-- If a finite tensor category `C` has a dual `D` all of whose objects are zero objects,
then all objects of `C` are zero objects. The coevaluation is a module category over
`D ⊠ C`, whose unit object `𝟙 ⊠ 𝟙` is a zero object, so the coevaluation has only zero
objects. -/
theorem Duality.isZero_of_isZero_dual (d : Duality C D) (hD : ∀ x : D.carrier, IsZero x)
    (c : C.carrier) : IsZero c := by
  have h1 : IsZero (𝟙_ d.prod'.carrier) := by
    have hadd :=
      (d.prodPresentation'.isDeligneTensorProduct.isRightExactBilinear.2 (𝟙_ C.carrier)).1
    exact (((Functor.curry.obj d.prodPresentation'.functor).flip.obj
      (𝟙_ C.carrier)).map_isZero (hD (𝟙_ D.carrier))).of_iso
        (Functor.Monoidal.εIso d.prodPresentation'.functor)
  have hcoev : ∀ m : d.coev.carrier, IsZero m := fun m => by
    have hadd := (d.coev.rightAction_bilinear.2 m).1
    exact (((MonoidalRightAction.curriedAction d.prod'.carrier d.coev.carrier).flip.obj
      m).map_isZero h1).of_iso (ρᵣ m).symm
  exact d.isZero_of_isZero_coev hcoev c

/-- If all objects of `C` are zero objects, then the unit object `𝟙 ⊠ 𝟙` of the product
`C ⊠ D` of a duality is a zero object. -/
theorem Duality.isZero_tensorUnit_prod (d : Duality C D) (hC : ∀ c : C.carrier, IsZero c) :
    IsZero (𝟙_ d.prod.carrier) := by
  have hadd :=
    (d.prodPresentation.isDeligneTensorProduct.isRightExactBilinear.2 (𝟙_ D.carrier)).1
  exact (((Functor.curry.obj d.prodPresentation.functor).flip.obj
    (𝟙_ D.carrier)).map_isZero (hC (𝟙_ C.carrier))).of_iso
      (Functor.Monoidal.εIso d.prodPresentation.functor)

/-- If all objects of `C` are zero objects, then the unit object `𝟙 ⊠ 𝟙` of the product
`D ⊠ C` of a duality is a zero object. -/
theorem Duality.isZero_tensorUnit_prod' (d : Duality C D) (hC : ∀ c : C.carrier, IsZero c) :
    IsZero (𝟙_ d.prod'.carrier) := by
  have hadd :=
    (d.prodPresentation'.isDeligneTensorProduct.isRightExactBilinear.1 (𝟙_ D.carrier)).1
  exact (((Functor.curry.obj d.prodPresentation'.functor).obj
    (𝟙_ D.carrier)).map_isZero (hC (𝟙_ C.carrier))).of_iso
      (Functor.Monoidal.εIso d.prodPresentation'.functor)

/-- If all objects of `C` are zero objects, then the evaluation of every duality of `C` has
only zero objects: it is a module category over `C ⊠ D`, whose unit object is a zero
object. -/
theorem Duality.isZero_ev_of_isZero (d : Duality C D) (hC : ∀ c : C.carrier, IsZero c)
    (m : d.ev.carrier) : IsZero m :=
  d.ev.isZero_of_isZero_tensorUnit_left (d.isZero_tensorUnit_prod hC) m

/-- If all objects of `C` are zero objects, then the coevaluation of every duality of `C`
has only zero objects: it is a module category over `D ⊠ C`, whose unit object is a zero
object. -/
theorem Duality.isZero_coev_of_isZero (d : Duality C D) (hC : ∀ c : C.carrier, IsZero c)
    (m : d.coev.carrier) : IsZero m :=
  d.coev.isZero_of_isZero_tensorUnit_right (d.isZero_tensorUnit_prod' hC) m

/-- If all objects of a finite tensor category `C` are zero objects, then so are all
objects of every dual `D` of `C`. By the second zigzag equation the identity bimodule
category of `D` is equivalent to a composite of a bimodule category with `id_D ⊠ ev`; the
evaluation is a module category over `C ⊠ D`, whose unit object `𝟙 ⊠ 𝟙` is a zero object,
so the evaluation, the product `id_D ⊠ ev` and the composite have only zero objects. -/
theorem Duality.isZero_dual_of_isZero (d : Duality C D) (hC : ∀ c : C.carrier, IsZero c)
    (x : D.carrier) : IsZero x := by
  obtain ⟨W, T, T', U, U', I, J, Z, -, -, -, -, ⟨E₂⟩, ⟨comp⟩, ⟨e⟩⟩ := d.zigzag'
  have hev : ∀ m : d.ev.carrier, IsZero m := d.isZero_ev_of_isZero hC
  have hJ : ∀ x : J.carrier, IsZero x :=
    E₂.isDeligneTensorProduct.isZero_of_isZero_obj fun m n => by
      have hadd := (E₂.isDeligneTensorProduct.isRightExactBilinear.1 m).1
      exact (E₂.functor.obj m).map_isZero (hev n)
  have hZ : ∀ z : Z.carrier, IsZero z :=
    comp.isRelativeDeligneProduct.isZero_of_isZero_obj fun m n => by
      have hadd := (comp.functor.isRightExactBilinear.1 m).1
      exact (comp.functor.functor.obj m).map_isZero (hJ n)
  exact isZero_of_equivalence_regular e hZ x

/-- In a 2-dualizability structure on a finite tensor category with a non-zero object, the
right adjoint of the evaluation in every chain of adjunctions has a non-zero object: a zero
right adjoint forces the evaluation, and then by the zigzag equation the category, to be
zero. -/
theorem TwoDualizability.exists_not_isZero_backward_ev (t : C.TwoDualizability)
    {c : C.carrier} (hc : ¬ IsZero c) (e : FinBimodCat.AdjunctionChain t.duality.ev) :
    ∃ g : (e.backward 0).carrier, ¬ IsZero g := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hc (t.duality.isZero_of_isZero_ev (e.isZero_of_isZero_backward h) c)

/-- In a 2-dualizability structure on a finite tensor category with a non-zero object, the
right adjoint of the coevaluation in its chain of adjunctions has a non-zero object. -/
theorem TwoDualizability.exists_not_isZero_backward_coev (t : C.TwoDualizability)
    {c : C.carrier} (hc : ¬ IsZero c) (e : FinBimodCat.AdjunctionChain t.duality.coev) :
    ∃ g : (e.backward 0).carrier, ¬ IsZero g := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hc (t.duality.isZero_of_isZero_coev (e.isZero_of_isZero_backward h) c)

/-- In a full dualizability structure on a finite tensor category with a non-zero object,
the right adjoints of the evaluation and of the coevaluation in their chains of
adjunctions have non-zero objects. -/
theorem FullDualizability.exists_not_isZero_backward (t : C.FullDualizability)
    {c : C.carrier} (hc : ¬ IsZero c) :
    (∃ g : (t.ev_chain.choose.backward 0).carrier, ¬ IsZero g) ∧
      ∃ g : (t.coev_chain.choose.backward 0).carrier, ¬ IsZero g := by
  constructor
  · by_contra h
    simp only [not_exists, not_not] at h
    exact hc (t.duality.isZero_of_isZero_ev (t.ev_chain.choose.isZero_of_isZero_backward h) c)
  · by_contra h
    simp only [not_exists, not_not] at h
    exact hc
      (t.duality.isZero_of_isZero_coev (t.coev_chain.choose.isZero_of_isZero_backward h) c)
variable (k)

/-- The zero finite tensor category is not a dual of `Vect`: there is no evaluation and
coevaluation satisfying the zigzag equations. -/
theorem isEmpty_duality_vect_zero : IsEmpty (Duality (vect k) (zero k)) :=
  ⟨fun d =>
    FinBimodCat.not_isZero_tensorUnit_vect k (d.isZero_of_isZero_dual (isZero_zero k) _)⟩

/-- `Vect` is not a dual of the zero finite tensor category. -/
theorem isEmpty_duality_zero_vect : IsEmpty (Duality (zero k) (vect k)) :=
  ⟨fun d =>
    FinBimodCat.not_isZero_tensorUnit_vect k (d.isZero_dual_of_isZero (isZero_zero k) _)⟩

/-- The dual in a 2-dualizability structure on `Vect` is not a zero category. -/
theorem TwoDualizability.not_isZero_dual_vect (t : (vect k).TwoDualizability) :
    ¬ ∀ x : t.dual.carrier, IsZero x := fun h =>
  FinBimodCat.not_isZero_tensorUnit_vect k (t.duality.isZero_of_isZero_dual h _)

/-- The dual in a full dualizability structure on `Vect` is not a zero category. -/
theorem FullDualizability.not_isZero_dual_vect (t : (vect k).FullDualizability) :
    ¬ ∀ x : t.dual.carrier, IsZero x :=
  t.toTwoDualizability.not_isZero_dual_vect k

/-- The dual in a 2-dualizability structure on the zero finite tensor category has only
zero objects. -/
theorem TwoDualizability.isZero_dual_zero (t : (zero k).TwoDualizability) (x : t.dual.carrier) :
    IsZero x :=
  t.duality.isZero_dual_of_isZero (isZero_zero k) x

/-- A 2-dualizability structure on the zero finite tensor category is zero throughout: in
every chain of adjunctions through its evaluation, all 1-morphisms, among them the
evaluation and its adjoints on both sides, have only zero objects. -/
theorem TwoDualizability.isZero_chain_ev_zero (t : (zero k).TwoDualizability)
    (c : FinBimodCat.AdjunctionChain t.duality.ev) (n : ℤ) :
    (∀ g : (c.forward n).carrier, IsZero g) ∧ ∀ g : (c.backward n).carrier, IsZero g :=
  ⟨(c.forward n).isZero_of_isZero_tensorUnit_left
      (t.duality.isZero_tensorUnit_prod (isZero_zero k)),
    (c.backward n).isZero_of_isZero_tensorUnit_right
      (t.duality.isZero_tensorUnit_prod (isZero_zero k))⟩

/-- In every chain of adjunctions through the coevaluation of a 2-dualizability structure
on the zero finite tensor category, all 1-morphisms have only zero objects. -/
theorem TwoDualizability.isZero_chain_coev_zero (t : (zero k).TwoDualizability)
    (c : FinBimodCat.AdjunctionChain t.duality.coev) (n : ℤ) :
    (∀ g : (c.forward n).carrier, IsZero g) ∧ ∀ g : (c.backward n).carrier, IsZero g :=
  ⟨(c.forward n).isZero_of_isZero_tensorUnit_right
      (t.duality.isZero_tensorUnit_prod' (isZero_zero k)),
    (c.backward n).isZero_of_isZero_tensorUnit_left
      (t.duality.isZero_tensorUnit_prod' (isZero_zero k))⟩

/-- In a 2-dualizability structure on `Vect`, the right adjoint of the evaluation in its
chain of adjunctions is not a zero bimodule category. -/
theorem TwoDualizability.exists_not_isZero_backward_ev_vect (t : (vect k).TwoDualizability)
    (e : FinBimodCat.AdjunctionChain t.duality.ev) :
    ∃ g : (e.backward 0).carrier, ¬ IsZero g :=
  t.exists_not_isZero_backward_ev (FinBimodCat.not_isZero_tensorUnit_vect k) e

end ZeroDual

end FinTensorCat

namespace FinBimodCat

section ZeroChain

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {k : Type w} [Field k] (A B : FinTensorCat.{w, v, u} k)

/-- The constant chain of adjunctions through the zero 1-morphism between two finite tensor
categories: every member is a zero 1-morphism and every adjunction is the adjunction of zero
1-morphisms. -/
noncomputable def AdjunctionChain.zero : AdjunctionChain (FinBimodCat.zero A B) where
  forward _ := FinBimodCat.zero A B
  backward _ := FinBimodCat.zero B A
  forward_zero := rfl
  adjunction _ := Adjunction.zero A B
  adjunction' _ := Adjunction.zero B A

/-- The units of the chain of zero 1-morphisms are the functors from the identity bimodule
category to the zero bimodule category. -/
theorem AdjunctionChain.zero_unit (n : ℤ) :
    ((AdjunctionChain.zero A B).adjunction n).unit = toZero (regular A) :=
  rfl

/-- The counits of the chain of zero 1-morphisms are the zero functors from the zero bimodule
category to the identity bimodule category. -/
theorem AdjunctionChain.zero_counit (n : ℤ) :
    ((AdjunctionChain.zero A B).adjunction n).counit = ofZero (regular B) :=
  rfl

/-- The units and counits of the chain of zero 1-morphisms are part of infinite chains of
adjunctions: the functor to the zero bimodule category and the zero functor out of it are
adjoint to each other on both sides. -/
theorem AdjunctionChain.zero_hasAdjointChains : (AdjunctionChain.zero A B).HasAdjointChains :=
  fun _ => ⟨hasAdjointChain_toZero _, hasAdjointChain_ofZero _, hasAdjointChain_toZero _,
    hasAdjointChain_ofZero _⟩

/-- The units of the chain of zero 1-morphisms take every object of the identity bimodule
category to a zero object. -/
theorem AdjunctionChain.zero_unit_obj_isZero (n : ℤ) (a : A.carrier) :
    IsZero (((AdjunctionChain.zero A B).adjunction n).unit.toFunctor.obj a) :=
  zero_isZero _

end ZeroChain

end FinBimodCat

namespace FinTensorCat

section ZeroSelfDual

open CategoryTheory CategoryTheory.Limits

universe w

variable (k : Type w) [Field k]

/-- The zero finite tensor category is its own dual: both products are the zero category,
the evaluation and the coevaluation are the zero bimodule categories between it and `Vect`,
and in both zigzags every bimodule category is the zero bimodule category, which is
equivalent to the identity bimodule category of the zero category. -/
noncomputable def zeroDuality : Duality (zero k) (zero k) where
  prod := zero k
  prodPresentation := Product.zeroLeft k (zero k)
  prod' := zero k
  prodPresentation' := Product.zeroLeft k (zero k)
  ev := FinBimodCat.zero (zero k) (vect k)
  coev := FinBimodCat.zero (vect k) (zero k)
  zigzag :=
    ⟨zero k, Product.zeroLeft k (zero k), Product.zeroLeft k (zero k),
      Product.zeroLeft k (vect k), Product.zeroRight k (vect k),
      FinBimodCat.zero (zero k) (zero k), FinBimodCat.zero (zero k) (zero k),
      FinBimodCat.zero (zero k) (zero k),
      Product.isAssociative_of_isZero _ _ _ _ (isZero_zero k),
      Product.isRightUnit_of_isZero _ (isZero_zero k),
      Product.isLeftUnit_of_isZero _ (isZero_zero k),
      ⟨FinBimodCat.ExternalProduct.ofIsZero _ _ _ _ _ (FinBimodCat.zeroObject _)
        FinBimodCat.zero_isZero (Or.inr FinBimodCat.zero_isZero)⟩,
      ⟨FinBimodCat.ExternalProduct.ofIsZero _ _ _ _ _ (FinBimodCat.zeroObject _)
        FinBimodCat.zero_isZero (Or.inl FinBimodCat.zero_isZero)⟩,
      ⟨FinBimodCat.Composite.zeroLeft _⟩,
      ⟨FinBimodCat.equivalenceOfIsZero FinBimodCat.zero_isZero (isZero_zero k)⟩⟩
  zigzag' :=
    ⟨zero k, Product.zeroLeft k (zero k), Product.zeroLeft k (zero k),
      Product.zeroLeft k (vect k), Product.zeroRight k (vect k),
      FinBimodCat.zero (zero k) (zero k), FinBimodCat.zero (zero k) (zero k),
      FinBimodCat.zero (zero k) (zero k),
      Product.isAssociative_of_isZero _ _ _ _ (isZero_zero k),
      Product.isRightUnit_of_isZero _ (isZero_zero k),
      Product.isLeftUnit_of_isZero _ (isZero_zero k),
      ⟨FinBimodCat.ExternalProduct.ofIsZero _ _ _ _ _ (FinBimodCat.zeroObject _)
        FinBimodCat.zero_isZero (Or.inl FinBimodCat.zero_isZero)⟩,
      ⟨FinBimodCat.ExternalProduct.ofIsZero _ _ _ _ _ (FinBimodCat.zeroObject _)
        FinBimodCat.zero_isZero (Or.inr FinBimodCat.zero_isZero)⟩,
      ⟨FinBimodCat.Composite.zeroLeft _⟩,
      ⟨FinBimodCat.equivalenceOfIsZero FinBimodCat.zero_isZero (isZero_zero k)⟩⟩

/-- The evaluation of the self-duality of the zero finite tensor category has only zero
objects, as every evaluation of a duality of a zero category must. -/
theorem zeroDuality_ev_isZero (m : (zeroDuality k).ev.carrier) : IsZero m :=
  FinBimodCat.zero_isZero m

/-- The 2-dualizability structure of the zero finite tensor category: it is its own dual,
and the evaluation and the coevaluation of its self-duality, which are zero 1-morphisms, sit
in the constant chains of zero 1-morphisms. -/
noncomputable def zeroTwoDualizability : (zero k).TwoDualizability where
  dual := zero k
  duality := zeroDuality k
  ev_chain := ⟨FinBimodCat.AdjunctionChain.zero _ _⟩
  coev_chain := ⟨FinBimodCat.AdjunctionChain.zero _ _⟩

/-- The full dualizability structure of the zero finite tensor category: the units and the
counits of the chains of zero 1-morphisms are the functors to a zero bimodule category and
the zero functors out of it, which have all adjoints. -/
noncomputable def zeroFullDualizability : (zero k).FullDualizability where
  dual := zero k
  duality := zeroDuality k
  ev_chain := ⟨FinBimodCat.AdjunctionChain.zero _ _,
    (FullDualizability.forall_hasAdjointChains_iff _).2
      (FinBimodCat.AdjunctionChain.zero_hasAdjointChains _ _)⟩
  coev_chain := ⟨FinBimodCat.AdjunctionChain.zero _ _,
    (FullDualizability.forall_hasAdjointChains_iff _).2
      (FinBimodCat.AdjunctionChain.zero_hasAdjointChains _ _)⟩

/-- The zero finite tensor category is 2-dualizable. -/
theorem TwoDualizability.nonempty_zero : Nonempty (zero k).TwoDualizability :=
  ⟨zeroTwoDualizability k⟩

/-- The zero finite tensor category is fully dualizable. -/
theorem FullDualizability.nonempty_zero : Nonempty (zero k).FullDualizability :=
  ⟨zeroFullDualizability k⟩

/-- The dual in a full dualizability structure on the zero finite tensor category has only
zero objects. -/
theorem FullDualizability.isZero_dual_zero (t : (zero k).FullDualizability)
    (x : t.dual.carrier) : IsZero x :=
  t.toTwoDualizability.isZero_dual_zero k x

end ZeroSelfDual

section ExtensionDual

open CategoryTheory MonoidalCategory FinBimodCat

universe w

variable (k : Type w) [Field k] (K : Type w) [Field K] [Algebra k K] [Module.Finite k K]

/-- The endomorphism of the unit object of the vector spaces over `K` that multiplies by a
scalar of `K`. -/
noncomputable def extensionUnitEnd (a : K) :
    𝟙_ (extension k K).carrier ⟶ 𝟙_ (extension k K).carrier :=
  show 𝟙_ (FGModuleCat.{w} K) ⟶ 𝟙_ (FGModuleCat.{w} K) from a • 𝟙 _

/-- Multiplication by a scalar of `K` is a central endomorphism of the unit object of the
vector spaces over `K`. -/
theorem isCentralUnitEnd_extensionUnitEnd (a : K) :
    IsCentralUnitEnd (extensionUnitEnd k K a) :=
  isCentralUnitEnd_smul_id (C := FGModuleCat.{w} K) a

/-- Multiplication by `1` is the identity of the unit object. -/
theorem extensionUnitEnd_one : extensionUnitEnd k K 1 = 𝟙 _ :=
  one_smul K (𝟙 (𝟙_ (FGModuleCat.{w} K)))

/-- Multiplication by a product of scalars is the composite of the multiplications. -/
theorem extensionUnitEnd_mul (a a' : K) :
    extensionUnitEnd k K (a * a') = extensionUnitEnd k K a ≫ extensionUnitEnd k K a' := by
  have h : (a * a') • 𝟙 (𝟙_ (FGModuleCat.{w} K)) =
      (a • 𝟙 (𝟙_ (FGModuleCat.{w} K))) ≫ (a' • 𝟙 (𝟙_ (FGModuleCat.{w} K))) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, mul_smul]
  exact h

/-- Multiplication by `a - c`, for `c` in `k`, is multiplication by `a` minus `c` times the
identity, for the `k`-linear structure of the vector spaces over `K`. -/
theorem extensionUnitEnd_sub_algebraMap (a : K) (c : k) :
    extensionUnitEnd k K (a - algebraMap k K c) = extensionUnitEnd k K a - c • 𝟙 _ := by
  have h : (a - algebraMap k K c) • 𝟙 (𝟙_ (FGModuleCat.{w} K)) =
      a • 𝟙 (𝟙_ (FGModuleCat.{w} K)) - c • 𝟙 (𝟙_ (FGModuleCat.{w} K)) := by
    rw [sub_smul]
    rfl
  exact h

/-- Let `Pc` be a product of the vector spaces over a finite extension `K` of `k` with
`Vect`, and `W` a product of `Vect` with `Pc`. If a composite over `W` of two 1-morphisms
`Vect → W → Vect` is equivalent to the identity 1-morphism of `Vect`, then `K = k`: the
scalars of `K` are central endomorphisms of the unit object of `W`, so they act on the
composite by natural endomorphisms of the identity functor, and on the object that
corresponds to the unit object of `Vect` they can only act by scalars of `k`. -/
theorem surjective_algebraMap_of_composite_equivalence_regular_vect
    {Pc W : FinTensorCat.{w, w, w + 1} k} (Pres : Product (extension k K) (vect k) Pc)
    (T : Product (vect k) Pc W) {I : FinBimodCat k (vect k) W} {J : FinBimodCat k W (vect k)}
    {Z : FinBimodCat k (vect k) (vect k)} (cZ : Composite I J Z)
    (eZ : Bicategory.Equivalence Z (regular (vect k))) :
    Function.Surjective (algebraMap k K) := by
  let e : Z.carrier ≌ (regular (vect k)).carrier :=
    CategoryTheory.Equivalence.mk eZ.hom.toFunctor eZ.inv.toFunctor
      { hom := eZ.unit.hom.1
        inv := eZ.unit.inv.1
        hom_inv_id := congrArg (fun t => t.1) eZ.unit.hom_inv_id
        inv_hom_id := congrArg (fun t => t.1) eZ.unit.inv_hom_id }
      { hom := eZ.counit.hom.1
        inv := eZ.counit.inv.1
        hom_inv_id := congrArg (fun t => t.1) eZ.counit.hom_inv_id
        inv_hom_id := congrArg (fun t => t.1) eZ.counit.inv_hom_id }
  have hadd : e.inverse.Additive := eZ.inv.isRightExactLinear.1
  have hlin : Functor.Linear k e.inverse := eZ.inv.isRightExactLinear.2.1
  let u : (regular (vect k)).carrier := 𝟙_ (vect k).carrier
  refine cZ.isRelativeDeligneProduct.surjective_algebraMap_of_unitEnd (K := K)
    (fun m => I.rightAction_bilinear.2 m)
    (fun a => unitEndMap T.functor (Prod.mkHom (𝟙 (𝟙_ (vect k).carrier))
      (unitEndMap Pres.functor
        (Prod.mkHom (extensionUnitEnd k K a) (𝟙 (𝟙_ (vect k).carrier))))))
    (fun a => T.isCentralUnitEnd isCentralUnitEnd_id
      (Pres.isCentralUnitEnd (isCentralUnitEnd_extensionUnitEnd k K a) isCentralUnitEnd_id))
    ?_ ?_ ?_ (z := e.inverse.obj u) ?_ ?_
  · have h1 : Prod.mkHom (𝟙 (𝟙_ (extension k K).carrier)) (𝟙 (𝟙_ (vect k).carrier)) =
        𝟙 (𝟙_ ((extension k K).carrier × (vect k).carrier)) := rfl
    have h2 : Prod.mkHom (𝟙 (𝟙_ (vect k).carrier)) (𝟙 (𝟙_ Pc.carrier)) =
        𝟙 (𝟙_ ((vect k).carrier × Pc.carrier)) := rfl
    rw [extensionUnitEnd_one, h1, unitEndMap_id, h2, unitEndMap_id]
  · intro a a'
    have h1 : Prod.mkHom (extensionUnitEnd k K a ≫ extensionUnitEnd k K a')
        (𝟙 (𝟙_ (vect k).carrier)) =
        Prod.mkHom (extensionUnitEnd k K a) (𝟙 (𝟙_ (vect k).carrier)) ≫
          Prod.mkHom (extensionUnitEnd k K a') (𝟙 (𝟙_ (vect k).carrier)) := by
      simp
    have h2 : ∀ x y : 𝟙_ Pc.carrier ⟶ 𝟙_ Pc.carrier,
        Prod.mkHom (𝟙 (𝟙_ (vect k).carrier)) (x ≫ y) =
          Prod.mkHom (𝟙 (𝟙_ (vect k).carrier)) x ≫ Prod.mkHom (𝟙 (𝟙_ (vect k).carrier)) y := by
      intro x y
      simp
    rw [extensionUnitEnd_mul, h1, unitEndMap_comp, h2, unitEndMap_comp]
  · intro a c
    rw [extensionUnitEnd_sub_algebraMap, Pres.unitEndMap_sub_smul_left,
      T.unitEndMap_sub_smul_right]
  · intro f
    obtain ⟨c, hc⟩ := (fgModuleCat_unit_end (k := k)).2
      (show End (𝟙_ (FGModuleCat.{w} k)) from e.inverse.preimage f)
    refine ⟨c, ?_⟩
    have hc' : e.inverse.preimage f = c • 𝟙 u := by
      rw [Algebra.algebraMap_eq_smul_one] at hc
      exact hc.symm
    rw [← e.inverse.map_preimage f, hc', Functor.map_smul, CategoryTheory.Functor.map_id]
  · intro h0
    have h1 : e.inverse.map (𝟙 u) = e.inverse.map 0 := by
      rw [CategoryTheory.Functor.map_id, h0, Functor.map_zero]
    exact not_isZero_tensorUnit_vect k
      ((Limits.IsZero.iff_id_eq_zero _).mpr (e.inverse.map_injective h1))

/-- Something that is not a dual, between finite tensor categories with nonzero objects: for
a finite field extension `K` of `k` other than `k`, the finite tensor category of vector
spaces over `K` is not a dual of `Vect`. The first zigzag would exhibit the identity
1-morphism of `Vect` as a composite over `Vect ⊠ (Vect_K ⊠ Vect)`, whose centre contains `K`,
and then `K` would act on `Vect` by natural endomorphisms of the identity functor. -/
theorem isEmpty_duality_vect_extension (h : 1 < Module.finrank k K) :
    IsEmpty (Duality (vect k) (extension k K)) := by
  refine ⟨fun d => ?_⟩
  obtain ⟨W, T, T', U, U', I, J, Z, -, -, -, -, -, ⟨cZ⟩, ⟨eZ⟩⟩ := d.zigzag
  have hs := surjective_algebraMap_of_composite_equivalence_regular_vect k K
    d.prodPresentation' T cZ eZ
  exact h.ne' (Module.finrank_of_bijective_algebraMap ⟨(algebraMap k K).injective, hs⟩)

/-- For a finite field extension `K` of `k` other than `k`, `Vect` is not a dual of the
finite tensor category of vector spaces over `K`: here it is the second zigzag that would
exhibit the identity 1-morphism of `Vect` as a composite over `Vect ⊠ (Vect_K ⊠ Vect)`. -/
theorem isEmpty_duality_extension_vect (h : 1 < Module.finrank k K) :
    IsEmpty (Duality (extension k K) (vect k)) := by
  refine ⟨fun d => ?_⟩
  obtain ⟨W, T, T', U, U', I, J, Z, -, -, -, -, -, ⟨cZ⟩, ⟨eZ⟩⟩ := d.zigzag'
  have hs := surjective_algebraMap_of_composite_equivalence_regular_vect k K
    d.prodPresentation T cZ eZ
  exact h.ne' (Module.finrank_of_bijective_algebraMap ⟨(algebraMap k K).injective, hs⟩)

/-- Over the real numbers, the finite tensor category of complex vector spaces is not a
dual of `Vect`. -/
theorem isEmpty_duality_vect_complex : IsEmpty (Duality (vect ℝ) (extension ℝ ℂ)) :=
  isEmpty_duality_vect_extension ℝ ℂ (by rw [Complex.finrank_real_complex]; norm_num)

/-- Over the real numbers, `Vect` is not a dual of the finite tensor category of complex
vector spaces. -/
theorem isEmpty_duality_complex_vect : IsEmpty (Duality (extension ℝ ℂ) (vect ℝ)) :=
  isEmpty_duality_extension_vect ℝ ℂ (by rw [Complex.finrank_real_complex]; norm_num)

/-- The dual in a 2-dualizability structure on `Vect` is not the finite tensor category of
vector spaces over a finite field extension `K` of `k` other than `k`. -/
theorem TwoDualizability.dual_vect_ne_extension (t : (vect k).TwoDualizability)
    (h : 1 < Module.finrank k K) : t.dual ≠ extension k K := fun hd =>
  (isEmpty_duality_vect_extension k K h).false (hd ▸ t.duality)

/-- The dual in a full dualizability structure on `Vect` is not the finite tensor category
of vector spaces over a finite field extension `K` of `k` other than `k`. -/
theorem FullDualizability.dual_vect_ne_extension (t : (vect k).FullDualizability)
    (h : 1 < Module.finrank k K) : t.dual ≠ extension k K := fun hd =>
  (isEmpty_duality_vect_extension k K h).false (hd ▸ t.duality)

/-- The dual in a 2-dualizability structure on the vector spaces over a finite field
extension `K` of `k` other than `k` is not `Vect`. -/
theorem TwoDualizability.dual_extension_ne_vect (t : (extension k K).TwoDualizability)
    (h : 1 < Module.finrank k K) : t.dual ≠ vect k := fun hd =>
  (isEmpty_duality_extension_vect k K h).false (hd ▸ t.duality)

end ExtensionDual

section Inseparable

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

universe w

variable (k : Type w) [Field k] (K : Type w) [Field K] [Algebra k K] [Module.Finite k K]

/-- If the vector spaces over a finite extension `K` of `k`, a finite tensor category over
`k`, are their own dual, then the ring `K ⊗[k] K` is reduced: a duality contains a product
of this finite tensor category with itself. -/
theorem Duality.isReduced_tensorProduct_of_extension
    (d : Duality (extension k K) (extension k K)) : IsReduced (K ⊗[k] K) :=
  Product.isReduced_tensorProduct_of_extension k K d.prodPresentation

/-- The unit object of the vector spaces over a finite extension `K` of `k` is not zero. -/
theorem not_isZero_tensorUnit_extension : ¬ IsZero (𝟙_ (extension k K).carrier) := by
  intro h
  have h0 : Module.finrank k
      (𝟙_ (extension k K).carrier ⟶ 𝟙_ (extension k K).carrier) = 0 := by
    have : Subsingleton (𝟙_ (extension k K).carrier ⟶ 𝟙_ (extension k K).carrier) :=
      ⟨fun f g => h.eq_of_src f g⟩
    exact Module.finrank_zero_of_subsingleton
  rw [finrank_end_unit_extension] at h0
  exact (Module.finrank_pos (R := k) (M := K)).ne' h0

end Inseparable

section CommutativeSelfDual

open CategoryTheory MonoidalCategory TensorProduct CommModules

universe w

variable (k : Type w) [Field k] (S : Type w) [CommRing S] [Algebra k S] [Module.Finite k S]
  [IsSemisimpleRing S] [IsSemisimpleRing (S ⊗[k] S)] [IsSemisimpleRing (S ⊗[k] (S ⊗[k] S))]

/-- The modules over a commutative algebra are their own dual. Let `S` be a commutative
finite-dimensional algebra over `k` such that `S`, `S ⊗ S` and `S ⊗ (S ⊗ S)` are semisimple,
and let `C` be the finite tensor category of `S`-modules, which the symmetry of the tensor
product identifies with its monoidal opposite. Then `C` is a dual of `C`:

* `C ⊠ C` is the category of modules over `S ⊗ S`, the product of two modules being their
  tensor product over `k`;
* the evaluation, from `C ⊠ C` to `Vect`, and the coevaluation, from `Vect` to `C ⊠ C`, are
  the category of `S`-modules, on which the modules over `S ⊗ S` act through the
  multiplication `S ⊗ S → S`.

This is the duality between a finite tensor category and its monoidal opposite of
Proposition 3.1.2 of Douglas, Schommer-Pries and Snyder, in the case of these categories
`C` only; the monoidal opposite of a general finite tensor category is not used. The two
zigzag equations are `CommModules.exists_zigzag_diagAlg` and
`CommModules.exists_zigzag_diagAlg'`. -/
noncomputable def commDuality : Duality (commAlg k S) (commAlg k S) where
  prod := commAlg k (S ⊗[k] S)
  prodPresentation := commProduct AlgEquiv.refl
  prod' := commAlg k (S ⊗[k] S)
  prodPresentation' := commProduct AlgEquiv.refl
  ev := commBimod k (S ⊗[k] S) k (DiagAlg k S)
  coev := commBimod k k (S ⊗[k] S) (DiagAlg k S)
  zigzag := exists_zigzag_diagAlg k S
  zigzag' := exists_zigzag_diagAlg' k S

/-- The modules over a commutative semisimple algebra whose tensor powers are semisimple are
their own dual. -/
theorem Duality.nonempty_commAlg : Nonempty (Duality (commAlg k S) (commAlg k S)) :=
  ⟨commDuality k S⟩

/-- The product `C ⊠ C` of the self-duality of the modules over `S` has the modules over
`S ⊗ S` as objects. -/
theorem commDuality_prod_carrier :
    (commDuality k S).prod.carrier = FGModuleCat.{w} (S ⊗[k] S) :=
  rfl

/-- The evaluation of the self-duality of the modules over `S` has the `S`-modules as
objects. -/
theorem commDuality_ev_carrier : (commDuality k S).ev.carrier = FGModuleCat.{w} S :=
  rfl

/-- The coevaluation of the self-duality of the modules over `S` has the `S`-modules as
objects. -/
theorem commDuality_coev_carrier : (commDuality k S).coev.carrier = FGModuleCat.{w} S :=
  rfl

/-- Value: the evaluation of the self-duality of the modules over `S` is the category `C` of
`S`-modules, on which `C ⊠ C` acts through the tensor product of `C`: the product `X ⊠ Y` of
two `S`-modules sends an `S`-module `M` to `(M ⊗ X) ⊗ Y`. Up to the symmetry of the tensor
product this is the action `(c ⊠ d) · m = c ⊗ m ⊗ d` of the source. -/
theorem commDuality_ev_actionObj (X Y M : FGModuleCat.{w} S) :
    Nonempty ((commDuality k S).ev.leftAction.actionObj
        ((commDuality k S).prodPresentation.functor.obj (X, Y)) M ≅
      ((M ⊗ X) ⊗ Y : FGModuleCat.{w} S)) :=
  ⟨diagActIso k M X Y⟩

/-- Value: the coevaluation of the self-duality of the modules over `S` is the category `C`
of `S`-modules, on which `C ⊠ C` acts from the right through the tensor product of `C`: the
product `X ⊠ Y` of two `S`-modules sends an `S`-module `M` to `(M ⊗ X) ⊗ Y`. -/
theorem commDuality_coev_actionObj (X Y M : FGModuleCat.{w} S) :
    Nonempty ((commDuality k S).coev.rightAction.actionObj M
        ((commDuality k S).prodPresentation'.functor.obj (X, Y)) ≅
      ((M ⊗ X) ⊗ Y : FGModuleCat.{w} S)) :=
  ⟨diagActIso k M X Y⟩

omit [IsSemisimpleRing (S ⊗[k] S)] [IsSemisimpleRing (S ⊗[k] (S ⊗[k] S))] in
/-- The endomorphisms of the unit object of the finite tensor category of modules over `S`
form a vector space of the dimension of `S`: unless `S` is `k`, this category is not
`Vect`. -/
theorem finrank_end_unit_commAlg :
    Module.finrank k (𝟙_ (commAlg k S).carrier ⟶ 𝟙_ (commAlg k S).carrier) =
      Module.finrank k S :=
  FiniteModules.finrank_end_ring k S

/-- Value: in the self-duality of the modules over `S`, the endomorphisms of the unit object
of the product `C ⊠ C` form a vector space of dimension `(dim S)²`. -/
theorem commDuality_finrank_end_unit_prod :
    Module.finrank k
        (𝟙_ (commDuality k S).prod.carrier ⟶ 𝟙_ (commDuality k S).prod.carrier) =
      Module.finrank k S * Module.finrank k S :=
  (finrank_end_unit_commAlg k (S ⊗[k] S)).trans (Module.finrank_tensorProduct (R := k) (S := k))

end CommutativeSelfDual

section SeparableExtension

open CategoryTheory MonoidalCategory TensorProduct CommModules

universe w

variable (k : Type w) [Field k] (K : Type w) [Field K] [Algebra k K] [Module.Finite k K]

/-- The vector spaces over a finite separable extension `K` of `k`, a finite tensor category
over `k`, are their own dual: the duality `commDuality` for `S = K`. Here `C ⊠ C` is the
category of modules over `K ⊗[k] K`, a product of fields, and the evaluation and the
coevaluation are the vector spaces over `K`. -/
noncomputable def extensionDuality [Algebra.IsSeparable k K] :
    Duality (extension k K) (extension k K) :=
  haveI : Algebra.FormallyUnramified k K := Algebra.FormallyUnramified.of_isSeparable k K
  haveI : IsSemisimpleRing (K ⊗[k] K) := isSemisimpleRing_tensorProduct k K K
  haveI : IsSemisimpleRing (K ⊗[k] (K ⊗[k] K)) := isSemisimpleRing_tensorProduct₃ k K K K
  commDuality k K

/-- The vector spaces over a finite extension `K` of `k`, a finite tensor category over `k`,
are their own dual exactly when the extension is separable. If it is, a duality is
`extensionDuality`; if it is not, the ring `K ⊗[k] K` has nilpotent elements and the
category has no product with itself. -/
theorem nonempty_duality_extension_self_iff :
    Nonempty (Duality (extension k K) (extension k K)) ↔ Algebra.IsSeparable k K :=
  ⟨fun ⟨d⟩ => Algebra.isSeparable_of_isReduced_tensorProduct k K
      (d.isReduced_tensorProduct_of_extension k K),
    fun _ => ⟨extensionDuality k K⟩⟩

/-- Value: in the self-duality of the vector spaces over a finite separable extension `K` of
`k`, the evaluation is the category of vector spaces over `K`, and the product `X ⊠ Y` of two
of them, an object of `C ⊠ C`, sends a vector space `M` over `K` to `(M ⊗ X) ⊗ Y`, the tensor
products being over `K`. -/
theorem extensionDuality_ev_actionObj [Algebra.IsSeparable k K] (X Y M : FGModuleCat.{w} K) :
    Nonempty ((extensionDuality k K).ev.leftAction.actionObj
        ((extensionDuality k K).prodPresentation.functor.obj (X, Y)) M ≅
      ((M ⊗ X) ⊗ Y : FGModuleCat.{w} K)) :=
  ⟨diagActIso k M X Y⟩

/-- The complex vector spaces, a finite tensor category over the real numbers, are their own
dual, although they are not a dual of the real vector spaces
(`isEmpty_duality_vect_complex`). -/
theorem nonempty_duality_complex : Nonempty (Duality (extension ℝ ℂ) (extension ℝ ℂ)) :=
  ⟨extensionDuality ℝ ℂ⟩

/-- Value: in the self-duality of the complex vector spaces over the real numbers, the
product `C ⊠ C` is the category of modules over `ℂ ⊗[ℝ] ℂ`, and the endomorphisms of its unit
object form a real vector space of dimension four. -/
theorem extensionDuality_complex_finrank_end_unit_prod :
    Module.finrank ℝ (𝟙_ (extensionDuality ℝ ℂ).prod.carrier ⟶
      𝟙_ (extensionDuality ℝ ℂ).prod.carrier) = 4 := by
  have : Algebra.FormallyUnramified ℝ ℂ := Algebra.FormallyUnramified.of_isSeparable ℝ ℂ
  have : IsSemisimpleRing (ℂ ⊗[ℝ] ℂ) := isSemisimpleRing_tensorProduct ℝ ℂ ℂ
  have : IsSemisimpleRing (ℂ ⊗[ℝ] (ℂ ⊗[ℝ] ℂ)) := isSemisimpleRing_tensorProduct₃ ℝ ℂ ℂ ℂ
  refine (commDuality_finrank_end_unit_prod ℝ ℂ).trans ?_
  rw [Complex.finrank_real_complex]

end SeparableExtension

section SplitAlgebra

open CategoryTheory MonoidalCategory TensorProduct CommModules

universe w

variable (k : Type w) [Field k]

/-- The modules over the algebra `k × k`, a finite tensor category that is a direct sum of
two copies of the category of finite-dimensional vector spaces, are their own dual: the
duality `commDuality` for `S = k × k`. -/
noncomputable def splitDuality : Duality (commAlg k (k × k)) (commAlg k (k × k)) :=
  haveI : Algebra.FormallyUnramified k (k × k) := formallyUnramified_prod_self k k
  haveI : IsSemisimpleRing ((k × k) ⊗[k] (k × k)) := isSemisimpleRing_tensorProduct k _ _
  haveI : IsSemisimpleRing ((k × k) ⊗[k] ((k × k) ⊗[k] (k × k))) :=
    isSemisimpleRing_tensorProduct₃ k _ _ _
  commDuality k (k × k)

/-- The unit object of the finite tensor category of modules over `k × k` has endomorphisms
of dimension two: it is not simple, and this category is not `Vect`. -/
theorem finrank_end_unit_commAlg_prod :
    Module.finrank k (𝟙_ (commAlg k (k × k)).carrier ⟶ 𝟙_ (commAlg k (k × k)).carrier) = 2 := by
  rw [finrank_end_unit_commAlg, Module.finrank_prod, Module.finrank_self]

/-- Value: in the self-duality of the modules over `k × k`, the endomorphisms of the unit
object of the product `C ⊠ C`, the category of modules over `(k × k) ⊗ (k × k)`, form a
vector space of dimension four. -/
theorem splitDuality_finrank_end_unit_prod :
    Module.finrank k (𝟙_ (splitDuality k).prod.carrier ⟶ 𝟙_ (splitDuality k).prod.carrier) =
      4 := by
  have : Algebra.FormallyUnramified k (k × k) := formallyUnramified_prod_self k k
  have : IsSemisimpleRing ((k × k) ⊗[k] (k × k)) := isSemisimpleRing_tensorProduct k _ _
  have : IsSemisimpleRing ((k × k) ⊗[k] ((k × k) ⊗[k] (k × k))) :=
    isSemisimpleRing_tensorProduct₃ k _ _ _
  refine (commDuality_finrank_end_unit_prod k (k × k)).trans ?_
  rw [Module.finrank_prod, Module.finrank_self]

end SplitAlgebra

section CommutativeDualizable

open CategoryTheory MonoidalCategory TensorProduct CommModules FinBimodCat

universe w

variable (k : Type w) [Field k] (S : Type w) [CommRing S] [Algebra k S] [Module.Finite k S]
  [IsSemisimpleRing S] [IsSemisimpleRing (S ⊗[k] S)] [IsSemisimpleRing (S ⊗[k] (S ⊗[k] S))]

/-- The chain of adjunctions through the evaluation of the self-duality of the modules over
`S`. The evaluation and the coevaluation are both the category of `S`-modules, with the
modules over `S ⊗ S` acting from one side, and each is left and right adjoint to the other:
the chain alternates between them. In the adjunction of the evaluation with the
coevaluation the unit is the functor `X ↦ S ⊗[S ⊗ S] X` from the modules over `S ⊗ S`, and
the counit forgets the action of `S ⊗[S ⊗ S] S`, which is `S`. -/
noncomputable def commEvChain : AdjunctionChain (commDuality k S).ev :=
  commAdjunctionChain k (S ⊗[k] S) k (DiagAlg k S)

/-- The chain of adjunctions through the coevaluation of the self-duality of the modules
over `S`: it alternates between the coevaluation and the evaluation. In the adjunction of
the coevaluation with the evaluation the unit is the functor `X ↦ S ⊗[k] X` from the vector
spaces, and the counit is the functor `Q ↦ S ⊗[S ⊗ S] Q` of coinvariants on the modules over
`S ⊗ S`. -/
noncomputable def commCoevChain : AdjunctionChain (commDuality k S).coev :=
  commAdjunctionChain k k (S ⊗[k] S) (DiagAlg k S)

/-- Value: every second 1-morphism of the chain through the evaluation of the self-duality
of the modules over `S` is the evaluation. -/
theorem commEvChain_forward (n : ℤ) : (commEvChain k S).forward n = (commDuality k S).ev :=
  rfl

/-- Value: the adjoints of the evaluation of the self-duality of the modules over `S`, on
both sides, are the coevaluation. -/
theorem commEvChain_backward (n : ℤ) :
    (commEvChain k S).backward n = (commDuality k S).coev :=
  rfl

/-- Value: every second 1-morphism of the chain through the coevaluation of the
self-duality of the modules over `S` is the coevaluation. -/
theorem commCoevChain_forward (n : ℤ) :
    (commCoevChain k S).forward n = (commDuality k S).coev :=
  rfl

/-- Value: the adjoints of the coevaluation of the self-duality of the modules over `S`, on
both sides, are the evaluation. -/
theorem commCoevChain_backward (n : ℤ) :
    (commCoevChain k S).backward n = (commDuality k S).ev :=
  rfl

/-- In the self-duality of the modules over `S` the evaluation is left adjoint and right
adjoint to the coevaluation. -/
theorem commDuality_nonempty_adjunction :
    Nonempty (Adjunction (commDuality k S).ev (commDuality k S).coev) ∧
      Nonempty (Adjunction (commDuality k S).coev (commDuality k S).ev) :=
  ⟨⟨(commEvChain k S).adjunction 0⟩, ⟨(commCoevChain k S).adjunction 0⟩⟩

/-- Value, the invariant of the circle: in the self-duality of the modules over `S`, the
composite of the coevaluation and the evaluation, a 1-morphism from `Vect` to `Vect`, is the
category of `S`-modules. This is the trace `C ⊠_{C ⊠ C} C` of the finite tensor category `C`
of `S`-modules: the category of modules over `S ⊗[S ⊗ S] S`, which is `S`. -/
theorem commDuality_exists_composite_coev_ev :
    ∃ Z : FinBimodCat k (vect k) (vect k),
      Nonempty (Composite (commDuality k S).coev (commDuality k S).ev Z) ∧
        Nonempty (Bicategory.Equivalence Z (commBimod k k k S)) :=
  ⟨relBimod k k (S ⊗[k] S) k (DiagAlg k S) (DiagAlg k S),
    ⟨composite k k (S ⊗[k] S) k (DiagAlg k S) (DiagAlg k S)⟩, ⟨diagTraceEquivalence k S⟩⟩

/-- Value: in each adjunction of the evaluation with the coevaluation, the composite of the
coevaluation and the evaluation, the source of the counit, is the bimodule category of
`S`-modules from `Vect` to `Vect`. -/
theorem commEvChain_nonempty_equivalence_FG (n : ℤ) :
    Nonempty (Bicategory.Equivalence ((commEvChain k S).adjunction n).FG (commBimod k k k S)) :=
  ⟨diagTraceEquivalence k S⟩

/-- Value: in each adjunction of the evaluation with the coevaluation, the composite of the
evaluation and the coevaluation, the target of the unit, has the modules over `S ⊗ S` as
objects. -/
theorem commEvChain_GF_carrier (n : ℤ) :
    ((commEvChain k S).adjunction n).GF.carrier = FGModuleCat.{w} (S ⊗[k] S) :=
  rfl

/-- Value: the unit of each adjunction of the evaluation with the coevaluation sends the
unit object of `C ⊠ C`, the module `S ⊗ S`, to an object whose endomorphisms form a space of
the dimension of `S`, the module `S` on which `S ⊗ S` acts through the multiplication. The
endomorphisms of the unit object itself have the square of that dimension
(`commDuality_finrank_end_unit_prod`): the unit is not an identity functor. -/
theorem commEvChain_finrank_end_unit (n : ℤ) :
    Module.finrank k
        (((commEvChain k S).adjunction n).unit.toFunctor.obj
            (𝟙_ (FGModuleCat.{w} (S ⊗[k] S))) ⟶
          ((commEvChain k S).adjunction n).unit.toFunctor.obj
            (𝟙_ (FGModuleCat.{w} (S ⊗[k] S)))) =
      Module.finrank k S :=
  finrank_end_commAdjunction_unit k (S ⊗[k] S) k (DiagAlg k S)

/-- Value: the unit of each adjunction of the coevaluation with the evaluation sends the
unit object `k` of `Vect` to an object whose endomorphisms form a space of the dimension of
`S`, the module `S`. -/
theorem commCoevChain_finrank_end_unit (n : ℤ) :
    Module.finrank k
        (((commCoevChain k S).adjunction n).unit.toFunctor.obj (𝟙_ (FGModuleCat.{w} k)) ⟶
          ((commCoevChain k S).adjunction n).unit.toFunctor.obj (𝟙_ (FGModuleCat.{w} k))) =
      Module.finrank k S :=
  finrank_end_commAdjunction_unit k k (S ⊗[k] S) (DiagAlg k S)

/-- Value: the counit of each adjunction of the coevaluation with the evaluation sends the
module `S ⊗ S` to an object whose endomorphisms form a space of the dimension of `S`, its
coinvariants `S`. -/
theorem commCoevChain_finrank_end_counit (n : ℤ) :
    Module.finrank k
        (((commCoevChain k S).adjunction n).counit.toFunctor.obj
            (𝟙_ (FGModuleCat.{w} (S ⊗[k] S))) ⟶
          ((commCoevChain k S).adjunction n).counit.toFunctor.obj
            (𝟙_ (FGModuleCat.{w} (S ⊗[k] S)))) =
      Module.finrank k S :=
  finrank_end_commAdjunction_counit_diagAlg k S

/-- The modules over a commutative algebra `S` with semisimple tensor powers are
2-dualizable: they are their own dual, and the evaluation and the coevaluation are adjoint
to each other on both sides. -/
noncomputable def commTwoDualizability : (commAlg k S).TwoDualizability where
  dual := commAlg k S
  duality := commDuality k S
  ev_chain := ⟨commEvChain k S⟩
  coev_chain := ⟨commCoevChain k S⟩

/-- Value: the dual in the 2-dualizability structure of the modules over `S` is the
category of modules over `S`. -/
theorem commTwoDualizability_dual : (commTwoDualizability k S).dual = commAlg k S :=
  rfl

/-- Value: the duality in the 2-dualizability structure of the modules over `S`. -/
theorem commTwoDualizability_duality : (commTwoDualizability k S).duality = commDuality k S :=
  rfl

/-- The modules over a commutative algebra whose tensor powers are semisimple are
2-dualizable. -/
theorem TwoDualizability.nonempty_commAlg : Nonempty (commAlg k S).TwoDualizability :=
  ⟨commTwoDualizability k S⟩

/-- The units and the counits of the chain of adjunctions through the evaluation of the
self-duality of the modules over `S` are part of infinite chains of adjunctions: all the
categories of modules involved are semisimple. -/
theorem commEvChain_hasAdjointChains : (commEvChain k S).HasAdjointChains :=
  haveI : Algebra.FormallyUnramified k (DiagAlg k S) :=
    Algebra.formallyUnramified_of_isSemisimpleRing_tensorProduct k S
  hasAdjointChains_commAdjunctionChain k (S ⊗[k] S) k (DiagAlg k S)

/-- The units and the counits of the chain of adjunctions through the coevaluation of the
self-duality of the modules over `S` are part of infinite chains of adjunctions. -/
theorem commCoevChain_hasAdjointChains : (commCoevChain k S).HasAdjointChains :=
  haveI : Algebra.FormallyUnramified k (DiagAlg k S) :=
    Algebra.formallyUnramified_of_isSemisimpleRing_tensorProduct k S
  hasAdjointChains_commAdjunctionChain k k (S ⊗[k] S) (DiagAlg k S)

/-- The modules over a commutative algebra `S` with semisimple tensor powers are fully
dualizable, with the same dual, duality and chains as in `commTwoDualizability`. -/
noncomputable def commFullDualizability : (commAlg k S).FullDualizability where
  dual := commAlg k S
  duality := commDuality k S
  ev_chain := ⟨commEvChain k S,
    (FullDualizability.forall_hasAdjointChains_iff _).2 (commEvChain_hasAdjointChains k S)⟩
  coev_chain := ⟨commCoevChain k S,
    (FullDualizability.forall_hasAdjointChains_iff _).2 (commCoevChain_hasAdjointChains k S)⟩

/-- The 2-dualizability structure underlying the full dualizability structure of the
modules over `S`. -/
theorem commFullDualizability_toTwoDualizability :
    (commFullDualizability k S).toTwoDualizability = commTwoDualizability k S :=
  rfl

/-- The modules over a commutative algebra whose tensor powers are semisimple are fully
dualizable. -/
theorem FullDualizability.nonempty_commAlg : Nonempty (commAlg k S).FullDualizability :=
  ⟨commFullDualizability k S⟩

end CommutativeDualizable

section SeparableExtensionDualizable

open CategoryTheory MonoidalCategory TensorProduct CommModules FinBimodCat

universe w

variable (k : Type w) [Field k] (K : Type w) [Field K] [Algebra k K] [Module.Finite k K]

/-- The vector spaces over a finite separable extension `K` of `k`, a finite tensor category
over `k`, are fully dualizable: the structure `commFullDualizability` for `S = K`, with the
duality `extensionDuality`. -/
noncomputable def extensionFullDualizability [Algebra.IsSeparable k K] :
    (extension k K).FullDualizability :=
  haveI : Algebra.FormallyUnramified k K := Algebra.FormallyUnramified.of_isSeparable k K
  haveI : IsSemisimpleRing (K ⊗[k] K) := isSemisimpleRing_tensorProduct k K K
  haveI : IsSemisimpleRing (K ⊗[k] (K ⊗[k] K)) := isSemisimpleRing_tensorProduct₃ k K K K
  commFullDualizability k K

/-- Value: the dual in the full dualizability structure of the vector spaces over a finite
separable extension `K` is the category of vector spaces over `K`. -/
theorem extensionFullDualizability_dual [Algebra.IsSeparable k K] :
    (extensionFullDualizability k K).dual = extension k K :=
  rfl

/-- Value: the duality in the full dualizability structure of the vector spaces over a
finite separable extension. -/
theorem extensionFullDualizability_duality [Algebra.IsSeparable k K] :
    (extensionFullDualizability k K).duality = extensionDuality k K :=
  rfl

/-- The vector spaces over a finite separable extension of `k` are fully dualizable. -/
theorem FullDualizability.nonempty_extension [Algebra.IsSeparable k K] :
    Nonempty (extension k K).FullDualizability :=
  ⟨extensionFullDualizability k K⟩

/-- The vector spaces over a finite separable extension of `k` are 2-dualizable. -/
theorem TwoDualizability.nonempty_extension [Algebra.IsSeparable k K] :
    Nonempty (extension k K).TwoDualizability :=
  ⟨(extensionFullDualizability k K).toTwoDualizability⟩

/-- The vector spaces over a finite extension `K` of `k` have a 2-dualizability structure
in which they are their own dual exactly when the extension is separable: over an
inseparable extension there is none. -/
theorem TwoDualizability.exists_dual_eq_extension_iff :
    (∃ t : (extension k K).TwoDualizability, t.dual = extension k K) ↔
      Algebra.IsSeparable k K :=
  ⟨fun ⟨t, h⟩ => (nonempty_duality_extension_self_iff k K).1
      ⟨cast (congrArg (Duality (extension k K)) h) t.duality⟩,
    fun _ => ⟨(extensionFullDualizability k K).toTwoDualizability, rfl⟩⟩

/-- The vector spaces over a finite extension `K` of `k` have a full dualizability
structure in which they are their own dual exactly when the extension is separable. -/
theorem FullDualizability.exists_dual_eq_extension_iff :
    (∃ t : (extension k K).FullDualizability, t.dual = extension k K) ↔
      Algebra.IsSeparable k K :=
  ⟨fun ⟨t, h⟩ => (nonempty_duality_extension_self_iff k K).1
      ⟨cast (congrArg (Duality (extension k K)) h) t.duality⟩,
    fun _ => ⟨extensionFullDualizability k K, rfl⟩⟩

/-- The complex vector spaces, a finite tensor category over the real numbers that is not
`Vect`, are 2-dualizable. -/
theorem TwoDualizability.nonempty_complex : Nonempty (extension ℝ ℂ).TwoDualizability :=
  TwoDualizability.nonempty_extension ℝ ℂ

/-- The complex vector spaces, a finite tensor category over the real numbers, are fully
dualizable. -/
theorem FullDualizability.nonempty_complex : Nonempty (extension ℝ ℂ).FullDualizability :=
  FullDualizability.nonempty_extension ℝ ℂ

end SeparableExtensionDualizable

section SplitDualizable

open CategoryTheory MonoidalCategory TensorProduct CommModules FinBimodCat

universe w

variable (k : Type w) [Field k]

/-- The chain of adjunctions through the evaluation of the self-duality of the modules over
`k × k`: the chain `commEvChain` for `S = k × k`. -/
noncomputable def splitEvChain : AdjunctionChain (splitDuality k).ev :=
  haveI : Algebra.FormallyUnramified k (k × k) := formallyUnramified_prod_self k k
  haveI : IsSemisimpleRing ((k × k) ⊗[k] (k × k)) := isSemisimpleRing_tensorProduct k _ _
  haveI : IsSemisimpleRing ((k × k) ⊗[k] ((k × k) ⊗[k] (k × k))) :=
    isSemisimpleRing_tensorProduct₃ k _ _ _
  commEvChain k (k × k)

/-- The chain of adjunctions through the coevaluation of the self-duality of the modules
over `k × k`: the chain `commCoevChain` for `S = k × k`. -/
noncomputable def splitCoevChain : AdjunctionChain (splitDuality k).coev :=
  haveI : Algebra.FormallyUnramified k (k × k) := formallyUnramified_prod_self k k
  haveI : IsSemisimpleRing ((k × k) ⊗[k] (k × k)) := isSemisimpleRing_tensorProduct k _ _
  haveI : IsSemisimpleRing ((k × k) ⊗[k] ((k × k) ⊗[k] (k × k))) :=
    isSemisimpleRing_tensorProduct₃ k _ _ _
  commCoevChain k (k × k)

/-- Value: for the modules over `k × k`, the unit of each adjunction of the evaluation with
the coevaluation sends the unit object of `C ⊠ C`, whose endomorphisms form a space of
dimension four, to an object whose endomorphisms form a space of dimension two. -/
theorem splitEvChain_finrank_end_unit (n : ℤ) :
    Module.finrank k
        (((splitEvChain k).adjunction n).unit.toFunctor.obj
            (𝟙_ (FGModuleCat.{w} ((k × k) ⊗[k] (k × k)))) ⟶
          ((splitEvChain k).adjunction n).unit.toFunctor.obj
            (𝟙_ (FGModuleCat.{w} ((k × k) ⊗[k] (k × k))))) = 2 := by
  have : Algebra.FormallyUnramified k (k × k) := formallyUnramified_prod_self k k
  have : IsSemisimpleRing ((k × k) ⊗[k] (k × k)) := isSemisimpleRing_tensorProduct k _ _
  have : IsSemisimpleRing ((k × k) ⊗[k] ((k × k) ⊗[k] (k × k))) :=
    isSemisimpleRing_tensorProduct₃ k _ _ _
  refine (commEvChain_finrank_end_unit k (k × k) n).trans ?_
  rw [Module.finrank_prod, Module.finrank_self]

/-- Value: for the modules over `k × k`, the unit of each adjunction of the coevaluation
with the evaluation sends the unit object `k` of `Vect`, whose endomorphisms are the
scalars, to an object whose endomorphisms form a space of dimension two. -/
theorem splitCoevChain_finrank_end_unit (n : ℤ) :
    Module.finrank k
        (((splitCoevChain k).adjunction n).unit.toFunctor.obj (𝟙_ (FGModuleCat.{w} k)) ⟶
          ((splitCoevChain k).adjunction n).unit.toFunctor.obj (𝟙_ (FGModuleCat.{w} k))) =
      2 := by
  have : Algebra.FormallyUnramified k (k × k) := formallyUnramified_prod_self k k
  have : IsSemisimpleRing ((k × k) ⊗[k] (k × k)) := isSemisimpleRing_tensorProduct k _ _
  have : IsSemisimpleRing ((k × k) ⊗[k] ((k × k) ⊗[k] (k × k))) :=
    isSemisimpleRing_tensorProduct₃ k _ _ _
  refine (commCoevChain_finrank_end_unit k (k × k) n).trans ?_
  rw [Module.finrank_prod, Module.finrank_self]

/-- Value: for the modules over `k × k`, the counit of each adjunction of the coevaluation
with the evaluation sends the module `(k × k) ⊗ (k × k)`, of dimension four, to an object
whose endomorphisms form a space of dimension two. -/
theorem splitCoevChain_finrank_end_counit (n : ℤ) :
    Module.finrank k
        (((splitCoevChain k).adjunction n).counit.toFunctor.obj
            (𝟙_ (FGModuleCat.{w} ((k × k) ⊗[k] (k × k)))) ⟶
          ((splitCoevChain k).adjunction n).counit.toFunctor.obj
            (𝟙_ (FGModuleCat.{w} ((k × k) ⊗[k] (k × k))))) = 2 := by
  have : Algebra.FormallyUnramified k (k × k) := formallyUnramified_prod_self k k
  have : IsSemisimpleRing ((k × k) ⊗[k] (k × k)) := isSemisimpleRing_tensorProduct k _ _
  have : IsSemisimpleRing ((k × k) ⊗[k] ((k × k) ⊗[k] (k × k))) :=
    isSemisimpleRing_tensorProduct₃ k _ _ _
  refine (commCoevChain_finrank_end_counit k (k × k) n).trans ?_
  rw [Module.finrank_prod, Module.finrank_self]

/-- The modules over `k × k`, a direct sum of two copies of `Vect`, are fully dualizable:
the structure `commFullDualizability` for `S = k × k`, with the duality `splitDuality`. -/
noncomputable def splitFullDualizability : (commAlg k (k × k)).FullDualizability :=
  haveI : Algebra.FormallyUnramified k (k × k) := formallyUnramified_prod_self k k
  haveI : IsSemisimpleRing ((k × k) ⊗[k] (k × k)) := isSemisimpleRing_tensorProduct k _ _
  haveI : IsSemisimpleRing ((k × k) ⊗[k] ((k × k) ⊗[k] (k × k))) :=
    isSemisimpleRing_tensorProduct₃ k _ _ _
  commFullDualizability k (k × k)

/-- Value: the duality in the full dualizability structure of the modules over `k × k`. -/
theorem splitFullDualizability_duality : (splitFullDualizability k).duality = splitDuality k :=
  rfl

/-- The modules over `k × k` are fully dualizable. -/
theorem FullDualizability.nonempty_split : Nonempty (commAlg k (k × k)).FullDualizability :=
  ⟨splitFullDualizability k⟩

/-- The modules over `k × k` are 2-dualizable. -/
theorem TwoDualizability.nonempty_split : Nonempty (commAlg k (k × k)).TwoDualizability :=
  ⟨(splitFullDualizability k).toTwoDualizability⟩

end SplitDualizable

section UnitsAndCounits

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct CommModules FinBimodCat

universe w

variable (k : Type w) [Field k]

section Algebra

variable (A : Type w) [CommRing A] [Algebra k A] [Module.Finite k A]

/-- Value of the condition of full dualizability on an adjunction of 1-morphisms. For a
commutative finite-dimensional algebra `A`, the modules over `A` form a 1-morphism from
`Vect` to `Vect` that is left adjoint to itself, with unit `V ↦ A ⊗ V`, into the modules over
`A ⊗ A`, and counit the coinvariants `Q ↦ Q / J Q` for the kernel `J` of the multiplication
of `A`. The unit and the counit are part of infinite chains of adjunctions exactly when `A` is
separable over `k`, that is formally unramified: if the counit is left exact then `J = J²`. -/
theorem FullDualizability.hasAdjointChains_commAdjunction_iff :
    FullDualizability.HasAdjointChains (commAdjunction k k k A) ↔
      Algebra.FormallyUnramified k A := by
  constructor
  · intro h
    have : PreservesFiniteLimits (counitFunctor k k k A) := h.2.preservesFiniteLimits
    exact formallyUnramified_of_preservesFiniteLimits_counitFunctor k k k A
  · intro h
    exact ⟨(hasAdjointChains_commAdjunctionChain k k k A 0).1,
      (hasAdjointChains_commAdjunctionChain k k k A 0).2.1⟩

end Algebra

attribute [local instance] FiniteModules.finite_dualNumber

/-- A non-semisimple 1-morphism that fails the condition: for the modules over the dual
numbers `k[ε]`, from `Vect` to `Vect`, the unit and the counit of the adjunction with itself
are not both part of infinite chains of adjunctions, as `k[ε]` is not reduced. -/
theorem FullDualizability.not_hasAdjointChains_commAdjunction_dualNumber :
    ¬ FullDualizability.HasAdjointChains (commAdjunction k k k (DualNumber k)) := by
  rw [FullDualizability.hasAdjointChains_commAdjunction_iff]
  intro h
  have hred : IsReduced (DualNumber k) :=
    Algebra.FormallyUnramified.isReduced_of_field k (DualNumber k)
  have h0 : (DualNumber.eps : DualNumber k) = 0 :=
    hred.eq_zero _ ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩
  have h1 := congrArg TrivSqZeroExt.snd h0
  rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at h1
  exact one_ne_zero h1

/-- Being part of an infinite chain of adjunctions of 1-morphisms does not give the condition
of full dualizability on the units and counits of the chain: the modules over the dual
numbers, from `Vect` to `Vect`, sit in the constant chain of the adjunction with themselves,
and no adjunction of this chain satisfies the condition. -/
theorem FullDualizability.exists_adjunctionChain_not_forall_hasAdjointChains :
    ∃ (F : FinBimodCat k (commAlg k k) (commAlg k k)) (c : AdjunctionChain F),
      ¬ ∀ n : ℤ, FullDualizability.HasAdjointChains (c.adjunction n) ∧
        FullDualizability.HasAdjointChains (c.adjunction' n) :=
  ⟨_, commAdjunctionChain k k k (DualNumber k), fun h =>
    FullDualizability.not_hasAdjointChains_commAdjunction_dualNumber k (h 0).1⟩

section Extension

variable (K : Type w) [Field K] [Algebra k K] [Module.Finite k K]

/-- Value of the condition on the 1-morphism of restriction of scalars. For a finite field
extension `K` of `k`, the vector spaces over `K` form a 1-morphism from `Vect` to the finite
tensor category of vector spaces over `K`, left adjoint to the same category in the other
direction. The unit of the adjunction is `V ↦ K ⊗ V`, between semisimple categories; the
counit is the coinvariants `Q ↦ Q / J Q` of the modules over `K ⊗ K`. The condition of full
dualizability holds for this adjunction exactly when the extension is separable. -/
theorem FullDualizability.hasAdjointChains_commAdjunction_extension_iff :
    FullDualizability.HasAdjointChains (commAdjunction k k K K) ↔ Algebra.IsSeparable k K := by
  constructor
  · intro h
    have : PreservesFiniteLimits (counitFunctor k K k K) := h.2.preservesFiniteLimits
    have : Algebra.FormallyUnramified k K :=
      formallyUnramified_of_preservesFiniteLimits_counitFunctor k K k K
    exact Algebra.FormallyUnramified.isSeparable k K
  · intro h
    have : Algebra.FormallyUnramified k K := Algebra.FormallyUnramified.of_isSeparable k K
    exact ⟨(hasAdjointChains_commAdjunctionChain k k K K 0).1,
      (hasAdjointChains_commAdjunctionChain k k K K 0).2.1⟩

/-- The two halves of the condition are independent: for an inseparable finite extension `K`
of `k`, the unit of the adjunction of the vector spaces over `K`, from `Vect` to the vector
spaces over `K`, with themselves is part of an infinite chain of adjunctions, both its source
and its target being semisimple, while the counit is not, and the condition of full
dualizability fails. -/
theorem FullDualizability.hasAdjointChain_unit_and_not_hasAdjointChains
    (h : ¬ Algebra.IsSeparable k K) :
    HasAdjointChain (commAdjunction k k K K).unit ∧
      ¬ HasAdjointChain (commAdjunction k k K K).counit ∧
        ¬ FullDualizability.HasAdjointChains (commAdjunction k k K K) := by
  have hu : HasAdjointChain (commAdjunction k k K K).unit := by
    have : IsSemisimple (regular (commAlg k k)).carrier := isSemisimple_commAlg k k
    have : IsSemisimpleRing (K ⊗[K] K) :=
      (Algebra.TensorProduct.lid K K).symm.toRingEquiv.isSemisimpleRing
    have : Module.Finite k (K ⊗[K] K) := finite_relTensorRing k K
    have : IsNoetherianRing (K ⊗[K] K) := IsNoetherianRing.of_finite k (K ⊗[K] K)
    have : IsSemisimple (commAdjunction k k K K).GF.carrier :=
      (FiniteModules.isSemisimple_iff_isSemisimpleRing (R := K ⊗[K] K)).2 inferInstance
    exact hasAdjointChain_of_isSemisimple _
  exact ⟨hu, fun hc => h ((FullDualizability.hasAdjointChains_commAdjunction_extension_iff k K).1
    ⟨hu, hc⟩), fun hh => h ((FullDualizability.hasAdjointChains_commAdjunction_extension_iff k K).1
    hh)⟩

/-- Value of the condition on the adjunction in the other direction. For a finite field
extension `K` of `k`, the vector spaces over `K` form a 1-morphism from the finite tensor
category of vector spaces over `K` to `Vect`, left adjoint to the same category in the other
direction. The counit of this adjunction is a functor between semisimple categories; the unit
sends a vector space over `K` to itself as a module over `K ⊗ K`, which acts through the
multiplication of `K`. The condition of full dualizability holds for this adjunction exactly
when the extension is separable: if the unit is part of an infinite chain of adjunctions, its
right adjoint is a left adjoint, so the unit preserves projective objects, and `K` is a
projective module over `K ⊗ K`. -/
theorem FullDualizability.hasAdjointChains_commAdjunction_restriction_iff :
    FullDualizability.HasAdjointChains (commAdjunction k K k K) ↔ Algebra.IsSeparable k K := by
  constructor
  · intro h
    obtain ⟨g, ⟨adj⟩, hg⟩ := h.1.exists_rightAdjoint_hasAdjointChain
    obtain ⟨g', ⟨adj'⟩⟩ := hg.exists_rightAdjoint
    let G : FGModuleCat.{w} (K ⊗[k] K) ⥤ FGModuleCat.{w} K := g.toFunctor
    have hG : unitFunctor k K k K ⊣ G := adjunctionToFunctor adj
    have : G.PreservesEpimorphisms :=
      Functor.preservesEpimorphisms_of_adjunction (adjunctionToFunctor adj')
    have : Algebra.FormallyUnramified k K :=
      formallyUnramified_of_adjunction_unitFunctor k K k K hG
    exact Algebra.FormallyUnramified.isSeparable k K
  · intro h
    have : Algebra.FormallyUnramified k K := Algebra.FormallyUnramified.of_isSeparable k K
    exact ⟨(hasAdjointChains_commAdjunctionChain k K k K 0).1,
      (hasAdjointChains_commAdjunctionChain k K k K 0).2.1⟩

/-- Conversely, for an inseparable finite extension `K` of `k`, the counit of the adjunction
of the vector spaces over `K`, from the vector spaces over `K` to `Vect`, with themselves is
part of an infinite chain of adjunctions, both its source and its target being semisimple,
while the unit is not, and the condition of full dualizability fails. -/
theorem FullDualizability.hasAdjointChain_counit_and_not_hasAdjointChains
    (h : ¬ Algebra.IsSeparable k K) :
    HasAdjointChain (commAdjunction k K k K).counit ∧
      ¬ HasAdjointChain (commAdjunction k K k K).unit ∧
        ¬ FullDualizability.HasAdjointChains (commAdjunction k K k K) := by
  have hc : HasAdjointChain (commAdjunction k K k K).counit := by
    have : IsSemisimple (regular (commAlg k k)).carrier := isSemisimple_commAlg k k
    have : IsSemisimpleRing (K ⊗[K] K) :=
      (Algebra.TensorProduct.lid K K).symm.toRingEquiv.isSemisimpleRing
    have : Module.Finite k (K ⊗[K] K) := finite_relTensorRing k K
    have : IsNoetherianRing (K ⊗[K] K) := IsNoetherianRing.of_finite k (K ⊗[K] K)
    have : IsSemisimple (commAdjunction k K k K).FG.carrier :=
      (FiniteModules.isSemisimple_iff_isSemisimpleRing (R := K ⊗[K] K)).2 inferInstance
    exact hasAdjointChain_of_isSemisimple _
  exact ⟨hc, fun hu => h
    ((FullDualizability.hasAdjointChains_commAdjunction_restriction_iff k K).1 ⟨hu, hc⟩),
    fun hh => h ((FullDualizability.hasAdjointChains_commAdjunction_restriction_iff k K).1 hh)⟩

end Extension

/-- Over a field that is not perfect there is an adjunction of 1-morphisms between finite
tensor categories whose counit is part of an infinite chain of adjunctions and which fails
the condition of full dualizability: the condition on the unit does not follow from the one
on the counit. -/
theorem FullDualizability.exists_hasAdjointChain_counit_not_hasAdjointChains
    (hk : ¬ PerfectField k) :
    ∃ (A B : FinTensorCat.{w, w, w + 1} k) (F : FinBimodCat k A B) (G : FinBimodCat k B A)
      (a : FinBimodCat.Adjunction F G),
      HasAdjointChain a.counit ∧ ¬ FullDualizability.HasAdjointChains a := by
  obtain ⟨K, _, _, _, hK⟩ := FiniteModules.exists_field_not_isSemisimpleRing_tensorProduct k hk
  have h := FullDualizability.hasAdjointChain_counit_and_not_hasAdjointChains k K fun hsep =>
    hK (isSemisimpleRing_tensorProduct_of_isSeparable k K)
  exact ⟨_, _, _, _, commAdjunction k K k K, h.1, h.2.2⟩

/-- Over a field that is not perfect there is an adjunction of 1-morphisms between finite
tensor categories whose unit is part of an infinite chain of adjunctions and which fails the
condition of full dualizability: the condition on the counit does not follow from the one on
the unit. -/
theorem FullDualizability.exists_hasAdjointChain_unit_not_hasAdjointChains
    (hk : ¬ PerfectField k) :
    ∃ (A B : FinTensorCat.{w, w, w + 1} k) (F : FinBimodCat k A B) (G : FinBimodCat k B A)
      (a : FinBimodCat.Adjunction F G),
      HasAdjointChain a.unit ∧ ¬ FullDualizability.HasAdjointChains a := by
  obtain ⟨K, _, _, _, hK⟩ := FiniteModules.exists_field_not_isSemisimpleRing_tensorProduct k hk
  have h := FullDualizability.hasAdjointChain_unit_and_not_hasAdjointChains k K fun hsep =>
    hK (isSemisimpleRing_tensorProduct_of_isSeparable k K)
  exact ⟨_, _, _, _, commAdjunction k k K K, h.1, h.2.2⟩

end UnitsAndCounits

section ArbitraryDual

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct CommModules

universe w

variable (k : Type w) [Field k] (K : Type w) [Field K] [Algebra k K] [Module.Finite k K]

/-- The unit object of a dual of the vector spaces over a finite extension `K` of `k` is not
zero: otherwise all objects of the dual, and then all vector spaces over `K`, would be
zero. -/
theorem Duality.not_isZero_tensorUnit_dual_of_extension {D : FinTensorCat.{w, w, w + 1} k}
    (d : Duality (extension k K) D) : ¬ IsZero (𝟙_ D.carrier) := fun h0 =>
  not_isZero_tensorUnit_extension k K
    (d.isZero_of_isZero_dual
      (fun x => (FinBimodCat.regular D).isZero_of_isZero_tensorUnit_left h0 x) _)

/-- A duality between finite tensor categories `C` and `D` contains a finite tensor category
presented as the triple product `C ⊠ (D ⊠ C)`; hence the tensor product over `k` of the
endomorphism rings of the unit objects of `C`, `D` and `C` is reduced. -/
theorem Duality.isReduced_tensorProduct_end_unit {C D : FinTensorCat.{w, w, w + 1} k}
    (d : Duality C D) :
    IsReduced (End (𝟙_ C.carrier) ⊗[k] (End (𝟙_ D.carrier) ⊗[k] End (𝟙_ C.carrier))) := by
  obtain ⟨W, T, -, -, -, -, -, -, -⟩ := d.zigzag
  exact T.isReduced_tensorProduct_end_unit₃ d.prodPresentation'

/-- If the vector spaces over a finite extension `K` of `k` have a dual `D`, whatever finite
tensor category `D` is, then the ring `K ⊗[k] K` is reduced: a duality contains a finite
tensor category presented as `Vect_K ⊠ (D ⊠ Vect_K)`, the endomorphism ring of whose unit
object is reduced and contains `K ⊗[k] K`. -/
theorem Duality.isReduced_tensorProduct_of_extension_left {D : FinTensorCat.{w, w, w + 1} k}
    (d : Duality (extension k K) D) : IsReduced (K ⊗[k] K) := by
  obtain ⟨W, T, -, -, -, -, -, -, -⟩ := d.zigzag
  exact isReduced_tensorProduct_of_product k K T d.prodPresentation'
    (d.not_isZero_tensorUnit_dual_of_extension k K)

/-- The vector spaces over a finite extension `K` of `k`, a finite tensor category over `k`,
have a dual exactly when the extension is separable: no finite tensor category whatever is
a dual of the vector spaces over an inseparable extension. -/
theorem exists_duality_extension_iff :
    (∃ D : FinTensorCat.{w, w, w + 1} k, Nonempty (Duality (extension k K) D)) ↔
      Algebra.IsSeparable k K :=
  ⟨fun ⟨_, ⟨d⟩⟩ => Algebra.isSeparable_of_isReduced_tensorProduct k K
      (d.isReduced_tensorProduct_of_extension_left k K),
    fun _ => ⟨extension k K, ⟨extensionDuality k K⟩⟩⟩

/-- The vector spaces over a finite extension `K` of `k` are 2-dualizable exactly when the
extension is separable. -/
theorem TwoDualizability.nonempty_extension_iff :
    Nonempty (extension k K).TwoDualizability ↔ Algebra.IsSeparable k K :=
  ⟨fun ⟨t⟩ => (exists_duality_extension_iff k K).1 ⟨t.dual, ⟨t.duality⟩⟩,
    fun _ => TwoDualizability.nonempty_extension k K⟩

/-- The vector spaces over a finite extension `K` of `k` are fully dualizable exactly when
the extension is separable. -/
theorem FullDualizability.nonempty_extension_iff :
    Nonempty (extension k K).FullDualizability ↔ Algebra.IsSeparable k K :=
  ⟨fun ⟨t⟩ => (exists_duality_extension_iff k K).1 ⟨t.dual, ⟨t.duality⟩⟩,
    fun _ => FullDualizability.nonempty_extension k K⟩

/-- Something with no dual at all: over a field that is not perfect there is a finite tensor
category with a nonzero unit object of which no finite tensor category is a dual; it is
neither 2-dualizable nor fully dualizable. For a finite extension `K` of `k` generated by a
`p`-th root of an element that is not a `p`-th power, the ring `K ⊗[k] K` has nilpotent
elements, so the vector spaces over `K` have no dual. -/
theorem exists_forall_isEmpty_duality (hk : ¬ PerfectField k) :
    ∃ C : FinTensorCat.{w, w, w + 1} k, ¬ IsZero (𝟙_ C.carrier) ∧
      (∀ D : FinTensorCat.{w, w, w + 1} k, IsEmpty (Duality C D)) ∧
        IsEmpty C.TwoDualizability ∧ IsEmpty C.FullDualizability := by
  obtain ⟨K, _, _, _, hK⟩ := FiniteModules.exists_field_not_isSemisimpleRing_tensorProduct k hk
  have hd : ∀ D : FinTensorCat.{w, w, w + 1} k, IsEmpty (Duality (extension k K) D) :=
    fun D => ⟨fun d => hK (by
      have := d.isReduced_tensorProduct_of_extension_left k K
      have : IsArtinianRing (K ⊗[k] K) := IsArtinianRing.of_finite k (K ⊗[k] K)
      exact IsArtinianRing.isSemisimpleRing_of_isReduced (K ⊗[k] K))⟩
  exact ⟨extension k K, not_isZero_tensorUnit_extension k K, hd,
    ⟨fun t => (hd t.dual).false t.duality⟩, ⟨fun t => (hd t.dual).false t.duality⟩⟩

/-- Value: over the field of rational functions in one variable over the field with two
elements there is a finite tensor category with a nonzero unit object that has no dual, is
not 2-dualizable and is not fully dualizable. -/
theorem exists_forall_isEmpty_duality_ratFunc :
    ∃ C : FinTensorCat.{0, 0, 1} (RatFunc (ZMod 2)), ¬ IsZero (𝟙_ C.carrier) ∧
      (∀ D : FinTensorCat.{0, 0, 1} (RatFunc (ZMod 2)), IsEmpty (Duality C D)) ∧
        IsEmpty C.TwoDualizability ∧ IsEmpty C.FullDualizability :=
  exists_forall_isEmpty_duality _ fun _ =>
    LinearTwist.frobenius_ratFunc_not_surjective
      (bijective_frobenius (RatFunc (ZMod 2)) 2).surjective

end ArbitraryDual

section MonoidalOppositeDual

open CategoryTheory MonoidalCategory MonoidalOpposite FinBimodCat

universe w

variable {k : Type w} [Field k] [PerfectField k] {C : FinTensorCat.{w, w, w + 1} k}
  [IsSemisimple C.carrier] {E E' : FinTensorCat.{w, w, w + 1} k}

/-- The duality between a semisimple finite tensor category `C` over a perfect field and its
monoidal opposite `Cᵐᵒᵖ`, for presentations of `E` as the product `C ⊠ Cᵐᵒᵖ` and of `E'` as
the product `Cᵐᵒᵖ ⊠ C`: the evaluation and the coevaluation are the category `C` itself,
with the two-sided actions `(c ⊠ d) ⊙ₗ m ≅ (c ⊗ m) ⊗ d` and `m ⊙ᵣ (d ⊠ c) ≅ (d ⊗ m) ⊗ c`. -/
noncomputable def Product.mopDuality (P : Product C C.mop E) (P' : Product C.mop C E') :
    Duality C C.mop where
  prod := E
  prodPresentation := P
  prod' := E'
  prodPresentation' := P'
  ev := P.evaluation
  coev := P'.coevaluation
  zigzag := by
    have hD : IsSemisimple C.mop.carrier := C.isSemisimple_mop
    have hE' : IsSemisimple E'.carrier := P'.isSemisimple
    obtain ⟨W, ⟨T⟩⟩ := exists_product_of_isSemisimple C E'
    obtain ⟨T', hT⟩ := Product.exists_isAssociative P P' T
    obtain ⟨U, hU⟩ := C.exists_product_isRightUnit
    obtain ⟨U', hU'⟩ := C.exists_product_isLeftUnit
    obtain ⟨I, ⟨eI⟩⟩ := exists_externalProduct (regular C) P'.coevaluation U T
    obtain ⟨J, ⟨eJ⟩⟩ := exists_externalProduct P.evaluation (regular C) T' U'
    exact ⟨W, T, T', U, U', I, J, regular C, hT, hU, hU', ⟨eI⟩, ⟨eJ⟩,
      nonempty_composite_zigzag hT hU hU' eI eJ, ⟨Bicategory.Equivalence.id _⟩⟩
  zigzag' := by
    have hD : IsSemisimple C.mop.carrier := C.isSemisimple_mop
    have hE : IsSemisimple E.carrier := P.isSemisimple
    obtain ⟨W, ⟨S⟩⟩ := exists_product_of_isSemisimple C.mop E
    obtain ⟨S', hS⟩ := Product.exists_isAssociative P' P S
    obtain ⟨V, hV⟩ := C.mop.exists_product_isRightUnit
    obtain ⟨V', hV'⟩ := C.mop.exists_product_isLeftUnit
    obtain ⟨I, ⟨eI⟩⟩ := exists_externalProduct P'.coevaluation (regular C.mop) V' S'
    obtain ⟨J, ⟨eJ⟩⟩ := exists_externalProduct (regular C.mop) P.evaluation S V
    exact ⟨W, S, S', V, V', I, J, regular C.mop, hS, hV, hV', ⟨eI⟩, ⟨eJ⟩,
      nonempty_composite_zigzagMirror hS hV hV' eI eJ, ⟨Bicategory.Equivalence.id _⟩⟩

/-- The evaluation of the duality with the monoidal opposite is the category `C` with the
two-sided action. -/
theorem Product.mopDuality_ev (P : Product C C.mop E) (P' : Product C.mop C E') :
    (P.mopDuality P').ev = P.evaluation :=
  rfl

/-- The coevaluation of the duality with the monoidal opposite is the category `C` with the
two-sided action. -/
theorem Product.mopDuality_coev (P : Product C C.mop E) (P' : Product C.mop C E') :
    (P.mopDuality P').coev = P'.coevaluation :=
  rfl

variable (C) in
/-- Every semisimple finite tensor category over a perfect field has a dual in the
3-category of finite tensor categories: its monoidal opposite. No braiding is used. -/
theorem Duality.nonempty_mop : Nonempty (Duality C C.mop) := by
  have hD : IsSemisimple C.mop.carrier := C.isSemisimple_mop
  obtain ⟨E, ⟨P⟩⟩ := exists_product_of_isSemisimple C C.mop
  obtain ⟨E', ⟨P'⟩⟩ := exists_product_of_isSemisimple C.mop C
  exact ⟨P.mopDuality P'⟩

end MonoidalOppositeDual

section GradedDual

open CategoryTheory MonoidalCategory MonoidalOpposite FinBimodCat groupCohomology

open scoped MonoidalLeftAction

variable (k : Type) [Field k] [PerfectField k] {G : Type} [Group G] [Finite G]
  (ω : mulCocycles₃ G kˣ)

/-- For a finite group `G`, commutative or not, the graded vector spaces `Vec_G^ω` over a
perfect field have a dual: their monoidal opposite. -/
theorem Duality.nonempty_vecG_mop : Nonempty (Duality (vecG k ω) (vecG k ω).mop) :=
  have : IsSemisimple (vecG k ω).carrier := (VecG.isFusion (k := k) (ω := ω)).toIsSemisimple
  Duality.nonempty_mop (vecG k ω)

/-- A finite tensor category with a dual that has no braiding: the vector spaces over the
rational numbers graded by the symmetric group on three letters. The dual is the monoidal
opposite, which no symmetry identifies with the category itself. -/
theorem Duality.nonempty_vecG_perm_mop_and_isEmpty_braidedCategory :
    Nonempty (Duality (vecG ℚ (1 : mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ))
        (vecG ℚ (1 : mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ)).mop) ∧
      IsEmpty (BraidedCategory (VecG ℚ (1 : mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ))) :=
  ⟨Duality.nonempty_vecG_mop ℚ 1,
    VecG.isEmpty_braidedCategory 1 (g := Equiv.swap (0 : Fin 3) 1)
      (h := Equiv.swap (0 : Fin 3) 2) (by decide)⟩

variable {k} {ω} {E : FinTensorCat.{0, 0, 1} k}

omit [PerfectField k] in
/-- The two sides of the evaluation: in the evaluation of the duality of `Vec_G^ω` with its
monoidal opposite, the object `δ_g ⊠ δ_h` of the product takes the line `δ_x` to the line
`δ_{g x h}`; the first factor acts on the left and the second on the right. -/
theorem Product.nonempty_evaluation_actionObj_single_iso
    (P : Product (vecG k ω) (vecG k ω).mop E) (g h x y : G) :
    Nonempty (MonoidalLeftAction.actionObj (D := P.evaluation.carrier)
        (P.functor.obj (VecG.single k ω g, MonoidalOpposite.mop (VecG.single k ω h)))
        (VecG.single k ω x) ≅ VecG.single k ω y) ↔ y = g * x * h := by
  have e : MonoidalLeftAction.actionObj (D := P.evaluation.carrier)
      (P.functor.obj (VecG.single k ω g, MonoidalOpposite.mop (VecG.single k ω h)))
      (VecG.single k ω x) ≅ VecG.single k ω (g * x * h) :=
    P.evaluationIso (VecG.single k ω g, MonoidalOpposite.mop (VecG.single k ω h))
        (VecG.single k ω x) ≪≫
      whiskerRightIso (VecG.singleTensorIso g x) (VecG.single k ω h) ≪≫
        VecG.singleTensorIso (g * x) h
  constructor
  · rintro ⟨i⟩
    exact (VecG.single_iso_iff.1 ⟨e.symm ≪≫ i⟩).symm
  · rintro rfl
    exact ⟨e⟩

end GradedDual

end FinTensorCat

namespace FinBimodCat

section UnitAdjoint

open CategoryTheory MonoidalCategory

universe w

variable {k : Type w} [Field k] {A E : FinTensorCat.{w, w, w + 1} k} {L : FinBimodCat k A E}
  {M : FinBimodCat k E A}

/-- Semisimplicity of the right adjoint: if the unit of an adjunction `L ⊣ M` of
1-morphisms, from `A` to `E` and back, is part of an infinite chain of adjunctions and the
unit object of `A` is projective, then the category `M` is semisimple. The unit is the
first half of the condition of full dualizability on the adjunction. -/
theorem Adjunction.isSemisimple_right_of_hasAdjointChain (adj : Adjunction L M)
    (hA : Projective (𝟙_ A.carrier)) (h : HasAdjointChain adj.unit) : IsSemisimple M.carrier :=
  IsFiniteAbelian.isSemisimple_of_forall_projective k _
    (adj.projective_right (adj.projective_unit_obj hA h))

/-- Semisimplicity of the left adjoint: if the unit of an adjunction `L ⊣ M` of 1-morphisms,
from `A` to `E` and back, is part of an infinite chain of adjunctions and the unit object of
`A` is projective, then the category `L` is semisimple. -/
theorem Adjunction.isSemisimple_left_of_hasAdjointChain (adj : Adjunction L M)
    (hA : Projective (𝟙_ A.carrier)) (h : HasAdjointChain adj.unit) : IsSemisimple L.carrier :=
  IsFiniteAbelian.isSemisimple_of_forall_projective k _
    (adj.projective_left (adj.projective_unit_obj hA h))

end UnitAdjoint

end FinBimodCat

namespace FinTensorCat

section SemisimpleEvaluation

open CategoryTheory MonoidalCategory FinBimodCat

universe w

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, w, w + 1} k}

/-- In a full dualizability structure the evaluation is a semisimple category. The
evaluation is right adjoint to its neighbour in the chain through it, and the unit of this
adjunction, a functor from `Vect` to the composite of the two, is part of an infinite chain
of adjunctions. -/
theorem FullDualizability.isSemisimple_ev (t : C.FullDualizability) :
    IsSemisimple t.duality.ev.carrier := by
  obtain ⟨e, he⟩ := t.ev_chain
  generalize t.duality.ev = F at e he
  obtain ⟨fwd, bwd, rfl, adj, adj'⟩ := e
  exact (adj' (-1)).isSemisimple_right_of_hasAdjointChain (projective_tensorUnit_vect k)
    (he (-1)).2.1

/-- In a full dualizability structure the coevaluation is a semisimple category. The
coevaluation is left adjoint to its neighbour in the chain through it, and the unit of this
adjunction, a functor from `Vect` to the composite of the two, is part of an infinite chain
of adjunctions. -/
theorem FullDualizability.isSemisimple_coev (t : C.FullDualizability) :
    IsSemisimple t.duality.coev.carrier := by
  obtain ⟨c, hc⟩ := t.coev_chain
  generalize t.duality.coev = F at c hc
  obtain ⟨fwd, bwd, rfl, adj, adj'⟩ := c
  exact (adj 0).isSemisimple_left_of_hasAdjointChain (projective_tensorUnit_vect k) (hc 0).1.1

/-- In a full dualizability structure the right adjoint of the evaluation in the chain
through it is a semisimple category. -/
theorem FullDualizability.exists_isSemisimple_backward_ev (t : C.FullDualizability) :
    ∃ e : AdjunctionChain t.duality.ev, IsSemisimple (e.backward 0).carrier ∧
      IsSemisimple (e.backward (-1)).carrier := by
  obtain ⟨e, he⟩ := t.ev_chain
  exact ⟨e, (e.adjunction' 0).isSemisimple_left_of_hasAdjointChain
    (projective_tensorUnit_vect k) (he 0).2.1,
    (e.adjunction' (-1)).isSemisimple_left_of_hasAdjointChain (projective_tensorUnit_vect k)
      (he (-1)).2.1⟩

/-- A finite tensor category with a full dualizability structure whose evaluation is
equivalent, as a category, to the category itself is semisimple. This is the case of the
duality of a finite tensor category with its monoidal opposite, whose evaluation is the
category itself with the two-sided action. -/
theorem FullDualizability.isSemisimple_of_equivalence_ev (t : C.FullDualizability)
    (e : t.duality.ev.carrier ≌ C.carrier) : IsSemisimple C.carrier :=
  have := t.isSemisimple_ev
  IsSemisimple.of_isEquivalence e.functor

/-- A finite tensor category that is not semisimple has no full dualizability structure
whose evaluation is equivalent to the category itself. -/
theorem FullDualizability.not_nonempty_equivalence_ev (hC : ¬ IsSemisimple C.carrier)
    (t : C.FullDualizability) : ¬ Nonempty (t.duality.ev.carrier ≌ C.carrier) :=
  fun ⟨e⟩ => hC (t.isSemisimple_of_equivalence_ev e)

/-- Over a field of characteristic two, the representations of the group of order two, a
finite tensor category that is not semisimple, have no full dualizability structure whose
evaluation is the category of these representations. -/
theorem FullDualizability.not_nonempty_equivalence_ev_repCyclicTwo (k : Type w) [Field k]
    [CharP k 2] (t : (repCyclicTwo k).FullDualizability) :
    ¬ Nonempty (t.duality.ev.carrier ≌ (repCyclicTwo k).carrier) :=
  FullDualizability.not_nonempty_equivalence_ev (not_isSemisimple_repCyclicTwo k) t

end SemisimpleEvaluation

section NotFullyDualizable

open CategoryTheory

universe w

/-- A finite tensor category over a perfect field that is not semisimple has no full
dualizability structure, whatever the dual, the evaluation and the coevaluation. -/
theorem FullDualizability.isEmpty_of_not_isSemisimple {k : Type w} [Field k] [PerfectField k]
    {C : FinTensorCat.{w, w, w + 1} k} (hC : ¬ IsSemisimple C.carrier) :
    IsEmpty C.FullDualizability := by
  refine ⟨fun t => hC ?_⟩
  obtain ⟨e, he⟩ := t.ev_chain
  obtain ⟨c, hc⟩ := t.coev_chain
  obtain ⟨L, adj, hadj⟩ := e.exists_leftAdjoint (he (-1)).2.1
  obtain ⟨R, adjc, hadjc⟩ := c.exists_rightAdjoint (hc 0).1.1
  exact isSemisimple_of_zigzag adj hadj adjc hadjc t.duality.zigzag

/-- Over a perfect field of characteristic two, the representations of the group of order
two, a finite tensor category that is not semisimple, are not fully dualizable. -/
theorem FullDualizability.isEmpty_repCyclicTwo (k : Type w) [Field k] [PerfectField k]
    [CharP k 2] : IsEmpty (repCyclicTwo k).FullDualizability :=
  FullDualizability.isEmpty_of_not_isSemisimple (not_isSemisimple_repCyclicTwo k)

/-- The representations of the group of order two over the field with two elements are not
fully dualizable. -/
theorem FullDualizability.isEmpty_repCyclicTwo_zmod :
    IsEmpty (repCyclicTwo (ZMod 2)).FullDualizability :=
  FullDualizability.isEmpty_repCyclicTwo (ZMod 2)

end NotFullyDualizable

section UnitNotAdjoint

open CategoryTheory MonoidalCategory FinBimodCat CommModules

universe w

variable (k : Type w) [Field k]

attribute [local instance] FiniteModules.finite_dualNumber

/-- The unit object of the modules over `k`, the field `k`, is projective. -/
theorem projective_tensorUnit_commAlg : Projective (𝟙_ (commAlg k k).carrier) :=
  FiniteModules.projective_of_module_projective (R := k) (𝟙_ (FGModuleCat.{w} k))

/-- Value: for a commutative finite-dimensional algebra `A`, the modules over `A` are a
1-morphism from `Vect` to `Vect` that is adjoint to itself; if the unit `V ↦ A ⊗ V` of this
adjunction is part of an infinite chain of adjunctions, then `A` is a semisimple ring. -/
theorem FullDualizability.isSemisimpleRing_of_hasAdjointChain_unit_commAdjunction
    (A : Type w) [CommRing A] [Algebra k A] [Module.Finite k A]
    (h : HasAdjointChain (commAdjunction k k k A).unit) : IsSemisimpleRing A :=
  have : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  FiniteModules.isSemisimple_iff_isSemisimpleRing.1
    ((commAdjunction k k k A).isSemisimple_right_of_hasAdjointChain
      (projective_tensorUnit_commAlg k) h)

/-- For the modules over the dual numbers `k[ε]`, which are not semisimple, the unit of the
adjunction with itself is not part of an infinite chain of adjunctions, although the
1-morphism is part of an infinite chain of adjunctions of 1-morphisms. So the chains of
adjunctions of 1-morphisms alone do not make the 1-morphisms semisimple; the chains through
the units do. -/
theorem FullDualizability.not_hasAdjointChain_unit_commAdjunction_dualNumber :
    ¬ HasAdjointChain (commAdjunction k k k (DualNumber k)).unit := fun h =>
  FiniteModules.not_isSemisimpleRing_dualNumber k
    (FullDualizability.isSemisimpleRing_of_hasAdjointChain_unit_commAdjunction k _ h)

/-- The hypothesis on the unit object is needed. Over a field of characteristic two, the
identity 1-morphism of the representations of the group of order two is adjoint to itself,
with the identity functor as unit, which is part of an infinite chain of adjunctions; but
its category is not semisimple: the unit object of these representations is not
projective. -/
theorem FullDualizability.hasAdjointChain_unit_refl_and_not_isSemisimple [CharP k 2] :
    HasAdjointChain (Adjunction.refl (repCyclicTwo k)).unit ∧
      ¬ IsSemisimple (regular (repCyclicTwo k)).carrier :=
  ⟨hasAdjointChain_id _, not_isSemisimple_repCyclicTwo k⟩

end UnitNotAdjoint

section TwoDualizableNotFullyDualizable

open CategoryTheory

universe w

/-- Every finite tensor category `C` over a perfect field, semisimple or not, has a dual in
the 3-category of finite tensor categories: its monoidal opposite, with the category `C`
acted on by `C ⊠ Cᵐᵒᵖ` as evaluation and the category `C` acted on by `Cᵐᵒᵖ ⊠ C` as
coevaluation. -/
theorem Duality.exists_mop_of_perfectField {k : Type w} [Field k] [PerfectField k]
    (C : FinTensorCat.{w, w, w + 1} k) :
    ∃ (d : Duality C C.mop) (P : Product C C.mop d.prod) (P' : Product C.mop C d.prod'),
      d.ev = P.evaluation ∧ d.coev = P'.coevaluation := by
  obtain ⟨E, ⟨P⟩⟩ := exists_product C C.mop
  obtain ⟨E', ⟨P'⟩⟩ := exists_product C.mop C
  obtain ⟨hz, hz'⟩ :=
    exists_zigzag_of_equivalence_coevaluation P P' (Bicategory.Equivalence.id P'.coevaluation)
  exact ⟨⟨E, P, E', P', P.evaluation, P'.coevaluation, hz, hz'⟩, P, P', rfl, rfl⟩

/-- Every finite tensor category `C` over a perfect field, semisimple or not, is
2-dualizable: the dual is the monoidal opposite of `C`, the evaluation is the category `C`
acted on by `C ⊠ Cᵐᵒᵖ`, the coevaluation is equivalent to the category `C` acted on by
`Cᵐᵒᵖ ⊠ C`, and both are part of infinite chains of adjunctions. -/
theorem TwoDualizability.exists_dual_eq_mop {k : Type w} [Field k] [PerfectField k]
    (C : FinTensorCat.{w, w, w + 1} k) :
    ∃ (t : C.TwoDualizability) (P : Product C C.mop t.duality.prod)
      (P' : Product C.mop C t.duality.prod'),
      t.dual = C.mop ∧ t.duality.ev = P.evaluation ∧
        Nonempty (Bicategory.Equivalence t.duality.coev P'.coevaluation) := by
  obtain ⟨E, E', P, P', coev, ⟨Ψ⟩, hev, hcoev⟩ := exists_adjunctionChain_evaluation_coevaluation C
  obtain ⟨hz, hz'⟩ := exists_zigzag_of_equivalence_coevaluation P P' Ψ
  exact ⟨⟨C.mop, ⟨E, P, E', P', P.evaluation, coev, hz, hz'⟩, hev, hcoev⟩, P, P', rfl, rfl,
    ⟨Ψ⟩⟩

/-- Every finite tensor category over a perfect field is 2-dualizable. -/
theorem TwoDualizability.nonempty_of_perfectField {k : Type w} [Field k] [PerfectField k]
    (C : FinTensorCat.{w, w, w + 1} k) : Nonempty C.TwoDualizability :=
  let ⟨t, _⟩ := TwoDualizability.exists_dual_eq_mop C
  ⟨t⟩

/-- A 2-dualizable object that is not fully dualizable: over a perfect field of
characteristic two, the representations of the group of order two, a finite tensor category
that is not semisimple, have a 2-dualizability structure and no full dualizability
structure. -/
theorem TwoDualizability.nonempty_and_isEmpty_fullDualizability_repCyclicTwo (k : Type w)
    [Field k] [PerfectField k] [CharP k 2] :
    Nonempty (repCyclicTwo k).TwoDualizability ∧ IsEmpty (repCyclicTwo k).FullDualizability :=
  ⟨TwoDualizability.nonempty_of_perfectField _, FullDualizability.isEmpty_repCyclicTwo k⟩

/-- The representations of the group of order two over the field with two elements are
2-dualizable and not fully dualizable. -/
theorem TwoDualizability.nonempty_and_isEmpty_fullDualizability_repCyclicTwo_zmod :
    Nonempty (repCyclicTwo (ZMod 2)).TwoDualizability ∧
      IsEmpty (repCyclicTwo (ZMod 2)).FullDualizability :=
  TwoDualizability.nonempty_and_isEmpty_fullDualizability_repCyclicTwo (ZMod 2)

/-- Full dualizability is strictly stronger than 2-dualizability: there is a finite tensor
category over a perfect field with a 2-dualizability structure and no full dualizability
structure. -/
theorem TwoDualizability.exists_nonempty_and_isEmpty_fullDualizability :
    ∃ C : FinTensorCat.{0, 0, 1} (ZMod 2),
      Nonempty C.TwoDualizability ∧ IsEmpty C.FullDualizability :=
  ⟨_, TwoDualizability.nonempty_and_isEmpty_fullDualizability_repCyclicTwo_zmod⟩

end TwoDualizableNotFullyDualizable

section AdjointValues

open CategoryTheory MonoidalCategory Opposite

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k] {C E E' : FinTensorCat.{w, w, w + 1} k}

/-- The dual bimodule category of the evaluation, a 1-morphism from `Vect` to `C ⊠ Cᵐᵒᵖ`: its
objects are those of `C`, with the morphisms reversed, and `C ⊠ Cᵐᵒᵖ` acts on it from the
right through left duals. If `y` is a left dual of an object `x` of `C ⊠ Cᵐᵒᵖ`, then `x`
sends the object `m` to `y ⊙ₗ m`. -/
theorem Product.nonempty_evaluation_dualOp_actionObj_iso (P : Product C C.mop E)
    (x y : E.carrier) [ExactPairing y x] (m : P.evaluation.dualOp.carrier) :
    Nonempty (m ⊙ᵣ x ≅ op (y ⊙ₗ m.unop)) := by
  let := E.rigidCategory
  let i : (ᘁx : E.carrier) ≅ y :=
    leftDualIso (inferInstance : ExactPairing (ᘁx : E.carrier) x)
      (inferInstance : ExactPairing y x)
  let j : (ᘁx : E.carrier) ⊙ₗ m.unop ≅ y ⊙ₗ m.unop :=
    ⟨i.hom ⊵ₗ m.unop, i.inv ⊵ₗ m.unop, by
      rw [← MonoidalLeftAction.comp_actionHomLeft, i.hom_inv_id,
        MonoidalLeftAction.id_actionHomLeft], by
      rw [← MonoidalLeftAction.comp_actionHomLeft, i.inv_hom_id,
        MonoidalLeftAction.id_actionHomLeft]⟩
  exact ⟨j.symm.op⟩

/-- The dual bimodule category, twisted the other way, of the category `C` acted on by
`Cᵐᵒᵖ ⊠ C`, a 1-morphism from `Cᵐᵒᵖ ⊠ C` to `Vect`: its objects are those of `C`, with the
morphisms reversed, and `Cᵐᵒᵖ ⊠ C` acts on it from the left through right duals. If `y` is
a right dual of an object `x` of `Cᵐᵒᵖ ⊠ C`, then `x` sends the object `m` to `m ⊙ᵣ y`. -/
theorem Product.nonempty_coevaluation_dualOp'_actionObj_iso (P' : Product C.mop C E')
    (x y : E'.carrier) [ExactPairing x y] (m : P'.coevaluation.dualOp'.carrier) :
    Nonempty (x ⊙ₗ m ≅ op (m.unop ⊙ᵣ y)) := by
  let := E'.rigidCategory
  let i : (xᘁ : E'.carrier) ≅ y :=
    rightDualIso (inferInstance : ExactPairing x (xᘁ : E'.carrier))
      (inferInstance : ExactPairing x y)
  let j : m.unop ⊙ᵣ (xᘁ : E'.carrier) ≅ m.unop ⊙ᵣ y :=
    ⟨m.unop ⊴ᵣ i.hom, m.unop ⊴ᵣ i.inv, by
      rw [← MonoidalRightAction.actionHomRight_comp, i.hom_inv_id,
        MonoidalRightAction.actionHomRight_id], by
      rw [← MonoidalRightAction.actionHomRight_comp, i.inv_hom_id,
        MonoidalRightAction.actionHomRight_id]⟩
  exact ⟨j.symm.op⟩

/-- The values of the adjoints of the evaluation. Every finite tensor category `C` over a
perfect field, semisimple or not, has a 2-dualizability structure with dual `Cᵐᵒᵖ`, and with
the category `C` acted on by `C ⊠ Cᵐᵒᵖ` as evaluation `ev`, in which the chain of adjunctions
through `ev` alternates between `ev` and its dual bimodule category: the opposite category,
on which an object `x` of `C ⊠ Cᵐᵒᵖ` acts from the right as a left dual of `x` acts on `ev`.
This dual is the right adjoint `evᴿ`, as in Table 2 of Douglas, Schommer-Pries and Snyder,
and here it is the left adjoint `evᴸ` as well: the two adjoints of the evaluation of a finite
tensor category are equivalent (Theorems 1.4.3 and 3.3.1 there). -/
theorem TwoDualizability.exists_backward_ev_eq_dualOp [PerfectField k]
    (C : FinTensorCat.{w, w, w + 1} k) :
    ∃ (t : C.TwoDualizability) (P : Product C C.mop t.duality.prod)
      (e : FinBimodCat.AdjunctionChain t.duality.ev),
      t.dual = C.mop ∧ t.duality.ev = P.evaluation ∧
        (∀ n : ℤ, e.forward n = P.evaluation ∧ e.backward n = P.evaluation.dualOp) ∧
          ∀ (x y : t.duality.prod.carrier) [ExactPairing y x]
            (m : P.evaluation.dualOp.carrier), Nonempty (m ⊙ᵣ x ≅ op (y ⊙ₗ m.unop)) := by
  obtain ⟨E, ⟨P⟩⟩ := exists_product C C.mop
  obtain ⟨E', ⟨P'⟩⟩ := exists_product C.mop C
  have hev := P.projective_evaluation_actionObj
  have hcoev := P'.coevaluation.projective_dualOp'_actionObj
    P'.projective_coevaluation_actionObj
  obtain ⟨D⟩ := P.evaluation.nonempty_dualPairing_dualOp hev
  obtain ⟨D'⟩ := P'.coevaluation.dualOp'.nonempty_dualPairing_dualOp hcoev
  obtain ⟨⟨a⟩, ⟨a'⟩⟩ := D.nonempty_adjunction_and_adjunction hev
    (P.evaluation.projective_dualOp_actionObj hev)
  obtain ⟨Ψ⟩ := P'.coevaluation.nonempty_equivalence_dualOp_dualOp'
  obtain ⟨hz, hz'⟩ := exists_zigzag_of_equivalence_coevaluation P P' Ψ
  let e : FinBimodCat.AdjunctionChain P.evaluation :=
    ⟨fun _ => P.evaluation, fun _ => P.evaluation.dualOp, rfl, fun _ => a', fun _ => a⟩
  exact ⟨⟨C.mop, ⟨E, P, E', P', P.evaluation, P'.coevaluation.dualOp'.dualOp, hz, hz'⟩, ⟨e⟩,
      (D'.nonempty_adjunctionChain hcoev
        (P'.coevaluation.dualOp'.projective_dualOp_actionObj hcoev)).2⟩, P, e, rfl, rfl,
    fun _ => ⟨rfl, rfl⟩, fun x y _ m => P.nonempty_evaluation_dualOp_actionObj_iso x y m⟩

/-- The values of the adjoints of the coevaluation. Every finite tensor category `C` over a
perfect field, semisimple or not, has a 2-dualizability structure with dual `Cᵐᵒᵖ`, and with
a coevaluation equivalent to the category `C` acted on by `Cᵐᵒᵖ ⊠ C`, in which the chain of
adjunctions through the coevaluation alternates between the coevaluation and the dual
bimodule category of the category `C` acted on by `Cᵐᵒᵖ ⊠ C`: the opposite category, on
which an object `x` of `Cᵐᵒᵖ ⊠ C` acts from the left as a right dual of `x` acts from the
right. This dual is the left adjoint `coevᴸ`, as in Table 2 of Douglas, Schommer-Pries and
Snyder, and here it is the right adjoint `coevᴿ` as well. -/
theorem TwoDualizability.exists_backward_coev_eq_dualOp' [PerfectField k]
    (C : FinTensorCat.{w, w, w + 1} k) :
    ∃ (t : C.TwoDualizability) (P' : Product C.mop C t.duality.prod')
      (c : FinBimodCat.AdjunctionChain t.duality.coev),
      t.dual = C.mop ∧ Nonempty (Bicategory.Equivalence t.duality.coev P'.coevaluation) ∧
        (∀ n : ℤ, c.forward n = t.duality.coev ∧ c.backward n = P'.coevaluation.dualOp') ∧
          ∀ (x y : t.duality.prod'.carrier) [ExactPairing x y]
            (m : P'.coevaluation.dualOp'.carrier), Nonempty (x ⊙ₗ m ≅ op (m.unop ⊙ᵣ y)) := by
  obtain ⟨E, ⟨P⟩⟩ := exists_product C C.mop
  obtain ⟨E', ⟨P'⟩⟩ := exists_product C.mop C
  have hev := P.projective_evaluation_actionObj
  have hcoev := P'.coevaluation.projective_dualOp'_actionObj
    P'.projective_coevaluation_actionObj
  obtain ⟨D⟩ := P.evaluation.nonempty_dualPairing_dualOp hev
  obtain ⟨D'⟩ := P'.coevaluation.dualOp'.nonempty_dualPairing_dualOp hcoev
  obtain ⟨⟨b⟩, ⟨b'⟩⟩ := D'.nonempty_adjunction_and_adjunction hcoev
    (P'.coevaluation.dualOp'.projective_dualOp_actionObj hcoev)
  obtain ⟨Ψ⟩ := P'.coevaluation.nonempty_equivalence_dualOp_dualOp'
  obtain ⟨hz, hz'⟩ := exists_zigzag_of_equivalence_coevaluation P P' Ψ
  let c : FinBimodCat.AdjunctionChain P'.coevaluation.dualOp'.dualOp :=
    ⟨fun _ => P'.coevaluation.dualOp'.dualOp, fun _ => P'.coevaluation.dualOp', rfl,
      fun _ => b, fun _ => b'⟩
  exact ⟨⟨C.mop, ⟨E, P, E', P', P.evaluation, P'.coevaluation.dualOp'.dualOp, hz, hz'⟩,
      (D.nonempty_adjunctionChain hev (P.evaluation.projective_dualOp_actionObj hev)).1,
      ⟨c⟩⟩, P', c, rfl, ⟨Ψ⟩, fun _ => ⟨rfl, rfl⟩,
    fun x y _ m => P'.nonempty_coevaluation_dualOp'_actionObj_iso x y m⟩

end AdjointValues

end FinTensorCat

namespace FinTensorCat

section SemisimpleNotFullyDualizable

open CategoryTheory MonoidalCategory groupCohomology

universe w

/-- In a finite tensor category with a full dualizability structure every derivation `d` of
the identity functor is inner: there is an endomorphism `r` of the unit object whose left
and right actions differ by `d`. The evaluation is a retract of `C ⊠ D`, because the unit of
the adjunction with its left adjoint has adjoints, and the first zigzag does the rest. -/
theorem FullDualizability.exists_unitEnd_eq_derivation {k : Type w} [Field k]
    {C : FinTensorCat.{w, w, w + 1} k} (t : C.FullDualizability)
    (d : ∀ c : C.carrier, c ⟶ c)
    (hnat : ∀ {c c' : C.carrier} (f : c ⟶ c'), f ≫ d c' = d c ≫ f)
    (hd : ∀ x y : C.carrier, d (x ⊗ y) = d x ▷ y + x ◁ d y) :
    ∃ r : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier,
      ∀ c : C.carrier, d c = unitLeftMul r c - unitRightMul r c := by
  obtain ⟨e, he⟩ := t.ev_chain
  obtain ⟨L, adj, hadj⟩ := e.exists_leftAdjoint (he (-1)).2.1
  obtain ⟨R, -⟩ := adj.exists_leftModuleRetract
    (adj.projective_unit_obj (projective_tensorUnit_vect k) hadj)
  obtain ⟨W, T, T', U, U', I, J, Z, hT, hU, hU', ⟨eI⟩, ⟨eJ⟩, ⟨cZ⟩, ⟨Φ⟩⟩ := t.duality.zigzag
  exact exists_unitEnd_eq_derivation_of_zigzag hT hU hU' eI eJ cZ Φ R d hnat hd

/-- The vector spaces graded by a finite group with an additive map to the field that is not
zero have no full dualizability structure: the derivation that multiplies degree `g` by
`χ g` is not inner, the endomorphisms of the unit object being scalars. -/
theorem FullDualizability.isEmpty_vecG_of_additive {k : Type} [Field k] {G : Type} [Group G]
    [Finite G] (χ : G → k) (hχ : ∀ g h, χ (g * h) = χ g + χ h) {g : G} (hg : χ g ≠ 0) :
    IsEmpty (vecG k (1 : mulCocycles₃ G kˣ)).FullDualizability := by
  refine ⟨fun t => hg ?_⟩
  obtain ⟨r, hr⟩ := FullDualizability.exists_unitEnd_eq_derivation t (VecG.degreeHom χ)
    (fun f => VecG.degreeHom_natural χ f) (VecG.degreeHom_tensor χ hχ)
  have h : ∀ (r : 𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)) ⟶ 𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)))
      (X : VecG k (1 : mulCocycles₃ G kˣ)), unitLeftMul r X - unitRightMul r X = 0 := by
    intro r X
    obtain ⟨a, ha⟩ :=
      (VecG.unit_end (k := k) (ω := (1 : mulCocycles₃ G kˣ))).2 (show End (𝟙_ _) from r)
    rw [Algebra.algebraMap_eq_smul_one] at ha
    subst ha
    exact sub_eq_zero.2 (isCentralUnitEnd_smul_id (R := k) a X)
  have h0 : VecG.degreeHom χ (VecG.single k 1 g) = 0 := (hr _).trans (h r _)
  have h1 := congrFun (congrFun (congrArg VecG.mat h0) PUnit.unit) PUnit.unit
  rwa [VecG.mat_degreeHom, if_pos rfl] at h1

/-- For a prime `p` the vector spaces over the field with `p` elements graded by the group of
order `p` are 2-dualizable and semisimple and are not fully dualizable: full dualizability is
stronger than the two conditions together. -/
theorem TwoDualizability.nonempty_and_isSemisimple_and_isEmpty_fullDualizability (p : ℕ)
    [Fact p.Prime] :
    Nonempty (vecG (ZMod p) (1 : mulCocycles₃ (Multiplicative (ZMod p))
        (ZMod p)ˣ)).TwoDualizability ∧
      IsSemisimple (vecG (ZMod p) (1 : mulCocycles₃ (Multiplicative (ZMod p))
        (ZMod p)ˣ)).carrier ∧
      IsEmpty (vecG (ZMod p) (1 : mulCocycles₃ (Multiplicative (ZMod p))
        (ZMod p)ˣ)).FullDualizability :=
  ⟨TwoDualizability.nonempty_of_perfectField _,
    (VecG.isFusion (k := ZMod p) (ω := 1)).toIsSemisimple,
    FullDualizability.isEmpty_vecG_of_additive Multiplicative.toAdd (fun _ _ => rfl)
      (g := Multiplicative.ofAdd 1) one_ne_zero⟩

/-- **Fully dualizable finite tensor categories are separable**, over a perfect field: not only is
the category semisimple, but so is its Drinfeld centre. -/
theorem FullDualizability.isSeparable {k : Type w} [Field k] [PerfectField k]
    {C : FinTensorCat.{w, w, w + 1} k} (t : C.FullDualizability) : IsSeparable k C.carrier := by
  obtain ⟨e, he⟩ := t.ev_chain
  obtain ⟨c, hc⟩ := t.coev_chain
  obtain ⟨L, adj, hadj⟩ := e.exists_leftAdjoint (he (-1)).2.1
  obtain ⟨R, adjc, hadjc⟩ := c.exists_rightAdjoint (hc 0).1.1
  exact isSeparable_of_zigzag_of_projective adj
    (adj.projective_unit_obj (projective_tensorUnit_vect k) hadj) adjc
    (adjc.projective_unit_obj (projective_tensorUnit_vect k) hadjc) t.duality.zigzag

/-- Separable tensor categories are fully dualizable. -/
theorem FullDualizability.nonempty_of_isSeparable {k : Type w} [Field k]
    {C : FinTensorCat.{w, w, w + 1} k} (hC : IsSeparable k C.carrier) :
    Nonempty C.FullDualizability := by
  have : PerfectField k := hC.1
  have hCs : IsSemisimple C.carrier := hC.2.1.toIsSemisimple
  have hD : IsSeparable k C.mop.carrier := C.isSeparable_mop hC
  have hDs : IsSemisimple C.mop.carrier := C.isSemisimple_mop
  have hV : IsSemisimple (vect k).carrier := fgModuleCat_isSemisimple
  obtain ⟨E, ⟨P⟩⟩ := exists_product_of_isSemisimple C C.mop
  obtain ⟨E', ⟨P'⟩⟩ := exists_product_of_isSemisimple C.mop C
  have hE : IsSemisimple E.carrier := P.isSemisimple
  have hE' : IsSemisimple E'.carrier := P'.isSemisimple
  have : IsSemisimple P.evaluation.carrier := hCs
  have : IsSemisimple P'.coevaluation.carrier := hCs
  obtain ⟨L, adj, hL⟩ := FinBimodCat.exists_adjunction_of_isSemisimple P.evaluation
    (fun _ _ _ ⟨c⟩ => FinBimodCat.Composite.isSemisimple_of_isSeparable P hC hD c)
    (fun _ GF _ _ ⟨c⟩ ⟨c'⟩ =>
      have : IsSemisimple GF.carrier :=
        FinBimodCat.Composite.isSemisimple_of_isSeparable P hC hD c
      FinBimodCat.Composite.isSemisimple_of_vect c')
    (fun _ GF _ _ ⟨c⟩ ⟨c'⟩ =>
      have : IsSemisimple GF.carrier :=
        FinBimodCat.Composite.isSemisimple_of_isSeparable P hC hD c
      FinBimodCat.Composite.isSemisimple_of_vect c')
  obtain ⟨L', adj', hL'⟩ := FinBimodCat.exists_adjunction_of_isSemisimple P'.coevaluation
    (fun _ _ _ ⟨c⟩ => FinBimodCat.Composite.isSemisimple_of_vect c)
    (fun _ GF _ _ ⟨c⟩ ⟨c'⟩ =>
      have : IsSemisimple GF.carrier := FinBimodCat.Composite.isSemisimple_of_vect c
      FinBimodCat.Composite.isSemisimple_of_isSeparable P' hD hC c')
    (fun _ GF _ _ ⟨c⟩ ⟨c'⟩ =>
      have : IsSemisimple GF.carrier := FinBimodCat.Composite.isSemisimple_of_vect c
      FinBimodCat.Composite.isSemisimple_of_isSeparable P' hD hC c')
  have : IsSemisimple adj.GF.carrier :=
    FinBimodCat.Composite.isSemisimple_of_vect adj.compGF
  have : IsSemisimple adj.FG.carrier :=
    FinBimodCat.Composite.isSemisimple_of_isSeparable P hC hD adj.compFG
  have : IsSemisimple adj'.GF.carrier :=
    FinBimodCat.Composite.isSemisimple_of_isSeparable P' hD hC adj'.compGF
  have : IsSemisimple adj'.FG.carrier :=
    FinBimodCat.Composite.isSemisimple_of_vect adj'.compFG
  obtain ⟨b, hb, hb'⟩ := adj.exists_swap
    (fun _ ⟨c⟩ => FinBimodCat.Composite.isSemisimple_of_isSeparable P hC hD c)
    (fun _ ⟨c⟩ => FinBimodCat.Composite.isSemisimple_of_isSeparable P hC hD c)
  obtain ⟨b', hb₁, hb₂⟩ := adj'.exists_swap
    (fun _ ⟨c⟩ => FinBimodCat.Composite.isSemisimple_of_vect c)
    (fun _ ⟨c⟩ => FinBimodCat.Composite.isSemisimple_of_vect c)
  have : IsSemisimple b.GF.carrier := hb ▸ ‹IsSemisimple adj.FG.carrier›
  have : IsSemisimple b.FG.carrier := hb' ▸ ‹IsSemisimple adj.GF.carrier›
  have : IsSemisimple b'.GF.carrier := hb₁ ▸ ‹IsSemisimple adj'.FG.carrier›
  have : IsSemisimple b'.FG.carrier := hb₂ ▸ ‹IsSemisimple adj'.GF.carrier›
  obtain ⟨hz, hz'⟩ :=
    exists_zigzag_of_equivalence_coevaluation P P' (Bicategory.Equivalence.id P'.coevaluation)
  exact ⟨⟨C.mop, ⟨E, P, E', P', P.evaluation, P'.coevaluation, hz, hz'⟩,
    ⟨⟨fun _ => P.evaluation, fun _ => L, rfl, fun _ => adj, fun _ => b⟩, fun _ =>
      ⟨⟨adj.hasAdjointChain_unit, adj.hasAdjointChain_counit⟩,
        b.hasAdjointChain_unit, b.hasAdjointChain_counit⟩⟩,
    ⟨⟨fun _ => P'.coevaluation, fun _ => L', rfl, fun _ => adj', fun _ => b'⟩, fun _ =>
      ⟨⟨adj'.hasAdjointChain_unit, adj'.hasAdjointChain_counit⟩,
        b'.hasAdjointChain_unit, b'.hasAdjointChain_counit⟩⟩⟩⟩

/-- **The fully dualizable finite tensor categories over a perfect field are the separable
ones.** -/
theorem FullDualizability.nonempty_iff_isSeparable {k : Type w} [Field k] [PerfectField k]
    {C : FinTensorCat.{w, w, w + 1} k} : Nonempty C.FullDualizability ↔ IsSeparable k C.carrier :=
  ⟨fun ⟨t⟩ => t.isSeparable, FullDualizability.nonempty_of_isSeparable⟩

/-- The vector spaces graded by a finite group, with any 3-cocycle, over a perfect field in
which the order of the group is not zero, are fully dualizable: they are separable. -/
theorem FullDualizability.nonempty_vecG_of_card_ne_zero {k : Type} [Field k] [PerfectField k]
    {G : Type} [Group G] [Fintype G] (ω : mulCocycles₃ G kˣ)
    (hG : (Fintype.card G : k) ≠ 0) : Nonempty (vecG k ω).FullDualizability :=
  FullDualizability.nonempty_of_isSeparable (isSeparable_vecG_of_card_ne_zero ω hG)

/-- For a prime `p` and a perfect field `k`, the vector spaces over `k` graded by the group of
order `p` are fully dualizable exactly when `p` is not zero in `k`. -/
theorem FullDualizability.nonempty_vecG_cyclic_iff (k : Type) [Field k] [PerfectField k]
    (p : ℕ) [Fact p.Prime] :
    Nonempty (vecG k (1 : mulCocycles₃ (Multiplicative (ZMod p)) kˣ)).FullDualizability ↔
      (p : k) ≠ 0 := by
  refine ⟨fun ⟨t⟩ hp => ?_, fun hp =>
    FullDualizability.nonempty_vecG_of_card_ne_zero 1 (by simpa using hp)⟩
  have : CharP k p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
  exact (FullDualizability.isEmpty_vecG_of_additive
    (fun g : Multiplicative (ZMod p) => ZMod.castHom (dvd_refl p) k g.toAdd)
    (fun g h => by simp) (g := Multiplicative.ofAdd 1) (by simp)).false t

end SemisimpleNotFullyDualizable

section Centre

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
open BraidedDualizability (unitActLeft unitActLeft_id unitActLeft_map unitActLeft_naturality
  unitActMul_map unitEndMap_associated unitEndMap_of_isLeftUnitProduct
  unitEndMap_of_isRightUnitProduct)
open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k]

section Cells

variable {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A₁ B₁}
  {N : FinBimodCat k A₂ B₂} {TA : Product A₁ A₂ A} {TB : Product B₁ B₂ B} {P : FinBimodCat k A B}

/-- On an external product a pair of endomorphisms of units acts from the left factorwise. -/
theorem unitActLeft_externalProduct (E : FinBimodCat.ExternalProduct M N TA TB P)
    (a : 𝟙_ A₁.carrier ⟶ 𝟙_ A₁.carrier) (b : 𝟙_ A₂.carrier ⟶ 𝟙_ A₂.carrier) (m : M.carrier)
    (n : N.carrier) :
    unitActLeft (unitEndMap TA.functor (Prod.mkHom a b)) ((E.functor.obj m).obj n) =
      (E.functor.map (unitActLeft a m)).app n ≫ (E.functor.obj m).map (unitActLeft b n) := by
  have hu := E.leftIso_unitality m n
  have hn := E.leftIso_naturality a b (𝟙 m) (𝟙 n)
  simp only [MonoidalLeftAction.actionHom_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.comp_id] at hn
  rw [← cancel_epi ((E.functor.map (λₗ[A₁.carrier] m).hom).app (𝟙_ A₂.carrier ⊙ₗ n) ≫
    (E.functor.obj m).map (λₗ[A₂.carrier] n).hom)]
  calc _ = (E.leftIso (𝟙_ A₁.carrier) (𝟙_ A₂.carrier) m n).hom ≫
        (TA.functor.map (Prod.mkHom a b) ⊵ₗ (E.functor.obj m).obj n) ≫
          (η TA.functor ⊵ₗ (E.functor.obj m).obj n) ≫ (λₗ ((E.functor.obj m).obj n)).hom := by
        rw [← hu]
        simp only [unitActLeft, Category.assoc, Iso.hom_inv_id_assoc]
        simp only [← MonoidalLeftAction.comp_actionHomLeft_assoc, unitEndMap,
          Functor.Monoidal.η_ε_assoc]
    _ = _ := by
        rw [← reassoc_of% hn, hu]
        simp only [unitActLeft, Functor.map_comp, NatTrans.comp_app, Category.assoc,
          NatTrans.naturality_assoc]
        simp [← Functor.map_comp]

/-- On an external product a pair of endomorphisms of units acts from the right factorwise. -/
theorem unitActMul_externalProduct (E : FinBimodCat.ExternalProduct M N TA TB P)
    (a : 𝟙_ B₁.carrier ⟶ 𝟙_ B₁.carrier) (b : 𝟙_ B₂.carrier ⟶ 𝟙_ B₂.carrier) (m : M.carrier)
    (n : N.carrier) :
    unitActMul (unitEndMap TB.functor (Prod.mkHom a b)) ((E.functor.obj m).obj n) =
      (E.functor.map (unitActMul a m)).app n ≫ (E.functor.obj m).map (unitActMul b n) := by
  have hu := E.rightIso_unitality m n
  have hn := E.rightIso_naturality (𝟙 m) (𝟙 n) a b
  simp only [MonoidalRightAction.id_actionHom, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.comp_id] at hn
  rw [← cancel_epi ((E.functor.map (ρᵣ[B₁.carrier] m).hom).app (n ⊙ᵣ 𝟙_ B₂.carrier) ≫
    (E.functor.obj m).map (ρᵣ[B₂.carrier] n).hom)]
  calc _ = (E.rightIso m n (𝟙_ B₁.carrier) (𝟙_ B₂.carrier)).hom ≫
        ((E.functor.obj m).obj n ⊴ᵣ TB.functor.map (Prod.mkHom a b)) ≫
          ((E.functor.obj m).obj n ⊴ᵣ η TB.functor) ≫ (ρᵣ ((E.functor.obj m).obj n)).hom := by
        rw [← hu]
        simp only [unitActMul, Category.assoc, Iso.hom_inv_id_assoc]
        simp only [← MonoidalRightAction.actionHomRight_comp_assoc, unitEndMap,
          Functor.Monoidal.η_ε_assoc]
    _ = _ := by
        rw [← reassoc_of% hn, hu]
        simp only [unitActMul, Functor.map_comp, NatTrans.comp_app, Category.assoc,
          NatTrans.naturality_assoc]
        simp [← Functor.map_comp]

variable {X Y Z : FinTensorCat.{w, v, u} k} {I : FinBimodCat k X Y} {J : FinBimodCat k Y Z}
  {Q : FinBimodCat k X Z}

/-- In a composite an endomorphism of the middle unit may act on either factor. -/
theorem composite_map_unitActMul (c : FinBimodCat.Composite I J Q)
    (r : 𝟙_ Y.carrier ⟶ 𝟙_ Y.carrier) (i : I.carrier) (j : J.carrier) :
    (c.functor.functor.map (unitActMul r i)).app j =
      (c.functor.functor.obj i).map (unitActLeft r j) := by
  have hn := c.functor.balancing_naturality (𝟙 i) r (𝟙 j)
  simp only [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at hn
  rw [← cancel_epi ((c.functor.functor.map (ρᵣ[Y.carrier] i).hom).app j)]
  calc _ = (c.functor.functor.map (i ⊴ᵣ r)).app j ≫
        (c.functor.functor.map (ρᵣ[Y.carrier] i).hom).app j := by
        simp only [← NatTrans.comp_app, ← Functor.map_comp, unitActMul, Iso.hom_inv_id_assoc]
    _ = (c.functor.balancing i (𝟙_ Y.carrier) j).hom ≫ (c.functor.functor.obj i).map (r ⊵ₗ j) ≫
        (c.functor.functor.obj i).map (λₗ[Y.carrier] j).hom := by
        rw [← c.functor.triangle i j, reassoc_of% hn]
    _ = _ := by
        rw [← c.functor.triangle i j, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
          unitActLeft, Iso.hom_inv_id_assoc]

/-- An endomorphism of the unit acts on a composite from the left through the first factor. -/
theorem unitActLeft_composite (c : FinBimodCat.Composite I J Q)
    (r : 𝟙_ X.carrier ⟶ 𝟙_ X.carrier) (i : I.carrier) (j : J.carrier) :
    unitActLeft r ((c.functor.functor.obj i).obj j) =
      (c.functor.functor.map (unitActLeft r i)).app j :=
  (unitActLeft_map (c.functor.functor.flip.obj j) r i).symm

/-- An endomorphism of the unit acts on a composite from the right through the second factor. -/
theorem unitActMul_composite (c : FinBimodCat.Composite I J Q)
    (r : 𝟙_ Z.carrier ⟶ 𝟙_ Z.carrier) (i : I.carrier) (j : J.carrier) :
    unitActMul r ((c.functor.functor.obj i).obj j) =
      (c.functor.functor.obj i).map (unitActMul r j) :=
  (unitActMul_map (c.functor.functor.obj i) r j).symm

end Cells

variable {C D : FinTensorCat.{w, w, w + 1} k}

/-- Let a composite of `I` and `J` be equivalent to the identity bimodule category. Then `s = r` for
endomorphisms of the unit such that `s` acts on `I` from the left as `t₁` from the right, `t₁` acts
on `J` as `t`, `t` on `I` as `t₂`, and `t₂` on `J` from the left as `r` from the right. -/
theorem eq_of_composite_regular {A B : FinTensorCat.{w, w, w + 1} k} {I : FinBimodCat k A B}
    {J : FinBimodCat k B A} {Z : FinBimodCat k A A} (cZ : FinBimodCat.Composite I J Z)
    (eZ : Bicategory.Equivalence Z (FinBimodCat.regular A))
    {s r : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier} {t₁ t t₂ : 𝟙_ B.carrier ⟶ 𝟙_ B.carrier}
    (hI : ∀ i : I.carrier, unitActLeft s i = unitActMul t₁ i ∧ unitActMul t i = unitActMul t₂ i)
    (hJ : ∀ j : J.carrier, unitActLeft t₁ j = unitActLeft t j ∧ unitActMul r j = unitActLeft t₂ j) :
    s = r := by
  have hZ : ∀ z : Z.carrier, unitActLeft s z = unitActMul r z := fun z => by
    let l : 𝟭 Z.carrier ⟶ 𝟭 Z.carrier :=
      { app := fun z => unitActLeft s z
        naturality := fun _ _ f => (unitActLeft_naturality s f).symm }
    let l' : 𝟭 Z.carrier ⟶ 𝟭 Z.carrier :=
      { app := fun z => unitActMul r z
        naturality := fun _ _ f => (unitActMul_naturality r f).symm }
    have e : l = l' := cZ.isRelativeDeligneProduct.natTrans_ext cZ.isRelativeDeligneProduct.abelian
      isRightExactLinear_id isRightExactLinear_id fun i j => by
        change unitActLeft s ((cZ.functor.functor.obj i).obj j) =
          unitActMul r ((cZ.functor.functor.obj i).obj j)
        rw [unitActLeft_composite cZ, unitActMul_composite cZ, (hI i).1,
          composite_map_unitActMul cZ, (hJ j).1, ← composite_map_unitActMul cZ, (hI i).2,
          composite_map_unitActMul cZ, (hJ j).2]
    exact congrArg (fun n => n.app z) e
  let x : (FinBimodCat.regular A).carrier := 𝟙_ A.carrier
  let i : eZ.hom.toFunctor.obj (eZ.inv.toFunctor.obj x) ≅ x :=
    { hom := eZ.counit.hom.1.app x
      inv := eZ.counit.inv.1.app x
      hom_inv_id := congrArg (fun n => n.1.app x) eZ.counit.hom_inv_id
      inv_hom_id := congrArg (fun n => n.1.app x) eZ.counit.inv_hom_id }
  have he : i.hom ≫ unitActLeft (N := (FinBimodCat.regular A).carrier) s x =
      i.hom ≫ unitActMul (M := (FinBimodCat.regular A).carrier) r x := by
    rw [← unitActLeft_naturality, ← unitActMul_naturality, ← unitActLeft_map, ← unitActMul_map,
      hZ]
  have h1 : unitActLeft (N := (FinBimodCat.regular A).carrier) s x =
      unitActMul (M := (FinBimodCat.regular A).carrier) r x :=
    (i.inv_hom_id_assoc _).symm.trans ((congrArg (i.inv ≫ ·) he).trans (i.inv_hom_id_assoc _))
  have h2 : (λ_ (𝟙_ A.carrier)).inv ≫ s ▷ 𝟙_ A.carrier ≫ (λ_ (𝟙_ A.carrier)).hom =
      (ρ_ (𝟙_ A.carrier)).inv ≫ 𝟙_ A.carrier ◁ r ≫ (ρ_ (𝟙_ A.carrier)).hom := h1
  simpa [unitors_equal, unitors_inv_equal] using h2

/-- In a duality the evaluation and the coevaluation match the centres of `C` and `D`: if on
the evaluation `s ⊠ 𝟙` acts as `𝟙 ⊠ s'` and on the coevaluation `s' ⊠ 𝟙` acts as `𝟙 ⊠ r`,
for endomorphisms of units with `s` and `r` central, then `s = r`. Both unit constraints and
the associativity constraint of the first zigzag are used. -/
theorem Duality.eq_of_unitActLeft_ev_of_unitActMul_coev (d : Duality C D)
    {s r : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier} {s' : 𝟙_ D.carrier ⟶ 𝟙_ D.carrier}
    (hs : IsCentralUnitEnd s) (hr : IsCentralUnitEnd r)
    (h : ∀ m : d.ev.carrier,
      unitActLeft (unitEndMap d.prodPresentation.functor (Prod.mkHom s (𝟙 (𝟙_ D.carrier)))) m =
        unitActLeft
          (unitEndMap d.prodPresentation.functor (Prod.mkHom (𝟙 (𝟙_ C.carrier)) s')) m)
    (h' : ∀ m : d.coev.carrier,
      unitActMul (unitEndMap d.prodPresentation'.functor (Prod.mkHom s' (𝟙 (𝟙_ C.carrier)))) m =
        unitActMul
          (unitEndMap d.prodPresentation'.functor (Prod.mkHom (𝟙 (𝟙_ D.carrier)) r)) m) :
    s = r := by
  obtain ⟨W, T, T', U, U', I, J, Z, hA, hU, hU', ⟨EI⟩, ⟨EJ⟩, ⟨cZ⟩, ⟨eZ⟩⟩ := d.zigzag
  let t₁ := unitEndMap T.functor (Prod.mkHom s (𝟙 (𝟙_ d.prod'.carrier)))
  let t := unitEndMap T.functor (Prod.mkHom (𝟙 (𝟙_ C.carrier))
    (unitEndMap d.prodPresentation'.functor (Prod.mkHom s' (𝟙 (𝟙_ C.carrier)))))
  let t₂ := unitEndMap T'.functor (Prod.mkHom (𝟙 (𝟙_ d.prod.carrier)) r)
  have eC : unitEndMap d.prodPresentation.functor
      (Prod.mkHom (𝟙 (𝟙_ C.carrier)) (𝟙 (𝟙_ D.carrier))) = 𝟙 _ := unitEndMap_id _
  have eD : unitEndMap d.prodPresentation'.functor
      (Prod.mkHom (𝟙 (𝟙_ D.carrier)) (𝟙 (𝟙_ C.carrier))) = 𝟙 _ := unitEndMap_id _
  have ht₁ : t₁ = unitEndMap T'.functor
      (Prod.mkHom (unitEndMap d.prodPresentation.functor (Prod.mkHom s (𝟙 (𝟙_ D.carrier))))
        (𝟙 (𝟙_ C.carrier))) := by
    simpa only [eD] using unitEndMap_associated hA s (𝟙 _) (𝟙 _)
  have ht : t = unitEndMap T'.functor
      (Prod.mkHom (unitEndMap d.prodPresentation.functor (Prod.mkHom (𝟙 (𝟙_ C.carrier)) s'))
        (𝟙 (𝟙_ C.carrier))) := unitEndMap_associated hA (𝟙 _) s' (𝟙 _)
  have ht₂ : t₂ = unitEndMap T.functor (Prod.mkHom (𝟙 (𝟙_ C.carrier))
      (unitEndMap d.prodPresentation'.functor (Prod.mkHom (𝟙 (𝟙_ D.carrier)) r))) := by
    simpa only [eC] using (unitEndMap_associated hA (𝟙 _) (𝟙 _) r).symm
  have hI : ∀ i : I.carrier, unitActLeft s i = unitActMul t₁ i ∧
      unitActMul t i = unitActMul t₂ i := fun i => by
    let nat (w : 𝟙_ W.carrier ⟶ 𝟙_ W.carrier) : 𝟭 I.carrier ⟶ 𝟭 I.carrier :=
      { app := fun i => unitActMul w i
        naturality := fun _ _ f => (unitActMul_naturality w f).symm }
    let l : 𝟭 I.carrier ⟶ 𝟭 I.carrier :=
      { app := fun i => unitActLeft s i
        naturality := fun _ _ f => (unitActLeft_naturality s f).symm }
    have e₁ : l = nat t₁ := EI.isDeligneTensorProduct.natTrans_ext EI.isDeligneTensorProduct.abelian
      isRightExactLinear_id isRightExactLinear_id fun c v => by
        change unitActLeft s ((EI.functor.obj c).obj v) = unitActMul t₁ ((EI.functor.obj c).obj v)
        rw [unitActMul_externalProduct EI]
        conv_lhs => rw [← unitEndMap_of_isRightUnitProduct hU s]
        rw [unitActLeft_externalProduct EI, unitActLeft_id, unitActMul_id]
        exact congrArg (fun f => (EI.functor.map f).app v ≫ _) (hs c)
    have e₂ : nat t = nat t₂ :=
      EI.isDeligneTensorProduct.natTrans_ext EI.isDeligneTensorProduct.abelian
      isRightExactLinear_id isRightExactLinear_id fun c v => by
        change unitActMul t ((EI.functor.obj c).obj v) = unitActMul t₂ ((EI.functor.obj c).obj v)
        rw [ht₂, unitActMul_externalProduct EI, unitActMul_externalProduct EI, h' v]
    exact ⟨congrArg (fun n => n.app i) e₁, congrArg (fun n => n.app i) e₂⟩
  have hJ : ∀ j : J.carrier, unitActLeft t₁ j = unitActLeft t j ∧
      unitActMul r j = unitActLeft t₂ j := fun j => by
    let nat (w : 𝟙_ W.carrier ⟶ 𝟙_ W.carrier) : 𝟭 J.carrier ⟶ 𝟭 J.carrier :=
      { app := fun j => unitActLeft w j
        naturality := fun _ _ f => (unitActLeft_naturality w f).symm }
    let l : 𝟭 J.carrier ⟶ 𝟭 J.carrier :=
      { app := fun j => unitActMul r j
        naturality := fun _ _ f => (unitActMul_naturality r f).symm }
    have e₁ : nat t₁ = nat t :=
      EJ.isDeligneTensorProduct.natTrans_ext EJ.isDeligneTensorProduct.abelian
      isRightExactLinear_id isRightExactLinear_id fun m c => by
        change unitActLeft t₁ ((EJ.functor.obj m).obj c) = unitActLeft t ((EJ.functor.obj m).obj c)
        rw [ht₁, ht, unitActLeft_externalProduct EJ, unitActLeft_externalProduct EJ, h m]
    have e₂ : l = nat t₂ := EJ.isDeligneTensorProduct.natTrans_ext EJ.isDeligneTensorProduct.abelian
      isRightExactLinear_id isRightExactLinear_id fun m c => by
        change unitActMul r ((EJ.functor.obj m).obj c) = unitActLeft t₂ ((EJ.functor.obj m).obj c)
        rw [unitActLeft_externalProduct EJ]
        conv_lhs => rw [← unitEndMap_of_isLeftUnitProduct hU' r]
        rw [unitActMul_externalProduct EJ, unitActLeft_id, unitActMul_id]
        exact congrArg (fun f => _ ≫ (EJ.functor.obj m).map f) (hr c).symm
    exact ⟨congrArg (fun n => n.app j) e₁, congrArg (fun n => n.app j) e₂⟩
  exact eq_of_composite_regular cZ eZ hI hJ

/-- The same for the second zigzag: if on the evaluation `𝟙 ⊠ s` acts as `s' ⊠ 𝟙` and on the
coevaluation `𝟙 ⊠ s'` acts as `r ⊠ 𝟙`, for endomorphisms `s` and `r` of the unit of `D` that are
central, then `s = r`. -/
theorem Duality.eq_of_unitActLeft_ev_of_unitActMul_coev' (d : Duality C D)
    {s r : 𝟙_ D.carrier ⟶ 𝟙_ D.carrier} {s' : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier}
    (hs : IsCentralUnitEnd s) (hr : IsCentralUnitEnd r)
    (h : ∀ m : d.ev.carrier,
      unitActLeft (unitEndMap d.prodPresentation.functor (Prod.mkHom (𝟙 (𝟙_ C.carrier)) s)) m =
        unitActLeft
          (unitEndMap d.prodPresentation.functor (Prod.mkHom s' (𝟙 (𝟙_ D.carrier)))) m)
    (h' : ∀ m : d.coev.carrier,
      unitActMul (unitEndMap d.prodPresentation'.functor (Prod.mkHom (𝟙 (𝟙_ D.carrier)) s')) m =
        unitActMul
          (unitEndMap d.prodPresentation'.functor (Prod.mkHom r (𝟙 (𝟙_ C.carrier)))) m) :
    s = r := by
  obtain ⟨W, T, T', U, U', I, J, Z, hA, hU, hU', ⟨EI⟩, ⟨EJ⟩, ⟨cZ⟩, ⟨eZ⟩⟩ := d.zigzag'
  let t₁ := unitEndMap T'.functor (Prod.mkHom (𝟙 (𝟙_ d.prod'.carrier)) s)
  let t := unitEndMap T'.functor (Prod.mkHom
    (unitEndMap d.prodPresentation'.functor (Prod.mkHom (𝟙 (𝟙_ D.carrier)) s')) (𝟙 (𝟙_ D.carrier)))
  let t₂ := unitEndMap T.functor (Prod.mkHom r (𝟙 (𝟙_ d.prod.carrier)))
  have eC : unitEndMap d.prodPresentation.functor
      (Prod.mkHom (𝟙 (𝟙_ C.carrier)) (𝟙 (𝟙_ D.carrier))) = 𝟙 _ := unitEndMap_id _
  have eD : unitEndMap d.prodPresentation'.functor
      (Prod.mkHom (𝟙 (𝟙_ D.carrier)) (𝟙 (𝟙_ C.carrier))) = 𝟙 _ := unitEndMap_id _
  have ht₁ : t₁ = unitEndMap T.functor (Prod.mkHom (𝟙 (𝟙_ D.carrier))
      (unitEndMap d.prodPresentation.functor (Prod.mkHom (𝟙 (𝟙_ C.carrier)) s))) := by
    simpa only [eD] using (unitEndMap_associated hA (𝟙 _) (𝟙 _) s).symm
  have ht : t = unitEndMap T.functor (Prod.mkHom (𝟙 (𝟙_ D.carrier))
      (unitEndMap d.prodPresentation.functor (Prod.mkHom s' (𝟙 (𝟙_ D.carrier))))) :=
    (unitEndMap_associated hA (𝟙 _) s' (𝟙 _)).symm
  have ht₂ : t₂ = unitEndMap T'.functor (Prod.mkHom
      (unitEndMap d.prodPresentation'.functor (Prod.mkHom r (𝟙 (𝟙_ C.carrier))))
        (𝟙 (𝟙_ D.carrier))) := by
    simpa only [eC] using unitEndMap_associated hA r (𝟙 _) (𝟙 _)
  have hI : ∀ i : I.carrier, unitActLeft s i = unitActMul t₁ i ∧
      unitActMul t i = unitActMul t₂ i := fun i => by
    let nat (w : 𝟙_ W.carrier ⟶ 𝟙_ W.carrier) : 𝟭 I.carrier ⟶ 𝟭 I.carrier :=
      { app := fun i => unitActMul w i
        naturality := fun _ _ f => (unitActMul_naturality w f).symm }
    let l : 𝟭 I.carrier ⟶ 𝟭 I.carrier :=
      { app := fun i => unitActLeft s i
        naturality := fun _ _ f => (unitActLeft_naturality s f).symm }
    have e₁ : l = nat t₁ := EI.isDeligneTensorProduct.natTrans_ext EI.isDeligneTensorProduct.abelian
      isRightExactLinear_id isRightExactLinear_id fun v c => by
        change unitActLeft s ((EI.functor.obj v).obj c) = unitActMul t₁ ((EI.functor.obj v).obj c)
        rw [unitActMul_externalProduct EI]
        conv_lhs => rw [← unitEndMap_of_isLeftUnitProduct hU' s]
        rw [unitActLeft_externalProduct EI, unitActLeft_id, unitActMul_id]
        exact congrArg (fun f => _ ≫ (EI.functor.obj v).map f) (hs c)
    have e₂ : nat t = nat t₂ :=
      EI.isDeligneTensorProduct.natTrans_ext EI.isDeligneTensorProduct.abelian
      isRightExactLinear_id isRightExactLinear_id fun v c => by
        change unitActMul t ((EI.functor.obj v).obj c) = unitActMul t₂ ((EI.functor.obj v).obj c)
        rw [ht₂, unitActMul_externalProduct EI, unitActMul_externalProduct EI, h' v]
    exact ⟨congrArg (fun n => n.app i) e₁, congrArg (fun n => n.app i) e₂⟩
  have hJ : ∀ j : J.carrier, unitActLeft t₁ j = unitActLeft t j ∧
      unitActMul r j = unitActLeft t₂ j := fun j => by
    let nat (w : 𝟙_ W.carrier ⟶ 𝟙_ W.carrier) : 𝟭 J.carrier ⟶ 𝟭 J.carrier :=
      { app := fun j => unitActLeft w j
        naturality := fun _ _ f => (unitActLeft_naturality w f).symm }
    let l : 𝟭 J.carrier ⟶ 𝟭 J.carrier :=
      { app := fun j => unitActMul r j
        naturality := fun _ _ f => (unitActMul_naturality r f).symm }
    have e₁ : nat t₁ = nat t :=
      EJ.isDeligneTensorProduct.natTrans_ext EJ.isDeligneTensorProduct.abelian
      isRightExactLinear_id isRightExactLinear_id fun c m => by
        change unitActLeft t₁ ((EJ.functor.obj c).obj m) = unitActLeft t ((EJ.functor.obj c).obj m)
        rw [ht₁, ht, unitActLeft_externalProduct EJ, unitActLeft_externalProduct EJ, h m]
    have e₂ : l = nat t₂ := EJ.isDeligneTensorProduct.natTrans_ext EJ.isDeligneTensorProduct.abelian
      isRightExactLinear_id isRightExactLinear_id fun c m => by
        change unitActMul r ((EJ.functor.obj c).obj m) = unitActLeft t₂ ((EJ.functor.obj c).obj m)
        rw [unitActLeft_externalProduct EJ]
        conv_lhs => rw [← unitEndMap_of_isRightUnitProduct hU r]
        rw [unitActMul_externalProduct EJ, unitActLeft_id, unitActMul_id]
        exact congrArg (fun f => (EJ.functor.map f).app m ≫ _) (hr c).symm
    exact ⟨congrArg (fun n => n.app j) e₁, congrArg (fun n => n.app j) e₂⟩
  exact eq_of_composite_regular cZ eZ hI hJ

end Centre

end FinTensorCat

end TensorCat
