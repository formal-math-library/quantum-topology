/-
The Picard 2-group of a braided fusion category and its nerve.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.InvertibleSubgroup
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.ModuleProduct
import Canon.Lemmas.TensorCat.Picard.ProductTransportExistence
import Canon.Lemmas.TensorCat.Picard.UnitCoherence
import Canon.TensorCat.Picard.BimodClass

/-!
# The Picard 2-group of a braided fusion category

A module category over a braided fusion category `C` is a bimodule category through the braiding.
The invertible ones, with their equivalences as module categories and their products `⊠_C`, form a
2-subgroup of the Brauer–Picard 2-group of `C`. No condition is put on the Müger centre of `C`.

## Main definitions

* `Published5.picardTwoGroup k C`: the Picard 2-group of `C`.
* `Published5.picardNerve C`: its nerve, a simplicial set that realises to the classifying space.
* `Published5.picardPoint C`: the base vertex of the nerve, at the unit object.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Simplicial TensorCat TensorCat.SemisimpleModuleCat

open FurtherTheory

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

variable (k C) in
/-- The Picard 2-group `Pic(C)` of a braided fusion category `C`, as a 2-subgroup of the
Brauer–Picard 2-group. Its objects are the invertible module categories over `C`, made bimodule
categories through the braiding. Its morphisms are the equivalences of module categories, with all
isomorphisms between them as 2-morphisms. Its products are the relative products `M ⊠_C N` of module
categories. Forgetting the 2-morphisms gives the Picard categorical group, determined up to monoidal
equivalence (`FurtherTheory.nonempty_presentation_iff`); for a category with trivial Müger centre it
is the group of braided autoequivalences (`FurtherTheory.exists_picardGroupoid_equivalence`).

See more: egno-tensor-categories p.281
See more: bbcw-symmetry-fractionalization-defects p.164
Convention: `C` is any braided fusion category over an algebraically closed field of characteristic zero, modular or not; module categories are finite semisimple; the sources take classes of objects (p. 281) or of morphisms (p. 164), here both are kept; products are given by their universal property. -/
def picardTwoGroup : BimodClass k C where
  Obj := { M : SemisimpleModuleCat k C // M.IsInvertible }
  toBimod M := M.1.toBimod
  unit := ⟨self C, isInvertible_self⟩
  unit_isEquivalent := ⟨selfToRegular C, inferInstanceAs (𝟭 C.carrier).IsEquivalence⟩
  IsHom F := IsModuleFunctor F ∧ F.toFunctor.IsEquivalence
  isEquivalence_of_isHom h := h.2
  isHom_id M := ModuleProduct.isEquivalence_id M.1
  isHom_comp := ModuleProduct.isEquivalence_comp
  isHom_of_iso i h :=
    ⟨h.1.of_iso i, @Functor.isEquivalence_of_iso _ _ _ _ _ _ (FinBimodCat.toFunctorIso i) h.2⟩
  isHom_inverse h η ε := ⟨h.1.of_inverse η ε, Functor.IsEquivalence.mk' _
    (FinBimodCat.toFunctorIso ε).symm (FinBimodCat.toFunctorIso η)⟩
  IsComposite := IsModuleComposite
  exists_isComposite M N := by
    obtain ⟨P, ⟨c⟩⟩ := exists_product M.1 N.1
    exact ⟨⟨P, PicardClosure.isInvertible_product_of_fusion c M.2 N.2⟩, c.1, c.2⟩
  exists_inverse_obj M := by
    obtain ⟨N, ⟨c⟩⟩ := M.2
    obtain ⟨c'⟩ := PicardClosure.nonempty_product_symm ⟨c⟩
    exact ⟨⟨N, M.1, ⟨c'⟩⟩, c.1, c'.1, c.2, c'.2⟩
  exists_leftUnit M := ⟨selfComposite M.1, isModuleComposite_selfComposite M.1⟩
  exists_rightUnit M := ⟨(ModuleProduct.productSelf M.1).1, (ModuleProduct.productSelf M.1).2⟩
  isComposite_postcomp hK hc := isModuleComposite_postcomp hc hK.1 hK.2
  isHom_of_isInduced := IsModuleFunctor.of_isInduced_equivalence
  isHom_of_isAssociator hP hX hQ hY h :=
    ⟨isModuleFunctor_of_isAssociator hP hX hQ hY h, h.isEquivalence⟩

variable (C) in
/-- The nerve of the Picard 2-group of a braided fusion category `C`. An `n`-simplex has an
invertible module category on each pair `i ≤ j` of vertices, a presentation of one of them as the
product of the two others on each triple, an associativity isomorphism on each quadruple, and the
pentagon holds on each quintuple. Its realisation is connected, with the Picard group of `C`, the
group of invertible objects of `C` and the units of `k` as its homotopy groups, and no others
(`Published5.nonempty_pi_one_picardNerve_mulEquiv`,
`Published5.nonempty_pi_two_picardNerve_mulEquiv`,
`Published5.nonempty_pi_three_picardNerve_mulEquiv`, `Published5.pathConnectedSpace_picardNerve`,
`Published5.subsingleton_pi_picardNerve_of_four_le`). For a finite group `G` the pointed homotopy
classes of maps from `BG` to the realisation are the braided `G`-crossed extensions of `C` up to
equivalence (`TensorCat.exists_equiv_crossedExtensionMap`).

Convention: the page has the classifying space of the whole 3-groupoid `BrPic`, up to homotopy equivalence; `BPic(C)` is that of the 2-subgroup `Pic(C)`, taken to be the realisation of this nerve, whose simplices are the homomorphisms to the 3-category with one object, not required to be strictly unital. In full: the classifying space `BPic(C)`, defined in the source up to homotopy equivalence, is taken to be the realisation of this nerve, whose simplices are the homomorphisms to the 3-category with one object, not required to be strictly unital.

See more: egno-tensor-categories p.282 -/
def picardNerve : SSet :=
  (picardTwoGroup k C).sSet

variable (C) in
/-- The base vertex of the nerve of the Picard 2-group: the unit object `C`, presented as the
product `C ⊠_C C` by the tensor product, with the associator of `C`. The realisation is connected
(`Published5.pathConnectedSpace_picardNerve`), so the choice does not matter; its homotopy groups at
this vertex are the Picard group, the invertible objects of `C` and the units of `k`
(`Published5.nonempty_pi_one_picardNerve_mulEquiv`,
`Published5.nonempty_pi_two_picardNerve_mulEquiv`,
`Published5.nonempty_pi_three_picardNerve_mulEquiv`).

See more: egno-tensor-categories p.282
Convention: the classifying space is based at the unit object; the nerve has further vertices, given by other presentations of this object and of its product, and the realisation is connected. -/
def picardPoint : (picardNerve C) _⦋0⦌ where
  edge _ _ _ := (picardTwoGroup k C).unit
  triangle _ _ := selfComposite (self C)
  triangle_isComposite _ _ := isModuleComposite_selfComposite (self C)
  exists_unit _ := (selfComposite (self C)).exists_unit_of_idempotent
    ⟨_, ⟨(selfComposite (self C)).postcomp (selfToRegular C)
      (inferInstanceAs (𝟭 C.carrier).IsEquivalence)⟩⟩
  tetrahedron _ _ _ := selfAssocIso C
  pentagon _ _ _ _ (a : C.carrier) (b : C.carrier) (c : C.carrier) (d : C.carrier) :=
    (MonoidalCategory.pentagon a b c d).symm

end Published5

end
