/-
The Picard categorical group of a braided category and its classifying simplicial set.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.PicardClosed
import Canon.Lemmas.TensorCat.Picard.UnitCoherence
import Canon.TensorCat.Picard.BimodClass
import Canon.TensorCat.Picard.ModuleCat
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The Picard 2-group of a non-degenerate braided fusion category

* `TensorCat.PicardPresentation k C hC P`: the monoidal category `P` is the Picard categorical
  group: invertible module categories, module equivalences up to isomorphism, `⊠_C`.
* `TensorCat.PicardClasses k C`: invertible module categories up to equivalence.
* `TensorCat.picardSSet C hC`, `TensorCat.picardVertex C hC`: the classifying simplicial set of the
  Picard 2-group and its base vertex.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section Classes

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier]

variable (k C) in
/-- The underlying set of the Picard group, whose multiplication is `PicardClasses.group` of
`Canon.TensorCat.Picard.ClassesGroup`: invertible module categories up to equivalence. Here `C` is
any semisimple braided finite tensor category, over which the exact module categories are the
semisimple ones, and `M ⊠_C N` is a product in the sense of `SemisimpleModuleCat.Product`.

See more: egno-tensor-categories p.281
Convention: over a fusion category in characteristic zero, the setting, inverses are two-sided; any other `C` gets this set too, and inverses are two-sided there as well. The law is the separate notion `PicardClasses.group`, for every `C`: the class of each product `M ⊠_C N` is the product of the classes. -/
def PicardClasses :=
  Quot fun M N : { M : SemisimpleModuleCat k C // M.IsInvertible } => M.1.IsEquivalent N.1

end Classes

section Group

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

open SemisimpleModuleCat in
variable (k C) in
/-- The Picard 2-group of a non-degenerate braided fusion category `C` as a 2-subgroup of the
Brauer–Picard 2-group: the invertible module categories, made bimodule categories through the
braiding, the equivalences of module categories and the products of module categories, before
passing to isomorphism classes of equivalences (`PicardPresentation`) or to classes of objects
(`PicardClasses`).

See more: bbcw-symmetry-fractionalization-defects p.164
Convention: `C` is non-degenerate, the source's modular setting, where products exist and inverses are two-sided; objects are not identified and products are given by universal properties; module categories are semisimple. -/
def picardClass (hC : HasTrivialMugerCenter C.carrier) : BimodClass k C where
  Obj := { M : SemisimpleModuleCat k C // M.IsInvertible }
  toBimod M := M.1.toBimod
  unit := ⟨self C, isInvertible_self⟩
  unit_isEquivalent := ⟨selfToRegular C, inferInstanceAs (𝟭 C.carrier).IsEquivalence⟩
  IsHom F := IsModuleFunctor F ∧ F.toFunctor.IsEquivalence
  isEquivalence_of_isHom h := h.2
  isHom_id M := ⟨isModuleFunctor_id M.1,
    (inferInstance : (𝟭 M.1.toBimod.carrier).IsEquivalence)⟩
  isHom_comp {_ _ _ F G} hF hG := ⟨isModuleFunctor_comp hF.1 hG.1,
    @Functor.isEquivalence_trans _ _ _ _ _ _ F.toFunctor G.toFunctor hF.2 hG.2⟩
  isHom_of_iso i h :=
    ⟨h.1.of_iso i, @Functor.isEquivalence_of_iso _ _ _ _ _ _ (FinBimodCat.toFunctorIso i) h.2⟩
  isHom_inverse {_ _ F _} h η₁ η₂ := ⟨h.1.of_inverse η₁ η₂,
    Functor.IsEquivalence.mk' F.toFunctor (FinBimodCat.toFunctorIso η₂).symm
      (FinBimodCat.toFunctorIso η₁)⟩
  IsComposite c := IsModuleComposite c
  exists_isComposite M N := by
    obtain ⟨P, ⟨c⟩⟩ := exists_product M.1 N.1
    exact ⟨⟨P, isInvertible_product hC c M.2 N.2⟩, c.1, c.2⟩
  exists_inverse_obj M := by
    obtain ⟨N, ⟨c⟩, ⟨c'⟩⟩ := M.2.exists_inverse hC
    exact ⟨⟨N, M.1, ⟨c'⟩⟩, c.1, c'.1, c.2, c'.2⟩
  exists_leftUnit M := ⟨selfComposite M.1, isModuleComposite_selfComposite M.1⟩
  exists_rightUnit M := by
    obtain ⟨c⟩ := M.2.exists_rightUnit hC
    exact ⟨c.1, c.2⟩
  isComposite_postcomp hK hc := isModuleComposite_postcomp hc hK.1 hK.2
  isHom_of_isInduced hc hc' hF hG h :=
    IsModuleFunctor.of_isInduced_equivalence hc hc' hF hG h
  isHom_of_isAssociator hP hX hQ hY h :=
    ⟨isModuleFunctor_of_isAssociator hP hX hQ hY h, h.isEquivalence⟩

variable (k C) in
/-- A presentation of the monoidal category `P` as the Picard categorical group of the braided
category `C`: objects name invertible module categories, every one up to equivalence; morphisms
are the module equivalences up to isomorphism; the tensor product is `⊠_C`, with its
associativity equivalences. The Picard categorical group itself is `FurtherTheory.PicardGroupoid`,
and `P` has a presentation exactly when it is monoidally equivalent to that.

See more: egno-tensor-categories p.281
See more: bbcw-symmetry-fractionalization-defects p.164
Convention: semisimple module categories over a non-degenerate braided fusion category, the modular setting; given up to monoidal equivalence, products being defined by universal properties: the `P` with a presentation are those monoidally equivalent to `Pic(C)`, which is `FurtherTheory.PicardGroupoid`. -/
abbrev PicardPresentation (hC : HasTrivialMugerCenter C.carrier) (P : Type*) [Category P]
    [MonoidalCategory P] :=
  (picardClass k C hC).GroupPresentation P

variable (C) in
/-- The classifying simplicial set of the Picard 2-group, its nerve: an `n`-simplex has an
invertible module category on each pair of vertices `i ≤ j`, a presentation of it as a product on
each triple, an associativity isomorphism on each quadruple, and the pentagon holds on each
quintuple.

See more: egno-tensor-categories p.282
Convention: the classifying space `BPic(C)` is taken to be the realisation of this nerve, whose simplices are the homomorphisms to the 3-category that need not be strictly unital; it is a connected Kan complex with homotopy groups `Pic(C)`, `Inv(C)`, `k^×`. -/
def picardSSet (hC : HasTrivialMugerCenter C.carrier) : SSet :=
  (picardClass k C hC).sSet

variable (C) in
/-- The base vertex of the classifying simplicial set: the unit `C`, the product `C ⊠_C C = C`
and the associator of `C`.

See more: egno-tensor-categories p.282
Convention: the base point is this vertex, at the unit object. -/
def picardVertex (hC : HasTrivialMugerCenter C.carrier) :
    (picardSSet C hC).obj (Opposite.op (SimplexCategory.mk 0)) where
  edge _ _ _ := (picardClass k C hC).unit
  triangle _ _ := SemisimpleModuleCat.selfComposite (SemisimpleModuleCat.self C)
  triangle_isComposite _ _ :=
    SemisimpleModuleCat.isModuleComposite_selfComposite (SemisimpleModuleCat.self C)
  exists_unit _ :=
    (SemisimpleModuleCat.selfComposite (SemisimpleModuleCat.self C)).exists_unit_of_idempotent
      ⟨_, ⟨(SemisimpleModuleCat.selfComposite (SemisimpleModuleCat.self C)).postcomp
        (SemisimpleModuleCat.selfToRegular C) (inferInstanceAs (𝟭 C.carrier).IsEquivalence)⟩⟩
  tetrahedron _ _ _ := SemisimpleModuleCat.selfAssocIso C
  pentagon _ _ _ _ (a : C.carrier) (b : C.carrier) (c : C.carrier) (d : C.carrier) :=
    (MonoidalCategory.pentagon a b c d).symm

end Group

end TensorCat

end
