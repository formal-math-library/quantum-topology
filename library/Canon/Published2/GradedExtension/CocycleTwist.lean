import Canon.Lemmas.TensorCat.TwistHomogeneous
import Canon.Lemmas.TensorCat.TwistRigid
import Canon.TensorCat.GradedExtension

/-!
# The twist of a graded extension by a 3-cocycle

Let `D` be an extension by a group `G` of a fusion category `C`, and let `ω` be a normalised
3-cocycle on `G` with values in the nonzero scalars. Multiplying the associativity isomorphism of
`D` by `ω (g, h, l)` on objects of degrees `g`, `h`, `l` gives another extension of `C`.

## Main definitions

* `Published2.GradedExtension.cocycleTwist E ω hω`: the twist of the extension `E` by `ω`.
-/

noncomputable section

namespace Published2.GradedExtension

open CategoryTheory MonoidalCategory TensorCat groupCohomology
open Functor.LaxMonoidal

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  (E : TensorCat.GradedExtension C G) {ω : G → G → G → kˣ} (hω : IsNormalizedMulCocycle₃ ω)

open Classical in
/-- The twist of the category of the extension, as a finite tensor category. -/
private abbrev twistTotal : FinTensorCat.{w, w, w + 1} k where
  carrier := (E.grading.Twist ω hω.1).1
  category := (E.grading.Twist ω hω.1).2.1
  preadditive := (E.grading.Twist ω hω.1).2.2.1
  linear := (E.grading.Twist ω hω.1).2.2.2.1
  monoidal := (E.grading.Twist ω hω.1).2.2.2.2
  isFiniteAbelian := E.total.isFiniteAbelian
  tensor_bilinear := E.total.tensor_bilinear
  rigid := by
    obtain ⟨r⟩ := E.total.rigid
    exact ⟨Grading.Twist.rigidCategory E.grading ω hω.1⟩

open Classical in
/-- The grading of the extension, as a grading of its twist. -/
private abbrev twistGrading : Grading G (twistTotal E hω).carrier where
  component := E.grading.component
  tensor_mem := E.grading.tensor_mem
  eq_zero_of_ne := E.grading.eq_zero_of_ne
  unit_mem := E.grading.unit_mem
  exists_decomposition := E.grading.exists_decomposition
  biproduct_mem := E.grading.biproduct_mem
  isClosedUnderIsomorphisms := E.grading.isClosedUnderIsomorphisms
  isClosedUnderKernels := E.grading.isClosedUnderKernels
  isClosedUnderCokernels := E.grading.isClosedUnderCokernels
  monoidalPreadditive := Grading.Twist.monoidalPreadditiveB E.grading ω hω.1

open Classical in
include hω in
/-- On the trivial component the associativity isomorphism does not change. -/
private theorem twistAssociator_ι (a b c : C.carrier) :
    (E.grading.twistAssociator ω (E.ι.obj a).obj (E.ι.obj b).obj (E.ι.obj c).obj).hom =
      (α_ (E.ι.obj a).obj (E.ι.obj b).obj (E.ι.obj c).obj).hom := by
  rw [Grading.twistAssociator_hom_of_mem E.grading ω (E.ι.obj a).property (E.ι.obj b).property
    (E.ι.obj c).property, hω.1.map_one_one_one, Units.val_one, one_smul]

open Classical in
include hω in
/-- On the trivial component the left unit isomorphism does not change. -/
private theorem twistLeftUnitor_ι (a : C.carrier) :
    (E.grading.twistLeftUnitor ω (E.ι.obj a).obj).hom = (λ_ (E.ι.obj a).obj).hom := by
  rw [Grading.twistLeftUnitor_hom_of_mem E.grading ω (E.ι.obj a).property,
    hω.1.map_one_one_one, inv_one, Units.val_one, one_smul]

open Classical in
include hω in
/-- On the trivial component the right unit isomorphism does not change. -/
private theorem twistRightUnitor_ι (a : C.carrier) :
    (E.grading.twistRightUnitor ω (E.ι.obj a).obj).hom = (ρ_ (E.ι.obj a).obj).hom := by
  change (ρ_ _).hom ≫ E.grading.scale (fun g => (ω g 1 1 : k)) _ = _
  rw [Grading.scale_of_mem E.grading _ (E.ι.obj a).property,
    hω.1.map_one_one_one, Units.val_one, one_smul, Category.comp_id]

/-- The identification of `C` with the trivial component, with its monoidal structure, is monoidal
for the twist as well. -/
@[instance_reducible]
private def twistMonoidal :
    (show C.carrier ⥤ ((twistGrading E hω).component 1).FullSubcategory from E.ι).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    (F := show C.carrier ⥤ ((twistGrading E hω).component 1).FullSubcategory from E.ι)
    { εIso := ObjectProperty.isoMk _
        ((E.grading.component 1).ι.mapIso (Functor.Monoidal.εIso E.ι))
      μIso := fun c c' => ObjectProperty.isoMk _
        ((E.grading.component 1).ι.mapIso (Functor.Monoidal.μIso E.ι c c'))
      μIso_hom_natural_left := fun f c => ObjectProperty.hom_ext _
        (congrArg InducedCategory.Hom.hom (μ_natural_left E.ι f c) :)
      μIso_hom_natural_right := fun c f => ObjectProperty.hom_ext _
        (congrArg InducedCategory.Hom.hom (μ_natural_right E.ι c f) :)
      associativity := fun a b c => ObjectProperty.hom_ext _
        ((congrArg InducedCategory.Hom.hom (associativity E.ι a b c)).trans
          (congrArg (· ≫ _) (twistAssociator_ι E hω a b c).symm))
      left_unitality := fun a => ObjectProperty.hom_ext _
        ((twistLeftUnitor_ι E hω a).trans
          (congrArg InducedCategory.Hom.hom (left_unitality E.ι a)))
      right_unitality := fun a => ObjectProperty.hom_ext _
        ((twistRightUnitor_ι E hω a).trans
          (congrArg InducedCategory.Hom.hom (right_unitality E.ι a))) }

open Classical in
variable (ω) in
/-- The **twist of a graded extension** `E` of a fusion category `C` by a normalised 3-cocycle `ω`
of the group `G`: the category of `E`, with its morphisms, its tensor product, its unit isomorphisms
and its grading, but with the associativity isomorphism multiplied by `ω g h l` on objects of
degrees `g`, `h`, `l` (`TensorCat.Grading.Twist`). The trivial component is unchanged, and it is
identified with `C` as in `E`.

See more: egno-tensor-categories p.283
See more: egno-tensor-categories p.282
Convention: `ω` is normalised, `ω g 1 h = 1`, as every class contains such a cocycle; then the unit isomorphisms and the tensor structure of the identification with `C` stay. -/
def cocycleTwist : TensorCat.GradedExtension C G where
  total := twistTotal E hω
  isFusion :=
    haveI := E.isFusion.toIsMultitensor
    { toIsMultitensor := Grading.Twist.isMultitensor E.grading ω hω.1
      toIsSemisimple := E.isFusion.toIsSemisimple
      enoughProjectives := E.isFusion.enoughProjectives
      finite_simples := E.isFusion.finite_simples
      unit_end := E.isFusion.unit_end }
  grading := twistGrading E hω
  isFaithful := E.isFaithful
  ι := E.ι
  ιMonoidal := twistMonoidal E hω
  ι_isTensorFunctor := E.ι_isTensorFunctor
  ι_isEquivalence := E.ι_isEquivalence

end Published2.GradedExtension
