import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.GraphGrading
import Canon.RepresentationTheory.Soergel.Diagrammatic.GraphCategory.Generators

/-!
# The category of graphs as a graded model of the Soergel calculus

For a Demazure surjective realization, the category of graphs with its generators satisfies the laws
of the Soergel calculus, and its morphisms are graded by the degree of graphs.

## Main definitions

* `ComplementaryLemmas.GraphCategory.model`: the category of graphs as a model of the calculus.
* `ComplementaryLemmas.GraphCategory.grading`: its grading.
-/

noncomputable section

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization

universe u v w

namespace ComplementaryLemmas.GraphCategory

variable {B : Type u} {M : CoxeterMatrix B} {k : Type v} {h : Type w} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]
  (P : M.Realization k h) {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- The category of graphs of a Demazure surjective realization, with its generators, as a model of
the Soergel calculus. Unlike other models it has no other morphisms than combinations of graphs and
no other relations than those of the calculus.
See more: Elias–Williamson, *Soergel calculus*, Definition 5.2. -/
def model (hd : P.IsDemazureSurjective) : P.DiagrammaticHeckeModel cs where
  C := GraphCategory P cs
  gens := generators P cs
  root_surjective s := (hd s).1
  obj_iso X := ⟨X.word, ⟨eqToIso (GraphModel.ext_word (foldr_obj_word P cs X.word).symm)⟩⟩
  box_injective := GraphModel.box_injective hd
  unit := GraphModel.unit_eq
  unit' := GraphModel.unit_eq'
  counit := GraphModel.counit_eq
  counit' := GraphModel.counit_eq'
  assoc := GraphModel.assoc_eq
  coassoc := GraphModel.coassoc_eq
  frobenius := GraphModel.frobenius_eq
  needle := GraphModel.needle_eq
  barbell := GraphModel.barbell_eq
  forcing := GraphModel.forcing_eq hd
  multiColour J hJ hfin _ _ hx hy _ _ c ls hls hzero :=
    GraphModel.multiColour_eq hd J hJ hfin hx hy c ls hls hzero

/-- The grading of the category of graphs by the degree of graphs: dots have degree `1`, trivalent
vertices `-1`, `2m`-valent vertices `0` and linear forms `2`.
See more: Elias–Williamson, *Soergel calculus*, Definition 5.2. -/
def grading (hd : P.IsDemazureSurjective) : (model P cs hd).Grading where
  deg := homogeneous
  id_mem := GraphModel.id_mem
  comp_mem := GraphModel.comp_mem
  isInternal := GraphModel.isInternal_homogeneous
  tensor_mem := GraphModel.tensor_mem
  associator_mem := GraphModel.associator_mem
  unitors_mem := GraphModel.unitors_mem
  box_mem := GraphModel.box_mem
  startDot_mem s := (GraphModel.isClass_startDot s).mem_homogeneous
  endDot_mem s := (GraphModel.isClass_endDot s).mem_homogeneous
  merge_mem s := (GraphModel.isClass_merge s).mem_homogeneous
  split_mem s := (GraphModel.isClass_split s).mem_homogeneous
  vertex_mem s t hst hm := (GraphModel.isClass_vertex s t hst hm).mem_homogeneous

end ComplementaryLemmas.GraphCategory
