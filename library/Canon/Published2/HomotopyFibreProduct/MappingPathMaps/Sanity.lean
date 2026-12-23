/-
Tests for `Canon.Published2.HomotopyFibreProduct.MappingPathMaps`.
-/
import Canon.Published2.HomotopyFibreProduct.MappingPathMaps
import Canon.HigherCat.HomotopyFiberProduct.Sanity
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.Links2.HomotopyFibreProduct.InvertiblePaths

/-!
# Tests for the maps of the mapping path space

* The mapping path space factors `f` as a levelwise weak homotopy equivalence, by constant paths,
  followed by the end point map; the projection to the source is a retraction of the former.
* The end point map is a levelwise Kan fibration of diagrams of Kan complexes.
* The homotopy fibre over a point is the fibre of the end point map over this point.
* The pairs of a projection and an end point that occur are those of a point `x` and a point `z`
  with a path from the image of `x` to `z`.
* In a level with a Kan complex as target the mapping path space consists of the invertible paths.
-/

namespace Published2.MappingPathMapsSanity

universe u

open CategoryTheory Simplicial Opposite HigherCat HomotopyFibreProduct
open HomotopicalAlgebra SSet.modelCategoryQuillen

variable {J : Type*} [Category J] {X Z : J ⥤ SSet.{u}}

/-- The map `f` is the composite of a map to the mapping path space, given by constant paths, with
the end point map.  The former is a section of the projection to the source, and it is a weak
homotopy equivalence in each level. -/
theorem exists_section_source (f : X ⟶ Z) : ∃ s : X ⟶ mappingPathSpace f,
    s ≫ mappingPathSpace.source f = 𝟙 X ∧ s ≫ mappingPathSpace.endpoint f = f ∧
      ∀ j, IsWeakEquivalence (s.app j) := by
  refine ⟨{ app := fun j => hoPullback.lift (a := 𝟙 (X.obj j)) (b := f.app j) (f := f.app j)
              (g := 𝟙 (Z.obj j)) (by simp)
            naturality := fun j j' φ => ?_ }, ?_, ?_, fun j => ?_⟩
  · refine hoPullback.hom_ext ?_ ?_ ?_ <;>
      simp [mappingPathSpace, levelwise, hoPullbackFunctor, pathSpace.const_map]
  · ext j : 2
    exact hoPullback.lift_fst (f := f.app j) (g := 𝟙 (Z.obj j)) (by simp)
  · ext j : 2
    exact hoPullback.lift_snd (f := f.app j) (g := 𝟙 (Z.obj j)) (by simp)
  · exact isWeakEquivalence_hoPullback_lift_id (f.app j)

/-- For diagrams of Kan complexes the end point map is a Kan fibration in each level. -/
theorem fibration_endpoint (f : X ⟶ Z) (j : J) [SSet.KanComplex (X.obj j)]
    [SSet.KanComplex (Z.obj j)] : Fibration ((mappingPathSpace.endpoint f).app j) :=
  fibration_hoPullback_snd (f.app j) (𝟙 (Z.obj j))

/-- The homotopy fibre over a point `z` is the fibre of the end point map over `z`. -/
theorem isPullback_incl (f : X ⟶ Z) (z : (Functor.const J).obj Δ[0] ⟶ Z) :
    IsPullback (homotopyFibre.incl f z) (levelwise.snd f z) (mappingPathSpace.endpoint f) z :=
  .of_forall_isPullback_app fun j =>
    isPullback_hoPullback_map_snd_of_eq (z.app j) (f.app j) (𝟙 (Z.obj j)) (by simp)

/-- A point `x` and a point `z` belong to one point of the mapping path space, as its projection and
its end point, exactly when there is a path from the image of `x` to `z`. -/
theorem exists_source_endpoint_iff (f : X ⟶ Z) (j : J) (x : (X.obj j) _⦋0⦌) (z : (Z.obj j) _⦋0⦌) :
    (∃ v : ((mappingPathSpace f).obj j) _⦋0⦌,
      ((mappingPathSpace.source f).app j).app _ v = x ∧
        ((mappingPathSpace.endpoint f).app j).app _ v = z) ↔
      Nonempty (SSet.Edge ((f.app j).app _ x) z) :=
  exists_vertex_hoPullback_iff (f.app j) (𝟙 (Z.obj j)) x z

/-- In a level with a Kan complex as target the mapping path space is that of the invertible paths,
with the same starts and ends. -/
theorem exists_iso_invertiblePaths (f : X ⟶ Z) (j : J) [SSet.KanComplex (Z.obj j)] :
    ∃ e : (mappingPathSpace f).obj j ≅ Export.mappingPathSpace (f.app j),
      e.hom ≫ Export.mappingPathSpace.start (f.app j) = (mappingPathSpace.source f).app j ∧
        e.hom ≫ Published3.InvertiblePathSpace.finish (f.app j) =
          (mappingPathSpace.endpoint f).app j :=
  HomotopyFibreProductLemmas.exists_iso_mappingPathSpace (f.app j)

end Published2.MappingPathMapsSanity
