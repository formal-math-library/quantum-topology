/-
Proof that the Lagrangian algebras of a Drinfeld centre classify module categories.
-/
import Canon.TensorCat.GappedBoundary.Statements
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.TensorCat.FullCentre.Existence
import Canon.Lemmas.TensorCat.FullCentre.Surjective
import Canon.Lemmas.TensorCat.FullCentre.Unique
import Canon.Lemmas.TensorCat.FullCentre.UniversalProperty

/-!
# Lagrangian algebras in a Drinfeld centre classify module categories: proof

The theorem `TensorCat.fullCentre_classifies_moduleCategories_proved` is assembled from the
lemmas on full centres: existence with the dimension, invariance and injectivity, and the
action of every connected étale algebra of the centre on an indecomposable module category.
-/

universe v u u₂

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The Drinfeld centre of a fusion category is a non-degenerate braided fusion category of
dimension the square of that of the category; every indecomposable finite semisimple module
category has a full centre, unique up to isomorphism of algebras, and it is Lagrangian; module
categories are equivalent exactly when their full centres are isomorphic; every Lagrangian
algebra is a full centre.

Route: the published proof (Davydov–Müger–Nikshych–Ostrik, Proposition 4.8) takes the algebra `R(1)`
of a surjective central functor, which is connected étale by its Lemma 3.5 and of dimension
`FPdim Z(C) / FPdim C^*_M` by its Lemma 3.11, here `TensorCat.exists_separableAlgebra_of_surjective`
and `TensorCat.FPdimCat_eq_mul_FPdim_of_surjective` in
`TensorCat.FullCentre.exists_isCounit_condensable`; it uses Schauenburg's equivalence
`Z(C) ≅ Z(C^*_M)`, here `TensorCat.DoubleCentralizer.isBraidedEquivalent_center_moduleEnd_mop`, and
the dimension and non-degeneracy of the centre, here `TensorCat.DrinfeldCenter.FPdimCat_eq_sq` and
`TensorCat.DrinfeldCenter.hasTrivialMugerCenter_of_isFusion`. Departures: the published proof gets
the bijection from braided equivalences of `Z(C)` with centres of fusion categories. These
correspond to Lagrangian algebras by its Corollary 4.1 and its section on the central functor, and
to indecomposable module categories by two theorems of Etingof, Nikshych and Ostrik (Theorem 3.1 of
*Weakly group-theoretical and solvable fusion categories* and Theorem 1.1 of *Fusion categories and
homotopy theory*). Neither correspondence is used here. Injectivity comes from a transfer of natural
transformations (`TensorCat.FullCentre.IsCounit.isModuleEquivalent`); for surjectivity a Lagrangian
`L` acts on the right modules of a connected summand of its underlying algebra
(`TensorCat.FullCentre.exists_isActing`), and the algebra map to the full centre is an isomorphism
by the equality of dimensions (`TensorCat.FullCentre.exists_isCounit_of_lagrangian`). -/
theorem fullCentre_classifies_moduleCategories_proved [IsFusion k C] :
    (∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C)),
      DrinfeldCenter.IsInherited k C) ∧
    ∀ [Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)],
      DrinfeldCenter.IsInherited k C →
    ∃ _ : IsFusion k (DrinfeldCenter C),
      HasTrivialMugerCenter (DrinfeldCenter C) ∧
      FPdimCat k (DrinfeldCenter C) = FPdimCat k C ^ 2 ∧
      (∀ (M : Type u₂) [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
        [IsModuleCategory k C M] [IsFiniteAbelian k M] [IsSemisimple M],
        IsIndecomposableModuleCategory C M →
          (∃ L : Mon (DrinfeldCenter C), IsFullCentre C M L.X) ∧
          (∀ L : Mon (DrinfeldCenter C), IsFullCentre C M L.X → IsLagrangianAlgebra k L.X) ∧
          ∀ L L' : Mon (DrinfeldCenter C), IsFullCentre C M L.X → IsFullCentre C M L'.X →
            Nonempty (L ≅ L')) ∧
      (∀ (M : Type u₂) [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
        [IsModuleCategory k C M] [IsFiniteAbelian k M] [IsSemisimple M]
        (N : Type u₂) [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
        [IsModuleCategory k C N] [IsFiniteAbelian k N] [IsSemisimple N],
        IsIndecomposableModuleCategory C M → IsIndecomposableModuleCategory C N →
          ∀ L L' : Mon (DrinfeldCenter C), IsFullCentre C M L.X → IsFullCentre C N L'.X →
            (Nonempty (L ≅ L') ↔ IsModuleEquivalent k C M N)) ∧
      ∀ L : Mon (DrinfeldCenter C), IsLagrangianAlgebra k L.X →
        ∃ (M : Type max u v) (_ : Category.{v} M) (_ : Preadditive M) (_ : Linear k M)
          (_ : MonoidalLeftAction C M),
          IsModuleCategory k C M ∧ IsFiniteAbelian k M ∧ IsSemisimple M ∧
            IsIndecomposableModuleCategory C M ∧ IsFullCentre C M L.X := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  refine ⟨⟨inferInstance, inferInstance, DrinfeldCenter.isInherited k C⟩, ?_⟩
  intro P Lin h
  obtain rfl := h.preadditive_eq
  obtain rfl := h.linear_eq
  have hZ : IsFusion k (DrinfeldCenter C) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  refine ⟨hZ, DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance,
    DrinfeldCenter.FPdimCat_eq_sq k, ?_, ?_, ?_⟩
  · intro M _ _ _ _ _ _ _ hM
    have := preservesFiniteColimits_actionLeft (C := C) (M := M)
    refine ⟨?_, fun L hL => ?_, fun L L' hL hL' => ?_⟩
    · obtain ⟨L, _, e, he, -⟩ := FullCentre.exists_isCounit_condensable k C M hM
      exact ⟨Mon.mk L, (isFullCentre_iff_exists_isCounit k L).2 ⟨e, he⟩⟩
    · obtain ⟨e, he⟩ := (isFullCentre_iff_exists_isCounit k L.X).1 hL
      exact ⟨he.isCondensable hM, he.FPdim_sq_eq hM⟩
    · obtain ⟨e, he⟩ := (isFullCentre_iff_exists_isCounit k L.X).1 hL
      obtain ⟨e', he'⟩ := (isFullCentre_iff_exists_isCounit k L'.X).1 hL'
      obtain ⟨f, hf, -⟩ := he.exists_iso he'
      exact ⟨Mon.mkIso' f⟩
  · intro M _ _ _ _ _ _ _ N _ _ _ _ _ _ _ hM hN L L' hL hL'
    have := preservesFiniteColimits_actionLeft (C := C) (M := M)
    have := preservesFiniteColimits_actionLeft (C := C) (M := N)
    obtain ⟨e, he⟩ := (isFullCentre_iff_exists_isCounit k L.X).1 hL
    refine ⟨fun ⟨f⟩ => ?_, fun ⟨F, _, _, _, _⟩ => ?_⟩
    · obtain ⟨e', he'⟩ := (isFullCentre_iff_exists_isCounit k L'.X).1 hL'
      let g : L.X ≅ L'.X := ⟨f.hom.hom, f.inv.hom, congrArg Mon.Hom.hom f.hom_inv_id,
        congrArg Mon.Hom.hom f.inv_hom_id⟩
      have : IsMonHom g.hom := f.hom.isMonHom_hom
      exact he.isModuleEquivalent he' g
    · obtain ⟨e', he'⟩ :=
        (isFullCentre_iff_exists_isCounit k L'.X).1 (hL'.of_isEquivalence F)
      obtain ⟨f, hf, -⟩ := he.exists_iso he'
      exact ⟨Mon.mkIso' f⟩
  · intro L hL
    obtain ⟨B, _, _, e, hex, hfin, hss, hind, he⟩ :=
      FullCentre.exists_isCounit_of_lagrangian k L.X hL.1 hL.2
    exact ⟨CategoryTheory.RightMod C B, inferInstance, inferInstance, inferInstance,
      inferInstance, hex.toIsModuleCategory, hfin, hss, hind,
      (isFullCentre_iff_exists_isCounit k L.X).2 ⟨e, he⟩⟩

end TensorCat
