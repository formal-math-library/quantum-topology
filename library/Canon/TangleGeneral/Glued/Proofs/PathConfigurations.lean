import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.TangleGeneral.Fibration.Trivial
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Canon.TangleGeneral.Glued.Proofs.SectionsPullback

/-!
# Configurations with a path from their values

Configurations over `T` with values in a Kan complex are enlarged by a path starting at the value;
the new value is the end of the path.  The projection forgetting the path is a trivial fibration,
and the values together with the projection are a fibration.  A section of the configurations with
a homotopy of its values is a section of the enlarged configurations with the final values.

## Main definitions

* `TangleGeneral.Glued.withPaths β`, `pathEndValue β`: configurations with paths and their values.
* `TangleGeneral.Glued.pathSection`: the sections given by sections and homotopies of values.
* `TangleGeneral.Glued.constPathCaps`: caps on the values give caps on the ends of constant paths.

## Main results

* `TangleGeneral.Glued.rlp_withPaths_fst`: forgetting paths is a trivial fibration.
* `TangleGeneral.Glued.pathSection_value`: the values of these sections.
* `TangleGeneral.Glued.isWeakEquivalence_constPathCaps`: capped configurations are unchanged.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat (pathSpace)
open Canon (componentsSubcomplex componentsLift)

noncomputable section

namespace TangleGeneral.Glued

variable {T Y₀ Y₁ M A : SSet.{0}} {ρ : Y₀ ⟶ T} {ρ₁ : Y₁ ⟶ T}

/-- Configurations with a path starting at their value. -/
abbrev withPaths (β : Y₀ ⟶ M) : SSet.{0} :=
  pullback β (pathSpace.ev M 0)

/-- Forgetting the path. -/
abbrev withPathsFst (β : Y₀ ⟶ M) : withPaths β ⟶ Y₀ :=
  pullback.fst _ _

/-- The end of the path, as value. -/
abbrev pathEndValue (β : Y₀ ⟶ M) : withPaths β ⟶ M :=
  pullback.snd _ _ ≫ pathSpace.ev M 1

/-- Configurations with their constant paths. -/
def withConstPaths (β : Y₀ ⟶ M) : Y₀ ⟶ withPaths β :=
  pullback.lift (𝟙 Y₀) (β ≫ pathSpace.const M)
    (by rw [Category.id_comp, Category.assoc, pathSpace.const_ev, Category.comp_id])

/-- Constant paths are forgotten. -/
@[reassoc (attr := simp)]
theorem withConstPaths_fst (β : Y₀ ⟶ M) : withConstPaths β ≫ withPathsFst β = 𝟙 Y₀ :=
  pullback.lift_fst _ _ _

/-- Constant paths end at the value. -/
@[reassoc (attr := simp)]
theorem withConstPaths_pathEndValue (β : Y₀ ⟶ M) : withConstPaths β ≫ pathEndValue β = β := by
  rw [withConstPaths, pullback.lift_snd_assoc, Category.assoc, pathSpace.const_ev,
    Category.comp_id]

section Fibration

variable [SSet.KanComplex M] (β : Y₀ ⟶ M)

/-- An end of paths in a Kan complex is a fibration. -/
theorem fibration_pathSpace_ev (i : Fin 2) : Fibration (pathSpace.ev M i) := by
  have := HigherCat.fibration_lift_pathSpace_ev M
  have := HigherCat.fibration_fst M M
  have := HigherCat.fibration_snd M M
  fin_cases i
  · exact (lift_fst (pathSpace.ev M 0) (pathSpace.ev M 1)) ▸ inferInstanceAs
      (Fibration (lift (pathSpace.ev M 0) (pathSpace.ev M 1) ≫ fst M M))
  · exact (lift_snd (pathSpace.ev M 0) (pathSpace.ev M 1)) ▸ inferInstanceAs
      (Fibration (lift (pathSpace.ev M 0) (pathSpace.ev M 1) ≫ snd M M))

/-- **Forgetting paths is a trivial fibration.** -/
theorem rlp_withPaths_fst : (MorphismProperty.monomorphisms SSet.{0}).rlp (withPathsFst β) := by
  have := fibration_pathSpace_ev (M := M) 0
  exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback β _).flip
    (rlp_monomorphisms_of_isWeakEquivalence (HigherCat.isWeakEquivalence_pathSpace_ev M 0))

/-- Forgetting paths is a fibration. -/
theorem fibration_withPaths_fst : Fibration (withPathsFst β) := by
  have := fibration_pathSpace_ev (M := M) 0
  exact Canon.fibration_pullback_fst β _

/-- Configurations with paths form a Kan complex. -/
theorem kanComplex_withPaths [SSet.KanComplex Y₀] : SSet.KanComplex (withPaths β) :=
  have := fibration_withPaths_fst β
  isFibrant_of_fibration (withPathsFst β)

/-- **The configuration and the end of its path are a fibration.** -/
theorem fibration_lift_pathEndValue : Fibration (lift (withPathsFst β) (pathEndValue β)) := by
  have := HigherCat.fibration_lift_pathSpace_ev M
  have ht : IsPullback (β ▷ M) (fst Y₀ M) (fst M M) β :=
    IsPullback.mk' (whiskerRight_fst β M)
      (fun _ φ φ' h₁ h₂ ↦ hom_ext _ _ h₂ (by simpa using congrArg (· ≫ snd M M) h₁))
      fun _ u v huv ↦ ⟨lift v (u ≫ snd M M), by ext1 <;> simp [huv], lift_fst _ _⟩
  have sq : IsPullback (pullback.snd _ _) (lift (withPathsFst β) (pathEndValue β))
      (lift (pathSpace.ev M 0) (pathSpace.ev M 1)) (β ▷ M) := by
    refine IsPullback.of_bot ?_ ?_ ht
    · rw [lift_fst, lift_fst]
      exact (IsPullback.of_hasPullback β _).flip
    · ext1
      · simp [pullback.condition]
      · simp
  exact (SSet.modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.of_isPullback sq
    ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))

/-- The end of the path is a fibration on configurations forming a Kan complex. -/
theorem fibration_pathEndValue [SSet.KanComplex Y₀] : Fibration (pathEndValue β) := by
  have := fibration_lift_pathEndValue β
  have := HigherCat.fibration_snd Y₀ M
  exact lift_snd (withPathsFst β) (pathEndValue β) ▸
    inferInstanceAs (Fibration (lift (withPathsFst β) (pathEndValue β) ≫ snd Y₀ M))

end Fibration

section Sections

variable (T) in
/-- The paths of a homotopy of families, point by point. -/
def pathsOfHomotopy (H : A ⊗ Δ[1] ⟶ (ihom T).obj M) : A ⟶ (ihom T).obj (pathSpace M) :=
  curry (curry (lift (snd Δ[1] (T ⊗ A) ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _)) ≫
    uncurry H))

/-- The ends of the paths of a homotopy. -/
theorem pathsOfHomotopy_ev (H : A ⊗ Δ[1] ⟶ (ihom T).obj M) (i : Fin 2) :
    pathsOfHomotopy T H ≫ (ihom T).map (pathSpace.ev M i) =
      lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H := by
  refine uncurry_injective ?_
  rw [pathsOfHomotopy, uncurry_natural_right, uncurry_curry, pathSpace.comp_ev, uncurry_curry,
    uncurry_natural_left, ← Category.assoc]
  refine congrArg (· ≫ uncurry H) ?_
  ext1
  · simp [pathSpace.incl]
  · ext1 <;> simp [pathSpace.incl, SSet.comp_const]

variable {β : Y₀ ⟶ M} (v : A ⟶ sectionSpace ρ) (h : A ⟶ (ihom T).obj (pathSpace M))
  (w : v ≫ sectionSpaceι ρ ≫ (ihom T).map β = h ≫ (ihom T).map (pathSpace.ev M 0))

/-- **A section with paths from its values**: the section of configurations with paths. -/
def pathSection : A ⟶ sectionSpace (withPathsFst β ≫ ρ) :=
  (isPullback_sectionSpace (IsPullback.of_hasPullback β (pathSpace.ev M 0)) (π := _ ≫ ρ) rfl).lift
    v h w

/-- Forgetting the paths gives the section. -/
@[reassoc (attr := simp)]
theorem pathSection_map : pathSection v h w ≫ sectionSpaceMap (withPathsFst β) rfl = v :=
  IsPullback.lift_fst _ _ _ _

/-- The paths of the section. -/
@[reassoc (attr := simp)]
theorem pathSection_paths :
    pathSection v h w ≫ sectionSpaceι _ ≫ (ihom T).map (pullback.snd β (pathSpace.ev M 0)) = h :=
  IsPullback.lift_snd _ _ _ _

/-- **The values of a section with paths** are the ends of the paths. -/
theorem pathSection_value :
    pathSection v h w ≫ sectionSpaceι _ ≫ (ihom T).map (pathEndValue β) =
      h ≫ (ihom T).map (pathSpace.ev M 1) := by
  rw [Functor.map_comp, ← reassoc_of% pathSection_paths v h w]

/-- Configurations with paths are natural in the configurations. -/
abbrev withPathsMap (a : Y₁ ⟶ Y₀) (β : Y₀ ⟶ M) : withPaths (a ≫ β) ⟶ withPaths β :=
  pullback.map _ _ _ _ a (𝟙 _) (𝟙 _) (by simp) (by simp)

/-- Forgetting paths is natural. -/
@[reassoc]
theorem withPathsMap_fst (a : Y₁ ⟶ Y₀) (β : Y₀ ⟶ M) :
    withPathsMap a β ≫ withPathsFst β = withPathsFst (a ≫ β) ≫ a :=
  pullback.lift_fst _ _ _

/-- The ends of paths are natural. -/
@[reassoc]
theorem withPathsMap_pathEndValue (a : Y₁ ⟶ Y₀) (β : Y₀ ⟶ M) :
    withPathsMap a β ≫ pathEndValue β = pathEndValue (a ≫ β) := by
  rw [withPathsMap, pullback.map, pullback.lift_snd_assoc, Category.comp_id]

/-- Sections with paths are natural in the sections and the configurations. -/
theorem pathSection_withPathsMap {B : SSet.{0}} {ι : B ⟶ A} {a : Y₁ ⟶ Y₀} (ha : a ≫ ρ = ρ₁)
    {v₁ : B ⟶ sectionSpace ρ₁} (hι : v₁ ≫ sectionSpaceMap a ha = ι ≫ v)
    {h₁ : B ⟶ (ihom T).obj (pathSpace M)} (hh : ι ≫ h = h₁)
    (w₁ : v₁ ≫ sectionSpaceι ρ₁ ≫ (ihom T).map (a ≫ β) = h₁ ≫ (ihom T).map (pathSpace.ev M 0)) :
    pathSection v₁ h₁ w₁ ≫ sectionSpaceMap (withPathsMap a β)
        (by rw [withPathsMap_fst_assoc, ha]) = ι ≫ pathSection v h w := by
  refine (isPullback_sectionSpace (IsPullback.of_hasPullback β (pathSpace.ev M 0))
    (π := _ ≫ ρ) rfl).hom_ext ?_ ?_
  · refine pullback.hom_ext ?_ (toUnit_unique _ _)
    simp only [Category.assoc, sectionSpaceMap_ι, sectionSpaceMap_ι_assoc, ← Functor.map_comp,
      pullback.lift_fst]
    rw [Functor.map_comp, ← sectionSpaceMap_ι_assoc (withPathsFst (a ≫ β)) rfl,
      pathSection_map_assoc, ← sectionSpaceMap_ι a ha, reassoc_of% hι,
      ← sectionSpaceMap_ι (withPathsFst β) rfl, pathSection_map_assoc]
  · simp only [Category.assoc, sectionSpaceMap_ι_assoc, ← Functor.map_comp,
      pullback.lift_snd, Category.comp_id]
    rw [pathSection_paths, pathSection_paths, hh]

end Sections

section Caps

variable {K E : SSet.{0}} (β : Y₀ ⟶ M) (κ : K ⟶ M)

/-- Caps on the values are caps on the ends of constant paths. -/
def constPathCaps : pullback β κ ⟶ pullback (pathEndValue β) κ :=
  pullback.map _ _ _ _ (withConstPaths β) (𝟙 _) (𝟙 _) (by simp) (by simp)

/-- Constant paths are forgotten under caps. -/
@[reassoc]
theorem constPathCaps_fst :
    constPathCaps β κ ≫ pullback.fst _ _ ≫ withPathsFst β = pullback.fst β κ := by
  simp [constPathCaps, pullback.map, pullback.lift_fst_assoc]

variable [SSet.KanComplex M] [SSet.KanComplex Y₀] [Fibration κ]

/-- **Capped configurations with paths** are weakly equivalent to capped configurations. -/
theorem isWeakEquivalence_constPathCaps : Canon.IsWeakEquivalence (constPathCaps β κ) := by
  have := kanComplex_withPaths β
  have := Canon.fibration_pullback_fst (pathEndValue β) κ
  have hs : Canon.IsWeakEquivalence (withConstPaths β) :=
    (Canon.IsWeakEquivalence.comp_iff_left
      (Canon.IsWeakEquivalence.of_rlp (rlp_withPaths_fst β))).1
        ((withConstPaths_fst β).symm ▸ .id _)
  refine Canon.IsWeakEquivalence.of_isPullback hs (p := pullback.fst (pathEndValue β) κ)
    (c := pullback.fst β κ) (IsPullback.of_right (h₁₂ := pullback.snd _ _) (v₁₃ := κ)
      (h₂₂ := pathEndValue β) ?_ ?_ (IsPullback.of_hasPullback _ κ).flip)
  · rw [constPathCaps, pullback.map, pullback.lift_snd, Category.comp_id,
      withConstPaths_pathEndValue]
    exact (IsPullback.of_hasPullback β κ).flip
  · simp [constPathCaps, pullback.map, pullback.lift_fst]

end Caps

end TangleGeneral.Glued
