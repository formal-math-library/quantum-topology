/-
Tests of the functor of maximal Picard subgroupoids.
-/
import Canon.HigherCat.PicardSubgroupoid.Sanity
import Canon.Lemmas.Links2.HigherCat.PicardPart
import Canon.Published2.PicardPart

/-!
# Tests of the functor of maximal Picard subgroupoids

* A symmetric monoidal functor and its restriction to the Picard parts commute with the inclusions,
  and the restriction is the only map that does.
* The spaces of objects of the Picard parts of the targets are the Γ-spaces
  `CobordismProgram.picardGammaSpace`.
* For the natural numbers under addition, of which only `0` is invertible, the zero map and the
  identity have the same restriction; for the integers they do not.
* On morphisms it is the restriction to the Picard subgroupoids.
-/



namespace Published2.PicardPartSanity

open CategoryTheory Simplicial Opposite HigherCat HigherCat.PicardSubgroupoidSanity
open HigherCat.InvertibleTheorySanity HigherCat.NUpleSimplicialSpace

universe u

variable {n : ℕ}

/-- On objects the functor is the maximal Picard subgroupoid. -/
theorem picardPart_obj (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    (picardPart n).obj A = picardSubgroupoid A :=
  rfl

/-- The restriction of a symmetric monoidal functor commutes with the inclusions. -/
theorem picardPart_map_inclusion {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ B) :
    (picardPart n).map F ≫ picardSubgroupoid.inclusion B = picardSubgroupoid.inclusion A ≫ F :=
  rfl

/-- The restriction is the only map of Picard parts that commutes with the inclusions. -/
theorem eq_picardPart_map {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ B)
    (G : picardSubgroupoid A ⟶ picardSubgroupoid B)
    (h : G ≫ picardSubgroupoid.inclusion B = picardSubgroupoid.inclusion A ≫ F) :
    G = (picardPart n).map F :=
  (existsUnique_comp_inclusion_eq_inclusion_comp A F).unique h (picardPart_map_inclusion F)

/-- The space of objects of the Picard part of a target, with its tensor product, is the Γ-space of
its invertible objects and morphisms. -/
theorem picardPart_evaluation (n : ℕ) :
    (ObjectProperty.ι _ : (CobordismProgram.Target.{u} n).carrier ⥤ _) ⋙ picardPart n ⋙
        (Functor.whiskeringRight _ _ _).obj
          ((evaluation (Fin n → SimplexCategory)ᵒᵖ SSet.{u}).obj (op (zeroIndex n))) =
      CobordismProgram.picardGammaSpace n :=
  rfl

/-- The zero map of the natural numbers is the identity on the Picard part, which is `0` alone. -/
theorem picardPart_map_zero_nat (n : ℕ) :
    (picardPart n).map ((gammaConst n).map (AddCommMonCat.ofHom (0 : ℕ →+ ℕ))) = 𝟙 _ := by
  refine (eq_picardPart_map _ (𝟙 _) ?_).symm
  ext k m Δ s
  refine funext fun β => ?_
  have h := (isInvertibleObj_gammaConst_iff ℕ _).1
    ((s.2 (SegalGamma.segalMorphism k β) (SimplexCategory.const ⦋0⦌ Δ.unop 0)).1
      fun i => SimplexCategory.const ⦋0⦌ (m.unop i) 0)
  exact Nat.isAddUnit_iff.1 ((congrArg IsAddUnit (congrFun (gammaConst_map_segalMorphism k β
    (show Fin k → ℕ from s.1) m (op ⦋0⦌)) 0)).mp h)

/-- The zero map of the integers is not the identity on the Picard part, which is everything. -/
theorem picardPart_map_zero_int (n : ℕ) :
    (picardPart n).map ((gammaConst n).map (AddCommMonCat.ofHom (0 : ℤ →+ ℤ))) ≠ 𝟙 _ := by
  intro h
  obtain ⟨y, hy⟩ := (mem_range_objMap_inclusion_gammaConst_iff ℤ
    (gammaConst.ofElement n _ 1)).2 (AddGroup.isAddUnit _)
  have h1 := congrArg (fun G => objMap ((G ≫ picardSubgroupoid.inclusion _).app (1 : ℕ)) y) h
  have h2 : (0 : ℤ) = 1 := congrFun (h1.trans hy) 0
  omega

/-- On morphisms the functor is the restriction to the maximal Picard subgroupoids. -/
theorem picardPart_map_eq {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ B) :
    (picardPart n).map F = picardSubgroupoid.map F :=
  picardPart_map F

end Published2.PicardPartSanity
