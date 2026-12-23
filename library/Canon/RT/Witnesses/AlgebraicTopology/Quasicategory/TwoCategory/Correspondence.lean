import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Functor.Currying

open CategoryTheory Bicategory

namespace RT.Witnesses.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence

variable (C : Type) [SmallCategory C]

/-- The cylinder `[1] × C` as an object of `Cat`. -/
abbrev cyl : Cat.{0, 0} := Cat.of (Fin 2 × C)

/-- The inclusion `C → [1] × C` at the vertex `i`. -/
def incl (i : Fin 2) : Cat.of C ⟶ cyl C := (Prod.sectR i C).toCatHom

/-- The natural transformation `ι₀ → ι₁` induced by `0 → 1`. -/
def unitTrans : incl C 0 ⟶ incl C 1 :=
  ⟨{  app x := ((homOfLE (by decide) : (0 : Fin 2) ⟶ 1), 𝟙 x)
      naturality _ _ g := Prod.ext (Subsingleton.elim _ _)
        ((Category.comp_id g).trans (Category.id_comp g).symm) }⟩

variable {C}

/-- The curried form of a functor out of the cylinder, an arrow of `Fun(C, D)`. -/
abbrev curried {D : Cat.{0, 0}} (f : cyl C ⟶ D) : ComposableArrows (C ⥤ D) 1 :=
  Functor.curry.obj (f.toFunctor : Fin 2 × C ⥤ D)

/-- `f ↦ u ▷ f` is faithful. -/
instance faithful (D : Cat.{0, 0}) : (intervalPrecomp (unitTrans C) D).Faithful where
  map_injective {f g} η η' h := by
    have h₀ := congrArg (fun φ => φ.left.toNatTrans) h
    have h₁ := congrArg (fun φ => φ.right.toNatTrans) h
    ext ⟨i, x⟩
    fin_cases i
    · exact congrArg (fun θ => NatTrans.app θ x) h₀
    · exact congrArg (fun θ => NatTrans.app θ x) h₁

/-- `f ↦ u ▷ f` is full: a morphism of arrows is a morphism of the curried functors. -/
instance full (D : Cat.{0, 0}) : (intervalPrecomp (unitTrans C) D).Full where
  map_surjective {f g} φ := by
    let θ : curried f ⟶ curried g :=
      ComposableArrows.homMk₁ φ.left.toNatTrans φ.right.toNatTrans (by
        ext x
        exact (congrArg (fun θ => NatTrans.app θ x) (congrArg Cat.Hom₂.toNatTrans φ.w)).symm)
    refine ⟨⟨Functor.fullyFaithfulCurry.preimage θ⟩, ?_⟩
    have hθ := Functor.fullyFaithfulCurry.map_preimage θ
    ext x
    · exact NatTrans.congr_app (NatTrans.congr_app hθ 0) x
    · exact NatTrans.congr_app (NatTrans.congr_app hθ 1) x

/-- The functor `[1] × C → D` of an arrow `α : F₀ → F₁` of `Fun(C, D)`. -/
abbrev uncurried {D : Cat.{0, 0}} (α : Arrow (Cat.of C ⟶ D)) : cyl C ⟶ D :=
  (Functor.uncurry.obj (ComposableArrows.mk₁ α.hom.toNatTrans)).toCatHom

/-- `f ↦ u ▷ f` is essentially surjective: an arrow `α` is `u ▷ uncurried α`. -/
instance essSurj (D : Cat.{0, 0}) : (intervalPrecomp (unitTrans C) D).EssSurj where
  mem_essImage α := ⟨uncurried α, ⟨Arrow.isoMk
    (Cat.Hom.isoMk (NatIso.ofComponents (fun x => Iso.refl _) (fun {X _} g => by
      change (((ComposableArrows.mk₁ α.hom.toNatTrans).map (𝟙 (0 : Fin 2))).app X ≫
        ((ComposableArrows.mk₁ α.hom.toNatTrans).obj 0).map g) ≫ 𝟙 _ =
          𝟙 _ ≫ α.left.toFunctor.map g
      erw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
        Category.comp_id])))
    (Cat.Hom.isoMk (NatIso.ofComponents (fun x => Iso.refl _) (fun {X _} g => by
      change (((ComposableArrows.mk₁ α.hom.toNatTrans).map (𝟙 (1 : Fin 2))).app X ≫
        ((ComposableArrows.mk₁ α.hom.toNatTrans).obj 1).map g) ≫ 𝟙 _ =
          𝟙 _ ≫ α.right.toFunctor.map g
      erw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
        Category.comp_id])))
    (by
      ext x
      change 𝟙 _ ≫ α.hom.toNatTrans.app x =
        (α.hom.toNatTrans.app x ≫ α.right.toFunctor.map (𝟙 x)) ≫ 𝟙 _
      erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id,
        Category.id_comp])⟩⟩

/-- `f ↦ u ▷ f : Fun([1] × C, D) → Arrow(Fun(C, D))` is an equivalence. -/
instance isEquivalence (D : Cat.{0, 0}) : (intervalPrecomp (unitTrans C) D).IsEquivalence where

variable (C)

/-- `[1] ⊗ C = [1] × C` in `Cat`: the cylinder with the natural transformation `ι₀ → ι₁`
induced by `0 → 1` (Gaitsgory–Rozenblyum, §6.1.3: in `Cat`, `[1] ⊗ C` is `[1] × C`). -/
def intervalTensorCat : IntervalTensor (Cat.of C) where
  obj := cyl C
  ι₀ := incl C 0
  ι₁ := incl C 1
  unit := unitTrans C
  isEquivalence D := (intervalPrecomp (unitTrans C) D).asEquivalence.core.isEquivalence_functor

/-- `[1] ⊗ [1]` in `Cat`: the square `[1] × [1]`, with `u` the natural transformation from the
bottom edge `{0} × [1]` to the top edge `{1} × [1]` (Gaitsgory–Rozenblyum, §6.1.3). -/
def intervalTensorCatFinTwo : IntervalTensor (Cat.of (Fin 2)) :=
  intervalTensorCat (Fin 2)

end RT.Witnesses.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence
