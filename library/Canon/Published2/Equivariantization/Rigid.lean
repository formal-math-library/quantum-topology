/-
The equivariantization of a rigid monoidal category is rigid.
-/
import Canon.Published2.Equivariantization.Dual

/-!
# Duality in an equivariantization

The dual of an equivariant object is its dual in the category of equivariant objects, with the
evaluation and the coevaluation of the given monoidal category. So the equivariantization of a
rigid monoidal category is rigid.

## Main definitions

* `Published2.Equivariantization.hasRightDual X`, `Published2.Equivariantization.hasLeftDual X`: the
  right and the left dual in the category of equivariant objects.
-/

noncomputable section

namespace Published2.Equivariantization

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {T : GroupAction G C}

private theorem map_evaluation {F : C ⥤ C} [F.Monoidal] {X Y : C} {a : F.obj X ⟶ X}
    {b : F.obj Y ⟶ Y} {e : X ⊗ Y ⟶ 𝟙_ C} (h : (a ⊗ₘ b) ≫ e = μ F X Y ≫ F.map e ≫ η F) :
    F.map e ≫ η F = (δ F X Y ≫ (a ⊗ₘ b)) ≫ e := by
  rw [Category.assoc, h, Functor.Monoidal.δ_μ_assoc]

private theorem map_coevaluation {F : C ⥤ C} [F.Monoidal] {X Y : C} {a : F.obj X ⟶ X}
    {b : F.obj Y ⟶ Y} {c : 𝟙_ C ⟶ X ⊗ Y} (h : (ε F ≫ F.map c ≫ δ F X Y) ≫ (a ⊗ₘ b) = c) :
    F.map c ≫ δ F X Y ≫ (a ⊗ₘ b) = η F ≫ c := by
  rw [← cancel_epi (ε F), Functor.Monoidal.ε_η_assoc, ← Category.assoc (F.map c),
    ← Category.assoc, h]

/-- The right dual of an equivariant object `X` in the monoidal category of equivariant objects, if
the underlying object of `X` has a right dual `X*` in `C`: it is `X*`, made equivariant by the
transposes of the inverses of the isomorphisms of `X` (`Published2.Equivariantization.rightDual`),
and its evaluation `X* ⊗ X ⟶ 𝟙` and coevaluation `𝟙 ⟶ X ⊗ X*` are those of `C`, which are morphisms
of equivariant objects. So every equivariant object has a right dual if every object of `C` has.

See more: dgno-braided-fusion-i p.40 -/
@[implicit_reducible]
def hasRightDual (X : Equivariant T) [HasRightDual X.obj] : HasRightDual X where
  rightDual := rightDual X
  exact :=
    { coevaluation' := ⟨η_ X.obj X.objᘁ, fun g =>
        let _ := Functor.Monoidal.mapExactPairing (T.F g) X.obj X.objᘁ
        map_coevaluation (ExactPairing.coevaluation_comp_rightMateIso (B := (T.F g).obj X.objᘁ)
          (B' := X.objᘁ) (X.u g))⟩
      evaluation' := ⟨ε_ X.obj X.objᘁ, fun g =>
        let _ := Functor.Monoidal.mapExactPairing (T.F g) X.obj X.objᘁ
        map_evaluation (ExactPairing.rightMateIso_comp_evaluation (B := (T.F g).obj X.objᘁ)
          (B' := X.objᘁ) (X.u g))⟩
      coevaluation_evaluation' :=
        Equivariant.hom_ext (ExactPairing.coevaluation_evaluation X.obj X.objᘁ)
      evaluation_coevaluation' :=
        Equivariant.hom_ext (ExactPairing.evaluation_coevaluation X.obj X.objᘁ) }

/-- The left dual of an equivariant object `X` in the monoidal category of equivariant objects, if
the underlying object of `X` has a left dual `*X` in `C`: it is `*X`, made equivariant by the
transposes of the inverses of the isomorphisms of `X` (`Published2.Equivariantization.leftDual`),
and its evaluation `X ⊗ *X ⟶ 𝟙` and coevaluation `𝟙 ⟶ *X ⊗ X` are those of `C`, which are morphisms
of equivariant objects. So every equivariant object has a left dual if every object of `C` has.

See more: dgno-braided-fusion-i p.40 -/
@[implicit_reducible]
def hasLeftDual (X : Equivariant T) [HasLeftDual X.obj] : HasLeftDual X where
  leftDual := leftDual X
  exact :=
    { coevaluation' := ⟨η_ (ᘁX.obj) X.obj, fun g =>
        let _ := Functor.Monoidal.mapExactPairing (T.F g) (ᘁX.obj) X.obj
        map_coevaluation (ExactPairing.coevaluation_comp_mateIso (A := (T.F g).obj (ᘁX.obj))
          (A' := ᘁX.obj) (X.u g))⟩
      evaluation' := ⟨ε_ (ᘁX.obj) X.obj, fun g =>
        let _ := Functor.Monoidal.mapExactPairing (T.F g) (ᘁX.obj) X.obj
        map_evaluation (ExactPairing.mateIso_comp_evaluation (A := (T.F g).obj (ᘁX.obj))
          (A' := ᘁX.obj) (X.u g))⟩
      coevaluation_evaluation' :=
        Equivariant.hom_ext (ExactPairing.coevaluation_evaluation (ᘁX.obj) X.obj)
      evaluation_coevaluation' :=
        Equivariant.hom_ext (ExactPairing.evaluation_coevaluation (ᘁX.obj) X.obj) }

end Published2.Equivariantization

end
