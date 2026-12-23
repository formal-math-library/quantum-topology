/-
Tests for the description of the slice over a vertex by simplices.
-/
import Canon.Export.Higher.SliceForget
import Canon.Published3.InfinityCat.SliceSimplices

/-!
# Tests for `Published3.sliceToSimplices`

* It is an isomorphism of simplicial sets.
* It commutes with the projections to `C`: the face of the simplex that leaves out the last vertex
  is the image of the simplex of the slice.
-/

namespace Published3.SliceSimplicesSanity

open CategoryTheory MonoidalCategory Limits Simplicial Opposite AugmentedSimplexCategory

universe u

variable {C : SSet.{u}} {x : C _⦋0⦌}

/-- A simplicial set with the trivial augmentation, as a presheaf on `Δ₊`. -/
noncomputable abbrev aug (X : SSet.{u}) : AugmentedSimplexCategoryᵒᵖ ⥤ Type u :=
  equivAugmentedSimplicialObject.inverse.obj ((SimplicialObject.trivAugmentation _).obj X)

/-- The map from an object of `Δ₊` to `[0]`. -/
def toPoint (b : AugmentedSimplexCategory) : b ⟶ WithInitial.of ⦋0⦌ :=
  match b with
  | WithInitial.of y => (SimplexCategory.const y ⦋0⦌ 0 : y ⟶ ⦋0⦌)
  | WithInitial.star => WithInitial.starInitial.to _

instance (b : AugmentedSimplexCategory) : Subsingleton (b ⟶ WithInitial.of ⦋0⦌) := by
  cases b
  · exact inferInstanceAs (Subsingleton (_ ⟶ ⦋0⦌))
  · exact inferInstanceAs (Subsingleton PUnit)

/-- The simplex of the slice over `x` that a simplex with last vertex `x` gives. -/
noncomputable def ofSimplex {n : SimplexCategoryᵒᵖ} (σ : (simplicesOver x).obj n) :
    (SSet.sliceOverVertex x).obj n :=
  let s : (aug C).obj (op (WithInitial.of n.unop ⊗ WithInitial.of ⦋0⦌)) := σ.1
  ⟨{ app b := ↾fun _ => (aug C).map (WithInitial.of n.unop ◁ toPoint b.unop).op s
     naturality b b' g := by
       ext τ
       have h : WithInitial.of n.unop ◁ toPoint b'.unop =
           WithInitial.of n.unop ◁ g.unop ≫ WithInitial.of n.unop ◁ toPoint b.unop := by
         rw [← MonoidalCategory.whiskerLeft_comp, Subsingleton.elim (g.unop ≫ _) _]
       change (aug C).map (WithInitial.of n.unop ◁ toPoint b'.unop).op s =
         (aug C).map (WithInitial.of n.unop ◁ g.unop).op
           ((aug C).map (WithInitial.of n.unop ◁ toPoint b.unop).op s)
       rw [h, op_comp, Functor.map_comp_apply] }, by
    rintro ⟨b | _⟩ τ
    · have h : inr (WithInitial.of n.unop) (WithInitial.of b) ≫
          WithInitial.of n.unop ◁ toPoint (WithInitial.of b) =
            toPoint (WithInitial.of b) ≫ inr (WithInitial.of n.unop) (WithInitial.of ⦋0⦌) := by
        rw [← id_tensorHom, inr_comp_tensorHom]
      change (aug C).map (inr (WithInitial.of n.unop) (WithInitial.of b)).op
        ((aug C).map (WithInitial.of n.unop ◁ toPoint (WithInitial.of b)).op s) = _
      rw [← Functor.map_comp_apply, ← op_comp, h, op_comp, Functor.map_comp_apply]
      exact congrArg (C.map (SimplexCategory.const b ⦋0⦌ 0).op) σ.2
    · exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)⟩

/-- Property: the simplices of the slice over `x` are the simplices of `C` with last vertex `x`. -/
theorem bijective_sliceToSimplices (x : C _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((sliceToSimplices x).app n) := by
  refine Function.bijective_iff_has_inverse.2 ⟨ofSimplex, fun η => ?_, fun σ => ?_⟩
  · refine Subtype.ext (NatTrans.ext (funext fun b => ConcreteCategory.hom_ext _ _ fun τ => ?_))
    refine (NatTrans.naturality_apply η.1 (toPoint b.unop).op
      (SSet.stdSimplex.obj₀Equiv.symm 0)).symm.trans (congrArg _ ?_)
    rcases b with ⟨b | _⟩
    · exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
    · exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
  · let s : (aug C).obj (op (WithInitial.of n.unop ⊗ WithInitial.of ⦋0⦌)) := σ.1
    refine Subtype.ext ?_
    change (aug C).map (WithInitial.of n.unop ◁ toPoint (WithInitial.of ⦋0⦌)).op s = s
    rw [Subsingleton.elim (toPoint (WithInitial.of ⦋0⦌)) (𝟙 _), MonoidalCategory.whiskerLeft_id]
    exact Functor.map_id_apply (aug C) _ _

/-- Property: the slice over `x` is isomorphic to the simplices over `x`. -/
theorem isIso_sliceToSimplices (x : C _⦋0⦌) : IsIso (sliceToSimplices x) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((sliceToSimplices x).app n) :=
    (isIso_iff_bijective _).2 (bijective_sliceToSimplices x n)
  exact NatIso.isIso_of_isIso_app _

/-- Property: without its last vertex the simplex is the image of the simplex of the slice under the
projection to `C`. -/
theorem map_sliceToSimplices {n : SimplexCategoryᵒᵖ} (η : (SSet.sliceOverVertex x).obj n) :
    C.map (inl' n.unop ⦋0⦌).op ((sliceToSimplices x).app n η).1 =
      (Export.sliceOverVertexForget x).app n η := by
  let i : (WithInitial.star : AugmentedSimplexCategory) ⟶ WithInitial.of ⦋0⦌ :=
    WithInitial.starInitial.to _
  let s : (aug C).obj (op (WithInitial.of n.unop ⊗ WithInitial.of ⦋0⦌)) :=
    η.1.app (op (WithInitial.of ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm 0)
  refine (Functor.map_comp_apply (aug C) (WithInitial.of n.unop ◁ i).op
    (ρ_ (WithInitial.of n.unop)).inv.op s).trans (congrArg _ ?_)
  refine (NatTrans.naturality_apply η.1 i.op (SSet.stdSimplex.obj₀Equiv.symm 0)).symm.trans
    (congrArg _ ?_)
  exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)

end Published3.SliceSimplicesSanity
