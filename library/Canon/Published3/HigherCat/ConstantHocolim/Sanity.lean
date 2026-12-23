import Canon.HigherCat.HomotopyColimit.Sanity
import Canon.Published3.HigherCat.ConstantHocolim

/-!
# Tests for the homotopy colimit of a constant diagram

* The comparison is an isomorphism, and it is natural in the value of the diagram.
* Its first component is the projection to the value; on the copy of the value at an object `j` the
  comparison is the identity together with the constant chain at `j`.
* On a category with one morphism the projection to the value is an isomorphism; on a group with two
  elements it is not.
-/

namespace Published3.ConstantHocolimSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial HigherCat
open HigherCat.homotopyColimit

variable (J : Type u) [SmallCategory J] (K : SSet.{u})

/-- The comparison is the one of the tests of the homotopy colimit. -/
theorem eq_constComparison :
    constantHocolimComparison J K = BorelHomotopyColimitSanity.constComparison K :=
  rfl

/-- The first component is the projection of the homotopy colimit to the value. -/
theorem comparison_fst : constantHocolimComparison J K ≫ fst K (nerve J) = toConst K :=
  rfl

/-- The comparison is bijective on simplices. -/
theorem comparison_bijective (k : SimplexCategoryᵒᵖ) :
    Function.Bijective ((constantHocolimComparison J K).app k) := by
  have := BorelHomotopyColimitSanity.isIso_constComparison (J := J) K
  rw [← eq_constComparison] at this
  exact (isIso_iff_bijective _).1 inferInstance

/-- The comparison is an isomorphism. -/
theorem isIso_comparison : IsIso (constantHocolimComparison J K) :=
  BorelHomotopyColimitSanity.isIso_constComparison K

/-- On the copy of the value at `j`, a simplex goes to itself and to the constant chain at `j`. -/
theorem ι_comparison (j : J) (k : SimplexCategoryᵒᵖ) (x : K.obj k) :
    (constantHocolimComparison J K).app k ((ι ((Functor.const J).obj K) j).app k x) =
      (x, (Functor.const _).obj j) :=
  rfl

/-- The comparison is natural in the value. -/
theorem comparison_naturality {K' : SSet.{u}} (f : K ⟶ K') :
    (homotopyColimit J).map ((Functor.const J).map f) ≫ constantHocolimComparison J K' =
      constantHocolimComparison J K ≫ f ▷ nerve J :=
  rfl

/-- On a category with one object and one morphism the projection to the value is bijective. -/
theorem bijective_toConst_punit (k : SimplexCategoryᵒᵖ) :
    Function.Bijective ((toConst (J := Discrete PUnit) K).app k) := by
  refine ((?_ : Function.Bijective Prod.fst).comp
    (comparison_bijective (Discrete PUnit) K k) :)
  exact ⟨fun a b h => Prod.ext h (Functor.punit_ext' _ _), fun x =>
    ⟨(x, (Functor.const _).obj ⟨PUnit.unit⟩), rfl⟩⟩

/-- On the category of a group with two elements the projection to the value is not injective: the
homotopy colimit of a point is the classifying space of the group, which has two edges. -/
theorem not_injective_toConst_group :
    ¬ Function.Injective ((toConst (J := SingleObj (Multiplicative (ZMod 2))) (𝟙_ SSet)).app
      (Opposite.op ⦋1⦌)) := fun h => by
  let G := Multiplicative (ZMod 2)
  let g : SingleObj.star G ⟶ SingleObj.star G := Multiplicative.ofAdd 1
  have hsurj := (comparison_bijective (SingleObj G) (𝟙_ SSet) (Opposite.op ⦋1⦌)).2
  obtain ⟨c, hc⟩ := hsurj (PUnit.unit, ComposableArrows.mk₁ (𝟙 (SingleObj.star G)))
  obtain ⟨d, hd⟩ := hsurj (PUnit.unit, ComposableArrows.mk₁ g)
  have hcd : c = d := h rfl
  have e : ComposableArrows.mk₁ (𝟙 (SingleObj.star G)) = ComposableArrows.mk₁ g :=
    congrArg Prod.snd (hc.symm.trans (hcd ▸ hd))
  have e' : (1 : G) = Multiplicative.ofAdd 1 :=
    congrArg (fun F : ComposableArrows (SingleObj G) 1 => (F.hom : G)) e
  exact absurd e' (by decide)

end Published3.ConstantHocolimSanity
