import Canon.Published2.HomotopyFixedPoints.FixedPoints
import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.Links2.SimplicialGroup.OneVertex

/-!
# Tests for the fixed points of a simplicial set with an action of a simplicial group
-/

namespace Published2.HomotopyFixedPoints.FixedPointsTests

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open homotopyFixedPoints (universalSpace)

universe u

section General

variable (G X : SSet.{u}) [MonObj G] [ModObj G X]

/-- The fixed points are the equivariant maps out of a point with the trivial action, a map being
given by its value. -/
theorem mem_fixedPoints_iff {n : SimplexCategoryᵒᵖ} (a : ((ihom (𝟙_ SSet.{u})).obj X).obj n) :
    letI : ModObj G (𝟙_ SSet.{u}) := Mod.scalarRestriction (toUnit G) (𝟙_ SSet.{u})
    a.app n (𝟙 n) PUnit.unit ∈ (fixedPoints G X).obj n ↔
      a ∈ (equivariantHom G (𝟙_ SSet.{u}) X).obj n := by
  have h (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) :
      X.map b (a.app n (𝟙 n) PUnit.unit) = a.app c b PUnit.unit :=
    (ihom_app_map_id a b PUnit.unit).symm
  refine ⟨fun ha c b g _ => ?_, fun ha c b g => ?_⟩
  · exact (h c b).symm.trans ((ha c b g).symm.trans (congrArg (smulApp G X g) (h c b)))
  · rw [h]
    exact (ha c b g PUnit.unit).symm

end General

section Discrete

variable (Γ S : Type u) [Group Γ] [MulAction Γ S]

/-- For a discrete group acting on a set these are the fixed points of the action. -/
theorem mem_fixedPoints_discrete {n : SimplexCategoryᵒᵖ} (s : S) :
    discreteSSet.ofPoint n s ∈ (fixedPoints (discreteSSet Γ) (discreteSSet S)).obj n ↔
      s ∈ MulAction.fixedPoints Γ S :=
  ⟨fun h g => h n (𝟙 n) g, fun h _ _ g => h g⟩

/-- A discrete group with more than one element has no fixed point on its universal space. -/
theorem fixedPoints_universalSpace [Nontrivial Γ] :
    fixedPoints (discreteSSet Γ) (universalSpace (discreteSSet Γ)) = ⊥ := by
  ext n x
  refine ⟨fun hx => ?_, False.elim⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  have h := hx n (𝟙 n) (discreteSSet.ofPoint n g)
  rw [Functor.map_id_apply] at h
  exact hg (universalSpace_free (discreteSSet Γ) _ x h)

end Discrete

section OneVertex

open SimplicialGroup

variable (A : Type u) [CommGroup A]

/-- The classifying space of a commutative group has one vertex. -/
theorem oneVertex_subsingleton : Subsingleton ((oneVertex A) _⦋0⦌) :=
  ⟨fun x y => Subtype.ext (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact x.2.trans y.2.symm)⟩

/-- The vertices of the group do not suffice: a simplicial group with one vertex and more than one
edge acts on itself by multiplication, and its vertex is fixed by the vertex of the group but is no
fixed point. -/
theorem oneVertex_notMem [Nontrivial A] (x : (oneVertex A) _⦋0⦌) :
    letI := ModObj.regular (oneVertex A)
    x ∉ (fixedPoints (oneVertex A) (oneVertex A)).obj (op ⦋0⦌) := by
  intro hx
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  have h := hx (op ⦋1⦌) (⦋1⦌.const ⦋0⦌ 0).op ⟨fun i => if i = 0 then 1 else a, if_pos rfl⟩
  exact ha (mul_eq_right.1 (congrFun (congrArg Subtype.val h) 1))

end OneVertex

end Published2.HomotopyFixedPoints.FixedPointsTests
