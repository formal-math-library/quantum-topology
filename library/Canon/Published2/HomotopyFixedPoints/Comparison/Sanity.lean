import Canon.Published2.HomotopyFixedPoints.Comparison
import Canon.Lemmas.HigherCat.Equivariant

/-!
# Tests for the map from fixed points to homotopy fixed points
-/

namespace Published2.HomotopyFixedPoints.ComparisonTests

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open homotopyFixedPoints (universalSpace)

universe u

/-- There is only one simplicial operator from vertices to the simplices of a given dimension. -/
theorem hom_eq {c : SimplexCategoryᵒᵖ} (b b' : op ⦋0⦌ ⟶ c) : b = b' :=
  Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)

section General

variable (G X : SSet.{u}) [GrpObj G] [ModObj G X]

/-- The comparison map is the restriction of equivariant maps along the map from the universal
space to a point. -/
theorem comparison_apply {n : SimplexCategoryᵒᵖ} (a : ((ihom (𝟙_ SSet.{u})).obj X).obj n)
    (ha : a.app n (𝟙 n) PUnit.unit ∈ (fixedPoints G X).obj n) (c : SimplexCategoryᵒᵖ) (b : n ⟶ c)
    (p : (universalSpace G).obj c) :
    ((comparison G X).app n ⟨_, ha⟩).1.app c b p = a.app c b ((toUnit (universalSpace G)).app c p) :=
  (ihom_app_map_id a b PUnit.unit).symm

/-- The point underlying the homotopy fixed point of a fixed point is the fixed point itself. -/
theorem comparison_forget :
    comparison G X ≫ homotopyFixedPoints.forget G X = (fixedPoints G X).ι := by
  ext n x
  exact (homotopyFixedPoints.forget_app_apply G X n ((comparison G X).app n x)).trans
    (Functor.map_id_apply X n x.1)

/-- Homotopy fixed points are the same as equivariant maps from the universal space. -/
theorem exists_unique_toMap (f : universalSpace G ⟶ X) :
    IsModHom G f ↔ ∃! r : (homotopyFixedPoints G X) _⦋0⦌, toMap r = f := by
  constructor
  · intro hf
    refine ⟨⟨_, (ofNatTrans_mem_equivariantHom_iff G _ X f _).2 hf⟩, rfl, fun r hr => ?_⟩
    subst hr
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    exact congrArg (r.1.app c) (hom_eq b _)
  · rintro ⟨r, rfl, -⟩
    exact (isModHom_iff_smulApp G _ X _).2 fun c g p => r.2 c _ g p

/-- The map of the homotopy fixed point of a fixed point is constant. -/
theorem toMap_comparison (x : (fixedPoints G X).toSSet _⦋0⦌) :
    toMap ((comparison G X).app _ x) = SSet.const x.1 := by
  ext c p
  rfl

/-- The point underlying a homotopy fixed point is the value of its map at the unit. -/
theorem toMap_unit (r : (homotopyFixedPoints G X) _⦋0⦌) :
    (toMap r).app _ (fun _ => oneApp G _) = (homotopyFixedPoints.forget G X).app _ r :=
  (congrArg (fun b => r.1.app _ b fun _ => oneApp G _) (hom_eq _ (𝟙 _))).trans
    (homotopyFixedPoints.forget_app_apply G X _ r).symm

end General

section Discrete

variable (Γ S : Type u) [Group Γ] [MulAction Γ S]

/-- For a discrete group acting on a set all homotopy fixed points come from fixed points. -/
theorem comparison_bijective (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((comparison (discreteSSet Γ) (discreteSSet S)).app n) := by
  constructor
  · intro x y h
    have := congrArg ((homotopyFixedPoints.forget (discreteSSet Γ) (discreteSSet S)).app n) h
    have e := comparison_forget (discreteSSet Γ) (discreteSSet S)
    have ex := congrArg (fun f => f.app n x) e
    have ey := congrArg (fun f => f.app n y) e
    exact Subtype.ext (ex.symm.trans (this.trans ey))
  · intro a
    obtain ⟨s, hs, h⟩ := (exists_homotopyFixedPoints_discreteSSet_iff Γ S a.1).1 ⟨a, rfl⟩
    refine ⟨⟨discreteSSet.ofPoint n s, fun _ _ g => hs g⟩, ?_⟩
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    exact (h c b p).symm

/-- The comparison map is not an equivalence in general: a group with more than one element has no
fixed point on its universal space, but this space has a homotopy fixed point, the identity. -/
theorem universalSpace_discrete [Nontrivial Γ] (n : SimplexCategoryᵒᵖ) :
    (fixedPoints (discreteSSet Γ) (universalSpace (discreteSSet Γ))).obj n = ∅ ∧
      ∃ r : (homotopyFixedPoints (discreteSSet Γ) (universalSpace (discreteSSet Γ))) _⦋0⦌,
        toMap r = 𝟙 _ := by
  constructor
  · refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
    have h := hx n (𝟙 n) (discreteSSet.ofPoint n g)
    rw [Functor.map_id_apply] at h
    exact hg (universalSpace_free (discreteSSet Γ) _ x h)
  · exact ((exists_unique_toMap _ _ (𝟙 (universalSpace (discreteSSet Γ)))).1
      inferInstance).exists

end Discrete

end Published2.HomotopyFixedPoints.ComparisonTests
