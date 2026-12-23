import Canon.Published2.Coinduced.Transpose

/-!
# Tests for the adjunction of restriction and coinduction
-/

namespace Published2.Coinduced.TransposeTests

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open Published2.SimplicialGroup

universe u

variable {H G : SSet.{u}} [GrpObj H] [GrpObj G] (φ : H ⟶ G) [IsMonHom φ]
  {X Y : SSet.{u}} [ModObj G X] [ModObj H Y]

/-- The counit of the adjunction: the value of a map at the unit of `G`. -/
def eval : (coinduced φ Y).toSSet ⟶ Y where
  app n := ↾fun f => f.1.app n (𝟙 n) (oneApp G n)
  naturality n m θ := by
    ext f
    refine Eq.trans ?_ (ihom_app_map_id f.1 θ (oneApp G n))
    rw [map_oneApp]
    exact congrArg (fun b => f.1.app m b (oneApp G m)) (Category.comp_id θ)

/-- The value of a map in the coinduced simplicial set is the value at the unit of a translate. -/
theorem app_eq_eval {n c : SimplexCategoryᵒᵖ} (f : (coinduced φ Y).toSSet.obj n) (b : n ⟶ c)
    (g : G.obj c) : f.1.app c b g = (eval φ).app c
      (smulApp G (coinduced φ Y).toSSet (invApp G g) ((coinduced φ Y).toSSet.map b f)) := by
  change f.1.app c b g =
    f.1.app c (b ≫ 𝟙 c) (mulApp G (invApp G (G.map (𝟙 c) (invApp G g))) (oneApp G c))
  rw [Category.comp_id, Functor.map_id_apply, invApp_invApp, mulApp_oneApp]

/-- The counit is `H`-equivariant. -/
theorem isModHom_eval :
    letI := Mod.scalarRestriction φ (coinduced φ Y).toSSet
    IsModHom H (eval (Y := Y) φ) := by
  let _ := Mod.scalarRestriction φ (coinduced φ Y).toSSet
  refine (isModHom_iff_smulApp H _ Y _).2 fun c h f => ?_
  refine Eq.trans ?_ (f.2 c (𝟙 c) (oneApp G c) h)
  change f.1.app c (𝟙 c) (mulApp G (invApp G (G.map (𝟙 c) (φ.app c h))) (oneApp G c)) = _
  rw [Functor.map_id_apply, mulApp_oneApp, app_invApp, oneApp_mulApp]

/-- The adjoint map is `G`-equivariant. -/
theorem isModHom_transpose (q : X ⟶ Y) (hq) : IsModHom G (transpose φ q hq) := by
  refine (isModHom_iff_smulApp G X _ _).2 fun n γ x => ?_
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext g
  change q.app c (smulApp G X (invApp G g) (X.map b (smulApp G X γ x))) =
    q.app c (smulApp G X (invApp G (mulApp G (invApp G (G.map b γ)) g)) (X.map b x))
  rw [map_smulApp, invApp_mulApp_rev, invApp_invApp, mulApp_smulApp]

/-- The adjoint map followed by the counit is the given map. -/
theorem transpose_eval (q : X ⟶ Y) (hq) : transpose φ q hq ≫ eval φ = q := by
  ext n x
  change q.app n (smulApp G X (invApp G (oneApp G n)) (X.map (𝟙 n) x)) = q.app n x
  rw [invApp_oneApp, oneApp_smulApp, Functor.map_id_apply]

/-- The adjoint map is the only `G`-equivariant map with this property. -/
theorem eq_transpose (q : X ⟶ Y) (hq) (r : X ⟶ (coinduced φ Y).toSSet) [IsModHom G r]
    (h : r ≫ eval φ = q) : r = transpose φ q hq := by
  subst h
  ext n x
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext g
  refine (app_eq_eval φ (r.app n x) b g).trans (congrArg ((eval φ).app c) ?_)
  exact (congrArg (smulApp G _ (invApp G g)) (congrArg (fun f => f x) (r.naturality b)).symm).trans
    ((isModHom_iff_smulApp G X _ r).1 inferInstance c (invApp G g) (X.map b x)).symm

/-- For the counit itself the adjoint map is the identity. -/
theorem transpose_eval_eq_id : transpose φ (eval (Y := Y) φ) (isModHom_eval φ) = 𝟙 _ :=
  (eq_transpose φ _ _ (𝟙 _) (Category.id_comp _)).symm

end Published2.Coinduced.TransposeTests
