import Canon.Bridge.Proofs.HigherCat.Cells.Triangle
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularCore

/-!
# Globular parts of spaces of morphisms

A simplex over given vertices in the first direction is globular as soon as it is globular in the
slice.  So the globular part of a space of morphisms of an uple space maps to the space of morphisms
of the globular part, over the inclusions, and strict triangles over three objects are globular
as soon as they are globular in their slice.

## Main definitions and results

* `BraidedDualizability.BrTensModel.homLift`, `homLift_mapHom`
* `BraidedDualizability.BrTensModel.mem_globular_of_tri`
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat Canon Canon.MultiSimplicialSpace

namespace BraidedDualizability.BrTensModel

variable {n : ℕ} {X : MultiSimplicialSpace.{u} (n + 1)}

/-- Images along composable operators compose. -/
theorem map_app_map_app {m : ℕ} (Z : NUpleSimplicialSpace.{u} m) {a b c : Fin m → SimplexCategory}
    (r : b ⟶ a) (s : c ⟶ b) {d : SimplexCategoryᵒᵖ} (z : (Z.obj (op a)).obj d) :
    (Z.map s.op).app d ((Z.map r.op).app d z) = (Z.map (s ≫ r).op).app d z := by
  rw [op_comp, Z.map_comp]
  rfl

/-- A simplex in the slice whose vertices in the first direction are degenerate is globular when
it is globular in the slice. -/
theorem mem_globular_cons {a : SimplexCategory} {κ : MultiSimplex n} {d : SimplexCategoryᵒᵖ}
    {σ : (X.obj (op ((MultiSimplex.cons n).obj (a, κ)))).obj d}
    (hv : ∀ θ : ⦋0⦌ ⟶ a, ∃ x : (X.obj (op (zeroIndex (n + 1)))).obj d,
      (X.map (HigherCat.toZero ((MultiSimplex.cons n).obj (⦋0⦌, κ))).op).app d x =
        ((X.slice.map θ.op).app (op κ)).app d σ)
    (hs : σ ∈ (globularSubcomplex (X.slice.obj (op a)) (op κ)).obj d) :
    σ ∈ (globularSubcomplex X (op ((MultiSimplex.cons n).obj (a, κ)))).obj d := by
  intro i j f hj
  induction i using Fin.cases with
  | zero =>
    obtain ⟨x, hx⟩ := hv (SimplexCategory.const ⦋0⦌ a ((f 0).toOrderHom 0))
    have hg : f = (fun l => Fin.cases (SimplexCategory.const (j 0) ⦋0⦌ 0) (fun l => f l.succ) l :
          j ⟶ (MultiSimplex.cons n).obj (⦋0⦌, κ)) ≫
        (MultiSimplex.cons n).map ((SimplexCategory.const ⦋0⦌ a ((f 0).toOrderHom 0), 𝟙 κ) :
          ((⦋0⦌, κ) : SimplexCategory × MultiSimplex n) ⟶ (a, κ)) := funext fun l => by
      induction l using Fin.cases with
      | zero =>
        refine SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun (v : Fin ((j 0).len + 1)) => ?_))
        have hv0 : v = 0 := Fin.ext (by have := v.isLt; have : (j 0).len = 0 := hj; omega)
        subst hv0
        rfl
      | succ l => exact (Category.comp_id _).symm
    have hx' : (X.map f.op).app d σ = (X.map (HigherCat.toZero j).op).app d x := by
      rw [hg, ← map_app_map_app X]
      refine (congrArg _ hx.symm).trans ((map_app_map_app X _ _ x).trans ?_)
      exact congrArg (fun t : _ ⟶ _ => (X.map t.op).app d x) (hom_zeroIndex_ext _ _)
    rw [hx', map_app_map_app X]
    exact congrArg (fun t : _ ⟶ _ => (X.map t.op).app d x) (hom_zeroIndex_ext _ _)
  | succ i =>
    let j' : MultiSimplex n := fun l => j l.succ
    let g : j ⟶ (MultiSimplex.cons n).obj (a, j') :=
      fun l => Fin.cases (f 0) (fun l => 𝟙 (j l.succ)) l
    let h : ((a, j') : SimplexCategory × MultiSimplex n) ⟶ (a, κ) := (𝟙 a, fun l => f l.succ)
    have hg : f = g ≫ (MultiSimplex.cons n).map h := funext fun l => by
      induction l using Fin.cases with
      | zero => exact (Category.comp_id (f 0)).symm
      | succ l => exact (Category.id_comp (f l.succ)).symm
    have hc : collapseAfter i.succ j ≫ g = g ≫ (MultiSimplex.cons n).map
        ((𝟙 a, collapseAfter i j') : ((a, j') : SimplexCategory × MultiSimplex n) ⟶ (a, j')) :=
      funext fun l => by
      induction l using Fin.cases with
      | zero =>
        show (if i.succ < 0 then _ else _) ≫ f 0 = f 0 ≫ 𝟙 a
        rw [if_neg (Fin.not_lt_zero _)]
        exact (Category.id_comp _).trans (Category.comp_id _).symm
      | succ l =>
        show (if i.succ < l.succ then _ else _) ≫ 𝟙 (j l.succ) =
          𝟙 (j l.succ) ≫ (if i < l then _ else _)
        simp only [Fin.succ_lt_succ_iff]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
    have hs' := hs i j' h.2 hj
    rw [hg, ← map_app_map_app X, map_app_map_app X g, hc, ← map_app_map_app X]
    exact congrArg _ hs'

/-- A simplex of the slice with a vertex among the degenerate images of an object. -/
theorem exists_of_mem_ofSimplex {x : X.Object} {κ : MultiSimplex n} {d : SimplexCategoryᵒᵖ}
    {τ : ((X.slice.obj (op ⦋0⦌)).obj (op κ)).obj d}
    (h : τ ∈ (SSet.Subcomplex.ofSimplex (objectSimplex x κ)).obj d) :
    ∃ x' : (X.obj (op (zeroIndex (n + 1)))).obj d,
      (X.map (HigherCat.toZero ((MultiSimplex.cons n).obj (⦋0⦌, κ))).op).app d x' = τ := by
  obtain ⟨g, hg⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 h
  refine ⟨(X.obj _).map g.op x, Eq.trans ?_ hg⟩
  exact NatTrans.naturality_apply (X.map _) g.op x

/-- A globular morphism between objects is globular in the space. -/
theorem mem_globular_of_hom {x y : X.Object} {κ : MultiSimplex n} {d : SimplexCategoryᵒᵖ}
    {σ : ((X.slice.obj (op ⦋1⦌)).obj (op κ)).obj d} (hσ : σ ∈ (homSubcomplex x y κ).obj d)
    (hs : (⟨σ, hσ⟩ : ((Hom x y).obj (op κ)).obj d) ∈
      (globularSubcomplex (Hom x y) (op κ)).obj d) :
    σ ∈ (globularSubcomplex X (op ((MultiSimplex.cons n).obj (⦋1⦌, κ)))).obj d := by
  refine mem_globular_cons (fun θ => ?_) fun i j f hj => congrArg Subtype.val (hs i j f hj)
  have hθ : θ = SimplexCategory.δ 1 ∨ θ = SimplexCategory.δ 0 := by
    obtain h | h := Fin.exists_fin_two.1 ⟨θ.toOrderHom 0, rfl⟩
    · left
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v => ?_))
      fin_cases v
      exact h
    · right
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v => ?_))
      fin_cases v
      exact h
  obtain rfl | rfl := hθ
  · exact exists_of_mem_ofSimplex hσ.1
  · exact exists_of_mem_ofSimplex hσ.2

variable (x y : MultiSimplicialSpace.Object (globularObj X))

/-- The globular part of a space of morphisms, in the slice of the globular part. -/
def homLiftSlice :
    globularObj (Hom (x.map (globularι X)) (y.map (globularι X))) ⟶
      (MultiSimplicialSpace.slice (globularObj X)).obj (op ⦋1⦌) where
  app _ :=
    { app := fun _ => ↾fun σ => ⟨σ.1.1, mem_globular_of_hom σ.1.2 σ.2⟩
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- An element of the globular part lies on an object iff it does in the space. -/
theorem mem_ofSimplex_objectSimplex {κ : MultiSimplex n} {d : SimplexCategoryᵒᵖ}
    (τ : (((MultiSimplicialSpace.slice (globularObj X)).obj (op ⦋0⦌)).obj (op κ)).obj d)
    (h : τ.1 ∈ (SSet.Subcomplex.ofSimplex (objectSimplex (x.map (globularι X)) κ)).obj d) :
    τ ∈ (SSet.Subcomplex.ofSimplex (objectSimplex x κ)).obj d := by
  obtain ⟨g, hg⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 h
  exact (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨g, Subtype.ext hg⟩

/-- The globular part of a space of morphisms maps to the space of morphisms of the globular
part. -/
def homLift : globularObj (Hom (x.map (globularι X)) (y.map (globularι X))) ⟶ Hom x y :=
  liftHom (homLiftSlice x y) x y fun _ _ σ =>
    ⟨mem_ofSimplex_objectSimplex x _ σ.1.2.1, mem_ofSimplex_objectSimplex y _ σ.1.2.2⟩

/-- The lift lies over the inclusion. -/
theorem homLift_mapHom : homLift x y ≫ mapHom (globularι X) x y = globularι _ := rfl

/-- A globular triangle over three objects is globular in the space. -/
theorem mem_globular_of_tri {x y z : X.Object} {κ : MultiSimplex n} {d : SimplexCategoryᵒᵖ}
    {σ : ((X.slice.obj (op ⦋2⦌)).obj (op κ)).obj d} (hσ : σ ∈ (triSubcomplex x y z κ).obj d)
    (hs : (⟨σ, hσ⟩ : ((triSpace x y z).obj (op κ)).obj d) ∈
      (globularSubcomplex (triSpace x y z) (op κ)).obj d) :
    σ ∈ (globularSubcomplex X (op ((MultiSimplex.cons n).obj (⦋2⦌, κ)))).obj d := by
  refine mem_globular_cons (fun θ => ?_) fun i j f hj => congrArg Subtype.val (hs i j f hj)
  have key : ∀ (i : Fin 3) (ν : ⦋0⦌ ⟶ ⦋1⦌),
      ((X.slice.map (ν ≫ SimplexCategory.δ i).op).app (op κ)).app d σ =
        ((X.slice.map ν.op).app (op κ)).app d (((faceMap X i).app (op κ)).app d σ) := fun i ν => by
    rw [op_comp, Functor.map_comp]
    rfl
  have hθ : θ = SimplexCategory.δ 1 ≫ SimplexCategory.δ 2 ∨
      θ = SimplexCategory.δ 0 ≫ SimplexCategory.δ 2 ∨
      θ = SimplexCategory.δ 0 ≫ SimplexCategory.δ 0 := by
    rcases Fin.exists_fin_succ.1 ⟨θ.toOrderHom 0, rfl⟩ with h | ⟨v, h⟩
    · exact Or.inl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun w => by
        fin_cases w; exact h)))
    · obtain h' | h' := Fin.exists_fin_two.1 ⟨v, rfl⟩
      · exact Or.inr (Or.inl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun w => by
          fin_cases w; rw [h'] at h; exact h))))
      · exact Or.inr (Or.inr (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun w => by
          fin_cases w; rw [h'] at h; exact h))))
  obtain rfl | rfl | rfl := hθ
  · rw [key]; exact exists_of_mem_ofSimplex hσ.1.1
  · rw [key]; exact exists_of_mem_ofSimplex hσ.1.2
  · rw [key]; exact exists_of_mem_ofSimplex hσ.2.1.2

/-- An object of the globular part. -/
def globularObject {m : ℕ} {Z : MultiSimplicialSpace.{u} m} (c : Z.Object) :
    MultiSimplicialSpace.Object (globularObj Z) :=
  ⟨c, fun i j f _ => by
    exact (map_app_map_app Z f _ c).trans
      (congrArg (fun t : _ ⟶ _ => (Z.map t.op).app _ c) (hom_zeroIndex_ext _ _))⟩

end BraidedDualizability.BrTensModel

end
