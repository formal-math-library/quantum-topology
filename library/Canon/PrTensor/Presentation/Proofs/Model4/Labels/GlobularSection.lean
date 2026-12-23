import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherCat.UnderlyingSegalCounit
import Canon.Lemmas.HigherCat.UnderlyingSegalIdempotent
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.HomSquare
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.LastIndex
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularCore

/-!
# The section of the underlying fold Segal space on globular spaces

For a strictly globular uple space the natural map from the underlying fold Segal space has a
natural section, by constant paths.  So the globular part of every uple space maps to its
underlying fold Segal space, naturally, over the inclusion.

## Main definitions and results

* `BraidedDualizability.BrTensModel.globularSection`
* `BraidedDualizability.BrTensModel.globularToUnderlying`, `globularToUnderlying_counit`
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.Bridge

namespace BraidedDualizability.BrTensModel

/-- A natural section of the natural map from the underlying fold Segal space on strictly
globular spaces. -/
structure GlobularSection (n : ℕ) where
  /-- The section. -/
  app : ∀ W : NUpleSimplicialSpace.{u} n, IsStrictlyGlobular W → (W ⟶ (underlyingSegal n).obj W)
  /-- It is a section. -/
  comp_counit : ∀ W hW, app W hW ≫ (underlyingSegalCounit n).app W = 𝟙 W
  /-- It is natural. -/
  naturality : ∀ {W W' : NUpleSimplicialSpace.{u} n} (hW : IsStrictlyGlobular W)
    (hW' : IsStrictlyGlobular W') (f : W ⟶ W'),
    f ≫ app W' hW' = app W hW ≫ (underlyingSegal n).map f

variable {n : ℕ}

section Step

variable (W : NUpleSimplicialSpace.{u} (n + 2)) (hW : IsStrictlyGlobular W)

/-- The degenerate vertices of the level `a`. -/
def globularVertices (a : SimplexCategoryᵒᵖ) :
    ((splitFirst (n + 1)).obj W).obj a ⟶
      ((vertexPowers (n + 1)).obj (((evaluation (Fin (n + 1) → SimplexCategory)ᵒᵖ SSet.{u}).obj
        (op (zeroIndex (n + 1))) ⋙ Functor.const _).obj
          (((splitFirst (n + 1)).obj W).obj (op ⦋0⦌)))).obj a :=
  ((vertexMaps (n + 1)).app ((splitFirst (n + 1)).obj W)).app a ≫
    ((vertexPowers (n + 1)).map (@inv _ _ _ _
      ((zeroDegeneracies (n + 1)).app (((splitFirst (n + 1)).obj W).obj (op ⦋0⦌))) hW.1)).app a

/-- The degenerate vertices are the vertices. -/
theorem globularVertices_comp (a : SimplexCategoryᵒᵖ) :
    𝟙 _ ≫ ((vertexMaps (n + 1)).app ((splitFirst (n + 1)).obj W)).app a =
      globularVertices W hW a ≫ ((vertexPowers (n + 1)).map
        ((zeroDegeneracies (n + 1)).app (((splitFirst (n + 1)).obj W).obj (op ⦋0⦌)))).app a := by
  have := hW.1
  rw [Category.id_comp, globularVertices, Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp,
    IsIso.inv_hom_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
  exact (Category.comp_id _).symm

/-- The level `a` in the step, by constant paths. -/
def toRestrictObjects (a : SimplexCategoryᵒᵖ) :
    ((splitFirst (n + 1)).obj W).obj a ⟶
      ((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj W)).obj a :=
  hoPullbackFunctor.lift (globularVertices_comp W hW a) ≫
    (restrictObjectsObjIso ((splitFirst (n + 1)).obj W) a).inv

/-- The level in the step lies over itself. -/
theorem toRestrictObjects_comp_ι (a : SimplexCategoryᵒᵖ) :
    toRestrictObjects W hW a ≫
      ((restrictObjectsι (n + 1)).app ((splitFirst (n + 1)).obj W)).app a = 𝟙 _ := by
  refine NatTrans.ext (funext fun k => ?_)
  refine (congrArg (_ ≫ ·) (restrictObjectsι_app_app_app _ a k)).trans ?_
  refine (congrArg (· ≫ _) (Category.comp_id _)).trans ?_
  exact hoPullback.lift_fst (congrArg (fun t => t.app k) (globularVertices_comp W hW a))

/-- The map to the step is natural in the level. -/
theorem toRestrictObjects_naturality {a b : SimplexCategoryᵒᵖ} (φ : a ⟶ b) :
    ((splitFirst (n + 1)).obj W).map φ ≫ toRestrictObjects W hW b =
      toRestrictObjects W hW a ≫
        ((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj W)).map φ := by
  refine NatTrans.ext (funext fun k => ?_)
  obtain ⟨hf, hg, e⟩ := restrictObjects_obj_map_app_eq ((splitFirst (n + 1)).obj W) φ k
  refine Eq.trans ?_ (congrArg ((toRestrictObjects W hW a).app k ≫ ·) e).symm
  refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans
    (Eq.trans ?_ (congrArg (· ≫ _) (Category.comp_id _)).symm)
  dsimp only [hoPullbackFunctor.lift]
  erw [hoPullback.comp_lift, hoPullback.lift_map]
  refine hoPullback.lift_congr _ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact congrArg (fun t => t.app k) (((vertexMaps (n + 1)).app ((splitFirst (n + 1)).obj W) ≫
      (vertexPowers (n + 1)).map (@inv _ _ _ _
        ((zeroDegeneracies (n + 1)).app
          (((splitFirst (n + 1)).obj W).obj (op ⦋0⦌))) hW.1)).naturality φ)

/-- The degenerate vertices are natural in the space. -/
theorem globularVertices_comp_map {W' : NUpleSimplicialSpace.{u} (n + 2)}
    (hW' : IsStrictlyGlobular W') (f : W ⟶ W') (a : SimplexCategoryᵒᵖ) :
    ((splitFirst (n + 1)).map f).app a ≫ globularVertices W' hW' a =
      globularVertices W hW a ≫ ((vertexPowers (n + 1)).map
        (((evaluation (Fin (n + 1) → SimplexCategory)ᵒᵖ SSet.{u}).obj (op (zeroIndex (n + 1))) ⋙
          Functor.const _).map (((splitFirst (n + 1)).map f).app (op ⦋0⦌)))).app a := by
  have := hW.1
  have := hW'.1
  have e : ((splitFirst (n + 1)).map f).app (op ⦋0⦌) ≫ inv ((zeroDegeneracies (n + 1)).app
        (((splitFirst (n + 1)).obj W').obj (op ⦋0⦌))) =
      inv ((zeroDegeneracies (n + 1)).app (((splitFirst (n + 1)).obj W).obj (op ⦋0⦌))) ≫
        ((evaluation (Fin (n + 1) → SimplexCategory)ᵒᵖ SSet.{u}).obj (op (zeroIndex (n + 1))) ⋙
          Functor.const _).map (((splitFirst (n + 1)).map f).app (op ⦋0⦌)) := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
    exact ((zeroDegeneracies (n + 1)).naturality _).symm
  have hv : ((splitFirst (n + 1)).map f).app a ≫
      ((vertexMaps (n + 1)).app ((splitFirst (n + 1)).obj W')).app a =
    ((vertexMaps (n + 1)).app ((splitFirst (n + 1)).obj W)).app a ≫
      ((vertexPowers (n + 1)).map (((splitFirst (n + 1)).map f).app (op ⦋0⦌))).app a :=
    congrArg (fun t => t.app a) ((vertexMaps (n + 1)).naturality ((splitFirst (n + 1)).map f))
  rw [globularVertices, globularVertices, ← Category.assoc, hv, Category.assoc, Category.assoc,
    ← NatTrans.comp_app, ← Functor.map_comp, e, Functor.map_comp, NatTrans.comp_app]

/-- The map to the step is natural in the space. -/
theorem toRestrictObjects_comp_map {W' : NUpleSimplicialSpace.{u} (n + 2)}
    (hW' : IsStrictlyGlobular W') (f : W ⟶ W') (a : SimplexCategoryᵒᵖ) :
    ((splitFirst (n + 1)).map f).app a ≫ toRestrictObjects W' hW' a =
      toRestrictObjects W hW a ≫
        ((restrictObjects (n + 1)).map ((splitFirst (n + 1)).map f)).app a := by
  refine NatTrans.ext (funext fun k => ?_)
  obtain ⟨hf, hg, e⟩ := restrictObjects_map_app_app ((splitFirst (n + 1)).obj W')
    ((splitFirst (n + 1)).map f) a k
  refine Eq.trans ?_ (congrArg ((toRestrictObjects W hW a).app k ≫ ·) e).symm
  refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans
    (Eq.trans ?_ (congrArg (· ≫ _) (Category.comp_id _)).symm)
  dsimp only [hoPullbackFunctor.lift]
  erw [hoPullback.comp_lift, hoPullback.lift_map]
  refine hoPullback.lift_congr _ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact congrArg (fun t => t.app k) (globularVertices_comp_map W hW hW' f a)

/-- The section split in the first direction. -/
def sectionLevels (s : GlobularSection.{u} (n + 1)) :
    (splitFirst (n + 1)).obj W ⟶
      (restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj W) ⋙ underlyingSegal (n + 1) where
  app a := s.app _ (hW.2 a) ≫ (underlyingSegal (n + 1)).map (toRestrictObjects W hW a)
  naturality a b φ := by
    rw [← Category.assoc, s.naturality (hW.2 a) (hW.2 b), Category.assoc, ← Functor.map_comp,
      toRestrictObjects_naturality, Functor.map_comp, Category.assoc]
    rfl

/-- The relabelling of the first index is invertible. -/
instance isIso_splitJoin (W : NUpleSimplicialSpace.{u} (n + 1)) : IsIso ((splitJoin n).app W) := by
  have : ∀ k, IsIso (((splitJoin n).app W).app k) := fun k => by
    let r : (consFunctor n).obj (k.unop 0, fun j => k.unop j.succ) ⟶ k.unop :=
      fun i => Fin.cases (𝟙 (k.unop 0)) (fun j => 𝟙 (k.unop j.succ)) i
    have : IsIso (relabelFirst n k.unop) := ⟨r,
      funext fun i => by
        induction i using Fin.cases with
        | zero => exact Category.id_comp (𝟙 (k.unop 0))
        | succ j => exact Category.id_comp (𝟙 (k.unop j.succ)),
      funext fun i => by
        induction i using Fin.cases with
        | zero => exact Category.id_comp (𝟙 (k.unop 0))
        | succ j => exact Category.id_comp (𝟙 (k.unop j.succ))⟩
    exact inferInstanceAs (IsIso (W.map (relabelFirst n k.unop).op))
  exact NatIso.isIso_of_isIso_app _

/-- The section in two more directions, with values in the join of its levels. -/
def joinedSection (s : GlobularSection.{u} (n + 1)) : W ⟶ (joinFirst (n + 1)).obj
    ((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj W) ⋙ underlyingSegal (n + 1)) :=
  inv ((splitJoin (n + 1)).app W) ≫ (joinFirst (n + 1)).map (sectionLevels W hW s)

/-- The section in two more directions. -/
def sectionStep (s : GlobularSection.{u} (n + 1)) : W ⟶ (underlyingSegal (n + 2)).obj W :=
  joinedSection W hW s ≫ eqToHom (underlyingSegal_obj_succ_succ n W).symm

/-- The levels of the section lie over themselves. -/
theorem sectionLevels_comp (s : GlobularSection.{u} (n + 1)) (a : SimplexCategoryᵒᵖ) :
    (sectionLevels W hW s).app a ≫ (underlyingSegalCounit (n + 1)).app _ ≫
      ((restrictObjectsι (n + 1)).app ((splitFirst (n + 1)).obj W)).app a = 𝟙 _ := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (s.app _ (hW.2 a) ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) ((underlyingSegalCounit (n + 1)).naturality _)))).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) (s.comp_counit _ (hW.2 a))).trans ((Category.id_comp _).trans ?_)
  exact toRestrictObjects_comp_ι W hW a

/-- The section in two more directions is a section. -/
theorem sectionStep_comp_counit (s : GlobularSection.{u} (n + 1)) :
    sectionStep W hW s ≫ (underlyingSegalCounit (n + 2)).app W = 𝟙 W := by
  have key : sectionLevels W hW s ≫ Functor.whiskerLeft _ (underlyingSegalCounit (n + 1)) ≫
      (restrictObjectsι (n + 1)).app ((splitFirst (n + 1)).obj W) = 𝟙 _ :=
    NatTrans.ext (funext fun a => sectionLevels_comp W hW s a)
  refine underlyingSegalCounit_induction n
    (P := fun G η => ∀ h : (joinFirst (n + 1)).obj ((restrictObjects (n + 1)).obj
      ((splitFirst (n + 1)).obj W) ⋙ underlyingSegal (n + 1)) = G.obj W,
        (joinedSection W hW s ≫ eqToHom h) ≫ η.app W = 𝟙 W)
    (fun h => (congrArg (· ≫ _) (Category.comp_id _)).trans ?_)
    (underlyingSegal_obj_succ_succ n W).symm
  rw [joinedSection, stepCounit_app, Category.assoc,
    ← Category.assoc ((joinFirst (n + 1)).map _), ← Functor.map_comp, key]
  exact (congrArg (_ ≫ ·) (congrArg (· ≫ _) ((joinFirst (n + 1)).map_id _))).trans
    ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (IsIso.inv_hom_id _))

/-- The levels of the section are natural. -/
theorem sectionLevels_comp_map (s : GlobularSection.{u} (n + 1))
    {W' : NUpleSimplicialSpace.{u} (n + 2)}
    (hW' : IsStrictlyGlobular W') (f : W ⟶ W') :
    (splitFirst (n + 1)).map f ≫ sectionLevels W' hW' s =
      sectionLevels W hW s ≫ Functor.whiskerRight
        ((restrictObjects (n + 1)).map ((splitFirst (n + 1)).map f)) (underlyingSegal (n + 1)) := by
  refine NatTrans.ext (funext fun a => ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (s.naturality (hW.2 a) (hW'.2 a) _))).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) (((underlyingSegal (n + 1)).map_comp _ _).symm.trans
    (Eq.trans ?_ ((underlyingSegal (n + 1)).map_comp _ _)))
  exact congrArg (underlyingSegal (n + 1)).map (toRestrictObjects_comp_map W hW hW' f a)

/-- The joined section is natural. -/
theorem joinedSection_naturality (s : GlobularSection.{u} (n + 1))
    {W' : NUpleSimplicialSpace.{u} (n + 2)} (hW' : IsStrictlyGlobular W') (f : W ⟶ W') :
    f ≫ joinedSection W' hW' s = joinedSection W hW s ≫ (joinFirst (n + 1)).map
      (Functor.whiskerRight ((restrictObjects (n + 1)).map ((splitFirst (n + 1)).map f))
        (underlyingSegal (n + 1))) := by
  have hn : (joinFirst (n + 1)).map ((splitFirst (n + 1)).map f) ≫
      (splitJoin (n + 1)).app W' = (splitJoin (n + 1)).app W ≫ f :=
    (splitJoin (n + 1)).naturality f
  have hi : f ≫ inv ((splitJoin (n + 1)).app W') = inv ((splitJoin (n + 1)).app W) ≫
      (joinFirst (n + 1)).map ((splitFirst (n + 1)).map f) := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
    exact hn.symm
  rw [joinedSection, joinedSection, ← Category.assoc, hi, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, sectionLevels_comp_map W hW s hW' f]

/-- The section in two more directions is natural. -/
theorem sectionStep_naturality (s : GlobularSection.{u} (n + 1))
    {W' : NUpleSimplicialSpace.{u} (n + 2)}
    (hW' : IsStrictlyGlobular W') (f : W ⟶ W') :
    f ≫ sectionStep W' hW' s = sectionStep W hW s ≫ (underlyingSegal (n + 2)).map f := by
  have key : ∀ G : NUpleSimplicialSpace.{u} (n + 1 + 1) ⥤ NUpleSimplicialSpace.{u} (n + 1 + 1),
      G = splitFirst (n + 1) ⋙ restrictObjects (n + 1) ⋙
        (Functor.whiskeringRight _ _ _).obj (underlyingSegal (n + 1)) ⋙ joinFirst (n + 1) →
      ∀ (h : (joinFirst (n + 1)).obj ((restrictObjects (n + 1)).obj
          ((splitFirst (n + 1)).obj W) ⋙ underlyingSegal (n + 1)) = G.obj W)
        (h' : (joinFirst (n + 1)).obj ((restrictObjects (n + 1)).obj
          ((splitFirst (n + 1)).obj W') ⋙ underlyingSegal (n + 1)) = G.obj W'),
        f ≫ joinedSection W' hW' s ≫ eqToHom h' = (joinedSection W hW s ≫ eqToHom h) ≫ G.map f := by
    rintro _ rfl h h'
    exact (congrArg (f ≫ ·) (Category.comp_id _)).trans
      ((joinedSection_naturality W hW s hW' f).trans (congrArg (· ≫ _) (Category.comp_id _)).symm)
  exact key _ (underlyingSegal_succ_succ n) _ _

end Step

/-- The natural section on strictly globular spaces. -/
def globularSection : ∀ n : ℕ, GlobularSection.{u} n
  | 0 => ⟨fun W _ => 𝟙 W, fun _ _ => Category.id_comp _,
      fun _ _ f => (Category.comp_id f).trans (Category.id_comp f).symm⟩
  | 1 => ⟨fun W _ => 𝟙 W, fun _ _ => Category.id_comp _,
      fun _ _ f => (Category.comp_id f).trans (Category.id_comp f).symm⟩
  | n + 2 =>
    { app := fun W hW => sectionStep W hW (globularSection (n + 1))
      comp_counit := fun W hW => sectionStep_comp_counit W hW (globularSection (n + 1))
      naturality := fun {W _} hW hW' f =>
        sectionStep_naturality W hW (globularSection (n + 1)) hW' f }

/-- The globular part maps to the underlying fold Segal space, naturally. -/
def globularToUnderlying (n : ℕ) : globularCore.{u} ⟶ underlyingSegal n where
  app X := (globularSection n).app _ (isStrictlyGlobular_globularCore X) ≫
    (underlyingSegal n).map (globularInclusion.app X)
  naturality X Y φ := by
    rw [← Category.assoc, (globularSection n).naturality (isStrictlyGlobular_globularCore X),
      Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun t => _ ≫ (underlyingSegal n).map t) (globularInclusion.naturality φ)

/-- The map to the underlying fold Segal space lies over the inclusion. -/
theorem globularToUnderlying_counit (n : ℕ) (X : NUpleSimplicialSpace.{u} n) :
    (globularToUnderlying n).app X ≫ (underlyingSegalCounit n).app X =
      globularInclusion.app X := by
  refine (Category.assoc _ _ _).trans ?_
  rw [(underlyingSegalCounit n).naturality, ← Category.assoc, (globularSection n).comp_counit,
    Category.id_comp]
  rfl

end BraidedDualizability.BrTensModel

end
