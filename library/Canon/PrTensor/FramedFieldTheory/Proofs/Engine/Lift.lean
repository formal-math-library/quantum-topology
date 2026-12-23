/-
Homotopy coherent transformations of lifted diagrams.
-/
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.CobordismGeneral.Localisation.SmallUniverse
import Canon.Lemmas.HigherCat.CoherentNat

/-!
# Homotopy coherent transformations of lifted diagrams

Lifting diagrams of simplicial sets from universe zero to a larger universe does not change
their simplicial sets of homotopy coherent transformations.

## Main definitions and results

* `BraidedDualizability.FFTEngine.liftCoherent`: the comparison, an isomorphism
  (`BraidedDualizability.FFTEngine.isIso_liftCoherent`).
* `BraidedDualizability.FFTEngine.liftCore`: the same for the spaces of symmetric monoidal
  functors, compatible with evaluation (`BraidedDualizability.FFTEngine.liftCore_evalObj`).
-/

universe v

open CategoryTheory Opposite Simplicial HigherCat MonoidalCategory CartesianMonoidalCategory
  CobordismGeneral.Localisation

namespace BraidedDualizability.FFTEngine

variable {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{0}}

/-- The triples of a simplex of a lifted simplicial set and two simplices of standard simplices
are the lifts of those in universe zero. -/
noncomputable def liftTriple (X : SSet.{0}) (a b : SimplexCategory) :
    SSet.uliftFunctor.{v, 0}.obj X ⊗
        ((SSet.stdSimplex.obj a : SSet.{v}) ⊗ (SSet.stdSimplex.obj b : SSet.{v})) ≅
      SSet.uliftFunctor.{v, 0}.obj
        (X ⊗ ((SSet.stdSimplex.obj a : SSet.{0}) ⊗ (SSet.stdSimplex.obj b : SSet.{0}))) :=
  whiskerLeftIso _ (MonoidalCategory.tensorIso (uliftSimplexIso a).symm (uliftSimplexIso b).symm ≪≫
    (uliftTensorIso _ _).symm) ≪≫ (uliftTensorIso _ _).symm

/-- A coherent family lifted to the larger universe. -/
noncomputable def liftFamily {m : SimplexCategory}
    (φ : CoherentFamily F G (SSet.stdSimplex.obj m)) :
    CoherentFamily (F ⋙ SSet.uliftFunctor.{v, 0}) (G ⋙ SSet.uliftFunctor.{v, 0})
      (SSet.stdSimplex.obj m) := fun k σ =>
  (liftTriple.{v} (F.obj σ.left) ⦋k⦌ m).hom ≫ SSet.uliftFunctor.{v, 0}.map (φ k σ)

theorem isCoherent_liftFamily {m : SimplexCategory}
    {φ : CoherentFamily F G (SSet.stdSimplex.obj m)} (h : φ.IsCoherent) :
    (liftFamily.{v} φ).IsCoherent := by
  intro k l θ σ
  ext q a
  refine ULift.ext _ _ ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h k l θ σ) q)
    ((liftTriple.{v} (F.obj σ.left) ⦋k⦌ m).hom.app q a).down

/-- Lifting as a map of simplicial sets of coherent transformations. -/
noncomputable def liftCoherent (F G : D ⥤ SSet.{0}) :
    SSet.uliftFunctor.{v, 0}.obj (coherentNat F G) ⟶
      coherentNat (F ⋙ SSet.uliftFunctor.{v, 0}) (G ⋙ SSet.uliftFunctor.{v, 0}) where
  app q := ↾fun φ => ⟨liftFamily φ.down.1, isCoherent_liftFamily φ.down.2⟩
  naturality q q' g := ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext (by
    funext k σ
    ext r a
    rfl)

theorem bijective_liftCoherent_app (F G : D ⥤ SSet.{0}) (q : SimplexCategoryᵒᵖ) :
    Function.Bijective ((liftCoherent.{v} F G).app q) := by
  constructor
  · rintro ⟨φ⟩ ⟨ψ⟩ h
    refine congrArg ULift.up (Subtype.ext (funext fun k => funext fun σ => ?_))
    have e := congrFun (congrFun (congrArg Subtype.val h) k) σ
    ext r a
    exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((cancel_epi _).1 e) r) (ULift.up.{v, 0} a))
  · intro ψ
    choose φ hφ using fun (k : ℕ) (σ : ComposableArrows D k) =>
      exists_uliftFunctor_map_eq ((liftTriple.{v} (F.obj σ.left) ⦋k⦌ q.unop).inv ≫ ψ.1 k σ)
    have hl : liftFamily.{v} φ = ψ.1 := funext fun k => funext fun σ => by
      rw [liftFamily, hφ, Iso.hom_inv_id_assoc]
    refine ⟨ULift.up ⟨φ, fun k l θ σ => ?_⟩, Subtype.ext hl⟩
    have h := ψ.2 k l θ σ
    rw [← hl] at h
    ext r a
    exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app h r)
      ((liftTriple.{v} (F.obj σ.left) ⦋k⦌ q.unop).inv.app r (ULift.up.{v, 0} a)))

instance isIso_liftCoherent (F G : D ⥤ SSet.{0}) : IsIso (liftCoherent.{v} F G) := by
  have (q : SimplexCategoryᵒᵖ) : IsIso ((liftCoherent.{v} F G).app q) :=
    (CategoryTheory.isIso_iff_bijective _).2 (bijective_liftCoherent_app F G q)
  exact NatIso.isIso_of_isIso_app _

section Fun

variable {n : ℕ}

/-- The lift of a Γ-object. -/
abbrev liftGamma (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    SegalGamma ⥤ NUpleSimplicialSpace.{v} n :=
  A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v, 0}

/-- The walking cells do not depend on the universe. -/
def liftSource (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (k : Fin n → SimplexCategory) :
    Functor.uncurry.obj (liftGamma.{v} A) ⊗ (CategoryTheory.Prod.snd SegalGamma
        (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{v} n).obj k) ⟶
      (Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
        (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj k)) ⋙
          SSet.uliftFunctor.{v, 0} where
  app _ :=
    { app := fun _ => ↾fun a => ULift.up ⟨a.1.down, ULift.up a.2.down⟩
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- Lifting, on the spaces of objects of the spaces of symmetric monoidal functors. -/
noncomputable def liftCore (A C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    SSet.uliftFunctor.{v, 0}.obj (symmMonoidalFun A C).core ⟶
      (symmMonoidalFun (liftGamma.{v} A) (liftGamma.{v} C)).core :=
  liftCoherent _ _ ≫ coherentNat.precomp (liftSource A (zeroIndex n))
    (Functor.uncurry.obj C ⋙ SSet.uliftFunctor.{v, 0})

instance isIso_liftSource (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (k : Fin n → SimplexCategory) : IsIso (liftSource.{v} A k) := by
  have (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) : IsIso ((liftSource.{v} A k).app d) := by
    have (q : SimplexCategoryᵒᵖ) : IsIso (((liftSource.{v} A k).app d).app q) :=
      (CategoryTheory.isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2
        ⟨fun a => ⟨ULift.up a.down.1, ULift.up a.down.2.down⟩, fun _ => rfl, fun _ => rfl⟩)
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

instance isIso_precomp {F F' : D ⥤ SSet.{v}} (α : F' ⟶ F) [IsIso α] (H : D ⥤ SSet.{v}) :
    IsIso (coherentNat.precomp α H) :=
  ⟨coherentNat.precomp (inv α) H,
    by rw [← coherentNat.precomp_comp, IsIso.inv_hom_id, coherentNat.precomp_id],
    by rw [← coherentNat.precomp_comp, IsIso.hom_inv_id, coherentNat.precomp_id]⟩

instance isIso_liftCore (A C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    IsIso (liftCore.{v} A C) :=
  inferInstanceAs (IsIso (liftCoherent _ _ ≫ coherentNat.precomp (liftSource A (zeroIndex n)) _))

/-- Lifting commutes with evaluation at an object. -/
theorem liftCore_evalObj (A C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (p : (A.obj (1 : ℕ)).Obj) :
    liftCore.{v} A C ≫ symmMonoidalFun.evalObj (liftGamma.{v} C)
        (A := liftGamma.{v} A) (ULift.up p) =
      SSet.uliftFunctor.{v, 0}.map (symmMonoidalFun.evalObj C p) := by
  refine (congrArg (liftCore.{v} A C ≫ ·)
    (symmMonoidalFun.evalObj_eq (A := liftGamma.{v} A) (liftGamma.{v} C) (ULift.up p))).trans
    (Eq.trans ?_ (congrArg SSet.uliftFunctor.{v, 0}.map (symmMonoidalFun.evalObj_eq C p)).symm)
  ext q φ
  exact rfl

/-- Lifting commutes with evaluation at every index. -/
theorem liftCore_evalAt (A C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (x : ((A.obj d.1).obj d.2) _⦋0⦌) :
    liftCore.{v} A C ≫ coherentHom.evalAt (CategoryTheory.Prod.snd _ _)
        (F := Functor.uncurry.obj (liftGamma.{v} A)) (G := Functor.uncurry.obj (liftGamma.{v} C))
        d (ULift.up.{v, 0} x) =
      SSet.uliftFunctor.{v, 0}.map (coherentHom.evalAt (CategoryTheory.Prod.snd _ _)
        (F := Functor.uncurry.obj A) (G := Functor.uncurry.obj C) d x) := by
  ext q φ
  exact rfl

end Fun

end BraidedDualizability.FFTEngine
