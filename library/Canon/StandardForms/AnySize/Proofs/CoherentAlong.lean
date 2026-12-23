import Canon.Lemmas.HigherCat.CoherentReindex
import Canon.StandardForms.AnySize.Proofs.LiftedConstruction
import Canon.StandardForms.AnySize.Proofs.SmallSupport

/-!
# Coherent maps into reindexed large targets

A functor `Φ` from a small category to the indices of `Γ`-objects in n-uple simplicial spaces turns
such an object into a diagram.  The homotopy coherent maps out of a small diagram into it have small
support, like those out of a diagram on all indices, and at the lift of a small target they are the
lifted small ones.

## Main definitions

* `StandardForms.AnySize.coherentAlong Φ P`: coherent maps out of `P` into the diagram along `Φ`.
* `StandardForms.AnySize.coherentAlongLift Φ e Z`: those into a small target, in a larger universe.

## Main results

* `StandardForms.AnySize.HasSmallSupport.coherentAlong`
* `StandardForms.AnySize.KeepsKan.coherentAlong`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat CobordismLurie
open CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

variable {n : ℕ} {D : Type} [SmallCategory D]
  (Φ : D ⥤ SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)

/-- Homotopy coherent maps out of a diagram into the diagram of the levels of a `Γ`-object along a
functor of indices, as a construction on `Γ`-objects. -/
def coherentAlong (P : D ⥤ SSet.{w}) : (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ SSet.{w} where
  obj C := coherentNat P (Φ ⋙ Functor.uncurry.obj C)
  map i := coherentNat.postcomp P (Functor.whiskerLeft Φ (Functor.uncurry.map i))
  map_id C := by
    rw [CategoryTheory.Functor.map_id]
    exact coherentNat.postcomp_id P _
  map_comp i j := by
    rw [Functor.map_comp, Functor.whiskerLeft_comp]
    exact coherentNat.postcomp_comp P _ _

/-- Homotopy coherent maps into Kan levels form a Kan complex. -/
theorem KeepsKan.coherentAlong (P : D ⥤ SSet.{w}) : KeepsKan (coherentAlong Φ P) :=
  fun _ hC => Bridge.kanComplex_coherentNat P fun d => hC (Φ.obj d).1 (Φ.obj d).2

/-- The subdiagram of a reindexed diagram over a subdiagram of the diagram. -/
def subDiagramAlong {D' : Type} [SmallCategory D'] (Ψ : D ⥤ D') {X : D' ⥤ SSet.{w}}
    (Y : SubDiagram X) : SubDiagram (Ψ ⋙ X) where
  obj c := Y.obj (Ψ.obj c.1, c.2)
  map f := Y.map (Prod.mkHom (Ψ.map f.1) f.2)

/-- The subdiagram over a subdiagram is the reindexed subdiagram. -/
def ofSubDiagramAlong {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (Y : SubDiagram (Functor.uncurry.obj C)) :
    (subDiagramAlong Φ Y).diagram ⟶ Φ ⋙ Functor.uncurry.obj Y.curried where
  app d :=
    { app := fun _ => ↾fun x => x
      naturality := fun _ m' f => ConcreteCategory.hom_ext _ _ fun x =>
        Y.curriedIncl_injective _ _ m'
          ((NatTrans.naturality_apply ((subDiagramAlong Φ Y).incl.app d) f x).trans
            (NatTrans.naturality_apply ((Y.curriedIncl.app (Φ.obj d).1).app (Φ.obj d).2) f
              x).symm) }
  naturality _ _ f := NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x =>
    Y.curriedIncl_injective _ _ m
      ((congrArg (fun t => t.app m x) ((subDiagramAlong Φ Y).incl.naturality f)).trans
        (congrArg (fun t => t.app m x)
          ((Functor.uncurry.map Y.curriedIncl).naturality (Φ.map f))).symm))

/-- Homotopy coherent maps out of a small diagram have small support. -/
theorem HasSmallSupport.coherentAlong {P : D ⥤ SSet.{w}} (hP : IsSmallDiagram P) :
    HasSmallSupport (coherentAlong Φ P) where
  mono C Y := mono_of_injective _ fun m _ _ h => Subtype.ext (funext fun j => funext fun σ =>
    SSet.hom_ext fun m' => ConcreteCategory.hom_ext _ _ fun a => Y.curriedIncl_injective _ _ m'
      (congrArg (fun g => g.app m' a) (congrFun (congrFun (congrArg Subtype.val h) j) σ)))
  exists_support C K hK s := by
    let X := Functor.uncurry.obj C
    obtain ⟨T', hT', h⟩ := exists_coherentNat_support (X := Φ ⋙ X) hP hK s
    have : ∀ c, Small.{0} (T'.obj c) := hT'
    obtain ⟨T, hT, hmem⟩ := exists_small_subDiagram_mem (X := X) (ι := Σ c, T'.obj c)
      (fun p => (Φ.obj p.1.1, p.1.2)) fun p => p.2.1
    refine ⟨T, hT, fun Y hY => ?_⟩
    obtain ⟨s', hs'⟩ := h (subDiagramAlong Φ Y) fun c x hx => hY _ (hmem ⟨c, x, hx⟩)
    exact ⟨s' ≫ coherentNat.postcomp P (ofSubDiagramAlong Φ Y), hs'⟩

/-- Homotopy coherent maps out of a small diagram into the diagram of a small target along a functor
of indices, as maps out of the lifted diagram into that of the lifted target. -/
def coherentAlongLift {P : D ⥤ SSet.{0}} {P' : D ⥤ SSet.{w}}
    (e : P' ≅ P ⋙ SSet.uliftFunctor.{w, 0}) (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    SSet.uliftFunctor.{w, 0}.obj (coherentNat P (Φ ⋙ Functor.uncurry.obj Z)) ≅
      (coherentAlong Φ P').obj (liftGamma.{w} Z) :=
  coherentNatLiftIso _ _ ≪≫ coherentNatCongr e (Functor.isoWhiskerLeft Φ (uncurryLiftIso Z))

end StandardForms.AnySize
