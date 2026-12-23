import Canon.Lemmas.HigherCat.CoherentNatZero
import Canon.StandardForms.AnySize.Proofs.SmallSupport

/-!
# Coherent maps into the diagrams of a construction

A construction assigns diagrams of simplicial sets to `Γ`-objects.  When each of its values has
small support, or keeps Kan complexes, so do the homotopy coherent maps from a small diagram into
the diagrams it assigns.

## Main definitions

* `StandardForms.AnySize.coherentInto P Φ`: coherent maps from `P` into the diagrams of `Φ`.

## Main results

* `StandardForms.AnySize.HasSmallSupport.coherentInto`: they have small support.
* `StandardForms.AnySize.KeepsKan.coherentInto`: they form Kan complexes.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat CobordismLurie
open CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

variable {n : ℕ} {J : Type} [SmallCategory J]

/-- Homotopy coherent maps out of a diagram into the diagrams that a construction assigns to
`Γ`-objects. -/
def coherentInto (P : J ⥤ SSet.{w})
    (Φ : (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ (J ⥤ SSet.{w})) :
    (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ SSet.{w} where
  obj C := coherentNat P (Φ.obj C)
  map i := coherentNat.postcomp P (Φ.map i)
  map_id C := by
    rw [CategoryTheory.Functor.map_id]
    exact coherentNat.postcomp_id P _
  map_comp i j := by
    rw [Functor.map_comp]
    exact coherentNat.postcomp_comp P _ _

/-- Homotopy coherent maps into diagrams of Kan complexes form a Kan complex. -/
theorem KeepsKan.coherentInto (P : J ⥤ SSet.{w})
    {Φ : (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ (J ⥤ SSet.{w})}
    (hΦ : ∀ j, KeepsKan (Φ ⋙ (evaluation _ _).obj j)) : KeepsKan (coherentInto P Φ) :=
  fun C hC => Bridge.kanComplex_coherentNat P fun j => hΦ j C hC

/-- **Homotopy limits keep small support**: so do homotopy coherent maps out of a small diagram
into the diagrams of a construction each of whose values has small support. -/
theorem HasSmallSupport.coherentInto {P : J ⥤ SSet.{w}} (hP : IsSmallDiagram P)
    {Φ : (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ (J ⥤ SSet.{w})}
    (hΦ : ∀ j, HasSmallSupport (Φ ⋙ (evaluation _ _).obj j)) :
    HasSmallSupport (coherentInto P Φ) where
  mono C Y := mono_of_injective _ fun m _ _ h => Subtype.ext (funext fun l => funext fun σ => by
    have := (hΦ σ.right).mono C Y
    exact (cancel_mono ((Φ ⋙ (evaluation _ _).obj σ.right).map Y.curriedIncl)).1
      (congrFun (congrFun (congrArg Subtype.val h) l) σ))
  exists_support C K hK := fun (s : K ⟶ coherentNat P (Φ.obj C)) => by
    let t := (coherentNat.universal P (Φ.obj C)).comap s
    have ht : t.IsCoherent := (coherentNat.universal_isCoherent P (Φ.obj C)).comap s
    choose T hT h using fun e : Σ l : ℕ, ComposableArrows J l =>
      (hΦ e.2.right).exists_support C (P.obj e.2.left ⊗ Δ[e.1] ⊗ K) (fun m => by
        have := hP e.2.left m
        have := CobordismGeneral.Localisation.small_stdSimplex_obj.{w} ⦋e.1⦌ m
        have := hK m
        exact inferInstanceAs (Small.{0} ((P.obj e.2.left).obj m ×
          ((SSet.stdSimplex.obj ⦋e.1⦌ : SSet.{w}).obj m × K.obj m)))) (t e.1 e.2)
    refine ⟨⨆ e, T e, isSmall_iSup hT, fun Y hY => ?_⟩
    choose t' ht' using fun e => h e Y ((le_iSup T e).trans hY)
    have hc : CoherentFamily.IsCoherent (F := P) (G := Φ.obj Y.curried) fun l σ => t' ⟨l, σ⟩ := by
      intro k l θ σ
      have := (hΦ σ.right).mono C Y
      refine (cancel_mono ((Φ ⋙ (evaluation _ _).obj σ.right).map Y.curriedIncl)).1 ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (ht' ⟨l, σ⟩))).symm
      refine Eq.trans ?_ (ht k l θ σ)
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
      exact (congrArg (_ ≫ ·) ((Φ.map Y.curriedIncl).naturality _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (Φ.obj C).map _) (ht' ⟨k, _⟩)))
    refine ⟨coherentNat.ofFamily _ hc, ?_⟩
    refine Eq.trans ?_
      ((coherentNat.comp_ofFamily s _ (coherentNat.universal_isCoherent _ _)).symm.trans
        ((congrArg (s ≫ ·) (coherentNat.ofFamily_universal _ _)).trans (Category.comp_id s)))
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun a => Subtype.ext ?_
    refine (CoherentFamily.postcomp_comap (Φ.map Y.curriedIncl) _ _).trans ?_
    exact congrArg (fun φ : CoherentFamily P (Φ.obj C) K => φ.comap (SSet.yonedaEquiv.symm a))
      (funext fun l => funext fun σ => ht' ⟨l, σ⟩)

end StandardForms.AnySize
