/-
Adjointable functors out of the product carry compact objects to compact objects.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.ThreeCells.LabelAdjunctions
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.ThreeCells.UnitComponent
import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimple
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Values of adjointable functors out of the product

Let a centered functor `H` between 2-morphisms out of the product of two objects have a right
adjoint among the labels. A transformation out of a free point is determined at the unit, so
the unit of the adjunction at a compact object `q` sees only finitely many simple summands of
`H q`, and endomorphisms of `H q` are seen faithfully: so `H q` is compact.

* `BraidedDualizability.FFT.isFinitelyPresentable_of_faithful_on_endomorphisms`.
* `BraidedDualizability.FFT.isFinitelyPresentable_obj_of_adjunction`.
-/

noncomputable section

universe v w w' u u'

open CategoryTheory CategoryTheory.Limits Bicategory PrTensor HigherCat
  HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading

namespace BraidedDualizability.FFT

attribute [local instance] Cardinal.fact_isRegular_aleph0

section Compact

variable {k : Type u} [Field k] {M N : Type (u + 1)} [Category.{u} M] [Preadditive M]
  [HasColimitsOfSize.{u, u} M] [Category.{u} N] [Preadditive N] [Linear k N]

include k in
/-- In a finite semisimple category an object whose endomorphisms are told apart by their
images after a morphism from a compact object is compact. -/
theorem isFinitelyPresentable_of_faithful_on_endomorphisms (hN : IsFiniteSemisimple k N)
    (G : N ⥤ M) [G.Additive] [PreservesColimitsOfSize.{u, u} G] {y : N} {X : M}
    [IsFinitelyPresentable.{u} X] (e : X ⟶ G.obj y)
    (he : ∀ p : y ⟶ y, e ≫ G.map p = e → p = 𝟙 y) : IsFinitelyPresentable.{u} y := by
  obtain ⟨hab, hind⟩ := Closure.exists_isIndFiniteSemisimple hN
  let := hab.abelian
  obtain ⟨ι, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ :=
    Canon.IsIndFiniteSemisimple.exists_simple_cofan (k := k) y
  let hc' := isColimitCofanMkObjOfIsColimit G f c.inj
    (hc.ofIsoColimit (Cofan.ext (Iso.refl c.pt) fun i => by simp))
  obtain ⟨s, hs⟩ := Canon.exists_finset_eq_sum_cofanProj hc'
    (e ≫ G.map a.inv)
  let p : c.pt ⟶ c.pt :=
    ∑ i ∈ s, Canon.cofanProj hc i ≫ c.inj i
  have hproj : ∀ i, G.map (Canon.cofanProj hc i) =
      Canon.cofanProj hc' i := fun i =>
    Cofan.IsColimit.hom_ext hc' _ _ fun j => by
      refine (?_ : G.map (c.inj j) ≫ G.map (Canon.cofanProj hc i) = _)
      rw [← G.map_comp]
      by_cases h : j = i
      · subst h
        exact ((congrArg G.map (Canon.inj_cofanProj_self hc j)).trans (G.map_id _)).trans
          (Canon.inj_cofanProj_self hc' j).symm
      · exact ((congrArg G.map (Canon.inj_cofanProj_ne hc h)).trans (G.map_zero _ _)).trans
          (Canon.inj_cofanProj_ne hc' h).symm
  have hp : a.inv ≫ p ≫ a.hom = 𝟙 y := he _ <| by
    have h : e ≫ G.map a.inv ≫ G.map p = e ≫ G.map a.inv := by
      refine Eq.trans ?_ hs.symm
      simp only [p, G.map_sum, G.map_comp, hproj, Preadditive.comp_sum, Category.assoc]
      rfl
    rw [G.map_comp, G.map_comp, reassoc_of% h, ← G.map_comp, a.inv_hom_id, G.map_id,
      Category.comp_id]
  have hp' : p = 𝟙 c.pt := by
    rw [← cancel_epi a.inv, ← cancel_mono a.hom, Category.assoc, hp]
    simp
  have : Finite ι := Finite.of_injective (β := (s : Set ι))
    (fun i => ⟨i, by
      by_contra hi
      have := hf i
      refine id_nonzero (f i) ?_
      have h := congrArg (fun t => c.inj i ≫ t ≫ Canon.cofanProj hc i) hp'
      simp only [p, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc] at h
      rw [Finset.sum_eq_zero (fun j hj => ?_)] at h
      · simpa [Canon.cofanProj] using h.symm
      · have hne : i ≠ j := fun h => hi (h ▸ hj)
        simp [Canon.cofanProj, hne]⟩)
    fun i j h => congrArg Subtype.val h
  exact (Canon.IsIndFiniteSemisimple.isFinitelyPresentable_iff_exists_cofan (k := k) y).2
    ⟨ι, this, f, c, hf, ⟨hc⟩, ⟨a⟩⟩

end Compact

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {X Y : (⊤ : SubBrTens k).Obj} {W : BrTensCat k}
  {π : BrTensCat.Product X.1 Y.1.bop W} {D : (⊤ : SubBrTens k).One X Y} {T : Type u'}
  [Bicategory.{w, w'} T]
  (K : Comparison (n := 0) (isComplete_twoHom P (⟨TwoCells.productAlg π, trivial⟩ :
    (⊤ : SubBrTens k).One X Y) D) T)
  {Q Q' : (threeLabels P (⟨TwoCells.productAlg π, trivial⟩ :
    (⊤ : SubBrTens k).One X Y) D).Bicat K}

/-- A functor out of a 2-morphism from the product with a right adjoint among the labels carries
compact objects to compact objects, if the target is finite semisimple. -/
theorem isFinitelyPresentable_obj_of_adjunction (hQ : IsFiniteSemisimple k Q'.val.1.carrier)
    {H : Q ⟶ Q'} {G : Q' ⟶ Q} (adj : H ⊣ G) (q : Q.val.1.carrier)
    [IsFinitelyPresentable.{u} q] :
    IsFinitelyPresentable.{u}
      ((threeFunctor K H).toHom.toBimoduleFunctor.toFunctor.obj q) := by
  obtain ⟨eD⟩ := TwoCells.nonempty_pairExtension_productAlg π D.1
  obtain ⟨t, ht⟩ := TwoCells.exists_point eD Q.val.1 q
  let R : (threeLabels P (⟨TwoCells.productAlg π, trivial⟩ :
      (⊤ : SubBrTens k).One X Y) D).Bicat K :=
    ⟨⟨TwoCells.restrictLeft eD (CenteredBimod.regular D.1), trivial⟩⟩
  let tt : R ⟶ Q := ⟨t, trivial⟩
  let w : tt ⟶ (tt ≫ H) ≫ G := adj.homEquiv₂ (𝟙 (tt ≫ H))
  obtain ⟨η', hη'⟩ := (fourCell_bijective K tt ((tt ≫ H) ≫ G)).2 w
  let y := (threeFunctor K (tt ≫ H)).toHom.toBimoduleFunctor.toFunctor.obj (unitObj eD)
  let i : t.toHom.toBimoduleFunctor.toFunctor.obj (unitObj eD) ≅ q :=
    eqToIso (congrArg (fun F : _ ⥤ _ => F.obj (unitObj eD)) ht) ≪≫
      MonoidalCategory.MonoidalRightAction.actionUnitIso q
  have := isCardinalPresentable_of_iso i.symm Cardinal.aleph0.{u}
  have : HasColimitsOfSize.{u, u} Q.val.1.carrier :=
    PrTensorLemmas.hasColimits_of_isLocallyPresentable Q.val.1.toBimodCatB.isLocallyPresentable
  let Gf := (threeFunctor K G).toHom.toBimoduleFunctor.toFunctor
  have : Gf.Additive := (threeFunctor K G).toHom.toBimoduleFunctor.isRightExactLinear.1
  have : PreservesColimitsOfSize.{u, u} Gf := (threeFunctor K G).toHom.preservesColimits
  have hy : IsFinitelyPresentable.{u} y := by
    refine isFinitelyPresentable_of_faithful_on_endomorphisms hQ Gf
      (η'.1.app (unitObj eD)) fun p hp => ?_
    obtain ⟨τ, hτ⟩ := exists_transformation_unit (threeFunctor K (tt ≫ H)) p
    have h₁ : η' ≫ τ ▷ threeFunctor K G = η' ≫ (𝟙 (threeFunctor K (tt ≫ H))) ▷ threeFunctor K G := by
      refine transformation_ext_unit (threeFunctor K tt) ?_
      change η'.1.app (unitObj eD) ≫ Gf.map (τ.1.app (unitObj eD)) =
        η'.1.app (unitObj eD) ≫ Gf.map (𝟙 y)
      refine (congrArg (fun x => _ ≫ Gf.map x) hτ).trans (hp.trans ?_)
      exact ((congrArg (fun x => η'.1.app (unitObj eD) ≫ x) (Gf.map_id y)).trans
        (Category.comp_id _)).symm
    have hj : ∀ σ : threeFunctor K (tt ≫ H) ⟶ threeFunctor K (tt ≫ H),
        adj.homEquiv₂ (fourCell K (f := tt ≫ H) (g := tt ≫ H) σ) =
          fourCell K (f := tt) (g := (tt ≫ H) ≫ G) (η' ≫ σ ▷ threeFunctor K G) := fun σ => by
      refine Eq.trans ?_ (fourCell_comp K (f := tt) (g := (tt ≫ H) ≫ G) (h := (tt ≫ H) ≫ G)
        η' (σ ▷ threeFunctor K G)).symm
      rw [hη', ← fourCell_whiskerRight K σ G]
      simp [w, Adjunction.homEquiv₂_apply]
    have h₂ : fourCell K (f := tt ≫ H) (g := tt ≫ H) τ =
        fourCell K (f := tt ≫ H) (g := tt ≫ H) (𝟙 (threeFunctor K (tt ≫ H))) :=
      adj.homEquiv₂.injective ((hj τ).trans ((congrArg _ h₁).trans (hj _).symm))
    rw [← hτ, (fourCell_bijective K _ _).1 h₂]
    rfl
  exact @isCardinalPresentable_of_iso _ _ _ _
    ((threeFunctor K H).toHom.toBimoduleFunctor.toFunctor.mapIso i) Cardinal.aleph0.{u} _ hy

end BraidedDualizability.FFT

end
