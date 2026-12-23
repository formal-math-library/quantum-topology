/-
Composites of bimodule categories with equivalent factors and restricted actions.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.CoreInverse
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.ReverseComposite
import Canon.Lemmas.BraidedDualizability.FreeBimodule
import Canon.Lemmas.BraidedDualizability.FreeHComposite
import Canon.Lemmas.PrTensor.InducedFunctorExistence
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleComposite.Transport

/-!
# Composites with equivalent factors and restricted actions

A composite of bimodule categories depends on its factors only up to equivalence, it may be
replaced by any equivalent bimodule category, and restricting its right action is restricting
that of the second factor. So, if the second factor with both actions restricted along monoidal
equivalences is an inverse of the first one, the composite is free of rank one on the right.

* `BraidedDualizability.RigidField.nonempty_equivalence_composite_congr`,
  `nonempty_composite_of_equivalence`, `nonempty_composite_restrictRight`.
* `BraidedDualizability.RigidField.nonempty_equivalence_of_linearOver`: restricted bimodule
  categories from functors linear along monoidal functors.
* `BraidedDualizability.RigidField.exists_generator_of_restrict_inverse`: the generator.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 3.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.RigidField

open TensBridge Canon.Bridge.PrTensorCells

attribute [local instance] bimoduleCategory

variable {k : Type u} [Field k] {A B C B' C' : TensCat k} {M : BimodCatB A B}
  {N N' : BimodCatB B C} {Q Q' : BimodCatB A C}

/-- Composites with equivalent second factors are equivalent. -/
theorem nonempty_equivalence_composite_congr (c : BimodCatB.Composite M N Q)
    (c' : BimodCatB.Composite M N' Q') (e : Bicategory.Equivalence N N') :
    Nonempty (Bicategory.Equivalence Q Q') := by
  obtain ⟨H, L, h₁, h₂, -⟩ :=
    PrTensorLemmas.exists_bimodCatHom_isInducedFunctor c c' (𝟙 M) e.hom
  let F := (𝟙 M : M ⟶ M).toBimoduleFunctor
  let G := e.hom.toBimoduleFunctor
  let _ := F.rightLinear
  let _ := G.leftLinear
  have : F.toFunctor.IsEquivalence := inferInstanceAs (𝟭 M.carrier).IsEquivalence
  have : G.toFunctor.IsEquivalence := PrTensorLemmas.isEquivalence_bimodCatB e
  have : H.toBimoduleFunctor.toFunctor.IsEquivalence := by
    refine isEquivalence_of_moduleEquivalences c.isRelativeDeligneKellyProduct
      c'.isRelativeDeligneKellyProduct F.toFunctor ?_ G.toFunctor ?_ ?_ L ?_ ?_ ?_
    · exact isCocontinuousLinear_id k
    · exact ⟨G.isRightExactLinear.1, G.isRightExactLinear.2.1, e.hom.preservesColimits⟩
    · exact ⟨H.toBimoduleFunctor.isRightExactLinear.1, H.toBimoduleFunctor.isRightExactLinear.2.1,
        H.preservesColimits⟩
    · intro m n n' g
      simpa [F, G] using h₁ (𝟙 m) g
    · intro m m' f n
      simpa [F, G] using h₁ f (𝟙 n)
    · intro m b n
      rw [TensorCat.BalancedFunctor.restrictBalancing_hom, ← cancel_mono
        ((c'.functor.functor.obj (F.toFunctor.obj m)).map
          (Functor.OplaxLeftLinear.δₗ G.toFunctor b n))]
      simp only [Category.assoc]
      rw [h₂ m b n, ← Functor.map_comp, Functor.LeftLinear.μₗ_comp_δₗ,
        CategoryTheory.Functor.map_id, Category.comp_id]
  exact BraidedDualizability.nonempty_equivalence_of_isEquivalence H

/-- A bimodule category equivalent to a composite is a composite. -/
theorem nonempty_composite_of_equivalence (c : BimodCatB.Composite M N Q)
    (e : Bicategory.Equivalence Q' Q) : Nonempty (BimodCatB.Composite M N Q') := by
  let G := bimodHom e.hom
  have : G.toFunctor.IsEquivalence := PrTensorLemmas.isEquivalence_bimodCatB e
  have hc : Canon.IsCocontinuousLinear k G.toFunctor :=
    ⟨G.rightExactLinear.additive, G.rightExactLinear.linear, e.hom.preservesColimits⟩
  have := Q'.isLocallyPresentable
  exact ⟨bimodCompositeBack ((bimodComposite c).lift G hc.inv.isRightExactLinear)
    ((isBalancedDeligneKellyProduct_bimodComposite c).postcompObj ⟨_, hc.inv⟩)⟩

/-- Two composites of the same bimodule categories are equivalent. -/
theorem nonempty_equivalence_composite (c : BimodCatB.Composite M N Q)
    (c' : BimodCatB.Composite M N Q') : Nonempty (Bicategory.Equivalence Q Q') := by
  obtain ⟨H, -, hH⟩ := c.exists_hom_isEquivalence c'
  exact BraidedDualizability.nonempty_equivalence_of_isEquivalence H

/-- A composite with the right action restricted is a composite with that of the second factor
restricted. -/
theorem nonempty_composite_restrictRight (c : BimodCatB.Composite M N Q)
    (G : C'.carrier ⥤ C.carrier) [G.Monoidal] (hG : IsCocontinuousLinear k G) :
    Nonempty (BimodCatB.Composite M (restrictRight G hG N) (restrictRight G hG Q)) := by
  obtain ⟨c₁⟩ := nonempty_composite_reverse c
  obtain ⟨c₂⟩ := nonempty_composite_restrictLeft (F := reverseFunctor G) (hF := hG) c₁
  exact nonempty_composite_reverse c₂

/-- Bimodule categories that are equivalent after restricting the left actions along a monoidal
equivalence are equivalent. -/
theorem nonempty_equivalence_of_restrictLeft (F : B'.carrier ⥤ B.carrier) [F.Monoidal]
    [F.IsEquivalence] (hF : IsCocontinuousLinear k F)
    (e : Bicategory.Equivalence (restrictLeft F hF N) (restrictLeft F hF N')) :
    Nonempty (Bicategory.Equivalence N N') := by
  let E := F.asEquivalence
  let : E.functor.Monoidal := ‹F.Monoidal›
  let := E.inverseMonoidal
  have : E.IsMonoidal := ⟨rfl, fun _ _ => rfl⟩
  have : NatTrans.IsMonoidal E.counitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal E.toAdjunction.counit)
  have hinv : IsCocontinuousLinear k E.inverse := isCocontinuousLinear_inv hF
  have : NatTrans.IsMonoidal (Iso.refl E.inverse).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 E.inverse))
  obtain ⟨e₁⟩ := nonempty_equivalence_restrictLeft (hF := hinv) (hF' := hinv)
    (Iso.refl E.inverse) ⟨e⟩
  obtain ⟨a⟩ := nonempty_equivalence_restrictLeft_comp N E.inverse hinv E.functor hF
    E.counitIso
  obtain ⟨b⟩ := nonempty_equivalence_restrictLeft_comp N' E.inverse hinv E.functor hF
    E.counitIso
  let T := a.inv ≫ e₁.hom ≫ b.hom
  have := PrTensorLemmas.isEquivalence_bimodCatB_inv a
  have := PrTensorLemmas.isEquivalence_bimodCatB e₁
  have := PrTensorLemmas.isEquivalence_bimodCatB b
  have : T.toBimoduleFunctor.toFunctor.IsEquivalence :=
    inferInstanceAs (a.inv.toBimoduleFunctor.toFunctor ⋙
      e₁.hom.toBimoduleFunctor.toFunctor ⋙ b.hom.toBimoduleFunctor.toFunctor).IsEquivalence
  exact BraidedDualizability.nonempty_equivalence_of_isEquivalence T

/-- An equivalence of categories that commutes with both actions along monoidal functors,
compatibly, is one of bimodule categories with the restricted actions. -/
theorem nonempty_equivalence_of_linearOver {Q : BimodCatB A C} {N : BimodCatB B' C'}
    (F : B'.carrier ⥤ A.carrier) [F.Monoidal] (hF : IsCocontinuousLinear k F)
    (G : C'.carrier ⥤ C.carrier) [G.Monoidal] (hG : IsCocontinuousLinear k G)
    {V : N.carrier ⥤ Q.carrier} [V.IsEquivalence] (hV : IsCocontinuousLinear k V)
    (l : TensorCat.LeftLinearOver F V) (r : TensorCat.RightLinearOver G V)
    (h : TensorCat.IsBilinearOver l r) :
    Nonempty (Bicategory.Equivalence N (restrictLeft F hF (restrictRight G hG Q))) := by
  let T := restrictLeft F hF (restrictRight G hG Q)
  let V' : N.carrier ⥤ T.carrier := V
  let H : N ⟶ T :=
    { toBimoduleFunctor :=
        { toFunctor := V'
          leftLinear := TensorCat.leftLinearOfLineator V' l.iso
            (fun f y => l.naturality_left f y) (fun x _ _ g => l.naturality_right x g)
            (fun x x' y => l.associativity x x' y) (fun y => l.unitality y)
          rightLinear := TensorCat.rightLinearOfLineator V' r.iso
            (fun y _ _ f => r.naturality_right y f) (fun g x => r.naturality_left g x)
            (fun y x x' => r.associativity y x x') (fun y => r.unitality y)
          isRightExactLinear := IsCocontinuousLinear.isRightExactLinear k hV
          middle := fun a n b => h a n b }
      preservesColimits := hV.2.2 }
  have : H.toBimoduleFunctor.toFunctor.IsEquivalence := ‹V.IsEquivalence›
  exact BraidedDualizability.nonempty_equivalence_of_isEquivalence H

/-- If, with both actions restricted along monoidal equivalences, the second factor of a composite
is an inverse of the first one, the composite is free of rank one on the right. -/
theorem exists_generator_of_restrict_inverse {M' : BimodCatB B A} (c : BimodCatB.Composite M N Q)
    (c' : BimodCatB.Composite M M' (BimodCatB.regular A)) (F : B'.carrier ⥤ B.carrier)
    [F.Monoidal] [F.IsEquivalence] (hF : IsCocontinuousLinear k F)
    (G : A.carrier ⥤ C.carrier) [G.Monoidal] [G.IsEquivalence] (hG : IsCocontinuousLinear k G)
    (e : Bicategory.Equivalence (restrictLeft F hF M') (restrictLeft F hF (restrictRight G hG N))) :
    ∃ q : Q.carrier,
      ((MonoidalRightAction.curriedAction C.carrier Q.carrier).flip.obj q).IsEquivalence := by
  obtain ⟨e'⟩ := nonempty_equivalence_of_restrictLeft F hF e
  obtain ⟨c''⟩ := nonempty_composite_restrictRight c G hG
  obtain ⟨f⟩ := nonempty_equivalence_composite_congr c' c'' e'
  have := PrTensorLemmas.isEquivalence_bimodCatB f
  have h : ((MonoidalRightAction.curriedAction A.carrier (BimodCatB.regular A).carrier).flip.obj
      (𝟙_ A.carrier)).IsEquivalence :=
    (isFreeOfType_regular A).generator
  let _ := f.hom.toBimoduleFunctor.rightLinear
  let H : (BimodCatB.regular A).carrier ⥤ Q.carrier := f.hom.toBimoduleFunctor.toFunctor
  refine ⟨H.obj (𝟙_ A.carrier), ?_⟩
  have hR : ((MonoidalRightAction.curriedAction A.carrier (BimodCatB.regular A).carrier).flip.obj
      (𝟙_ A.carrier) ⋙ H).IsEquivalence := inferInstance
  have : (G ⋙ (MonoidalRightAction.curriedAction C.carrier Q.carrier).flip.obj
      (H.obj (𝟙_ A.carrier))).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (NatIso.ofComponents
        (fun a => (Functor.RightLinear.μᵣIso f.hom.toBimoduleFunctor.toFunctor
          (𝟙_ A.carrier : (BimodCatB.regular A).carrier) a).symm)
        fun {a a'} g => Functor.OplaxRightLinear.δᵣ_naturality_right
          (F := f.hom.toBimoduleFunctor.toFunctor) _ g) hR
  exact Functor.isEquivalence_of_comp_left G _

end BraidedDualizability.RigidField
