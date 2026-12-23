/-
Tests for the composition functor on bimodule functors.
-/
import Canon.Lemmas.DefectTQFT.Walls.SmallPointed
import Canon.Lemmas.Links.TensorCategory.EndComposition
import Canon.Lemmas.TensorCat.InducedFunctorComp
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndUniversal
import Canon.Published.TensorCategory.EndComposition
import Canon.TensorCat.TC.Adjunction

/-!
# Tests for the composition functor on bimodule functors

* The composition functor exists for the endofunctors of semisimple bimodule categories over
  multifusion categories, such as the vector spaces graded by a group of three elements over
  themselves.
* The value `F ⊠_D G` is isomorphic to every bimodule functor `H` between the relative products with
  `H (m ⊠ n) ≅ F m ⊠ G n`, compatibly with the balancing and the outer actions.  So the identity
  functors compose to the identity, and for the products of the regular bimodule category with `M`
  and `M'` the value at `m` is `F 𝟙 ⊙ₗ G m`.
* The composition functor is unique up to a unique isomorphism of balanced functors that respects
  the isomorphisms `(F ⊠_D G) (m ⊠ n) ≅ F m ⊠ G n`.
-/

namespace Published.TensorCategory.EndCompositionTest

open CategoryTheory MonoidalCategory TensorCat

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe w v

attribute [local instance] centreRightAction centreLeftAction

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, v, v} k} {M M' : FinBimodCat k C D}
  {N N' : FinBimodCat k D E} {P P' : FinBimodCat k C E} {c : FinBimodCat.Composite M N P}
  {c' : FinBimodCat.Composite M' N' P'}

/-- Value. A bimodule functor `H` between the relative products with `H (m ⊠ n) ≅ F m ⊠ G n`,
compatibly with the balancing and the outer actions, is the value `F ⊠_D G`. -/
theorem nonempty_iso_of_isInduced (T : EndComposition c c') (F : M ⟶ M') (G : N ⟶ N') (H : P ⟶ P')
    (h : c.IsInduced c' F G H) : Nonempty ((T.balanced.functor.obj F).obj G ≅ H) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨i, -⟩ := EndComposition.existsUnique_iso_of_isInducedIso (T.isInducedIso F G) he
  exact ⟨i⟩

/-- Value. The identity functors compose to the identity functor. -/
theorem nonempty_unit_iso (T : EndComposition c c) :
    Nonempty ((T.balanced.functor.obj (𝟙 M)).obj (𝟙 N) ≅ 𝟙 P) := by
  refine nonempty_iso_of_isInduced T _ _ _ ⟨fun m n => Iso.refl _, fun {m m' n n'} f g => ?_,
    fun m b n => ?_, fun a m n => ?_, fun m n x => ?_⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change (c.functor.balancing m b n).hom ≫ 𝟙 _ ≫ (c.functor.functor.obj m).map (𝟙 _) =
      𝟙 _ ≫ (c.functor.functor.map (𝟙 _)).app n ≫ (c.functor.balancing m b n).hom
    simp
  · change δₗ (c.functor.functor.flip.obj n) a m ≫ 𝟙 _ ≫ a ⊴ₗ 𝟙 _ =
      𝟙 _ ≫ (c.functor.functor.map (𝟙 _)).app n ≫ δₗ (c.functor.functor.flip.obj n) a m
    simp
  · change δᵣ (c.functor.functor.obj m) n x ≫ 𝟙 _ ≫ 𝟙 _ ⊵ᵣ x =
      𝟙 _ ≫ (c.functor.functor.obj m).map (𝟙 _) ≫ δᵣ (c.functor.functor.obj m) n x
    simp

/-- Property. Composition along the middle category commutes with composition of functors. -/
theorem nonempty_comp_iso {M'' : FinBimodCat k C D} {N'' : FinBimodCat k D E}
    {P'' : FinBimodCat k C E} {c'' : FinBimodCat.Composite M'' N'' P''} (T : EndComposition c c')
    (T' : EndComposition c' c'') (T'' : EndComposition c c'') (F : M ⟶ M') (F' : M' ⟶ M'')
    (G : N ⟶ N') (G' : N' ⟶ N'') :
    Nonempty ((T''.balanced.functor.obj (F ≫ F')).obj (G ≫ G') ≅
      (T.balanced.functor.obj F).obj G ≫ (T'.balanced.functor.obj F').obj G') :=
  nonempty_iso_of_isInduced T'' _ _ _
    (IsInducedFunctor.comp ⟨_, T.isInducedIso F G⟩ ⟨_, T'.isInducedIso F' G'⟩)

/-- Property. The composition functor is unique up to a unique isomorphism of balanced functors that
respects its values at the objects `m ⊠ n`. -/
theorem existsUnique_iso (T T' : EndComposition c c') :
    ∃! e : T.balanced ≅ T'.balanced, ∀ (F : M ⟶ M') (G : N ⟶ N') (m : M.carrier) (n : N.carrier),
      ((e.hom.natTrans.app F).app G).1.app ((c.functor.functor.obj m).obj n) ≫
        (T'.iso F G m n).hom = (T.iso F G m n).hom :=
  EndComposition.existsUnique_iso T T'

/-- Value. For the products of the regular bimodule category of `C` with `M` and `M'`, the functor
`F ⊠_C G` takes `m` to `F 𝟙 ⊙ₗ G m`. -/
theorem nonempty_leftUnit_iso
    (T : EndComposition (FinBimodCat.Composite.leftUnit M) (FinBimodCat.Composite.leftUnit M'))
    (F : FinBimodCat.regular C ⟶ FinBimodCat.regular C) (G : M ⟶ M') (m : M.carrier) :
    Nonempty (((T.balanced.functor.obj F).obj G).toFunctor.obj m ≅
      MonoidalLeftActionStruct.actionObj (C := C.carrier) (F.toFunctor.obj (𝟙_ C.carrier))
        (G.toFunctor.obj m)) :=
  ⟨((T.balanced.functor.obj F).obj G).toFunctor.mapIso (λₗ m).symm ≪≫ T.iso F G (𝟙_ C.carrier) m⟩

section Existence

open FinBimodCat FinBimodCat.Composite

/-- Example. Every relative product of semisimple bimodule categories over multifusion categories
has a composition functor on endofunctors. -/
theorem nonempty_of_isMultifusion [IsAlgClosed k] [CharZero k] [IsMultifusion k C.carrier]
    [IsMultifusion k D.carrier] [IsMultifusion k E.carrier] [IsSemisimple M.carrier]
    [IsSemisimple N.carrier] [IsSemisimple P.carrier] (c : Composite M N P) :
    Nonempty (EndComposition c c) :=
  ⟨.ofEndBalancedFunctor c c.isRightExactBilinear_endProdFunctor_of_isMultifusion⟩

/-- Example. The vector spaces graded by a group of three elements, as a bimodule category over
themselves. -/
theorem nonempty_three : Nonempty (EndComposition
    (leftUnit (regular DefectTQFT.SmallPointed.three))
    (leftUnit (regular DefectTQFT.SmallPointed.three))) :=
  have : IsSemisimple (regular DefectTQFT.SmallPointed.three).carrier :=
    IsMultifusion.toIsSemisimple (k := ℂ) (C := DefectTQFT.SmallPointed.three.carrier)
  nonempty_of_isMultifusion _

end Existence

end Published.TensorCategory.EndCompositionTest
