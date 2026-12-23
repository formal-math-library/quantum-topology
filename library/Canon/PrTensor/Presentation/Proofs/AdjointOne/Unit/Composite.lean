/-
A composite with the unit of a pairing restricts to the whiskered bimodule.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Left.Equivalence
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.Agreement
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.HorizontalValues
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.Restriction

/-!
# The restriction of a composite with the unit

Let `C` be paired with `G` by an equivalence, let `J` go from `G` to `D`, and let `Q` be the
whiskering of `J` by `C`. Pairing the unit of `C` with the pairings of its unit exhibits `J` as the
restriction of the composite of the unit bimodule with `Q`.

* `BraidedDualizability.AdjointOne.isEquivalence_unitComposite`: the pairing is an equivalence.
* `BraidedDualizability.AdjointOne.nonempty_rightRestriction_unitComposite`: the restriction.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon Canon.CentralAlgebra.MopPairing

section Balance

universe w v u

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {I P K : CentralAlgebra A B} {U : CenteredBimodule I P} {Q : CenteredBimodule P K}
  {Z : CenteredBimodule I K} (V : VerticalComposition U Q Z)

/-- The balancing carries acting on both entries to acting on the second. -/
theorem balance_inv_map_balance (e : U.carrier) {p p' : P.carrier} {y y' : Q.carrier}
    (f : p ⟶ p') (r : y ⟶ y') :
    (V.balance e p y).inv ≫ (V.toFunctor.obj (e ⊙ᵣ p)).map r ≫
        (V.toFunctor.map (e ⊴ᵣ f)).app y' ≫ (V.balance e p' y').hom =
      (V.toFunctor.obj e).map (p ⊴ₗ r ≫ f ⊵ₗ y') := by
  rw [reassoc_of% (CrossedValues.balance_inv_naturality_right V e p r),
    reassoc_of% (CrossedValues.balance_inv_naturality_middle V e f y')]
  simp

/-- The balancing carries acting by a map to the unit to acting by it on the second entry. -/
theorem balance_inv_map_unit (e : U.carrier) {p : P.carrier} (y : Q.carrier)
    (f : p ⟶ 𝟙_ P.carrier) :
    (V.balance e p y).inv ≫ (V.toFunctor.map (e ⊴ᵣ f ≫ (ρᵣ e).hom)).app y =
      (V.toFunctor.obj e).map (f ⊵ₗ y ≫ (λₗ y).hom) := by
  rw [Functor.map_comp, NatTrans.comp_app,
    reassoc_of% (CrossedValues.balance_inv_naturality_middle V e f y), Functor.map_comp]
  refine congrArg (_ ≫ ·) ?_
  rw [Iso.inv_comp_eq]
  exact (V.triangle e y).symm

variable {C G D J : Type*} [Category C] [MonoidalCategory C] [Category G] [MonoidalCategory G]
  [Category D] [MonoidalCategory D] [Category J] [MonoidalLeftAction G J]
  [MonoidalRightAction D J] {middle : ∀ (g : G) (x : J) (d : D), (g ⊙ₗ x) ⊙ᵣ d ≅ g ⊙ₗ (x ⊙ᵣ d)}
  {π : C × G ⥤ P.carrier} [π.Monoidal] {κ : C × D ⥤ K.carrier} [κ.Monoidal]
  {j : J ⥤ Q.carrier} (X : CrossedValues k π κ j middle)

/-- An agreement of the values is carried to the composite. -/
theorem composite_middle (e : U.carrier) (x : J) {w : C × D} {g : G} {d : D}
    (fK : κ.obj w ⟶ κ.obj (𝟙_ C, d)) (f₀ : π.obj (w.1, 𝟙_ G) ⟶ π.obj (𝟙_ C, g))
    (s : x ⊙ᵣ w.2 ⟶ x) (r : g ⊙ₗ x ⟶ x ⊙ᵣ d)
    (hv : j.obj x ⊴ᵣ fK ≫ (X.cross x (𝟙_ C, d)).hom ≫ η π ⊵ₗ _ ≫ (λₗ _).hom =
      (X.cross x w).hom ≫ (π.obj (w.1, 𝟙_ G) ⊴ₗ j.map s ≫ f₀ ⊵ₗ j.obj x) ≫
        (X.move g x).hom ≫ j.map r) :
    ((X.act V e x w).hom ≫ (V.toFunctor.obj _).map (j.map s) ≫
        (V.toFunctor.map (e ⊴ᵣ f₀)).app (j.obj x) ≫ (X.bal V e g x).hom) ≫
          (V.toFunctor.obj e).map (j.map r) =
      (V.toFunctor.obj e).obj (j.obj x) ⊴ᵣ fK ≫ (X.act V e x (𝟙_ C, d)).hom ≫
        (V.toFunctor.map (e ⊴ᵣ η π ≫ (ρᵣ e).hom)).app _ := by
  simp only [CrossedValues.act_hom, CrossedValues.bal_hom, Category.assoc]
  rw [reassoc_of% (balance_inv_map_balance V e f₀ (j.map s)),
    reassoc_of% (V.rightIso_naturality_right e (j.obj x) fK)]
  erw [balance_inv_map_unit V e _ (η π)]
  refine congrArg (_ ≫ ·) ?_
  simp only [← Functor.map_comp]
  exact congrArg (V.toFunctor.obj e).map hv.symm

end Balance

section Values

universe w v u

attribute [local instance] CenteredBimodule.outerRightAction CenteredBimodule.outerLeftAction

/-- The pasting of a crossing with a map of pairs and the middle isomorphisms. -/
private theorem image_paste {W : Type*} [Category W] {o o' z₀ z₁ c₀ c₁ r r₀ : W}
    {f : o ⟶ o'} {g : o' ⟶ z₀} {R : o' ⟶ c₁} {K : o ⟶ c₀} {θ : c₀ ⟶ c₁} {i : c₁ ⟶ c₁}
    {ρ : c₁ ⟶ r} {ρ₀ : c₀ ⟶ r₀} {θ₀ : r₀ ⟶ r} {mid : r ⟶ z₁} {rest : z₁ ⟶ z₀}
    (hmid : g = R ≫ ρ ≫ mid ≫ rest) (hf : f ≫ R = K ≫ θ ≫ i) (hi : i = 𝟙 _)
    (hex : θ ≫ ρ = ρ₀ ≫ θ₀) :
    f ≫ g = K ≫ (ρ₀ ≫ θ₀ ≫ mid) ≫ rest := by
  rw [hmid, reassoc_of% hf, hi, Category.id_comp, reassoc_of% hex]
  simp

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A₁ A₂} {G D : CentralAlgebra A₂ A₃} {P K : CentralAlgebra A₁ A₃}
  {γ₀ : CentralAlgebraComposition C G P} {γ : CentralAlgebraComposition C D K}
  {M : CenteredBimodule C C} {J : CenteredBimodule G D} {Z : CenteredBimodule P K}
  (n : HorizontalComposition γ₀ γ M J Z) (o : CentralObject M)

/-- The middle isomorphisms under crossing, after a map to an image of the middle category. -/
theorem crossedValues_middle_image (a : A₂.carrier) (x : J.carrier) {c : C.carrier}
    (θ : c ⟶ (C.central.right.obj a).1) :
    (n.toFunctor.obj o.obj).obj x ⊴ᵣ
          (γ.proj.map ((inclLeft C.carrier D.carrier).map θ) ≫ γ.middle.hom.app a) ≫
        (crossValue n o x (𝟙_ C.carrier, (D.central.left.obj a).1)).hom ≫
          η γ₀.proj ⊵ₗ _ ≫ (λₗ _).hom =
      (crossValue n o x (c, 𝟙_ D.carrier)).hom ≫
        (γ₀.proj.obj (c, 𝟙_ G.carrier) ⊴ₗ (n.toFunctor.obj o.obj).map (ρᵣ x).hom ≫
          (γ₀.proj.map ((inclLeft C.carrier G.carrier).map θ) ≫ γ₀.middle.hom.app a) ⊵ₗ
            (n.toFunctor.obj o.obj).obj x) ≫
          (objLeftIso n (G.central.left.obj a).1 o.obj x).hom ≫
            (n.toFunctor.obj o.obj).map (J.centeredLeft.iso a x).hom := by
  refine ((congrArg (· ≫ _) (MonoidalRightAction.actionHomRight_comp _ _ _)).trans
    (Category.assoc _ _ _)).trans ?_
  refine Eq.trans (image_paste (crossedValues_middle n o a x)
    (crossValue_naturality n o x ((inclLeft C.carrier D.carrier).map θ)) ?_
    (MonoidalLeftAction.action_exchange _ _).symm) ?_
  · simp [constUnit]
  · exact congrArg (fun t ↦ _ ≫ (_ ≫ t) ≫ _) (MonoidalLeftAction.comp_actionHomLeft _ _ _).symm

end Values

universe w

attribute [local instance] endofunctorMonoidalCategory CenteredBimodule.outerRightAction
  CenteredBimodule.outerLeftAction

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C : CentralAlgebra A B} {G D : CentralAlgebra B A} {P K : CentralAlgebra A A}
  (h : CentralAlgebra.MopPairing C G)
  {γ₀ : CentralAlgebraComposition C G P} {γ : CentralAlgebraComposition C D K}
  (E : P.carrier ⥤ CocontinuousLinearFunctor k C.carrier C.carrier) [E.Monoidal]
  (α : γ₀.proj ⋙ E ≅ h.pairAction) [NatTrans.IsMonoidal α.hom]
  (hE : ∀ m, IsCocontinuousLinear k ((CentralAlgebra.MopPairing.rightEndofunctor E).flip.obj m))
  {J : CenteredBimodule G D} {Q : CenteredBimodule P K}
  {Z : CenteredBimodule (CentralAlgebra.id A) K}
  (nQ : HorizontalComposition γ₀ γ C.identityBimodule J Q)
  (V : VerticalComposition (h.unit E α hE) Q Z)

/-- Pairing the unit with the pairings of the unit is an equivalence. -/
theorem isEquivalence_unitComposite [h.functor.IsEquivalence] :
    (nQ.toFunctor.obj (𝟙_ C.carrier) ⋙ V.toFunctor.obj (𝟙_ C.carrier)).IsEquivalence := by
  let U := h.unit E α hE
  let := MonoidalCategory.selRightfAction P.carrier
  let g : G.carrier ⥤ P.carrier := inclRight C.carrier G.carrier ⋙ γ₀.proj
  let := restrictRightAction g P.carrier
  let := restrictRightAction g U.carrier
  let j : J.carrier ⥤ Q.carrier := nQ.toFunctor.obj (𝟙_ C.carrier)
  have := U.toPresentableLinearCategory.isLocallyPresentable
  have := J.toPresentableLinearCategory.isLocallyPresentable
  have hj : IsCocontinuousLinear k j :=
    nQ.universal.isCocontinuousBilinear.cocontinuousLinear_left (𝟙_ C.carrier)
  have hV := (BalancedFunctor.isBalancedDeligneKellyProduct_restrictAlongRight_iff (j := j)
    (g := g) (hj := nQ.toComponentwiseBalancedFunctor.objLeftLinear (𝟙_ C.carrier)) hj
    (fun q ↦ Q.toTensorCatBimodule.isCocontinuousLinear_left q)
    (fun t ↦ Q.toTensorCatBimodule.isCocontinuousLinear_left' t)
    (HorizontalComposition.isBalancedDeligneKellyProduct_inducedRight nQ)
    (fun q ↦ U.toTensorCatBimodule.isCocontinuousLinear_right q)
    (fun m ↦ U.toTensorCatBimodule.isCocontinuousLinear_right' m)
    ⟨V.toBimoduleBalancedFunctor.toBalancedFunctor,
      V.universal.isCocontinuousBilinear⟩).2 V.universal
  have : (unmopFunctor C.carrier).IsEquivalence :=
    (MonoidalOpposite.unmopEquiv C.carrier).isEquivalence_functor
  have : (h.functor ⋙ unmopFunctor C.carrier).IsEquivalence := Functor.isEquivalence_trans _ _
  obtain ⟨b⟩ := h.nonempty_unit_inclRight E α
  have : ((MonoidalRightAction.curriedAction G.carrier U.carrier).flip.obj
      (𝟙_ C.carrier : U.carrier)).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := h.functor ⋙ unmopFunctor C.carrier)
      (b.symm ≪≫ NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
        (Category.comp_id _).trans (Category.id_comp _).symm)
  exact hV.isEquivalence_obj (𝟙_ C.carrier)
    (fun q ↦ U.toTensorCatBimodule.isCocontinuousLinear_right (g.obj q))
    (fun m ↦ γ₀.isCocontinuousLinear_inclRight.comp
      (U.toTensorCatBimodule.isCocontinuousLinear_right' m))
    (fun q ↦ J.toTensorCatBimodule.isCocontinuousLinear_left q)
    (fun c ↦ J.toTensorCatBimodule.isCocontinuousLinear_left' c)

include hE nQ V in
/-- The composite of the unit of a pairing with a whiskering restricts to the whiskered
bimodule. -/
theorem nonempty_rightRestriction_unitComposite [h.functor.IsEquivalence]
    (hmid : ∀ b, E.map (γ₀.middle.hom.app b) ≫
        α.hom.app (𝟙_ C.carrier, (G.central.left.obj b).1) =
      α.hom.app ((C.central.right.obj b).1, 𝟙_ G.carrier) ≫ h.middle.hom.app b) :
    Nonempty (RightRestriction h γ J Z.carrier) := by
  let U := h.unit E α hE
  let _ : MonoidalRightAction (C.carrier × G.carrier) U.carrier :=
    restrictRightAction γ₀.proj U.carrier
  let _ : MonoidalRightAction (C.carrier × D.carrier) Z.carrier :=
    restrictRightAction γ.proj Z.carrier
  let o := unitCentralObject C
  let X := crossedValues nQ o
  let PB := X.pairedBalancing V
  let e : U.carrier := 𝟙_ C.carrier
  obtain ⟨L, hL⟩ := PB.exists_fstLinear e (u := h.functor) (generatorAgree h E α)
    (generatorAgree_natural h E α) (generatorAgree_tensor h E α) (generatorAgree_unit h E α)
    (fun g x ↦ BimoduleCategory.triangle_right (k := k) g x)
  obtain ⟨R, hR⟩ := PB.exists_sndLinear e
  have := isEquivalence_unitComposite h E α hE nQ V
  refine ⟨{
    functor := nQ.toFunctor.obj (𝟙_ C.carrier) ⋙ V.toFunctor.obj (𝟙_ C.carrier)
    cocontinuous := (nQ.universal.isCocontinuousBilinear.cocontinuousLinear_left _).comp
      (V.universal.isCocontinuousBilinear.cocontinuousLinear_left _)
    fstLinear := L
    sndLinear := R
    exchange := fun g x d ↦ ?_
    middle := fun b x ↦ ?_ }⟩
  · have := PB.fstIso_sndIso e (generatorAgree h E α) g x d
    rw [← hL g x, ← hR (g ⊙ₗ x) d, ← hR x d, ← hL g (x ⊙ᵣ d)] at this
    exact this
  refine ((congrArg (· ≫ _) (hL (G.leftFunctor.obj b) x)).trans ?_).trans
    (congrArg (_ ≫ ·) (hR x (D.leftFunctor.obj b)).symm)
  refine Eq.trans (congrArg (fun t ↦ (_ ≫ _ ≫ (V.toFunctor.map t).app _ ≫ _) ≫ _)
    (generatorAgree_middle h E α hmid b)) ?_
  exact composite_middle V X e x (γ.proj.map ((inclLeft C.carrier D.carrier).map
      (h.leftIso.hom.app b).unmop) ≫ γ.middle.hom.app b) _ (ρᵣ x).hom (J.centeredLeft.iso b x).hom
    (crossedValues_middle_image nQ o b x (h.leftIso.hom.app b).unmop)

end BraidedDualizability.AdjointOne

end
