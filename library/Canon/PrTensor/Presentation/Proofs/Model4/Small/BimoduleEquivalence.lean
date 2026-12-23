import Canon.PrTensor.Presentation.Proofs.Model4.Small.BimoduleCode
import Canon.PrTensor.Presentation.Proofs.Model4.Small.BimoduleAgreement
import Canon.PrTensor.Presentation.Proofs.Model4.Small.LinearExtension
import Canon.Lemmas.PrTensor.Tensor

/-!
# Centered bimodule categories with one code

Two centered bimodule categories which realise one code are equivalent by a centered bimodule
functor.

## Main result

* `BraidedDualizability.BrTensModel.Small.exists_hom_of_realises`
-/

open CategoryTheory Limits MonoidalCategory
open Functor.OplaxLeftLinear Functor.OplaxRightLinear Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace BraidedDualizability.BrTensModel.Small

attribute [local instance] Cardinal.fact_isRegular_aleph0

open PrTensor TensorCat.BimoduleCategory

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}
  {a b c d : Type u} [SmallCategory a] [SmallCategory b] [SmallCategory c] [SmallCategory d]
  [MonoidalCategory c] [MonoidalCategory d] {vC : a × b → c} {vD : a × b → d}

-- Simplification matches objects of bimodule categories only up to unfolding.
set_option backward.isDefEq.respectTransparency false in
/-- Two centered bimodule categories which realise one code over compact dense subcategories are
equivalent by a centered bimodule functor. -/
theorem exists_hom_of_realises (e : c ⥤ C.carrier) (e' : d ⥤ D.carrier) [e.Monoidal]
    [e'.Monoidal] (he : IsCompactDense e) (he' : IsCompactDense e') {jA : a ⥤ A.carrier}
    {jB : b ⥤ B.bop.carrier} (hjA : IsCompactDense jA) (hjB : IsCompactDense jB)
    (σ : ∀ p : a × b, (C.functor.obj (jA.obj p.1, jB.obj p.2)).1 ≅ e.obj (vC p))
    (σ' : ∀ p : a × b, (D.functor.obj (jA.obj p.1, jB.obj p.2)).1 ≅ e'.obj (vD p))
    (s : BimodCode k c d vC vD) (M N : CenteredBimod C D)
    (h : s.Realises e e' (fun p ↦ (jA.obj p.1, jB.obj p.2)) σ σ' M)
    (h₀ : s.Realises e e' (fun p ↦ (jA.obj p.1, jB.obj p.2)) σ σ' N) :
    ∃ F : M ⟶ N, F.toHom.toBimoduleFunctor.toFunctor.IsEquivalence := by
  obtain ⟨j, _, _, hj, L, R, Ln₁, Ln₂, Rn₁, Rn₂, La, Lu, Ra, Ru, Hm, Hc⟩ := h
  obtain ⟨i, _, _, hi, L', R', Ln₁', Ln₂', Rn₁', Rn₂', La', Lu', Ra', Ru', Hm', Hc'⟩ := h₀
  have := M.toBimodCatB.isLocallyPresentable
  have := N.toBimodCatB.isLocallyPresentable
  obtain ⟨κ, _, hκ⟩ := IsLocallyPresentable.exists_cardinal.{u} M.carrier
  obtain ⟨κ', _, hκ'⟩ := IsLocallyPresentable.exists_cardinal.{u} N.carrier
  obtain ⟨Φ, hΦe, ⟨ι⟩⟩ := exists_equivalence_of_compactDense hj hi
  have : HasFiniteCoproducts M.carrier := ⟨fun _ ↦ inferInstance⟩
  have : HasFiniteBiproducts M.carrier := HasFiniteBiproducts.of_hasFiniteCoproducts
  obtain ⟨hΦ, -, -⟩ := isCocontinuousLinear_of_compactDense (k := k) hj ι
  have : PreservesColimitsOfSize.{u, u} Φ := hΦ.2.2
  let Al' := MonoidalLeftAction.curriedAction C.carrier N.carrier
  let Ar' := MonoidalRightAction.curriedAction D.carrier N.carrier
  let θl (x : c) (t : s.lin.Obj) : Φ.obj (e.obj x ⊙ₗ j.obj t) ≅ e.obj x ⊙ₗ Φ.obj (j.obj t) :=
    Φ.mapIso (L x t) ≪≫ ι.app ((s.left.obj x).obj t) ≪≫ (L' x t).symm ≪≫
      (Al'.obj (e.obj x)).mapIso (ι.app t).symm
  let θr (x : d) (t : s.lin.Obj) : Φ.obj (j.obj t ⊙ᵣ e'.obj x) ≅ Φ.obj (j.obj t) ⊙ᵣ e'.obj x :=
    Φ.mapIso (R x t) ≪≫ ι.app ((s.right.obj x).obj t) ≪≫ (R' x t).symm ≪≫
      (Ar'.obj (e'.obj x)).mapIso (ι.app t).symm
  have sl (x : c) (t : s.lin.Obj) :
      (θl x t).hom ≫ (e.obj x ⊴ₗ ι.hom.app t) ≫ (L' x t).hom =
        Φ.map (L x t).hom ≫ ι.hom.app ((s.left.obj x).obj t) := by
    simp [θl, Al', ← MonoidalLeftAction.actionHomRight_comp_assoc]
  have sr (x : d) (t : s.lin.Obj) :
      (θr x t).hom ≫ (ι.hom.app t ⊵ᵣ e'.obj x) ≫ (R' x t).hom =
        Φ.map (R x t).hom ≫ ι.hom.app ((s.right.obj x).obj t) := by
    simp [θr, Ar', ← MonoidalRightAction.comp_actionHomLeft_assoc]
  have nι {x y : s.lin.Obj} (f : x ⟶ y) :
      Φ.map (j.map f) ≫ ι.hom.app y = ι.hom.app x ≫ i.map f := ι.hom.naturality f
  have hl₁ {x x' : c} (f : x ⟶ x') (t : s.lin.Obj) :
      Φ.map (e.map f ⊵ₗ j.obj t) ≫ (θl x' t).hom =
        (θl x t).hom ≫ (e.map f ⊵ₗ Φ.obj (j.obj t)) := by
    rw [← cancel_mono ((e.obj x' ⊴ₗ ι.hom.app t) ≫ (L' x' t).hom), Category.assoc, sl,
      ← Φ.map_comp_assoc, Ln₁, Φ.map_comp_assoc, nι, Category.assoc,
      ← MonoidalLeftAction.action_exchange_assoc, Ln₁', reassoc_of% sl]
  have hl₂ (x : c) {t t' : s.lin.Obj} (f : t ⟶ t') :
      Φ.map (e.obj x ⊴ₗ j.map f) ≫ (θl x t').hom =
        (θl x t).hom ≫ (e.obj x ⊴ₗ Φ.map (j.map f)) := by
    rw [← cancel_mono ((e.obj x ⊴ₗ ι.hom.app t') ≫ (L' x t').hom), Category.assoc, sl,
      ← Φ.map_comp_assoc, Ln₂, Φ.map_comp_assoc, nι, Category.assoc,
      ← MonoidalLeftAction.actionHomRight_comp_assoc, nι,
      MonoidalLeftAction.actionHomRight_comp_assoc, Ln₂', reassoc_of% sl]
  have hr₁ {x x' : d} (f : x ⟶ x') (t : s.lin.Obj) :
      Φ.map (j.obj t ⊴ᵣ e'.map f) ≫ (θr x' t).hom =
        (θr x t).hom ≫ (Φ.obj (j.obj t) ⊴ᵣ e'.map f) := by
    rw [← cancel_mono ((ι.hom.app t ⊵ᵣ e'.obj x') ≫ (R' x' t).hom), Category.assoc, sr,
      ← Φ.map_comp_assoc, Rn₁, Φ.map_comp_assoc, nι, Category.assoc,
      MonoidalRightAction.action_exchange_assoc, Rn₁', reassoc_of% sr]
  have hr₂ (x : d) {t t' : s.lin.Obj} (f : t ⟶ t') :
      Φ.map (j.map f ⊵ᵣ e'.obj x) ≫ (θr x t').hom =
        (θr x t).hom ≫ (Φ.map (j.map f) ⊵ᵣ e'.obj x) := by
    rw [← cancel_mono ((ι.hom.app t' ⊵ᵣ e'.obj x) ≫ (R' x t').hom), Category.assoc, sr,
      ← Φ.map_comp_assoc, Rn₂, Φ.map_comp_assoc, nι, Category.assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, nι,
      MonoidalRightAction.comp_actionHomLeft_assoc, Rn₂', reassoc_of% sr]
  have tl (x y : C.carrier) {m m' : N.carrier} (f : m ⟶ m') :
      (αₗ x y m).hom ≫ (x ⊴ₗ y ⊴ₗ f) = ((x ⊗ y) ⊴ₗ f) ≫ (αₗ x y m').hom := by simp
  have tr (x y : D.carrier) {m m' : N.carrier} (f : m ⟶ m') :
      (αᵣ m x y).hom ≫ ((f ⊵ᵣ x) ⊵ᵣ y) = (f ⊵ᵣ (x ⊗ y)) ≫ (αᵣ m' x y).hom := by simp
  have nm {x : C.carrier} {y : D.carrier} {m m' : N.carrier} (f : m ⟶ m') :
      ((x ⊴ₗ f) ⊵ᵣ y) ≫ (middleAssocIso x m' y).hom =
        (middleAssocIso x m y).hom ≫ (x ⊴ₗ (f ⊵ᵣ y)) := by
    simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
      middleAssocIso_hom_naturality (𝟙 x) f (𝟙 y)
  obtain ⟨instL, hL⟩ := exists_leftLinear (N := N.toBimodCatB) hj Φ (e := e) he θl hl₁ hl₂
    (fun δ' nl nr hg x x' t ↦ by
      rw [← cancel_mono ((e.obj x ⊴ₗ e.obj x' ⊴ₗ ι.hom.app t) ≫ (e.obj x ⊴ₗ (L' x' t).hom) ≫
        (L' x ((s.left.obj x').obj t)).hom)]
      simp only [Category.assoc]
      simp only [← MonoidalLeftAction.actionHomRight_comp_assoc]
      rw [hg x' t, sl]
      simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
      rw [← reassoc_of% nr, hg, sl, reassoc_of% tl, ← La',
        MonoidalLeftAction.action_exchange_assoc, ← reassoc_of% nl, hg, reassoc_of% sl, ← nι]
      simp only [← Φ.map_comp_assoc, ← La])
    (fun t ↦ by
      have : IsIso ((ε e ⊵ₗ i.obj t) ≫ (L' (𝟙_ c) t).hom ≫ i.map (s.leftUnit t)) := by
        rw [Lu']
        infer_instance
      have := IsIso.of_isIso_comp_left (ε e ⊵ₗ i.obj t)
        ((L' (𝟙_ c) t).hom ≫ i.map (s.leftUnit t))
      have := IsIso.of_isIso_comp_left (L' (𝟙_ c) t).hom (i.map (s.leftUnit t))
      rw [← cancel_mono ((e.obj (𝟙_ c) ⊴ₗ ι.hom.app t) ≫ (L' (𝟙_ c) t).hom ≫
        i.map (s.leftUnit t))]
      simp only [Category.assoc]
      rw [reassoc_of% sl, ← nι, ← MonoidalLeftAction.action_exchange_assoc, Lu',
        MonoidalLeftAction.unit_actionHomRight]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
      rw [← Φ.map_comp_assoc, ← Φ.map_comp_assoc, Category.assoc, Lu])
  obtain ⟨instR, hR⟩ := exists_rightLinear (N := N.toBimodCatB) hj Φ (e := e') he' θr hr₁ hr₂
    (fun δ' nl nr hg x x' t ↦ by
      rw [← cancel_mono (((ι.hom.app t ⊵ᵣ e'.obj x) ⊵ᵣ e'.obj x') ≫
        ((R' x t).hom ⊵ᵣ e'.obj x') ≫ (R' x' ((s.right.obj x).obj t)).hom)]
      simp only [Category.assoc]
      simp only [← MonoidalRightAction.comp_actionHomLeft_assoc]
      rw [hg x t, sr]
      simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
      rw [← reassoc_of% nr, hg, sr, reassoc_of% tr, ← Ra',
        ← MonoidalRightAction.action_exchange_assoc, ← reassoc_of% nl, hg, reassoc_of% sr, ← nι]
      simp only [← Φ.map_comp_assoc, ← Ra])
    (fun t ↦ by
      have : IsIso ((i.obj t ⊴ᵣ ε e') ≫ (R' (𝟙_ d) t).hom ≫ i.map (s.rightUnit t)) := by
        rw [Ru']
        infer_instance
      have := IsIso.of_isIso_comp_left (i.obj t ⊴ᵣ ε e')
        ((R' (𝟙_ d) t).hom ≫ i.map (s.rightUnit t))
      have := IsIso.of_isIso_comp_left (R' (𝟙_ d) t).hom (i.map (s.rightUnit t))
      rw [← cancel_mono ((ι.hom.app t ⊵ᵣ e'.obj (𝟙_ d)) ≫ (R' (𝟙_ d) t).hom ≫
        i.map (s.rightUnit t))]
      simp only [Category.assoc]
      rw [reassoc_of% sr, ← nι, MonoidalRightAction.action_exchange_assoc, Ru',
        MonoidalRightAction.unit_actionHomRight]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
      rw [← Φ.map_comp_assoc, ← Φ.map_comp_assoc, Category.assoc, Ru])
  have hmid := middle_of_generators (N := N.toBimodCatB) hj he he' Φ fun x t x' ↦ by
    rw [← cancel_mono ((e.obj x ⊴ₗ (ι.hom.app t ⊵ᵣ e'.obj x')) ≫ (e.obj x ⊴ₗ (R' x' t).hom) ≫
      (L' x ((s.right.obj x').obj t)).hom)]
    simp only [Category.assoc]
    rw [← MonoidalLeftAction.actionHomRight_comp_assoc _ (δᵣ Φ _ _),
      ← MonoidalLeftAction.actionHomRight_comp_assoc, Category.assoc, hR, sr,
      MonoidalLeftAction.actionHomRight_comp_assoc, ← δₗ_naturality_right_assoc, hL, sl,
      ← reassoc_of% nm, ← Hm',
      ← MonoidalRightAction.comp_actionHomLeft_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc,
      Category.assoc, hL, sl, MonoidalRightAction.comp_actionHomLeft_assoc,
      ← δᵣ_naturality_left_assoc, hR, reassoc_of% sr, ← nι]
    simp only [← Φ.map_comp_assoc, ← Hm]
  let F₀ : M.toBimodCatB ⟶ N.toBimodCatB :=
    { toBimoduleFunctor :=
        { toFunctor := Φ
          isRightExactLinear := hΦ.isRightExactLinear
          middle := hmid }
      preservesColimits := hΦ.2.2 }
  refine ⟨⟨F₀, centering_of_generators hj hjA hjB Φ fun x y t ↦ ?_⟩, hΦe⟩
  rw [← cancel_mono ((Φ.obj (j.obj t) ⊴ᵣ (σ' (x, y)).hom) ≫
    (ι.hom.app t ⊵ᵣ e'.obj (vD (x, y))) ≫ (R' (vD (x, y)) t).hom)]
  simp only [Category.assoc]
  rw [← δᵣ_naturality_right_assoc, hR, sr, MonoidalRightAction.action_exchange_assoc,
    ← reassoc_of% CenteredBimod.actionHomRight_comp_centering N, ← Hc' (x, y) t,
    MonoidalLeftAction.action_exchange_assoc, ← δₗ_naturality_left_assoc, hL,
    reassoc_of% sl, ← nι]
  simp only [← Φ.map_comp_assoc, ← Hc (x, y) t]

end BraidedDualizability.BrTensModel.Small
