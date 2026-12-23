import Canon.PrTensor.Presentation.Proofs.Model.BimoduleExistence
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.CenterTransport
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CenteredCode

/-!
# Centered crossings of coded bimodule categories, taken back

A bimodule category over the codes of two tensor categories is one over the tensor categories
themselves along encoding, and a centered crossing between functors to the centres of the codes
becomes one between functors to the centres of the tensor categories.

## Main definitions

* `BraidedDualizability.BrTensModel.uncodedCrossing`: a crossing seen over the tensor categories.

## Main results

* `BraidedDualizability.BrTensModel.IsCenteredCrossing.uncoded`: uncoded crossings are centered.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe w v u u₁ u₂ u₃ u₀

section Push

variable {T : Type u₁} [Category.{v} T] [MonoidalCategory T]
  {T' : Type u₂} [Category.{v} T'] [MonoidalCategory T']
  (D : T' ⥤ T) [D.Monoidal] [D.Full] [D.Faithful] (E : T ⥤ T') [E.Monoidal]
  (η : E ⋙ D ≅ 𝟭 T) [NatTrans.IsMonoidal η.hom]

/-- The functor carries a half-braiding to the crossing of the image. -/
theorem map_halfBraiding_push (z : Center T) (x : T) :
    E.map (z.2.β x).hom =
      δ E z.1 x ≫ (pushCrossing D E η z.1 z.2.β (E.obj x)).hom ≫ μ E x z.1 := by
  apply D.map_injective
  rw [← cancel_mono ((pushApp D E η (x ⊗ z.1)).hom), pushIso_naturality, D.map_comp, D.map_comp,
    map_pushCrossing]
  have hl : (pushApp D E η (z.1 ⊗ x)).hom = D.map (δ E z.1 x) ≫ δ D (E.obj z.1) (E.obj x) ≫
      ((pushApp D E η z.1).hom ⊗ₘ (pushApp D E η x).hom) := by
    rw [← pushIso_tensor D E η, Functor.Monoidal.δ_μ_assoc, ← D.map_comp_assoc,
      Functor.Monoidal.δ_μ, CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [Category.assoc]
  rw [pushIso_tensor, hl]
  simp only [Category.assoc]
  congr 2
  rw [tensorHom_def, tensorHom_def']
  simp

end Push

section Structure

variable {k : Type w} [CommRing k]
  {A : Type u₀} [Category.{v} A] [MonoidalCategory A]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {G₀ : A ⥤ Center C} [G₀.Monoidal] {G₁ : A ⥤ Center D} [G₁.Monoidal]
  {M : Type u₃} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]

/-- A centered crossing at a tensor product is that of the factors in turn, between the
constraints of the two functors. -/
theorem IsCenteredCrossing.tensor_hom
    {e : ∀ (a : A) (m : M), (G₀.obj a).1 ⊙ₗ m ≅ m ⊙ᵣ (G₁.obj a).1}
    (he : IsCenteredCrossing k M G₀ G₁ e) (a b : A) (m : M) :
    (e (a ⊗ b) m).hom = (δ G₀ a b).f ⊵ₗ m ≫ (αₗ (G₀.obj a).1 (G₀.obj b).1 m).hom ≫
      (G₀.obj a).1 ⊴ₗ (e b m).hom ≫
        (BimoduleCategory.middle k (G₀.obj a).1 m (G₁.obj b).1).inv ≫
          (e a m).hom ⊵ᵣ (G₁.obj b).1 ≫ (αᵣ m (G₁.obj a).1 (G₁.obj b).1).inv ≫
            m ⊴ᵣ (μ G₁ a b).f := by
  refine Eq.trans ?_ (congrArg ((δ G₀ a b).f ⊵ₗ m ≫ ·) (he.crossesTensor a b m))
  erw [← MonoidalLeftAction.comp_actionHomLeft_assoc,
    show (δ G₀ a b).f ≫ (μ G₀ a b).f = 𝟙 _ from
      congrArg Center.Hom.f (Functor.Monoidal.δ_μ G₀ a b),
    MonoidalLeftAction.id_actionHomLeft, Category.id_comp]

end Structure

section Uncode

variable {k : Type u} [Field k] {S T : Canon.TensorCat.{u, u, u + 1} k} {N : PrCode k}
  [MonoidalLeftAction (TensorCat.code S).Obj N.Obj]
  [MonoidalRightAction (TensorCat.code T).Obj N.Obj]
  [BimoduleCategory k (TensorCat.code S).Obj (TensorCat.code T).Obj N.Obj]
  [IsCocontinuousBimodule (TensorCat.code S).Obj (TensorCat.code T).Obj N.Obj]
  {Z W : Type (u + 1)} [Category.{u} Z] [MonoidalCategory Z] [Category.{u} W] [MonoidalCategory W]
  {L : Z ⥤ Center S.carrier} [L.Monoidal] {R : Z ⥤ Center T.carrier} [R.Monoidal]
  {G₀ : W ⥤ Center (TensorCat.code S).Obj} [G₀.Monoidal]
  {G₁ : W ⥤ Center (TensorCat.code T).Obj} [G₁.Monoidal]
  {F : Z ⥤ W} [F.Monoidal]
  (θ₀ : F ⋙ G₀ ≅ L ⋙ codePush S) (θ₁ : F ⋙ G₁ ≅ R ⋙ codePush T)
  (e : ∀ (a : W) (m : N.Obj), (G₀.obj a).1 ⊙ₗ m ≅ m ⊙ᵣ (G₁.obj a).1)

/-- A crossing over the codes, seen over the tensor categories along comparisons with the pushed
functors. -/
def uncodedCrossing (z : Z) (m : (TensorCatBimodule.ofCode S T N).carrier) :
    (L.obj z).1 ⊙ₗ m ≅ m ⊙ᵣ (R.obj z).1 := by
  exact ((MonoidalLeftAction.actionRight (TensorCat.code S).Obj (show N.Obj from m)).mapIso
      ((Center.forget _).mapIso (θ₀.app z)).symm :
        (TensorCat.encode S).obj (L.obj z).1 ⊙ₗ (show N.Obj from m) ≅
          (G₀.obj (F.obj z)).1 ⊙ₗ (show N.Obj from m)) ≪≫
    e (F.obj z) m ≪≫
      ((MonoidalRightAction.actionLeft (TensorCat.code T).Obj (show N.Obj from m)).mapIso
        ((Center.forget _).mapIso (θ₁.app z)) :
          (show N.Obj from m) ⊙ᵣ (G₁.obj (F.obj z)).1 ≅
            (show N.Obj from m) ⊙ᵣ (TensorCat.encode T).obj (R.obj z).1)

variable [NatTrans.IsMonoidal θ₀.hom] [NatTrans.IsMonoidal θ₁.hom] {θ₀ θ₁ e}

/-- A centered crossing over the codes gives one over the tensor categories. -/
theorem IsCenteredCrossing.uncoded (he : IsCenteredCrossing k N.Obj G₀ G₁ e) :
    IsCenteredCrossing k (TensorCatBimodule.ofCode S T N).carrier L R
      (uncodedCrossing θ₀ θ₁ e) := by
  have hpush : ∀ (X : Canon.TensorCat.{u, u, u + 1} k) {Y : Z ⥤ Center X.carrier}
      {H : Z ⥤ Center (TensorCat.code X).Obj} (θ : H ≅ Y ⋙ codePush X) (z : Z) (x : X.carrier),
      (TensorCat.encode X).map ((Y.obj z).2.β x).hom =
        δ (TensorCat.encode X) (Y.obj z).1 x ≫
          (θ.inv.app z).f ▷ (TensorCat.encode X).obj x ≫
            ((H.obj z).2.β ((TensorCat.encode X).obj x)).hom ≫
              (TensorCat.encode X).obj x ◁ (θ.hom.app z).f ≫
                μ (TensorCat.encode X) x (Y.obj z).1 := by
    intro X Y H θ z x
    have hθ : (θ.inv.app z).f ≫ (θ.hom.app z).f = 𝟙 _ :=
      congrArg Center.Hom.f (θ.inv_hom_id_app z)
    erw [reassoc_of% ((θ.inv.app z).comm ((TensorCat.encode X).obj x)),
      ← MonoidalCategory.whiskerLeft_comp_assoc, hθ, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
    exact map_halfBraiding_push (TensorCat.decode X) _ (TensorCat.encodeDecodeIso X) _ x
  have hten : ∀ (X : Canon.TensorCat.{u, u, u + 1} k) {Y : Z ⥤ Center X.carrier} [Y.Monoidal]
      {H : Z ⥤ Center (TensorCat.code X).Obj} [H.Monoidal] (θ : H ≅ Y ⋙ codePush X)
      [NatTrans.IsMonoidal θ.hom] (a b : Z),
      μ (TensorCat.encode X) (Y.obj a).1 (Y.obj b).1 ≫ (TensorCat.encode X).map (μ Y a b).f ≫
          (θ.inv.app (a ⊗ b)).f =
        ((θ.inv.app a).f ⊗ₘ (θ.inv.app b).f) ≫ (μ H a b).f := by
    intro X Y _ H _ θ _ a b
    have h := congrArg Center.Hom.f (NatTrans.IsMonoidal.tensor (τ := θ.inv) a b)
    simp only [Center.comp_f] at h
    refine Eq.trans ?_ h
    change _ = ((μ (TensorCat.encode X) (Y.obj a).1 (Y.obj b).1 ≫
      (TensorCat.encode X).map (𝟙 _)) ≫ (TensorCat.encode X).map (μ Y a b).f) ≫ _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact (Category.assoc _ _ _).symm
  constructor
  · intro a b f (m : N.Obj)
    let p : ∀ z, (TensorCat.encode S).obj (L.obj z).1 ⟶ (G₀.obj (F.obj z)).1 :=
      fun z ↦ (θ₀.inv.app z).f
    let q : ∀ z, (G₁.obj (F.obj z)).1 ⟶ (TensorCat.encode T).obj (R.obj z).1 :=
      fun z ↦ (θ₁.hom.app z).f
    change (TensorCat.encode S).map (L.map f).f ⊵ₗ m ≫ p b ⊵ₗ m ≫ (e (F.obj b) m).hom ≫
        m ⊴ᵣ q b =
      (p a ⊵ₗ m ≫ (e (F.obj a) m).hom ≫ m ⊴ᵣ q a) ≫ m ⊴ᵣ (TensorCat.encode T).map (R.map f).f
    have h₀ : (TensorCat.encode S).map (L.map f).f ≫ p b = p a ≫ (G₀.map (F.map f)).f :=
      congrArg Center.Hom.f (θ₀.inv.naturality f)
    have h₁ : (G₁.map (F.map f)).f ≫ q b = q a ≫ (TensorCat.encode T).map (R.map f).f :=
      congrArg Center.Hom.f (θ₁.hom.naturality f)
    rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, h₀, MonoidalLeftAction.comp_actionHomLeft]
    simp only [Category.assoc, ← MonoidalRightAction.actionHomRight_comp, ← h₁]
    rw [reassoc_of% (he.naturality_left (F.map f) m), ← MonoidalRightAction.actionHomRight_comp]
  · intro a (m : N.Obj) (m' : N.Obj) (f : m ⟶ m')
    let p : (TensorCat.encode S).obj (L.obj a).1 ⟶ (G₀.obj (F.obj a)).1 := (θ₀.inv.app a).f
    let q : (G₁.obj (F.obj a)).1 ⟶ (TensorCat.encode T).obj (R.obj a).1 := (θ₁.hom.app a).f
    change (TensorCat.encode S).obj (L.obj a).1 ⊴ₗ f ≫ p ⊵ₗ m' ≫
        (e (F.obj a) m').hom ≫ m' ⊴ᵣ q =
      (p ⊵ₗ m ≫ (e (F.obj a) m).hom ≫ m ⊴ᵣ q) ≫
        f ⊵ᵣ (TensorCat.encode T).obj (R.obj a).1
    rw [MonoidalLeftAction.action_exchange_assoc, reassoc_of% (he.naturality_right (F.obj a) f),
      Category.assoc, Category.assoc, ← MonoidalRightAction.action_exchange]
  · intro a
    exact CrossesLeft.restrict (k := k) (TensorCat.encode S) (TensorCat.encode T)
      ((TensorCat.isCocontinuousLinear_encode S).isRightExactLinear k)
      ((TensorCat.isCocontinuousLinear_encode T).isRightExactLinear k)
      ((Center.forget _).mapIso (θ₀.app a).symm) ((Center.forget _).mapIso (θ₁.app a).symm)
      (he.crossesLeft (F.obj a)) (hpush S θ₀ a)
  · intro a
    exact CrossesRight.restrict (k := k) (TensorCat.encode S) (TensorCat.encode T)
      ((TensorCat.isCocontinuousLinear_encode S).isRightExactLinear k)
      ((TensorCat.isCocontinuousLinear_encode T).isRightExactLinear k)
      ((Center.forget _).mapIso (θ₀.app a).symm) ((Center.forget _).mapIso (θ₁.app a).symm)
      (he.crossesRight (F.obj a)) (hpush T θ₁ a)
  · intro a b
    exact CrossesTensor.restrict (k := k) (TensorCat.encode S) (TensorCat.encode T)
      ((TensorCat.isCocontinuousLinear_encode S).isRightExactLinear k)
      ((TensorCat.isCocontinuousLinear_encode T).isRightExactLinear k)
      ((Center.forget _).mapIso (θ₀.app a).symm) ((Center.forget _).mapIso (θ₁.app a).symm)
      ((he.precomp F).crossesTensor a b)
      ((Center.forget _).mapIso (θ₀.app b).symm) ((Center.forget _).mapIso (θ₁.app b).symm)
      ((Center.forget _).mapIso (θ₀.app (a ⊗ b)).symm)
      ((Center.forget _).mapIso (θ₁.app (a ⊗ b)).symm) (hten S θ₀ a b) (hten T θ₁ a b)

end Uncode

end BraidedDualizability.BrTensModel

end
