import Canon.PrTensor.Presentation.Proofs.Model4.CompA.HCompositePairing
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingRow

/-!
# The balancing in the pairing of a horizontal composite

On the edge of the pairing of a horizontal composite the balancing over the middle braided tensor
category, read off from the comparison of the two composites of central algebras, is the
balancing of the horizontal composite on codes: decode, balance, encode.

## Main results

* `BraidedDualizability.BrTensModel.hcompositePairing_balance`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.LaxRightLinear
open Functor.OplaxRightLinear (δᵣ)
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

attribute [local instance] PrTensor.CentralAlg.leftAction PrTensor.CentralAlg.rightAction
  PrTensor.CenteredBimod.leftAction PrTensor.CenteredBimod.rightAction
  PrTensor.CentralAlg.Composite.monoidal bimoduleCategory Canon.prodLeftAction
  Canon.prodRightAction PrTensor.sectLMonoidal PrTensor.sectRMonoidal
  decodedLeftAct decodedRightAct decodedBimod

variable {k : Type u} [Field k]

section Rearrange

/-- Two natural ends of a comparison, moved across it. -/
theorem rearrange_right {K : Type*} [Category K] {R : Type*} [Category R] [MonoidalCategory R]
    [MonoidalRightAction R K] {x : K} {c d e : R} {b g g' o' : K} {p : c ⟶ d}
    {r : x ⊙ᵣ d ⟶ b} {μ : b ⟶ g} {f : g ⟶ g'} {s : b ⟶ o'} {q : d ⟶ e} {r' : x ⊙ᵣ e ⟶ o'}
    {w : o' ⟶ g'} (hn : x ⊴ᵣ q ≫ r' = r ≫ s) (he : μ ≫ f = s ≫ w) :
    ((x ⊴ᵣ p ≫ r ≫ μ) ≫ f : x ⊙ᵣ c ⟶ g') = x ⊴ᵣ (p ≫ q) ≫ r' ≫ w := by
  rw [MonoidalRightAction.actionHomRight_comp, Category.assoc, Category.assoc, Category.assoc,
    reassoc_of% hn, he]

/-- A linear comparison, a functor and a morphism after it, through the image of one morphism. -/
theorem postcomp_then_map {K L : Type*} [Category K] [Category L] (E : K ⥤ L) {a : L}
    {b c d : K} (μ : a ⟶ E.obj b) (t : b ⟶ c) (f : c ⟶ d) (t' : b ⟶ d) (h : t ≫ f = t') :
    (μ ≫ E.map t) ≫ E.map f = μ ≫ E.map t' := by
  rw [← h, E.map_comp, Category.assoc]

/-- The middle law with the centering moved across. -/
theorem balance_square {K : Type*} [Category K] {R : Type*} [Category R] [MonoidalCategory R]
    [MonoidalRightAction R K] {x : K} {c c' e e' : R} {o o' p₁ p₂ p₃ q d : K} {n : c ⟶ c'}
    {f : c' ⟶ e'} {g : c ⟶ e} {M : e ⟶ e'} {R₂ : x ⊙ᵣ e ⟶ o} {R₁ : x ⊙ᵣ e' ⟶ o'}
    {z : o ⟶ p₁} {bal : p₁ ⟶ p₂} {cN : p₂ ⟶ p₃} {cN' : p₃ ⟶ p₂} {w₁ : o' ⟶ p₃} {w : p₂ ⟶ q}
    {A : o' ⟶ q} {B : o ⟶ d} {a' : d ⟶ p₁} (hm : n ≫ f = g ≫ M)
    (e₂ : R₂ ≫ z ≫ bal ≫ cN = x ⊴ᵣ M ≫ R₁ ≫ w₁) (hc : cN ≫ cN' = 𝟙 p₂)
    (hA : A = w₁ ≫ cN' ≫ w) (hB : B ≫ a' = z) :
    x ⊴ᵣ n ≫ x ⊴ᵣ f ≫ R₁ ≫ A = (x ⊴ᵣ g ≫ R₂ ≫ B) ≫ a' ≫ bal ≫ w := by
  rw [← MonoidalRightAction.actionHomRight_comp_assoc, hm,
    MonoidalRightAction.actionHomRight_comp_assoc, hA]
  simp only [Category.assoc]
  rw [← reassoc_of% e₂, reassoc_of% hc, reassoc_of% hB]

/-- A linear functor carries a law between comparisons and morphisms after them. -/
theorem linear_balance {Q R R' : Type*} [Category Q] [MonoidalCategory Q] [Category R]
    [MonoidalRightAction Q R] [Category R'] [MonoidalRightAction Q R'] (E : R ⥤ R')
    [E.RightLinear Q] {r : R} {q q' : Q} {n : q ⟶ q'} {a b : R} {Y : r ⊙ᵣ q' ⟶ b}
    {Z : r ⊙ᵣ q ⟶ a} {X : a ⟶ b} (h : r ⊴ᵣ n ≫ Y = Z ≫ X) :
    E.obj r ⊴ᵣ n ≫ μᵣ E r q' ≫ E.map Y = (μᵣ E r q ≫ E.map Z) ≫ E.map X := by
  rw [Category.assoc, ← E.map_comp, ← h, E.map_comp, μᵣ_naturality_right_assoc]

/-- A morphism of a pair followed by one in the first argument that inverts its first part. -/
theorem map_pair_cancel {K L V : Type*} [Category K] [Category L] [Category V] (F : K ⥤ L ⥤ V)
    {x y : K} {p q : L} {a : x ⟶ y} {a' : y ⟶ x} (e : a ≫ a' = 𝟙 x) (g : p ⟶ q) :
    ((F.map a).app p ≫ (F.obj y).map g) ≫ (F.map a').app q = (F.obj x).map g := by
  rw [Category.assoc, (F.map a').naturality, ← NatTrans.comp_app_assoc, ← F.map_comp, e,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]

end Rearrange

section Decode

variable {S T : Canon.TensorCat.{u, u, u + 1} k} {M : Canon.TensorCatBimodule S T}

/-- Decoding the right unitor. -/
theorem decode_rightUnitor (m : (TensorCatBimodule.code M).Obj) :
    μᵣ (TensorCatBimodule.decode M).toFunctor m (𝟙_ (TensorCat.code T).Obj) ≫
        (TensorCatBimodule.decode M).toFunctor.map (ρᵣ m).hom =
      (TensorCatBimodule.decode M).toFunctor.obj m ⊴ᵣ η (TensorCat.decode T) ≫
        (ρᵣ[T.carrier] ((TensorCatBimodule.decode M).toFunctor.obj m)).hom :=
  (μᵣ_unitality (TensorCatBimodule.decode M).toFunctor m).symm

/-- Decoding an identity, through an isomorphism of the acting object. -/
theorem decode_identity (m : (TensorCatBimodule.code M).Obj) (c : (TensorCat.code T).Obj)
    {c₀ : T.carrier} (i : (TensorCat.decode T).obj c ≅ c₀) :
    μᵣ (TensorCatBimodule.decode M).toFunctor m c ≫
        (TensorCatBimodule.decode M).toFunctor.map (𝟙 (m ⊙ᵣ c)) =
      (TensorCatBimodule.decode M).toFunctor.obj m ⊴ᵣ i.hom ≫
        (TensorCatBimodule.decode M).toFunctor.obj m ⊴ᵣ i.inv ≫
          μᵣ (TensorCatBimodule.decode M).toFunctor m c := by
  rw [CategoryTheory.Functor.map_id, Category.comp_id, ← Category.assoc,
    ← MonoidalRightAction.actionHomRight_comp, i.hom_inv_id,
    MonoidalRightAction.actionHomRight_id]
  exact (Category.id_comp _).symm

/-- The comparison in `decode_identity` is inverted. -/
theorem decode_identity_cancel (m : (TensorCatBimodule.code M).Obj) (c : (TensorCat.code T).Obj)
    {c₀ : T.carrier} (i : (TensorCat.decode T).obj c ≅ c₀) :
    ((TensorCatBimodule.decode M).toFunctor.obj m ⊴ᵣ i.inv ≫
        μᵣ (TensorCatBimodule.decode M).toFunctor m c) ≫
      δᵣ (TensorCatBimodule.decode M).toFunctor m c ≫
        MonoidalRightActionStruct.actionHomRight (C := T.carrier)
          ((TensorCatBimodule.decode M).toFunctor.obj m) i.hom =
      𝟙 ((TensorCatBimodule.decode M).toFunctor.obj m ⊙ᵣ c₀) := by
  exact (Category.assoc _ _ _).trans ((congrArg
    ((TensorCatBimodule.decode M).toFunctor.obj m ⊴ᵣ i.inv ≫ ·)
    (by rw [← Category.assoc, Functor.RightLinear.μᵣ_comp_δᵣ]; exact Category.id_comp _)).trans
      ((MonoidalRightAction.actionHomRight_comp _ _ _).symm.trans
        ((congrArg _ i.inv_hom_id).trans (MonoidalRightAction.actionHomRight_id _ _))))

variable {x : S.carrier} {y : T.carrier}
  {x' : (TensorCat.code S).Obj} {y' : (TensorCat.code T).Obj}
  (a : (TensorCat.decode S).obj x' ≅ x) (b : (TensorCat.decode T).obj y' ≅ y)

/-- Decoding a coded crossing inverted. -/
theorem decode_codedCrossing_inv (e : ∀ m : M.carrier, x ⊙ₗ m ≅ m ⊙ᵣ y)
    (n : (TensorCatBimodule.code M).Obj) :
    μᵣ (TensorCatBimodule.decode M).toFunctor n y' ≫
        (TensorCatBimodule.decode M).toFunctor.map (codedCrossing M a b e n).inv =
      (TensorCatBimodule.decode M).toFunctor.obj n ⊴ᵣ b.hom ≫
        (e ((TensorCatBimodule.decode M).toFunctor.obj n)).inv ≫
          a.inv ⊵ₗ (TensorCatBimodule.decode M).toFunctor.obj n ≫
            μₗ (TensorCatBimodule.decode M).toFunctor x' n := by
  have h := carriesCrossing_decode a b e n
  have e' : (decodedCrossing M a b e ((TensorCatBimodule.decode M).toFunctor.obj n)).inv =
      (TensorCatBimodule.decode M).toFunctor.obj n ⊴ᵣ b.hom ≫
        (e ((TensorCatBimodule.decode M).toFunctor.obj n)).inv ≫
          a.inv ⊵ₗ (TensorCatBimodule.decode M).toFunctor.obj n :=
    Category.assoc _ _ _
  rw [← cancel_epi (decodedCrossing M a b e ((TensorCatBimodule.decode M).toFunctor.obj n)).hom,
    ← reassoc_of% h, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  exact (Iso.hom_inv_id_assoc _ _).symm.trans (congrArg (_ ≫ ·)
    ((congrArg (· ≫ _) e').trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))

end Decode

/-- The inverse comparison on the first category is that of a pushed object. -/
theorem decodedLeft_inv_app {A B : PrTensor.BrTensCat k} (C : PrTensor.CentralAlg A B)
    (a : BrCode A) : (decodedLeft C).inv.app a =
      (pushApp (algDecode C) (algEncode C) (algEncodeDecodeIso C)
        (C.left.obj ((brDecode A).obj a)).1).inv :=
  congrArg Iso.inv (Iso.ext (α := (decodedLeft C).app a) (decodedLeft_hom_app C a))

variable {A₁ A₂ A₃ : PrTensor.BrTensCat k}
  {C₁ D₁ : PrTensor.CentralAlg A₁ A₂} {C₂ D₂ : PrTensor.CentralAlg A₂ A₃}
  {CC DD : PrTensor.CentralAlg A₁ A₃} {M : PrTensor.CenteredBimod C₁ D₁}
  {N : PrTensor.CenteredBimod C₂ D₂} {cC : PrTensor.CentralAlg.Composite C₁ C₂ CC}
  {cD : PrTensor.CentralAlg.Composite D₁ D₂ DD} {Q : PrTensor.CenteredBimod CC DD}
  (h : PrTensor.CenteredBimod.HComposite M N cC cD Q)

/-- The coded comparison of the right actions followed by morphisms of the factors, through
morphisms of acting objects by which the decoded morphisms factor. -/
theorem right_hcompositeCode {m : BimodCode M} {n : BimodCode N} {x : AlgCode D₁}
    {y : AlgCode D₂} {m' : BimodCode M} {n' : BimodCode N} (f : m ⊙ᵣ x ⟶ m') (g : n ⊙ᵣ y ⟶ n')
    {x₀ : D₁.carrier} {y₀ : D₂.carrier} (u : (algDecode D₁).obj x ⟶ x₀)
    (v : (algDecode D₂).obj y ⟶ y₀)
    {f₀ : (TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.obj m ⊙ᵣ x₀ ⟶
      (TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.obj m'}
    {g₀ : (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.obj n ⊙ᵣ y₀ ⟶
      (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.obj n'}
    (hf : μᵣ (TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor m x ≫
        (TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.map f =
      (TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.obj m ⊴ᵣ u ≫ f₀)
    (hg : μᵣ (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor n y ≫
        (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.map g =
      (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.obj n ⊴ᵣ v ≫ g₀) :
    ((hcompositeCodeMap h).right (m, n) (x, y)).hom ≫ (hcompositeCode h).map (f ×ₘ g) =
      μᵣ (TensorCatBimodule.encode (bimod Q.toBimodCatB)).toFunctor
          ((hcompositePair h).obj
            ((TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.obj m,
              (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.obj n))
          ((compositeCode cD).obj (x, y)) ≫
        (TensorCatBimodule.encode (bimod Q.toBimodCatB)).toFunctor.map
          (MonoidalRightActionStruct.actionHomRight (C := DD.carrier) ((hcompositePair h).obj
              ((TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.obj m,
                (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.obj n))
              ((compositeCodeIso cD).hom.app (x, y) ≫ (compositeProj cD).map (u ×ₘ v) :
                (algDecode DD).obj ((compositeCode cD).obj (x, y)) ⟶
                  (compositeProj cD).obj (x₀, y₀)) ≫
            ((hcompositeMap h).right
              ((TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.obj m,
                (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.obj n) (x₀, y₀)).hom ≫
              (hcompositePair h).map
                (X := ((TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.obj m,
                  (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.obj n) ⊙ᵣ (x₀, y₀))
                (f₀ ×ₘ g₀)) := by
  have e := congrArg₂ (fun p q ↦ (hcompositePair h).map (p ×ₘ q)) hf hg
  have hn := (hcompositeMap h).right_naturality_right
    ((TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.obj m,
      (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.obj n)
    (d := ((algDecode D₁).obj x, (algDecode D₂).obj y)) (d' := (x₀, y₀)) (u ×ₘ v)
  refine postcomp_then_map _ _ _ _ _ ?_
  exact rearrange_right hn (((hcompositePair h).map_comp _ _).symm.trans
    (e.trans ((hcompositePair h).map_comp (_ ×ₘ _) (_ ×ₘ _))))

variable (m : BimodCode M) (b : BrCode A₂) (n : BimodCode N)

/-- The balancing of a horizontal composite on codes. -/
theorem hcompositePairing_balance :
    ((hcompositePairing h).balance (p := 0) (q := 1) (show (0 : Fin 2) ≤ 1 by decide) m b n).hom =
      (TensorCatBimodule.encode (bimod Q.toBimodCatB)).toFunctor.map
        ((h.functor.functor.map
            (δᵣ (TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor m
                ((codedRight D₁).obj b) ≫
              (TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.obj m ⊴ᵣ
                (decodedRight D₁).hom.app b :
              (TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.obj
                  (m ⊙ᵣ (codedRight D₁).obj b) ⟶
                (TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.obj m ⊙ᵣ
                  (brDecode A₂).obj b)).app
            ((TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.obj n) ≫
          (h.functor.balancing ((TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.obj m)
            ((brDecode A₂).obj b)
            ((TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.obj n)).hom ≫
            (h.functor.functor.obj
              ((TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.obj m)).map
              ((decodedLeft C₂).inv.app b ⊵ₗ
                  (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.obj n ≫
                μₗ (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor
                  ((codedLeft C₂).obj b) n :
                (brDecode A₂).obj b ⊙ₗ
                    (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.obj n ⟶
                  (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.obj
                    ((codedLeft C₂).obj b ⊙ₗ n))) := by
  have hg : (0 : Fin 2) ≤ 1 := by decide
  have hm := decode_compositeCodeMiddle cD b
  refine (cancel_epi (actIso (hcompositePairing h).prod hg le_rfl (Iso.refl _)
    ((centeredCollage N).collage.ru hg n)).hom).1 ?_
  refine ((hcompositePairing h).act_balance hg m b n).trans ?_
  refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (bimap_curry (hcompositeCode h) _ _)).trans
    (right_hcompositeCode h (m := m) (n := n) (x := 𝟙_ (AlgCode D₁))
      (y := (codedLeft D₂).obj b) (m' := m) (n' := (codedLeft C₂).obj b ⊙ₗ n) (ρᵣ m).hom
      (centeredCrossing N ((brDecode A₂).obj b, 𝟙_ A₃.bop.carrier) n).inv
      (η (algDecode D₁)) ((decodedLeft D₂).hom.app b) (decode_rightUnitor m)
      ((decode_codedCrossing_inv _ _ _ n).trans (congrArg₂ (fun p q ↦ _ ⊴ᵣ p ≫ _ ≫ q ⊵ₗ _ ≫ _)
        (decodedLeft_hom_app D₂ b).symm (decodedLeft_inv_app C₂ b).symm))))).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) ((congrArg (_ ≫ ·)
    (bimap_curry (hcompositeCode h) _ _)).trans
    (right_hcompositeCode h (m := m) (n := n) (x := (codedRight D₁).obj b)
      (y := 𝟙_ (AlgCode D₂)) (m' := m ⊙ᵣ (codedRight D₁).obj b) (n' := n)
      (𝟙 _) (ρᵣ n).hom ((decodedRight D₁).hom.app b) (η (algDecode D₂))
      (decode_identity _ _ ((decodedRight D₁).app b)) (decode_rightUnitor n)))).symm
  refine linear_balance (Q := AlgCode DD)
    (TensorCatBimodule.encode (bimod Q.toBimodCatB)).toFunctor ?_
  refine balance_square (R := DD.carrier)
    (cN' := (h.functor.functor.obj
      ((TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.obj m)).map
      (N.centering ((brDecode A₂).obj b, 𝟙_ A₃.bop.carrier)
        ((TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor.obj n)).inv) ?_
    ((hcompositeForward h).rightIso_middle ((brDecode A₂).obj b) _ _) ?_ ?_ ?_
  · exact hm
  · exact (Functor.map_comp _ _ _).symm.trans
      ((congrArg _ (Iso.hom_inv_id _)).trans (CategoryTheory.Functor.map_id _ _))
  · exact congrArg (_ ≫ ·) (Functor.map_comp _ _ _)
  · exact map_pair_cancel h.functor.functor (decode_identity_cancel _ _ ((decodedRight D₁).app b)) _

end BraidedDualizability.BrTensModel

end
