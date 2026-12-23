import Canon.PrTensor.Presentation.Proofs.Model4.CompA.CompositePairing
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingRow

/-!
# The balancing in the pairing of a composite of central algebras

On the point of the pairing of a composite of central algebras the balancing over the middle
braided tensor category, read off from the comparison of its two images, is the balancing of the
composite on codes: decode, balance, encode.

## Main results

* `BraidedDualizability.BrTensModel.compositePairing_balance`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon.Bridge.PrTensorCells
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal
  PrTensor.CentralAlg.leftAction PrTensor.CentralAlg.rightAction
  PrTensor.CentralAlg.Composite.monoidal

variable {k : Type u} [Field k]

/-- Decoding an inverted pushed crossing. -/
theorem map_pushCrossing_inv {T T' : Type*} [Category T] [MonoidalCategory T] [Category T']
    [MonoidalCategory T'] (D : T' ⥤ T) [D.Monoidal] [D.Full] [D.Faithful] (E : T ⥤ T')
    [E.Monoidal] (η : E ⋙ D ≅ 𝟭 T) [NatTrans.IsMonoidal η.hom] (a : T) (b : ∀ u, a ⊗ u ≅ u ⊗ a)
    (m : T') :
    μ D m (E.obj a) ≫ D.map (pushCrossing D E η a b m).inv =
      D.obj m ◁ (pushApp D E η a).hom ≫ (b (D.obj m)).inv ≫
        (pushApp D E η a).inv ▷ D.obj m ≫ μ D (E.obj a) m := by
  rw [← cancel_mono (D.map (pushCrossing D E η a b m).hom), Category.assoc, ← D.map_comp,
    Iso.inv_hom_id, D.map_id, Category.comp_id, map_pushCrossing]
  simp [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]

/-- The middle law with two conjugations cancelled. -/
theorem middle_word_square {K : Type*} [Category K] [MonoidalCategory K]
    {X a₀ a₁ a₂ a₃ o₁ o₁' o₂ q₀ q₁ q : K} {l : a₀ ⟶ a₁} {mid : a₁ ⟶ a₂} {p : a₂ ⟶ a₃}
    {p' : a₃ ⟶ a₂} {μ₁ : X ⊗ a₁ ⟶ o₁} {μ₂ : X ⊗ a₂ ⟶ o₂} {y : o₂ ⟶ q₁} {w : q₁ ⟶ q}
    {x : o₂ ⟶ q} {s : o₁ ⟶ o₁'} {t : o₁' ⟶ q₀} {r : o₁ ⟶ q₀} {bal : q₀ ⟶ q₁}
    (e₃ : p ≫ p' = 𝟙 a₂) (e₁ : x = y ≫ w) (e₂ : s ≫ t = r)
    (h : X ◁ mid ≫ μ₂ ≫ y = μ₁ ≫ r ≫ bal) :
    X ◁ (l ≫ mid ≫ p) ≫ X ◁ p' ≫ μ₂ ≫ x = (X ◁ l ≫ μ₁ ≫ s) ≫ t ≫ bal ≫ w := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, e₁]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc X p p', e₃, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, reassoc_of% h, reassoc_of% e₂]

variable {A B E : PrTensor.BrTensCat k} {C : PrTensor.CentralAlg A B}
  {D : PrTensor.CentralAlg B E} {T : PrTensor.CentralAlg A E}
  (c : PrTensor.CentralAlg.Composite C D T)

/-- Across the middle comparison the balancing moves into a pair: the form in which the middle
comparison meets the product of two objects. -/
theorem whiskerLeft_compositeMiddle (z : C.carrier) (b : B.carrier) (d : D.carrier) :
    (compositeProj c).obj (z, d) ◁ (compositeMiddle c).hom.app b ≫
        μ (compositeProj c) (z, d) (𝟙_ C.carrier, (D.left.obj b).1) ≫
          (compositeProj c).map ((ρ_ z).hom ×ₘ ((D.left.obj b).2.β d).inv) =
      μ (compositeProj c) (z, d) ((C.right.obj b).1, 𝟙_ D.carrier) ≫
        (compositeProj c).map (𝟙 (z ⊗ (C.right.obj b).1) ×ₘ (ρ_ d).hom) ≫
          (c.balanced.balancing z b d).hom := by
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (balancingWord_whiskerLeft c (λ_ (C.right.obj b).1).inv (ρ_ (D.left.obj b).1).hom
      (z, d)))).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  refine Eq.trans ?_ (congrArg (_ ≫ ·)
    (Transport.word_id (compositeProj c) (PrTensor.CentralAlg.balancingHom c.balanced b) z d))
  refine (balancingWord_comp_map c _ _ _).trans
    (Eq.trans (balancingWord_congr c ?_ ?_) (map_comp_balancingWord c _ _ _).symm)
  · simp
  · simp

/-- A morphism of the coded composite whose decoding is the decoding of an encoded one is that
one. -/
theorem eq_encode_of_decode {x y : AlgCode C × AlgCode D}
    {f : (compositeCode c).obj x ⟶ (compositeCode c).obj y}
    {w : (compositeProj c).obj ((algDecode C).obj x.1, (algDecode D).obj x.2) ⟶
      (compositeProj c).obj ((algDecode C).obj y.1, (algDecode D).obj y.2)}
    (h : (algDecode T).map f ≫ (compositeCodeIso c).hom.app y =
      (compositeCodeIso c).hom.app x ≫ w) :
    f = (algEncode T).map w := by
  apply (algDecode T).map_injective
  rw [← cancel_mono ((compositeCodeIso c).hom.app y), h]
  have n := (algEncodeDecodeIso T).hom.naturality w
  simp [compositeCodeIso, codedPairIso]
  exact n.symm

/-- The coded product followed by morphisms of the factors, through morphisms of the second
objects by which the decoded morphisms factor. -/
theorem μ_compositeCode_map {m : AlgCode C} {n : AlgCode D} {x : AlgCode C} {y : AlgCode D}
    {m' : AlgCode C} {n' : AlgCode D} (f : m ⊗ x ⟶ m') (g : n ⊗ y ⟶ n')
    {x₀ : C.carrier} {y₀ : D.carrier} (u : (algDecode C).obj x ⟶ x₀)
    (v : (algDecode D).obj y ⟶ y₀)
    {f₀ : (algDecode C).obj m ⊗ x₀ ⟶ (algDecode C).obj m'}
    {g₀ : (algDecode D).obj n ⊗ y₀ ⟶ (algDecode D).obj n'}
    (hf : μ (algDecode C) m x ≫ (algDecode C).map f = (algDecode C).obj m ◁ u ≫ f₀)
    (hg : μ (algDecode D) n y ≫ (algDecode D).map g = (algDecode D).obj n ◁ v ≫ g₀) :
    μ (compositeCode c) (m, n) (x, y) ≫ (compositeCode c).map (f ×ₘ g) =
      μ (algEncode T) ((compositeProj c).obj ((algDecode C).obj m, (algDecode D).obj n))
          ((compositeProj c).obj ((algDecode C).obj x, (algDecode D).obj y)) ≫
        (algEncode T).map
          ((compositeProj c).obj ((algDecode C).obj m, (algDecode D).obj n) ◁
              (compositeProj c).map (u ×ₘ v) ≫
            μ (compositeProj c) ((algDecode C).obj m, (algDecode D).obj n) (x₀, y₀) ≫
              (compositeProj c).map (f₀ ×ₘ g₀)) := by
  change (μ (algEncode T) _ _ ≫ (algEncode T).map (μ (compositeProj c)
      ((algDecode C).obj m, (algDecode D).obj n) ((algDecode C).obj x, (algDecode D).obj y) ≫
        (compositeProj c).map (μ (algDecode C) m x ×ₘ μ (algDecode D) n y))) ≫
      (algEncode T).map ((compositeProj c).map ((algDecode C).map f ×ₘ (algDecode D).map g)) = _
  rw [Category.assoc, ← Functor.map_comp, Category.assoc, ← Functor.map_comp]
  refine congrArg (fun t ↦ _ ≫ (algEncode T).map t) ?_
  refine Eq.trans (congrArg (fun t ↦ _ ≫ (compositeProj c).map t)
    (Prod.ext hf hg :
      (μ (algDecode C) m x ×ₘ μ (algDecode D) n y) ≫
          ((algDecode C).map f ×ₘ (algDecode D).map g) =
        ((algDecode C).obj m ◁ u ×ₘ (algDecode D).obj n ◁ v) ≫ (f₀ ×ₘ g₀))) ?_
  rw [Functor.map_comp, μ_natural_right_assoc]
  rfl

/-- The coded middle comparison is the encoded one. -/
theorem compositeCodeMiddle_eq_encode (b : BrCode B) :
    (compositeCodeMiddle c).hom.app b = (algEncode T).map
      ((compositeProj c).map ((decodedRight C).hom.app b ×ₘ η (algDecode D)) ≫
        (compositeMiddle c).hom.app ((brDecode B).obj b) ≫
          (compositeProj c).map (ε (algDecode C) ×ₘ (decodedLeft D).inv.app b)) := by
  refine eq_encode_of_decode c (x := ((codedRight C).obj b, 𝟙_ (AlgCode D)))
    (y := (𝟙_ (AlgCode C), (codedLeft D).obj b)) ?_
  have e : (compositeProj c).map (η (algDecode C) ×ₘ (decodedLeft D).hom.app b) ≫
      (compositeProj c).map (ε (algDecode C) ×ₘ (decodedLeft D).inv.app b) = 𝟙 _ := by
    rw [← Functor.map_comp, ← (compositeProj c).map_id]
    exact congrArg _ (Prod.ext (Functor.Monoidal.η_ε _) ((decodedLeft D).hom_inv_id_app b))
  exact (((congrArg (_ ≫ ·) (congrArg (_ ≫ ·) e)).trans
    (congrArg (_ ≫ ·) (Category.comp_id _))).symm).trans
    (((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ _) (decode_compositeCodeMiddle c b)).trans
        ((Category.assoc _ _ _).trans (Category.assoc _ _ _))))

variable (m : AlgCode C) (b : BrCode B) (n : AlgCode D)

/-- The balancing of a composite of central algebras on codes. -/
theorem compositePairing_balance :
    ((compositePairing c).balance (p := 0) (q := 0) le_rfl m b n).hom =
      (algEncode T).map
        ((compositeProj c).map
            ((δ (algDecode C) m ((codedRight C).obj b) ≫
                (algDecode C).obj m ◁ (decodedRight C).hom.app b) ×ₘ
              𝟙 ((algDecode D).obj n)) ≫
          (c.balanced.balancing ((algDecode C).obj m) ((brDecode B).obj b)
            ((algDecode D).obj n)).hom ≫
            (compositeProj c).map
              (𝟙 ((algDecode C).obj m) ×ₘ
                ((decodedLeft D).inv.app b ▷ (algDecode D).obj n ≫
                  μ (algDecode D) ((codedLeft D).obj b) n))) := by
  let z := (algDecode C).obj m
  let d := (algDecode D).obj n
  let P := compositeProj c
  let β := (D.left.obj ((brDecode B).obj b)).2.β d
  have hru : ∀ {S : PrTensor.BrTensCat k} {S' : PrTensor.BrTensCat k}
      (X : PrTensor.CentralAlg S S') (v : AlgCode X),
      μ (algDecode X) v (𝟙_ (AlgCode X)) ≫ (algDecode X).map (ρ_ v).hom =
        (algDecode X).obj v ◁ η (algDecode X) ≫ (ρ_ ((algDecode X).obj v)).hom := fun X v ↦ by
    rw [← Functor.OplaxMonoidal.right_unitality_hom (algDecode X) v,
      Functor.Monoidal.μ_δ_assoc]
  have hid : μ (algDecode C) m ((codedRight C).obj b) ≫ (algDecode C).map (𝟙 _) =
      z ◁ (decodedRight C).hom.app b ≫ z ◁ (decodedRight C).inv.app b ≫
        μ (algDecode C) m ((codedRight C).obj b) := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_app,
      MonoidalCategory.whiskerLeft_id]
    simp
  have hcr : μ (algDecode D) n ((codedLeft D).obj b) ≫
      (algDecode D).map (codedLeftCross D b n).inv =
        d ◁ (decodedLeft D).hom.app b ≫ β.inv ≫ (decodedLeft D).inv.app b ▷ d ≫
          μ (algDecode D) ((codedLeft D).obj b) n := by
    have e : (decodedLeft D).inv.app b = _ :=
      congrArg Iso.inv (Iso.ext (α := (decodedLeft D).app b) (decodedLeft_hom_app D b))
    rw [decodedLeft_hom_app, e]
    exact map_pushCrossing_inv _ _ _ _ _ n
  have l₁ := μ_compositeCode_map c (𝟙 _) (ρ_ n).hom _ _ hid (hru D n)
  have l₂ := μ_compositeCode_map c (ρ_ m).hom (codedLeftCross D b n).inv _ _ (hru C m) hcr
  refine (cancel_epi (actIso (compositePairing c).prod (i := 0) (j := 0) (l := 0) le_rfl le_rfl
    (Iso.refl _)
    ((centralCollage D).collage.ru (i := 0) le_rfl n)).hom).1 ?_
  refine ((compositePairing c).act_balance (p := 0) le_rfl m b n).trans ?_
  refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (bimap_curry (compositeCode c) _ _)).trans l₂)).trans
    ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) ((congrArg (_ ≫ ·)
    (bimap_curry (compositeCode c) _ _)).trans l₁)).symm
  change (algEncode T).obj (P.obj (z, d)) ◁ (compositeCodeMiddle c).hom.app b ≫ _ = _
  rw [compositeCodeMiddle_eq_encode, Category.assoc, ← Functor.map_comp]
  refine (Functor.LaxMonoidal.μ_natural_right_assoc _ _ _ _).trans ?_
  rw [← Functor.map_comp]
  refine congrArg (fun t ↦ _ ≫ (algEncode T).map t) ?_
  have e₁ : P.map ((ρ_ z).hom ×ₘ (β.inv ≫ (decodedLeft D).inv.app b ▷ d ≫
        μ (algDecode D) ((codedLeft D).obj b) n)) =
      P.map ((ρ_ z).hom ×ₘ β.inv) ≫
        P.map (𝟙 z ×ₘ ((decodedLeft D).inv.app b ▷ d ≫
          μ (algDecode D) ((codedLeft D).obj b) n)) := by
    rw [← P.map_comp]
    exact congrArg P.map (Prod.ext (Category.comp_id _).symm rfl)
  have e₂ : P.map ((z ◁ (decodedRight C).inv.app b ≫ μ (algDecode C) m ((codedRight C).obj b)) ×ₘ
        (ρ_ d).hom) ≫
      P.map ((δ (algDecode C) m ((codedRight C).obj b) ≫ z ◁ (decodedRight C).hom.app b) ×ₘ 𝟙 d) =
      P.map (𝟙 (z ⊗ (C.right.obj ((brDecode B).obj b)).1) ×ₘ (ρ_ d).hom) :=
    (P.map_comp _ _).symm.trans (congrArg P.map (Prod.ext
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Functor.Monoidal.μ_δ_assoc _ _ _ _)).trans
        ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
          ((congrArg _ ((decodedRight C).inv_hom_id_app b)).trans
            (MonoidalCategory.whiskerLeft_id _ _)))))
      (Category.comp_id _)))
  have e₃ : P.map (ε (algDecode C) ×ₘ (decodedLeft D).inv.app b) ≫
      P.map (η (algDecode C) ×ₘ (decodedLeft D).hom.app b) = 𝟙 _ :=
    (P.map_comp _ _).symm.trans ((congrArg P.map
      (Prod.ext (Functor.Monoidal.ε_η _) ((decodedLeft D).inv_hom_id_app b))).trans (P.map_id _))
  have h := whiskerLeft_compositeMiddle c z ((brDecode B).obj b) d
  exact middle_word_square e₃ e₁ e₂ h

end BraidedDualizability.BrTensModel

end
