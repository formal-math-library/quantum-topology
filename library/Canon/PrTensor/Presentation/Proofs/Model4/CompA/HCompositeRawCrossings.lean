import Canon.PrTensor.Presentation.Proofs.Model4.CompA.CrossMap
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.HCompositeCode

/-!
# The centerings in a horizontal composite, through pairs

On the values of the balanced functor of a horizontal composite of centered bimodule categories
the centerings of the two outer categories are those of one factor paired with the crossing of
units of the other, and the centering of the middle category in one factor is carried to that in
the other by the comparisons of the two composites of central algebras.

## Main results

* `BraidedDualizability.BrTensModel.hcomposite_left_crossing`,
  `BraidedDualizability.BrTensModel.hcomposite_middle_crossing`,
  `BraidedDualizability.BrTensModel.hcomposite_right_crossing`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

attribute [local instance] PrTensor.CentralAlg.leftAction PrTensor.CentralAlg.rightAction
  PrTensor.CenteredBimod.leftAction PrTensor.CenteredBimod.rightAction
  PrTensor.CentralAlg.Composite.monoidal bimoduleCategory Canon.prodLeftAction
  Canon.prodRightAction PrTensor.sectLMonoidal PrTensor.sectRMonoidal

section Assemble

variable {V : Type*} [Category V]

/-- Moving two invertible ends of a law across. -/
theorem assemble_outer {a b c c' d e p : V} {l : a ⟶ b} {L₀ : b ⟶ c} {G : c ⟶ d}
    {G' : c ⟶ c'} {R : e ≅ d} (w : d ≅ c') {Q : a ⟶ p} {t : p ⟶ e} (hG : G ≫ w.hom = G')
    (key : Q ≫ t ≫ R.hom ≫ w.hom = l ≫ L₀ ≫ G') :
    l ≫ L₀ ≫ G ≫ R.inv = Q ≫ t := by
  rw [← cancel_mono (R.hom ≫ w.hom)]
  simp [hG, key]

/-- A composite of unit comparisons in one argument of a bifunctor loses its second part. -/
theorem pair_unitor {K L : Type*} [Category K] [Category L] (F : K ⥤ L ⥤ V) {x y z : K}
    (i : x ≅ y) (j : z ≅ y) {p q : L} (g : p ⟶ q) :
    (F.map (i.hom ≫ j.inv)).app p ≫ (F.obj z).map g ≫ (F.map j.hom).app q =
      (F.obj x).map g ≫ (F.map i.hom).app q := by
  rw [(F.map j.hom).naturality, ← NatTrans.comp_app_assoc, ← F.map_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, (F.map i.hom).naturality]

/-- Joining the two middle laws across invertible ends. -/
theorem assemble_middle {a a' b b' c d e f g g' i : V} {L₂ : a' ⟶ b} {x : b ⟶ c} {c₂ : c ⟶ d}
    {p : c ⟶ e} {bal : e ⟶ f} {M : a' ⟶ a} {L₁ : a ⟶ b'} {q : b' ⟶ f} {cN : f ⟶ g'}
    {c₁ : b' ⟶ i} {u : i ⟶ g} {M₂ : V} {R₁ : M₂ ≅ g} {w : g ≅ g'} {M₁ : V} {R₂ : M₁ ≅ d}
    {z : d ≅ e} {M' : M₁ ⟶ M₂}
    (e₁ : L₂ ≫ x ≫ p ≫ bal = M ≫ L₁ ≫ q)
    (e₂ : R₂.hom ≫ z.hom ≫ bal ≫ cN = M' ≫ R₁.hom ≫ w.hom) (hp : c₂ ≫ z.hom = p)
    (hq : c₁ ≫ u ≫ w.hom = q ≫ cN) :
    M ≫ L₁ ≫ (c₁ ≫ u) ≫ R₁.inv = (L₂ ≫ (x ≫ c₂) ≫ R₂.inv) ≫ M' := by
  rw [← cancel_mono (R₁.hom ≫ w.hom)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← e₂, hq, reassoc_of% hp,
    ← reassoc_of% e₁]

end Assemble

variable {k : Type u} [Field k] {A₁ A₂ A₃ : PrTensor.BrTensCat k}
  {C₁ D₁ : PrTensor.CentralAlg A₁ A₂} {C₂ D₂ : PrTensor.CentralAlg A₂ A₃}
  {CC DD : PrTensor.CentralAlg A₁ A₃} {M : PrTensor.CenteredBimod C₁ D₁}
  {N : PrTensor.CenteredBimod C₂ D₂} {cC : PrTensor.CentralAlg.Composite C₁ C₂ CC}
  {cD : PrTensor.CentralAlg.Composite D₁ D₂ DD} {Q : PrTensor.CenteredBimod CC DD}
  (h : PrTensor.CenteredBimod.HComposite M N cC cD Q) (m : M.carrier) (n : N.carrier)

/-- The centering of the first category is that of the first factor. -/
theorem hcomposite_left_crossing (a : A₁.carrier) :
    (compositeLeftIso cC).hom.app a ⊵ₗ (hcompositePair h).obj (m, n) ≫
        crossMap (hcompositeMap h) (c := ((C₁.left.obj a).1, 𝟙_ C₂.carrier)) (x := (m, n))
          (d := ((D₁.left.obj a).1, 𝟙_ D₂.carrier))
          ((M.centering (a, 𝟙_ A₂.bop.carrier) m).hom ×ₘ ((λₗ n).hom ≫ (ρᵣ n).inv)) =
      (Q.centering (a, 𝟙_ A₃.bop.carrier) ((hcompositePair h).obj (m, n))).hom ≫
        (hcompositePair h).obj (m, n) ⊴ᵣ (compositeLeftIso cD).hom.app a := by
  refine assemble_outer ((h.functor.functor.obj (m ⊙ᵣ (D₁.left.obj a).1)).mapIso
    (ρᵣ[D₂.carrier] n)) ?_ ((hcompositeForward h).centeredLeft a m n)
  change ((h.functor.functor.map _).app _ ≫ (h.functor.functor.obj _).map _) ≫ _ = _
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg (_ ≫ ·) ((Functor.map_comp _ _ _).symm.trans (congrArg _ ?_))
  exact (Category.assoc _ _ _).trans ((congrArg _ (Iso.inv_hom_id _)).trans (Category.comp_id _))

/-- The centering of the last category is that of the second factor. -/
theorem hcomposite_right_crossing (e : A₃.carrier) :
    (compositeRightIso cC).hom.app e ⊵ₗ (hcompositePair h).obj (m, n) ≫
        crossMap (hcompositeMap h) (c := (𝟙_ C₁.carrier, (C₂.right.obj e).1)) (x := (m, n))
          (d := (𝟙_ D₁.carrier, (D₂.right.obj e).1))
          (((λₗ m).hom ≫ (ρᵣ m).inv) ×ₘ (N.centering (𝟙_ A₂.carrier, e) n).hom) =
      (Q.centering (𝟙_ A₁.carrier, e) ((hcompositePair h).obj (m, n))).hom ≫
        (hcompositePair h).obj (m, n) ⊴ᵣ (compositeRightIso cD).hom.app e := by
  refine assemble_outer ((h.functor.functor.mapIso (ρᵣ[D₁.carrier] m)).app _) ?_
    ((hcompositeForward h).centeredRight e m n)
  change ((h.functor.functor.map _).app _ ≫ (h.functor.functor.obj _).map _) ≫ _ = _
  refine (Category.assoc _ _ _).trans ?_
  exact pair_unitor h.functor.functor (λₗ[C₁.carrier] m) (ρᵣ[D₁.carrier] m) _

/-- The centering of the middle category in the first factor is that in the second. -/
theorem hcomposite_middle_crossing (b : A₂.carrier) :
    (compositeMiddle cC).hom.app b ⊵ₗ (hcompositePair h).obj (m, n) ≫
        crossMap (hcompositeMap h) (c := (𝟙_ C₁.carrier, (C₂.left.obj b).1)) (x := (m, n))
          (d := (𝟙_ D₁.carrier, (D₂.left.obj b).1))
          (((λₗ m).hom ≫ (ρᵣ m).inv) ×ₘ (N.centering (b, 𝟙_ A₃.bop.carrier) n).hom) =
      crossMap (hcompositeMap h) (c := ((C₁.right.obj b).1, 𝟙_ C₂.carrier)) (x := (m, n))
          (d := ((D₁.right.obj b).1, 𝟙_ D₂.carrier))
          ((M.centering (𝟙_ A₁.carrier, b) m).hom ×ₘ ((λₗ n).hom ≫ (ρᵣ n).inv)) ≫
        (hcompositePair h).obj (m, n) ⊴ᵣ (compositeMiddle cD).hom.app b := by
  refine assemble_middle
    (R₁ := (hcompositeForward h).rightIso m n (𝟙_ D₁.carrier, (D₂.left.obj b).1))
    (R₂ := (hcompositeForward h).rightIso m n ((D₁.right.obj b).1, 𝟙_ D₂.carrier))
    (w := (h.functor.functor.mapIso (ρᵣ[D₁.carrier] m)).app (n ⊙ᵣ (D₂.left.obj b).1))
    (z := (h.functor.functor.obj (m ⊙ᵣ (D₁.right.obj b).1)).mapIso (ρᵣ[D₂.carrier] n))
    ((hcompositeForward h).leftIso_middle b m n) ((hcompositeForward h).rightIso_middle b m n)
    ?_ ?_
  · refine (Functor.map_comp _ _ _).symm.trans (congrArg _ ?_)
    exact (Category.assoc _ _ _).trans ((congrArg _ (Iso.inv_hom_id _)).trans (Category.comp_id _))
  · exact (pair_unitor h.functor.functor (λₗ[C₁.carrier] m) (ρᵣ[D₁.carrier] m) _).trans
      (NatTrans.naturality _ _)

end BraidedDualizability.BrTensModel

end
