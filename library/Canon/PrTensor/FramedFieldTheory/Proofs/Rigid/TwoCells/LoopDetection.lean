/-
Natural endomorphisms of the rigid loops at the product of two objects of `RigidBrTens`.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCells.Adjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCells.LoopEquivalence

/-!
# Natural endomorphisms of rigid loops

Let a space be presented as a sub-4-category full on 3-morphisms that contains the 2-morphisms of
`RigidBrTens`. A family of endomorphisms of the rigid loops at the product of two objects,
natural among them, consists of invertible ones once it is invertible at the identity. So rigid
labelled 2-morphisms have adjoints among themselves.

* `RigidField.isIso_of_natural`: natural endomorphisms of rigid loops.
* `RigidField.exists_adjunctions_two`: adjoints of rigid labelled 2-morphisms.
-/

universe u v w w' u'

namespace BraidedDualizability.RigidField

open CategoryTheory Bicategory MonoidalCategory PrTensor HigherCat HigherCat.NUpleSimplicialSpace
open Reading TwoCells

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A) {X Y : S.Obj}
  {B : Type u'} [Bicategory.{w, w'} B] (K : Comparison (isComplete_oneHom P X Y) B)
  {W : BrTensCat k} (π : BrTensCat.Product X.1 Y.1.bop W)
  (hfull : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : M.1 ⟶ N.1), S.three f)
  {R : SubBrTens k} (hR : R.IsRigidBrTens)
  (hle : ∀ {X' Y' : BrTensCat k} {C D : CentralAlg X' Y'} (M : CenteredBimod C D),
    R.two M → S.two M)
  (hX : R.obj X.1) (hY : R.obj Y.1)

include hR hX hY in
/-- The loops at the product that lie in `RigidBrTens` are those with enough compact
projectives. -/
theorem two_loop_iff (M : CenteredBimod (productAlg π) (productAlg π)) :
    R.two M ↔ HasEnoughCompactProjectives k M.carrier :=
  hR.2.2.1 (X := ⟨X.1, hX⟩) (Y := ⟨Y.1, hY⟩) (C := ⟨productAlg π, one_productAlg π hR hX hY⟩)
    (D := ⟨productAlg π, one_productAlg π hR hX hY⟩) M

/-- A loop at the product with enough compact projectives as a labelled 2-morphism. -/
noncomputable abbrev loopLabel (M : CenteredBimod (productAlg π) (productAlg π))
    (hM : HasEnoughCompactProjectives k M.carrier) :
    base π hR hle hX hY K ⟶ base π hR hle hX hY K :=
  (⟨M, hle _ ((two_loop_iff π hR hX hY M).2 hM)⟩ :
    S.Two (base π hR hle hX hY K).val (base π hR hle hX hY K).val)

include hfull in
/-- Natural endomorphisms of the rigid loops at the product, invertible at the identity, are
invertible. -/
theorem isIso_of_natural
    (z : ∀ M : base π hR hle hX hY K ⟶ base π hR hle hX hY K,
      R.two (twoOf P K M).1 → (M ⟶ M))
    (hnat : ∀ {M N} (hM : R.two (twoOf P K M).1) (hN : R.two (twoOf P K N).1) (F : M ⟶ N),
      z M hM ≫ F = F ≫ z N hN)
    (hunit : IsIso (z (𝟙 _) (two_id P K (one_productAlg π hR hX hY)))) (L : _)
    (hL : R.two (twoOf P K L).1) : IsIso (z L hL) := by
  choose Z hZ using fun M hM => exists_threeMor_eq (z M hM)
  let ζ (M : CenteredBimod (productAlg π) (productAlg π))
      (hM : HasEnoughCompactProjectives k M.carrier) : M ⟶ M :=
    (Z (loopLabel P K π hR hle hX hY M hM) ((two_loop_iff π hR hX hY M).2 hM)).1
  have hζ (M N : CenteredBimod (productAlg π) (productAlg π))
      (hM : HasEnoughCompactProjectives k M.carrier)
      (hN : HasEnoughCompactProjectives k N.carrier) (G : M ⟶ N) :
      Nonempty (ζ M hM ≫ G ≅ G ≫ ζ N hN) := by
    let G' : S.Three ((twoLabels P X Y).label K (loopLabel P K π hR hle hX hY M hM))
        ((twoLabels P X Y).label K (loopLabel P K π hR hle hX hY N hN)) :=
      ⟨G, hfull (M := (twoLabels P X Y).label K (loopLabel P K π hR hle hX hY M hM))
        (N := (twoLabels P X Y).label K (loopLabel P K π hR hle hX hY N hN)) G⟩
    have h := hnat (M := loopLabel P K π hR hle hX hY M hM)
      (N := loopLabel P K π hR hle hX hY N hN) ((two_loop_iff π hR hX hY M).2 hM)
      ((two_loop_iff π hR hX hY N).2 hN) (threeMor P K G')
    rw [← hZ, ← hZ, threeMor_comp, threeMor_comp] at h
    exact (threeMor_eq_iff _ _).1 h
  have hC : HasEnoughCompactProjectives k W.carrier :=
    ((hR.2.1 (X := ⟨X.1, hX⟩) (Y := ⟨Y.1, hY⟩) (productAlg π)).1
      (one_productAlg π hR hX hY)).hasEnoughCompactProjectives
  have : IsIso (threeMor P K (Z (𝟙 _) (two_id P K (one_productAlg π hR hX hY)))) :=
    (hZ _ _).symm ▸ hunit
  have hZ₁ : (ζ (CenteredBimod.regular (productAlg π))
      hC).toHom.toBimoduleFunctor.toFunctor.IsEquivalence :=
    isEquivalence_of_isIso_threeMor (Z (𝟙 _) (two_id P K (one_productAlg π hR hX hY)))
  have : (Z L hL).1.toHom.toBimoduleFunctor.toFunctor.IsEquivalence :=
    @isEquivalence_of_natural _ _ _ _ _ ζ hζ (exists_loopPoint π) hC
      ((twoLabels P X Y).label K L).1 ((two_loop_iff π hR hX hY _).1 hL) hZ₁
  rw [← hZ L hL]
  exact isIso_threeMor_of_isEquivalence hfull (Z L hL)

include hfull hR hle hX hY in
/-- Labelled 2-morphisms of `RigidBrTens` have both adjoints among themselves. -/
theorem exists_adjunctions_two {i j : (twoLabels P X Y).Bicat K} (f : i ⟶ j)
    (hf : R.two (twoOf P K f).1) :
    (∃ g : j ⟶ i, R.two (twoOf P K g).1 ∧ Nonempty (f ⊣ g)) ∧
      ∃ g : j ⟶ i, R.two (twoOf P K g).1 ∧ Nonempty (g ⊣ f) := by
  obtain ⟨W, ⟨π⟩⟩ := exists_brProduct X.1 Y.1.bop
  exact exists_adjunctions_label P K π hfull hR hle hX hY
    (fun z hnat hunit => isIso_of_natural P K π hfull hR hle hX hY z hnat hunit) f hf

end BraidedDualizability.RigidField
