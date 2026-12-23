/-
Invertible 2-morphisms between rigid labels, detected after whiskering.
-/
import Canon.BraidedDualizability.Base.Proofs.CenteredEquivalence
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Detection
import Canon.BraidedDualizability.RigidBrTens.Proofs.LowCells

/-!
# The product of two objects detects invertible 2-morphisms

In `RigidBrTens` the product of two objects is a 1-morphism between them, and
the regular bimodule category of a 1-morphism, with left action restricted to the product, is a
2-morphism out of it; the space may be presented as any larger sub-4-category full on
3-morphisms. Whiskering by it does not change the underlying category, so an
endomorphism is invertible as soon as it is after this whiskering.

* `RigidField.base`, `RigidField.restrictedRegular`: the object and the 2-morphism.
* `RigidField.isIso_threeMor_of_isEquivalence`: functors that are equivalences give invertible
  2-morphisms.
* `RigidField.exists_detect`: the detection.
-/

universe u v w w' u'

namespace BraidedDualizability.RigidField

open CategoryTheory Bicategory MonoidalCategory PrTensor HigherCat HigherCat.NUpleSimplicialSpace
open Reading TwoCells

open scoped MonoidalLeftAction MonoidalRightAction

section Pure

/-- A bifunctor sends an identity in the first variable to the identity. -/
theorem map_id_app_comp {C D E : Type*} [Category C] [Category D] [Category E] (G : C ⥤ D ⥤ E)
    (x : C) {m m' : D} (g : m ⟶ m') : (G.map (𝟙 x)).app m ≫ (G.obj x).map g = (G.obj x).map g := by
  simp

variable {k : Type u} [Field k] {A B C : TensCat k} {L : BimodCatB A B} {M : BimodCatB B C}
  {Q Q₀ : BimodCatB A C}

/-- Pure tensors with a fixed object give an equivalence onto a composite when they do so onto
another composite of the same bimodule categories. -/
theorem isEquivalence_pure (c : BimodCatB.Composite L M Q) (c₀ : BimodCatB.Composite L M Q₀)
    (l : L.carrier) [(c₀.functor.functor.obj l).IsEquivalence] :
    (c.functor.functor.obj l).IsEquivalence := by
  obtain ⟨e, he, ⟨φ⟩⟩ := IsRelativeDeligneKellyProduct.exists_equivalence
    c₀.isRelativeDeligneKellyProduct c.isRelativeDeligneKellyProduct
  exact Functor.isEquivalence_of_iso (F := c₀.functor.functor.obj l ⋙ e.functor)
    { hom := φ.hom.natTrans.app l
      inv := φ.inv.natTrans.app l
      hom_inv_id := congrArg (fun t => t.natTrans.app l) φ.hom_inv_id
      inv_hom_id := congrArg (fun t => t.natTrans.app l) φ.inv_hom_id }

end Pure

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A} {X Y : S.Obj}
  {B : Type u'} [Bicategory.{w, w'} B] {K : Comparison (isComplete_oneHom P X Y) B}
  {W : BrTensCat k} (π : BrTensCat.Product X.1 Y.1.bop W)
  {R : SubBrTens k} (hR : R.IsRigidBrTens)
  (hle : ∀ {X' Y' : BrTensCat k} {C D : CentralAlg X' Y'} (M : CenteredBimod C D),
    R.two M → S.two M)

include hR in
/-- In `RigidBrTens` the product of two objects is a 1-morphism between them. -/
theorem one_productAlg (hX : R.obj X.1) (hY : R.obj Y.1) : R.one (productAlg π) :=
  RigidCells.one_of_toTensCat_eq hR (R.obj_product π hX (RigidCells.obj_bop hR hY)) hX hY rfl

/-- In `RigidBrTens` the left restriction of a 2-morphism is a 2-morphism. -/
theorem two_restrictLeft {C D : CentralAlg X.1 Y.1} (e : PairExtension π C.functor)
    (hR : R.IsRigidBrTens) (hX : R.obj X.1) (hY : R.obj Y.1) {M : CenteredBimod C D}
    (hM : R.two M) : R.two (restrictLeft e M) :=
  (hR.2.2.1 (X := ⟨X.1, hX⟩) (Y := ⟨Y.1, hY⟩) (C := ⟨productAlg π, one_productAlg π hR hX hY⟩)
    (D := ⟨D, R.one_target hM⟩) (restrictLeft e M)).2
    ((hR.2.2.1 (X := ⟨X.1, hX⟩) (Y := ⟨Y.1, hY⟩) (C := ⟨C, R.one_source hM⟩)
      (D := ⟨D, R.one_target hM⟩) M).1 hM :)

/-- The product of two objects of `RigidBrTens` as a labelled 1-morphism. -/
noncomputable abbrev base (hX : R.obj X.1) (hY : R.obj Y.1)
    (K : Comparison (isComplete_oneHom P X Y) B) : (twoLabels P X Y).Bicat K :=
  ⟨⟨productAlg π, S.one_target (hle _ (R.two_regular (one_productAlg π hR hX hY)))⟩⟩

/-- The regular bimodule category of a 1-morphism of `RigidBrTens` with left action restricted to
the product. -/
noncomputable abbrev restrictedRegular (hX : R.obj X.1) (hY : R.obj Y.1)
    {D : (twoLabels P X Y).Bicat K} (hD : R.one D.val.1)
    (e : PairExtension π D.val.1.functor) : base π hR hle hX hY K ⟶ D :=
  (⟨restrictLeft e (CenteredBimod.regular D.val.1),
    hle _ (two_restrictLeft π e hR hX hY (R.two_regular hD))⟩ :
      S.Two (base π hR hle hX hY K).val D.val)

variable {i j : (twoLabels P X Y).Bicat K} {f g : i ⟶ j}
  (hfull : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : M.1 ⟶ N.1), S.three f)

include hfull in
/-- The class of a functor whose underlying functor is an equivalence is invertible. -/
theorem isIso_threeMor_of_isEquivalence
    (F : S.Three ((twoLabels P X Y).label K f) ((twoLabels P X Y).label K g))
    [F.1.toHom.toBimoduleFunctor.toFunctor.IsEquivalence] : IsIso (threeMor P K F) := by
  obtain ⟨e, he⟩ := exists_centeredEquivalence_hom_eq F.1
  exact TwoCells.isIso_threeMor_of_equivalence he (hfull _)

/-- The functor of an invertible class is an equivalence of categories. -/
theorem isEquivalence_of_isIso_threeMor
    (F : S.Three ((twoLabels P X Y).label K f) ((twoLabels P X Y).label K g))
    [IsIso (threeMor P K F)] : F.1.toHom.toBimoduleFunctor.toFunctor.IsEquivalence := by
  obtain ⟨G, hG⟩ := exists_threeMor_eq (inv (threeMor P K F))
  obtain ⟨a⟩ := (threeMor_eq_iff ⟨F.1 ≫ G.1, S.three_comp F.2 G.2⟩
    ⟨𝟙 _, S.three_id ((twoLabels P X Y).label K f).2⟩).1
      (((threeMor_comp F G).symm.trans (by rw [hG, IsIso.hom_inv_id])).trans
        (threeMor_id f).symm)
  obtain ⟨b⟩ := (threeMor_eq_iff ⟨G.1 ≫ F.1, S.three_comp G.2 F.2⟩
    ⟨𝟙 _, S.three_id ((twoLabels P X Y).label K g).2⟩).1
      (((threeMor_comp G F).symm.trans (by rw [hG, IsIso.inv_hom_id])).trans
        (threeMor_id g).symm)
  let E : ((twoLabels P X Y).label K f).1.carrier ≌ ((twoLabels P X Y).label K g).1.carrier :=
    CategoryTheory.Equivalence.mk F.1.toHom.toBimoduleFunctor.toFunctor
      G.1.toHom.toBimoduleFunctor.toFunctor
      { hom := a.inv.1
        inv := a.hom.1
        hom_inv_id := congrArg Subtype.val a.inv_hom_id
        inv_hom_id := congrArg Subtype.val a.hom_inv_id }
      { hom := b.hom.1
        inv := b.inv.1
        hom_inv_id := congrArg Subtype.val b.hom_inv_id
        inv_hom_id := congrArg Subtype.val b.inv_hom_id }
  exact E.isEquivalence_functor

include hfull hR hle in
/-- **Detection.** Every 1-morphism of `RigidBrTens` receives a 2-morphism of `RigidBrTens` from
the product of the two objects whose whiskering detects invertible endomorphisms. -/
theorem exists_detect (hX : R.obj X.1) (hY : R.obj Y.1) (D : (twoLabels P X Y).Bicat K)
    (hD : R.one D.val.1) :
    ∃ r : base π hR hle hX hY K ⟶ D, R.two ((twoLabels P X Y).label K r).1 ∧
      ∀ {E : (twoLabels P X Y).Bicat K} {M : D ⟶ E} (z : M ⟶ M), IsIso (r ◁ z) → IsIso z := by
  obtain ⟨e⟩ := nonempty_pairExtension_productAlg π D.val.1
  refine ⟨restrictedRegular π hR hle hX hY hD e,
    two_restrictLeft π e hR hX hY (R.two_regular hD), fun {E M} z hz => ?_⟩
  obtain ⟨Z, rfl⟩ := exists_threeMor_eq z
  obtain ⟨H, hH, i, hi, -⟩ := exists_whiskerLeft (restrictedRegular π hR hle hX hY hD e) Z
  have : IsIso (threeMor P K H) := hH ▸ hz
  have := isEquivalence_of_isIso_threeMor H
  let c := (twoComposite ((twoLabels P X Y).label K (restrictedRegular π hR hle hX hY hD e))
    ((twoLabels P X Y).label K M)).2.toComposite
  let c₀ := restrictLeftBimodComposite e ((twoLabels P X Y).label K M).1
  have h₀ : (c₀.functor.functor.obj (𝟙_ D.val.1.carrier)).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := 𝟭 _)
      (NatIso.ofComponents (fun m => (λₗ m).symm) fun {m m'} g => by
        change g ≫ (λₗ m').inv = (λₗ m).inv ≫ (𝟙_ D.val.1.carrier) ⊴ₗ g
        simp)
  have hp : (c.functor.functor.obj (𝟙_ D.val.1.carrier)).IsEquivalence :=
    @isEquivalence_pure _ _ _ _ _ _ _ _ _ c c₀ _ h₀
  have α : c.functor.functor.obj (𝟙_ D.val.1.carrier) ⋙ H.1.toHom.toBimoduleFunctor.toFunctor ≅
      Z.1.toHom.toBimoduleFunctor.toFunctor ⋙ c.functor.functor.obj (𝟙_ D.val.1.carrier) :=
    NatIso.ofComponents (fun m => i _ m) fun {m m'} g => by
      have h := hi (𝟙 (𝟙_ D.val.1.carrier)) g
      exact (congrArg (fun t => H.1.toHom.toBimoduleFunctor.toFunctor.map t ≫ _)
        (map_id_app_comp c.functor.functor (𝟙_ D.val.1.carrier) g)).symm.trans (h.trans
          (congrArg (fun t => _ ≫ t) (map_id_app_comp c.functor.functor (𝟙_ D.val.1.carrier)
            (Z.1.toHom.toBimoduleFunctor.toFunctor.map g))))
  have h₁ := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hp
    (inferInstance : H.1.toHom.toBimoduleFunctor.toFunctor.IsEquivalence)
  have h₂ : (Z.1.toHom.toBimoduleFunctor.toFunctor ⋙
      c.functor.functor.obj (𝟙_ D.val.1.carrier)).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ α h₁
  have : Z.1.toHom.toBimoduleFunctor.toFunctor.IsEquivalence :=
    @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ _ _ hp h₂
  exact isIso_threeMor_of_isEquivalence hfull Z

end BraidedDualizability.RigidField
