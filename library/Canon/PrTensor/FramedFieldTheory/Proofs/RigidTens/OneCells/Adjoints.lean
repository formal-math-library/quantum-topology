/-
Adjoints of 1-morphisms of RigidTens in a space presented as Tens.
-/
import Canon.Lemmas.PrTensor.Fusion
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCells.Detect
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCells.LoopEquivalence
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.OneCells.StandardAdjunctions

/-!
# Adjoints of 1-morphisms of RigidTens

The vector spaces, written as their product with themselves, detect invertible endomorphisms of
cells after whiskering by the regular bimodule category restricted along a monoidal functor, and
natural endomorphisms of their loops with enough compact projectives are invertible once they are
at the identity. So a bimodule category with enough compact projectives between cp-rigid tensor
categories has both adjoints among these in every space presented as Tens.

* `BraidedDualizability.RigidTensField.exists_detect`: the detection.
* `BraidedDualizability.RigidTensField.isIso_of_natural`: natural endomorphisms of loops.
* `BraidedDualizability.RigidTensField.exists_adjunctions_label`: the adjoints.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.6.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory HigherCat PrTensor PrTensorLemmas

namespace BraidedDualizability.RigidTensField

open AdjointOne Reading RigidField TwoCells

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
  {P : TensPresentation k A} {B₀ : Type u'} [Bicategory.{w, w'} B₀]
  {C₀ : Comparison P.complete B₀} {i j : (tensLabels P).Bicat C₀}

/-- The functor of an invertible class is an equivalence of categories. -/
theorem isEquivalence_of_isIso_functorMor {f g : i ⟶ j} (F : cellOf P C₀ f ⟶ cellOf P C₀ g)
    [IsIso (functorMor P C₀ F)] : F.toHom.toBimoduleFunctor.toFunctor.IsEquivalence := by
  obtain ⟨G, hG⟩ := exists_functorMor_eq (inv (functorMor P C₀ F))
  obtain ⟨a⟩ := (functorMor_eq_iff (F ≫ G) (𝟙 _)).1
    (((functorMor_comp F G).symm.trans (by rw [hG, IsIso.hom_inv_id])).trans
      (functorMor_id f).symm)
  obtain ⟨b⟩ := (functorMor_eq_iff (G ≫ F) (𝟙 _)).1
    (((functorMor_comp G F).symm.trans (by rw [hG, IsIso.inv_hom_id])).trans
      (functorMor_id g).symm)
  let E : (cellOf P C₀ f).carrier ≌ (cellOf P C₀ g).carrier :=
    CategoryTheory.Equivalence.mk F.toHom.toBimoduleFunctor.toFunctor
      G.toHom.toBimoduleFunctor.toFunctor (functorIso a).symm (functorIso b)
  exact E.isEquivalence_functor

/-- The class of a functor that is an equivalence of categories is invertible. -/
theorem isIso_functorMor_of_isEquivalence {f g : i ⟶ j} (F : cellOf P C₀ f ⟶ cellOf P C₀ g)
    [F.toHom.toBimoduleFunctor.toFunctor.IsEquivalence] : IsIso (functorMor P C₀ F) := by
  obtain ⟨e, rfl⟩ := exists_centeredEquivalence_hom_eq F
  exact inferInstanceAs (IsIso (equivalenceIso P C₀ e).hom)

variable {W : BrTensCat k}
  (π : BrTensCat.Product (BrTensCat.vect k) (BrTensCat.vect k).bop W)

variable (C₀) in
/-- The tensor category of the product of two copies of the vector spaces, as a label. -/
abbrev base (W : BrTensCat k) : (tensLabels P).Bicat C₀ :=
  ⟨W.toTensCat⟩

include π in
/-- The product of the vector spaces with themselves is cp-rigid. -/
theorem isCpRigid_base : IsCpRigid k W.carrier :=
  (rigidBrTens (k := k)).obj_product π (isCpRigid_moduleCat k)
    (RigidCells.obj_bop (isRigidBrTens_rigidBrTens k) (isCpRigid_moduleCat k))

include π in
/-- Every cell of `RigidTens` receives one from the base whose whiskering detects invertible
endomorphisms. -/
theorem exists_detect (D : (tensLabels P).Bicat C₀) (hD : IsCpRigid k D.val.carrier) :
    ∃ r : base C₀ W ⟶ D, IsRigid (cellOf P C₀ r) ∧
      ∀ {E : (tensLabels P).Bicat C₀} {M : D ⟶ E} (z : M ⟶ M), IsIso (r ◁ z) → IsIso z := by
  obtain ⟨e⟩ := nonempty_pairExtension_productAlg π (vectLoop D.val)
  let r : base C₀ W ⟶ D :=
    centre (C := vectLoop W.toTensCat) (D := vectLoop D.val)
      (TwoCells.restrictLeft e (CenteredBimod.regular (vectLoop D.val))).toBimodCatB
  have hv := isCpRigid_moduleCat k
  refine ⟨r, ⟨⟨hv, hv, isCpRigid_base π⟩, ⟨hv, hv, hD⟩, hD.hasEnoughCompactProjectives⟩,
    fun {E M} z hz => ?_⟩
  obtain ⟨Z, rfl⟩ := exists_functorMor_eq z
  obtain ⟨H, hH, i, hi, -⟩ := exists_whiskerLeft r Z
  have : IsIso (functorMor P C₀ H) := hH ▸ hz
  have := isEquivalence_of_isIso_functorMor H
  let c := (chosen P C₀ r M).toComposite
  let c₀ := restrictLeftBimodComposite e (cellOf P C₀ M)
  have h₀ : (c₀.functor.functor.obj (𝟙_ D.val.carrier)).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := 𝟭 _)
      (NatIso.ofComponents (fun m => (λₗ m).symm) fun {m m'} g => by
        change g ≫ (λₗ m').inv = (λₗ m).inv ≫ (𝟙_ D.val.carrier) ⊴ₗ g
        simp)
  have hp : (c.functor.functor.obj (𝟙_ D.val.carrier)).IsEquivalence :=
    @isEquivalence_pure _ _ _ _ _ _ _ _ _ c c₀ _ h₀
  have α : c.functor.functor.obj (𝟙_ D.val.carrier) ⋙ H.toHom.toBimoduleFunctor.toFunctor ≅
      Z.toHom.toBimoduleFunctor.toFunctor ⋙ c.functor.functor.obj (𝟙_ D.val.carrier) :=
    NatIso.ofComponents (fun m => i _ m) fun {m m'} g => by
      have h := hi (𝟙 (𝟙_ D.val.carrier)) g
      exact (congrArg (fun t => H.toHom.toBimoduleFunctor.toFunctor.map t ≫ _)
        (map_id_app_comp c.functor.functor (𝟙_ D.val.carrier) g)).symm.trans (h.trans
          (congrArg (fun t => _ ≫ t) (map_id_app_comp c.functor.functor (𝟙_ D.val.carrier)
            (Z.toHom.toBimoduleFunctor.toFunctor.map g))))
  have h₁ := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hp
    (inferInstance : H.toHom.toBimoduleFunctor.toFunctor.IsEquivalence)
  have h₂ : (Z.toHom.toBimoduleFunctor.toFunctor ⋙
      c.functor.functor.obj (𝟙_ D.val.carrier)).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ α h₁
  have : Z.toHom.toBimoduleFunctor.toFunctor.IsEquivalence :=
    @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ _ _ hp h₂
  exact isIso_functorMor_of_isEquivalence Z

/-- The identity of an object of `RigidTens` is of `RigidTens`. -/
theorem isRigid_id {D : (tensLabels P).Bicat C₀} (hD : IsCpRigid k D.val.carrier) :
    IsRigid (cellOf P C₀ (𝟙 D)) :=
  (rigidBrTens (k := k)).two_regular ⟨isCpRigid_moduleCat k, isCpRigid_moduleCat k, hD⟩

/-- Natural endomorphisms of the loops of `RigidTens` at the base, invertible at the identity, are
invertible. -/
theorem isIso_of_natural
    (z : ∀ M : base C₀ W ⟶ base C₀ W, IsRigid (cellOf P C₀ M) → (M ⟶ M))
    (hnat : ∀ {M N} (hM : IsRigid (cellOf P C₀ M)) (hN : IsRigid (cellOf P C₀ N)) (F : M ⟶ N),
      z M hM ≫ F = F ≫ z N hN)
    (hunit : IsIso (z (𝟙 _) (isRigid_id (isCpRigid_base π)))) (L : _)
    (hL : IsRigid (cellOf P C₀ L)) : IsIso (z L hL) := by
  choose Z hZ using fun M hM => exists_functorMor_eq (z M hM)
  let W' := W.toTensCat
  let loop (M : CenteredBimod (productAlg π) (productAlg π)) :
      base (P := P) C₀ W ⟶ base (P := P) C₀ W :=
    centre (C := vectLoop W') (D := vectLoop W') M.toBimodCatB
  have hloop (M : CenteredBimod (productAlg π) (productAlg π))
      (hM : HasEnoughCompactProjectives k M.carrier) : IsRigid (cellOf P C₀ (loop M)) :=
    ⟨⟨isCpRigid_moduleCat k, isCpRigid_moduleCat k, isCpRigid_base π⟩,
      ⟨isCpRigid_moduleCat k, isCpRigid_moduleCat k, isCpRigid_base π⟩, hM⟩
  let ζ (M : CenteredBimod (productAlg π) (productAlg π))
      (hM : HasEnoughCompactProjectives k M.carrier) : M ⟶ M :=
    ⟨(Z (loop M) (hloop M hM)).toHom, LevelOne.centering_comm_of_vect _⟩
  have hζ (M N : CenteredBimod (productAlg π) (productAlg π))
      (hM : HasEnoughCompactProjectives k M.carrier)
      (hN : HasEnoughCompactProjectives k N.carrier) (G : M ⟶ N) :
      Nonempty (ζ M hM ≫ G ≅ G ≫ ζ N hN) := by
    let G' : cellOf P C₀ (loop M) ⟶ cellOf P C₀ (loop N) := liftHom G.toHom
    have h := hnat (hloop M hM) (hloop N hN) (functorMor P C₀ G')
    rw [← hZ, ← hZ, functorMor_comp, functorMor_comp] at h
    obtain ⟨a⟩ := (functorMor_eq_iff _ _).1 h
    exact ⟨⟨a.hom, a.inv, a.hom_inv_id, a.inv_hom_id⟩⟩
  have hC : HasEnoughCompactProjectives k W.carrier :=
    (isCpRigid_base π).hasEnoughCompactProjectives
  let R : base C₀ W ⟶ base C₀ W := loop (CenteredBimod.regular (productAlg π))
  have hR : R = 𝟙 (base C₀ W) := centre_toBimodCatB (CenteredBimod.regular (vectLoop W'))
  have hZ₁ : (ζ (CenteredBimod.regular (productAlg π))
      hC).toHom.toBimoduleFunctor.toFunctor.IsEquivalence := by
    have key : ∀ (M : base C₀ W ⟶ base C₀ W) (_ : M = 𝟙 _) (hM : IsRigid (cellOf P C₀ M)),
        (Z M hM).toHom.toBimoduleFunctor.toFunctor.IsEquivalence := by
      rintro M rfl hM
      have : IsIso (functorMor P C₀ (Z (𝟙 _) hM)) := (hZ _ _).symm ▸ hunit
      exact isEquivalence_of_isIso_functorMor _
    exact key R hR _
  let L' : CenteredBimod (productAlg π) (productAlg π) :=
    centre (C := productAlg π) (D := productAlg π) (cellOf P C₀ L).toBimodCatB
  have h' : (ζ L' hL.2.2).toHom.toBimoduleFunctor.toFunctor.IsEquivalence :=
    @isEquivalence_of_natural _ _ _ _ _ ζ hζ (exists_loopPoint π) hC L' hL.2.2 hZ₁
  have key : ∀ (M : base C₀ W ⟶ base C₀ W) (hM : IsRigid (cellOf P C₀ M)), M = L →
      (Z M hM).toHom.toBimoduleFunctor.toFunctor.IsEquivalence → IsIso (z L hL) := by
    rintro M hM rfl h
    rw [← hZ]
    exact isIso_functorMor_of_isEquivalence _
  exact key (loop L') _ (centre_toBimodCatB (cellOf P C₀ L)) h'

/-- A bimodule category with enough compact projectives between cp-rigid tensor categories has
both adjoints among them. -/
theorem exists_adjunctions_label (f : i ⟶ j) (hf : IsRigid (cellOf P C₀ f)) :
    (∃ g : j ⟶ i, IsRigid (cellOf P C₀ g) ∧ Nonempty (f ⊣ g)) ∧
      ∃ g : j ⟶ i, IsRigid (cellOf P C₀ g) ∧ Nonempty (g ⊣ f) := by
  obtain ⟨W, ⟨π⟩⟩ := exists_brProduct (BrTensCat.vect k) (BrTensCat.vect k).bop
  refine exists_adjunctions_of_class (base C₀ W) (standardConstraints P C₀)
    (fun _ _ f => IsRigid (cellOf P C₀ f)) (isRigid_id (isCpRigid_base π))
    (fun {a b d f g} h h' => (rigidBrTens (k := k)).two_composite (chosen P C₀ f g) h h')
    (fun f h => (exists_isStandard P C₀ f h).1) (fun g h => (exists_isStandard P C₀ g h).2)
    (fun z hnat hunit => isIso_of_natural π z hnat hunit) ?_ f hf
  intro a b f h
  obtain ⟨r, hr, hd⟩ := exists_detect π a h.1.2.2
  exact ⟨r, hr, hd⟩

end BraidedDualizability.RigidTensField

end
