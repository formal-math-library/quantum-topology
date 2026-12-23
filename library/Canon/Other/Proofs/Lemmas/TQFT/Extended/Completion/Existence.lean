import Canon.Other.Proofs.Lemmas.Category.Bicategory.AdjunctionTransport
import Canon.Other.Proofs.Lemmas.Category.Bicategory.CommutingEnd
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Reduction.CoevEquivalence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Completion.Precoherent
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.SerreComparison

/-!
# Existence of precoherent completions

An evaluation with a right adjoint, a left adjoint and a cusp on the first object extends to
precoherent cell data. The two sides of a cusp flip are the 2-cells given by the two adjunctions, so
they differ by an automorphism of an identity, which is absorbed in the saddle; the cusp on the
second object is then fixed by the swallowtail, as bending with a coevaluation is fully faithful.

## Main results

* `Bord2.Oriented.exists_cuspFlip`: some adjunction makes the cusp flip hold.
* `Bord2.Oriented.exists_swallowtail`: some cusp of the second object makes the swallowtails hold.
* `Bord2.Oriented.exists_isPrecoherent`: precoherent completions exist.
-/

open CategoryTheory Bicategory

namespace Canon.Bord2.Oriented

open CategoryTheory.Prod SymmetricMonoidalBicategoryData ElbowCells

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}
  {ev : tensorObj a b ⟶ unit} {R : unit ⟶ tensorObj a b}

/-- The fold on the left is right adjoint to the insertion of `R`. -/
abbrev foldLeftAdjunction (adj : R ⊣ ev) :
    ((SymmetricMonoidalBicategoryData.leftUnitor a).inv ≫ tensorHom R (𝟙 a)) ⊣ foldLeft ev :=
  (Equivalence.invAdjunction (SymmetricMonoidalBicategoryData.leftUnitor a)).comp
    (BicatAdjunction.tensor adj (Bicategory.Adjunction.id a))

/-- The fold on the right is left adjoint to the insertion of the turned `R`. -/
abbrev foldRightAdjunction (adj : ev ⊣ R) :
    foldRight (braiding b a ≫ ev) ⊣
      ((SymmetricMonoidalBicategoryData.rightUnitor a).hom ≫
        tensorHom (𝟙 a) (R ≫ braiding a b)) ≫
          (SymmetricMonoidalBicategoryData.associator a b a).inv :=
  (Equivalence.homAdjunction (SymmetricMonoidalBicategoryData.associator a b a)).comp
    ((BicatAdjunction.tensor (Bicategory.Adjunction.id a)
        ((BicatAdjunction.braiding b a).comp adj)).comp
      (Equivalence.invAdjunction (SymmetricMonoidalBicategoryData.rightUnitor a)))

variable (p : zigzagFst ev (R ≫ braiding a b) ≅ 𝟙 a)

/-- The turned cusp. -/
abbrev turnedCusp : zigzagSnd (braiding b a ≫ ev) R ≅ 𝟙 a :=
  (zigzagSndCongr (Iso.refl _) (coevBraidTwice R) ≪≫ zigzagFlip ev (R ≫ braiding a b)) ≪≫ p

/-- The first side of the flip is the cell of the left adjoint. -/
theorem flipCuspSaddle_eq (adjL : R ⊣ ev) (η : 𝟙 _ ⟶ ev ≫ R) (ε : R ≫ ev ⟶ 𝟙 _)
    (cup : 𝟙 unit ⟶ R ≫ ev) (q : CellPair (zigzagSnd ev (R ≫ braiding a b)) (𝟙 b)) :
    (ElbowCells.ofFirst ⟨adjL.counit, η⟩ cup ε ⟨p.hom, p.inv⟩ q).flipCuspSaddle =
      cellOfLeftAdjoint (foldLeftAdjunction adjL) (α_ _ _ _ ≪≫ turnedCusp p) := by
  dsimp only [flipCuspSaddle, ElbowCells.ofFirst, CellPair.congr, CellPair.hom, CellPair.inv,
    cellOfLeftAdjoint, foldLeftAdjunction, turnedCusp, BicatAdjunction.tensor, BicatAdjunction.prod,
    Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit, Pseudofunctor.mapAdjunction,
    Bicategory.Adjunction.id]
  have e : tensor.map₂ (Prod.mkHom adjL.counit (ρ_ (𝟙 a)).hom) =
      (tensorIso (Iso.refl (ev ≫ R)) (λ_ (𝟙 a))).hom ≫
        tensorHom₂ adjL.counit (𝟙 (𝟙 a)) := by
    change tensorHom₂ adjL.counit (ρ_ (𝟙 a)).hom =
      tensorHom₂ (𝟙 (ev ≫ R)) (λ_ (𝟙 a)).hom ≫ tensorHom₂ adjL.counit (𝟙 (𝟙 a))
    rw [← HomFunctor.tensorHom₂_comp, Category.id_comp, Category.comp_id, unitors_equal]
  rw [e]
  generalize (zigzagSndCongr (Iso.refl (braiding b a ≫ ev)) (coevBraidTwice R) ≪≫
    zigzagFlip ev (R ≫ braiding a b)) = Z
  simp only [compTensorRight, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv]
  bicategory

/-- The second side of the flip is the cell of the right adjoint. -/
theorem flipSaddleCusp_eq (adj : ev ⊣ R) (θ : ev ≫ R ⟶ 𝟙 _)
    (cup : 𝟙 unit ⟶ R ≫ ev) (q : CellPair (zigzagSnd ev (R ≫ braiding a b)) (𝟙 b)) :
    (ElbowCells.ofFirst ⟨θ, adj.unit⟩ cup adj.counit ⟨p.hom, p.inv⟩ q).flipSaddleCusp =
      cellOfRightAdjoint (foldRightAdjunction adj)
        (α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ p) := by
  dsimp only [flipSaddleCusp, ElbowCells.ofFirst, CellPair.congr, CellPair.hom, CellPair.inv,
    cellOfRightAdjoint, foldRightAdjunction, saddleTurn, BicatAdjunction.tensor,
    BicatAdjunction.prod, BicatAdjunction.braiding,
    Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit, Pseudofunctor.mapAdjunction,
    Bicategory.Adjunction.id]
  have e (x : 𝟙 (tensorObj b a) ⟶ (braiding b a ≫ ev) ≫ R ≫ braiding a b) :
      tensor.map₂ (Prod.mkHom (ρ_ (𝟙 a)).inv x) =
        tensorHom₂ (𝟙 (𝟙 a)) x ≫
          (tensorIso (λ_ (𝟙 a)) (Iso.refl ((braiding b a ≫ ev) ≫ R ≫ braiding a b))).inv := by
    change tensorHom₂ (ρ_ (𝟙 a)).inv x =
      tensorHom₂ (𝟙 (𝟙 a)) x ≫ tensorHom₂ (λ_ (𝟙 a)).inv (𝟙 _)
    rw [← HomFunctor.tensorHom₂_comp, Category.id_comp, Category.comp_id, unitors_inv_equal]
  rw [e]
  simp only [compTensorLeft, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom]
  bicategory

/-- A pair of endomorphisms of identities as one of the identity of the product. -/
abbrev endPair {x y : M} (s : 𝟙 x ⟶ 𝟙 x) (t : 𝟙 y ⟶ 𝟙 y) :
    𝟙 (tensorObj x y) ⟶ 𝟙 (tensorObj x y) :=
  (tensorId x y).inv ≫ tensorHom₂ s t ≫ (tensorId x y).hom

/-- The fold on the right carries an endomorphism on the first strand to its end. -/
theorem commutesEnd_foldRight (e' : tensorObj b a ⟶ unit) (s : 𝟙 a ⟶ 𝟙 a) :
    CommutesEnd (foldRight e') (endPair (endPair s (𝟙 (𝟙 b))) (𝟙 (𝟙 a))) s := by
  have hT := SymmetricMonoidalBicategory.isTransformation (B := M)
  refine CommutesEnd.comp (y := endPair s (𝟙 (𝟙 (tensorObj b a)))) ?_
    (CommutesEnd.comp (y := endPair s (𝟙 (𝟙 unit))) ?_ (CommutesEnd.inv _ ?_))
  · have n := hT.associatorNat_natural s (𝟙 (𝟙 b)) (𝟙 (𝟙 a))
    rw [hT.associatorNat_id'] at n
    simp only [BicatSquare.changeSides, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
      whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_inv] at n
    unfold CommutesEnd endPair
    have e₁ : tensorHom₂ ((tensorId a b).inv ≫ tensorHom₂ s (𝟙 (𝟙 b)) ≫ (tensorId a b).hom)
        (𝟙 (𝟙 a)) = (tensorIso (tensorId a b) (Iso.refl (𝟙 a))).inv ≫
          tensorHom₂ (tensorHom₂ s (𝟙 (𝟙 b))) (𝟙 (𝟙 a)) ≫
            (tensorIso (tensorId a b) (Iso.refl (𝟙 a))).hom := by
      change _ = tensorHom₂ _ (𝟙 _) ≫ _ ≫ tensorHom₂ _ (𝟙 _)
      simp [← HomFunctor.tensorHom₂_comp]
    have e₂ : tensorHom₂ s (tensorHom₂ (𝟙 (𝟙 b)) (𝟙 (𝟙 a))) =
        (tensorIso (Iso.refl (𝟙 a)) (tensorId b a)).hom ≫ tensorHom₂ s (𝟙 _) ≫
          (tensorIso (Iso.refl (𝟙 a)) (tensorId b a)).inv := by
      change _ = tensorHom₂ (𝟙 _) _ ≫ _ ≫ tensorHom₂ (𝟙 _) _
      simp [← HomFunctor.tensorHom₂_comp, HomFunctor.tensorHom₂_id]
    rw [e₁]
    rw [e₂] at n
    have h := CommutesEnd.of_conj
      (k := (SymmetricMonoidalBicategoryData.associator a b a).hom)
      (tensorIso (tensorId a b) (Iso.refl (𝟙 a)) ≪≫ tensorId (tensorObj a b) a)
      (tensorIso (Iso.refl (𝟙 a)) (tensorId b a) ≪≫ tensorId a (tensorObj b a))
      (T := tensorHom₂ (tensorHom₂ s (𝟙 (𝟙 b))) (𝟙 (𝟙 a)))
      (S := tensorHom₂ s (tensorHom₂ (𝟙 (𝟙 b)) (𝟙 (𝟙 a)))) (by
        rw [e₂]; simpa using n)
    rw [e₂] at h
    simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc] at h
    simpa [CommutesEnd] using h
  · refine CommutesEnd.map (x := (s ×ₘ 𝟙 (𝟙 (tensorObj b a)))) (y := (s ×ₘ 𝟙 (𝟙 unit)))
      (k := (𝟙 a ×ₘ e')) tensor ?_
    exact CategoryTheory.Prod.hom_ext (CommutesEnd.id s) (CommutesEnd.refl e')
  · have n := hT.rightUnitorNat_natural s
    rw [hT.rightUnitorNat_id'] at n
    simp only [BicatSquare.changeSides, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Iso.refl_inv, id_whiskerRight, Category.id_comp] at n
    have h := CommutesEnd.of_conj
      (k := (SymmetricMonoidalBicategoryData.rightUnitor a).hom) (Iso.refl (𝟙 a)) (tensorId a unit)
      (T := s) (S := tensorHom₂ s (𝟙 (𝟙 unit))) (by simpa using n)
    simpa [CommutesEnd] using h

/-- Twisting the saddle by an endomorphism on the first strand twists the first side of the flip at
its end. -/
theorem flipCuspSaddle_twist (θ : ev ≫ R ⟶ 𝟙 _) (η : 𝟙 _ ⟶ ev ≫ R) (ε : R ≫ ev ⟶ 𝟙 _)
    (cup : 𝟙 unit ⟶ R ≫ ev) (q : CellPair (zigzagSnd ev (R ≫ braiding a b)) (𝟙 b))
    (r : CellPair (zigzagFst ev (R ≫ braiding a b)) (𝟙 a)) (s : 𝟙 a ⟶ 𝟙 a) :
    (ElbowCells.ofFirst ⟨θ ≫ endPair s (𝟙 (𝟙 b)), η⟩ cup ε r q).flipCuspSaddle =
      (ElbowCells.ofFirst ⟨θ, η⟩ cup ε r q).flipCuspSaddle ≫
        (ρ_ (foldRight (braiding b a ≫ ev))).inv ≫ foldRight (braiding b a ≫ ev) ◁ s ≫
          (ρ_ (foldRight (braiding b a ≫ ev))).hom := by
  have h := commutesEnd_foldRight (a := a) (b := b) (braiding b a ≫ ev) s
  have e : tensorHom₂ (θ ≫ endPair s (𝟙 (𝟙 b))) (𝟙 (𝟙 a)) ≫
      (tensorId (tensorObj a b) a).hom = tensorHom₂ θ (𝟙 (𝟙 a)) ≫
        (tensorId (tensorObj a b) a).hom ≫ endPair (endPair s (𝟙 (𝟙 b))) (𝟙 (𝟙 a)) := by
    rw [← Category.comp_id (𝟙 (𝟙 a)), HomFunctor.tensorHom₂_comp, Category.comp_id]
    simp [endPair]
  dsimp only [flipCuspSaddle, ElbowCells.ofFirst, CellPair.congr, CellPair.hom, CellPair.inv]
  rw [e]
  generalize endPair (endPair s (𝟙 (𝟙 b))) (𝟙 (𝟙 a)) = E at *
  generalize (zigzagSndCongr (Iso.refl (braiding b a ≫ ev)) (coevBraidTwice R) ≪≫
    zigzagFlip ev (R ≫ braiding a b)) = Z
  obtain ⟨r₁, r₂⟩ := r
  unfold CommutesEnd at h
  have h' : E ▷ foldRight (braiding b a ≫ ev) =
      𝟙 _ ⊗≫ foldRight (braiding b a ≫ ev) ◁ s ⊗≫ 𝟙 _ := by
    rw [← cancel_epi (λ_ (foldRight (braiding b a ≫ ev))).inv,
      ← cancel_mono (λ_ (foldRight (braiding b a ≫ ev))).hom, Category.assoc]
    refine h.trans ?_
    bicategory
  simp only [Bicategory.comp_whiskerRight, h', Iso.refl_hom, compTensorRight, Iso.trans_hom,
    Iso.symm_hom]
  bicategory

/-- Some twist of a counit satisfies the cusp flip. -/
theorem exists_cuspFlip (adj : ev ⊣ R) (adjL : R ⊣ ev) :
    ∃ adj' : R ⊣ ev, ∀ (q : CellPair (zigzagSnd ev (R ≫ braiding a b)) (𝟙 b)),
      (ElbowCells.ofFirst ⟨adj'.counit, adj.unit⟩ adj'.unit adj.counit
          ⟨p.hom, p.inv⟩ q).flipCuspSaddle =
        (ElbowCells.ofFirst ⟨adj'.counit, adj.unit⟩ adj'.unit adj.counit
          ⟨p.hom, p.inv⟩ q).flipSaddleCusp := by
  obtain ⟨s, hs⟩ := exists_cellOfRightAdjoint_eq (foldLeftAdjunction adjL) (foldRightAdjunction adj)
    (α_ _ _ _ ≪≫ turnedCusp p) (α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ p)
  let σ : 𝟙 (tensorObj a b) ≅ 𝟙 (tensorObj a b) :=
    (tensorId a b).symm ≪≫ tensorIso s (Iso.refl _) ≪≫ tensorId a b
  let i : R ≅ R := ((ρ_ R).symm ≪≫ whiskerLeftIso R σ ≪≫ ρ_ R).symm
  have hi : (BicatAdjunction.ofIsoLeft adjL i).counit =
      adjL.counit ≫ endPair s.hom (𝟙 (𝟙 b)) := by
    change ev ◁ ((ρ_ R).inv ≫ R ◁ σ.hom ≫ (ρ_ R).hom) ≫ adjL.counit = adjL.counit ≫ σ.hom
    generalize σ.hom = t
    calc _ = 𝟙 _ ⊗≫ ((ev ≫ R) ◁ t ≫ adjL.counit ▷ 𝟙 (tensorObj a b)) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  refine ⟨BicatAdjunction.ofIsoLeft adjL i, fun q => ?_⟩
  rw [hi, flipCuspSaddle_twist, flipCuspSaddle_eq p adjL, flipSaddleCusp_eq p adj]
  exact hs.symm

/-- Tensoring an endomorphism of the second object with the first, after the turned coevaluation. -/
abbrev turnedBend (R : unit ⟶ tensorObj a b) : (b ⟶ b) ⥤ ((unit : M) ⟶ tensorObj b a) where
  obj x := (R ≫ braiding a b) ≫ tensorHom x (𝟙 a)
  map η := (R ≫ braiding a b) ◁ tensorHom₂ η (𝟙 (𝟙 a))
  map_id x := by rw [HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id]
  map_comp η θ := by
    rw [← Bicategory.whiskerLeft_comp, ← HomFunctor.tensorHom₂_comp, Category.id_comp]

include p in
/-- The functor tensoring after the turned coevaluation is an equivalence. -/
theorem isEquivalence_turnedBend
    (hq : Nonempty (zigzagSnd ev (R ≫ braiding a b) ≅ 𝟙 b)) : (turnedBend R).IsEquivalence := by
  let d : DualData b :=
    { dual := a
      ev := braiding b a ≫ ev
      coev := R
      zigzag := ⟨((zigzagFlip (braiding b a ≫ ev) R).symm ≪≫
        zigzagSndCongr (evBraidTwice ev).symm (Iso.refl _)) ≪≫ hq.some⟩
      zigzag' := ⟨turnedCusp p⟩ }
  let e : d.coevTensor b ⋙ postcomp (unit : M) (braiding a b) ≅ turnedBend R :=
    NatIso.ofComponents (fun x => α_ R (tensorHom (𝟙 a) x) (braiding a b) ≪≫
      whiskerLeftIso R (braidingNat (𝟙 a) x) ≪≫ (α_ _ _ _).symm) fun {x y} η => by
      have n := SymmetricMonoidalBicategory.isTransformation.braidingNat_natural (𝟙 (𝟙 a)) η
      change (R ◁ tensorHom₂ (𝟙 (𝟙 a)) η) ▷ braiding a b ≫ ((α_ R (tensorHom (𝟙 a) y) _).hom ≫
          R ◁ (braidingNat (𝟙 a) y).hom ≫ (α_ R _ (tensorHom y (𝟙 a))).inv) =
        ((α_ R (tensorHom (𝟙 a) x) _).hom ≫ R ◁ (braidingNat (𝟙 a) x).hom ≫
          (α_ R _ (tensorHom x (𝟙 a))).inv) ≫ (R ≫ braiding a b) ◁ tensorHom₂ η (𝟙 (𝟙 a))
      simp only [whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Bicategory.whiskerLeft_comp_assoc, n]
      bicategory
  have := d.isEquivalence_coevTensor b
  have := HomFunctor.isEquivalence_postcomp (unit : M)
    (braidingInverse a b)
  exact Functor.isEquivalence_of_iso e

/-- A cusp on the first object determines one on the second making both swallowtails trivial. -/
theorem exists_swallowtail (hq : Nonempty (zigzagSnd ev (R ≫ braiding a b) ≅ 𝟙 b)) :
    ∃ q : zigzagSnd ev (R ≫ braiding a b) ≅ 𝟙 b,
      ∀ (saddle : CellPair (ev ≫ R) (𝟙 (tensorObj a b))) (cup : 𝟙 unit ⟶ R ≫ ev)
        (cap : R ≫ ev ⟶ 𝟙 unit),
        (ElbowCells.ofFirst saddle cup cap ⟨p.hom, p.inv⟩ ⟨q.hom, q.inv⟩).swallowtail = 𝟙 _ ∧
          (ElbowCells.ofFirst saddle cup cap ⟨p.hom, p.inv⟩ ⟨q.hom, q.inv⟩).swallowtailRev =
            𝟙 _ := by
  have := isEquivalence_turnedBend p hq
  let w : (turnedBend R).obj (zigzagSnd ev (R ≫ braiding a b)) ≅ (turnedBend R).obj (𝟙 b) :=
    (zigzagCoevIso ev (R ≫ braiding a b)).symm ≪≫
      whiskerLeftIso (R ≫ braiding a b) (tensorIso (Iso.refl (𝟙 b)) p)
  have h₁ : (R ≫ braiding a b) ◁ tensorHom₂ ((turnedBend R).preimageIso w).hom (𝟙 (𝟙 a)) =
      (zigzagCoevIso ev (R ≫ braiding a b)).inv ≫
        (R ≫ braiding a b) ◁ tensorHom₂ (𝟙 (𝟙 b)) p.hom :=
    (turnedBend R).map_preimage w.hom
  have h₂ : (R ≫ braiding a b) ◁ tensorHom₂ ((turnedBend R).preimageIso w).inv (𝟙 (𝟙 a)) =
      (R ≫ braiding a b) ◁ tensorHom₂ (𝟙 (𝟙 b)) p.inv ≫
        (zigzagCoevIso ev (R ≫ braiding a b)).hom :=
    (turnedBend R).map_preimage w.inv
  have h₃ : tensorHom₂ (𝟙 (𝟙 b)) p.inv ≫ tensorHom₂ (𝟙 (𝟙 b)) p.hom =
      𝟙 (tensorHom (𝟙 b) (𝟙 a)) := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id, p.inv_hom_id, HomFunctor.tensorHom₂_id]
  refine ⟨(turnedBend R).preimageIso w, fun saddle cup cap => ⟨?_, ?_⟩⟩ <;>
    dsimp only [swallowtail, swallowtailRev, ElbowCells.ofFirst, CellPair.hom, CellPair.inv] <;>
    simp only [Bicategory.whiskerLeft_comp, Category.assoc, h₁, h₂, Iso.hom_inv_id_assoc] <;>
    rw [← Bicategory.whiskerLeft_comp_assoc _ (tensorHom₂ (𝟙 (𝟙 b)) p.inv), h₃] <;> simp

/-- An evaluation with adjoints on both sides and any cusp extend to precoherent cell data. -/
theorem exists_isPrecoherent (adj : ev ⊣ R) (hL : Nonempty (R ⊣ ev))
    (hq : Nonempty (zigzagSnd ev (R ≫ braiding a b) ≅ 𝟙 b))
    (p : zigzagFst ev (R ≫ braiding a b) ≅ 𝟙 a) :
    ∃ θ cup q, (⟨a, b, ev, R, ⟨θ, adj.unit⟩, cup, adj.counit, ⟨p.hom, p.inv⟩, q⟩ :
      CellData M).IsPrecoherent := by
  obtain ⟨adjL⟩ := hL
  obtain ⟨adj', hflip⟩ := exists_cuspFlip p adj adjL
  obtain ⟨q, hsw⟩ := exists_swallowtail p hq
  refine ⟨adj'.counit, adj'.unit, ⟨q.hom, q.inv⟩, ⟨?_, ?_, ?_, ?_, (hsw _ _ _).1, (hsw _ _ _).2,
    hflip _, p.hom_inv_id, p.inv_hom_id, q.hom_inv_id, q.inv_hom_id⟩⟩
  · calc _ = (λ_ R).inv ≫ leftZigzag adj'.unit adj'.counit ≫ (ρ_ R).hom := by
          dsimp [leftZigzag]; bicategory
      _ = _ := by rw [adj'.left_triangle]; simp
  · calc _ = (ρ_ ev).inv ≫ rightZigzag adj'.unit adj'.counit ≫ (λ_ ev).hom := by
          dsimp [rightZigzag]; bicategory
      _ = _ := by rw [adj'.right_triangle]; simp
  · calc _ = (ρ_ R).inv ≫ rightZigzag adj.unit adj.counit ≫ (λ_ R).hom := by
          dsimp [rightZigzag]; bicategory
      _ = _ := by rw [adj.right_triangle]; simp
  · calc _ = (λ_ ev).inv ≫ leftZigzag adj.unit adj.counit ≫ (ρ_ ev).hom := by
          dsimp [leftZigzag]; bicategory
      _ = _ := by rw [adj.left_triangle]; simp

end Canon.Bord2.Oriented
