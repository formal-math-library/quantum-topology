/-
Values of framed points and of good morphisms in a presented space.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Labels
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.EdgeClass
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.PartValues
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ArrowSquares

/-!
# Values of framed points and good morphisms

Let a space be presented as Tens and let labels in its category on points be the classes of the
presented objects and arrows. Then an object with a framed point is equivalent to a cp-rigid
tensor category, and an edge of a good morphism is equivalent among all arrows to a bimodule
category with enough compact projectives between cp-rigid tensor categories, as composing with
isomorphisms keeps the component of an arrow of a complete Segal space.

* `BraidedDualizability.RigidTensField.exists_isEquivalentObj_of_isFramed`
* `BraidedDualizability.RigidTensField.exists_isEquivalentObj_of_isGood`
* `BraidedDualizability.RigidTensField.exists_labelData_values`: labels with both properties.
-/

noncomputable section

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.HoPoint PrTensor
open HigherCat.NUpleSimplicialSpace (objMap)
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)
open BraidedDualizability.FramedPointing (lineObj lineArrow objectShape_eq)

namespace BraidedDualizability.RigidTensField

/-- An identification of spaces carries the component of the edges of an arrow to that of its
image. -/
theorem edgeClass_map {Z Z' : SimplicialObject SSet.{v}} (e : Z = Z') {hZ : IsSegalSpace Z}
    {hZ' : IsSegalSpace Z'} {p q : HoPoint hZ} (f : p ⟶ q) :
    (arrow ((HoPoint.map (hZ' := hZ') (eqToHom e)).map f)).edgeClass =
      SSet.mapπ₀ ((eqToHom e).app (op ⦋1⦌)) (arrow f).edgeClass := by
  subst e
  rw [eqToHom_refl, NatTrans.id_app, SSet.mapπ₀_id_apply, HoPoint.map_id]
  rfl

/-- Equal insertion functors give the same comparison of values. -/
theorem eqToHom_slice_app {n : ℕ} {X : NUpleSimplicialSpace.{v} n}
    {F G : SimplexCategory ⥤ (Fin n → SimplexCategory)} (h : F = G)
    (e : G.op ⋙ X = F.op ⋙ X) (a : SimplexCategory) :
    (eqToHom e).app (op a) = X.map (eqToHom (congrArg (·.obj a) h)).op := by
  subst h
  simp

variable {k : Type u} [Field k] {T : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
  (P : TensPresentation k T)

/-- The point of an object is that of its reading in the first direction. -/
theorem hoPointsFunctor_obj_mk (b : (T.obj (1 : ℕ)).Obj) :
    (hoPointsFunctor P.monoidal 1).obj (hoCat.mk b) = ⟨lineObj b⟩ := by
  refine congrArg HoPoint.mk ?_
  refine (congrArg (fun g => g.app (op ⦋0⦌) ((T.obj (1 : ℕ)).objZero b))
    (eqToHom_slice_app sliceFunctor_zero_zeroIndex _ ⦋0⦌)).trans ?_
  have hθ : (eqToHom (congrArg (·.obj ⦋0⦌) sliceFunctor_zero_zeroIndex)) ≫
      toZero ((consFunctor 2).obj (⦋0⦌, zeroIndex 2)) = eqToHom objectShape_eq :=
    hom_zeroIndex_ext _ _
  exact congrArg (fun g => g.app (op ⦋0⦌) b) (((T.obj (1 : ℕ)).map_comp
    (toZero ((consFunctor 2).obj (⦋0⦌, zeroIndex 2))).op
    (eqToHom (congrArg (·.obj ⦋0⦌) sliceFunctor_zero_zeroIndex)).op).symm.trans
    (congrArg (fun g => (T.obj (1 : ℕ)).map g.op) hθ))

/-- An object whose point is isomorphic to a label is equivalent to the presented object. -/
theorem isEquivalentObj_of_iso_label {b : (T.obj (1 : ℕ)).Obj} {C : TensCat k}
    (i : (⟨lineObj b⟩ : gammaLevel (hoPointsDiagram P.monoidal.1) 1) ≅ TensBridge.label P C) :
    IsEquivalentObj _ b (P.obj C) :=
  have := isEquivalence_hoPointsFunctor P.monoidal 1
  isEquivalentObj_of_hoCat_iso P.complete
    ((hoPointsFunctor P.monoidal 1).preimageIso (eqToIso (hoPointsFunctor_obj_mk P b) ≪≫ i))

section Labels

variable [MonoidalCategory (gammaLevel (hoPointsDiagram P.monoidal.1) 1)]
  (L : TensBridge.LabelData k (gammaLevel (hoPointsDiagram P.monoidal.1) 1))
  (hobj : ∀ C, L.obj C = (hoPointsFunctor P.monoidal 1).obj (hoCat.mk (P.obj C)))

include hobj

/-- An object with a framed point is equivalent to a cp-rigid tensor category. -/
theorem exists_isEquivalentObj_of_isFramed {x : (T.obj (1 : ℕ)).Obj}
    {S : gammaLevel (hoPointsDiagram P.monoidal.1) 1} {a : 𝟙_ _ ⟶ S} (ha : L.IsFramed a)
    (i : (hoPointsFunctor P.monoidal 1).obj (hoCat.mk x) ≅ S) :
    ∃ C : TensCat k, IsCpRigid k C.carrier ∧ IsEquivalentObj _ x (P.obj C) := by
  obtain ⟨c⟩ := ha
  have := isEquivalence_hoPointsFunctor P.monoidal 1
  exact ⟨c.cat, c.isCpRigid, isEquivalentObj_of_hoCat_iso P.complete
    ((hoPointsFunctor P.monoidal 1).preimageIso
      (i ≪≫ c.iso.symm ≪≫ eqToIso (hobj c.cat)))⟩

/-- The edge of a good morphism is equivalent, among all arrows, to a bimodule category with
enough compact projectives between cp-rigid tensor categories. -/
theorem exists_isEquivalentObj_of_isGood
    (hhom : ∀ {C D : TensCat k} (M : BimodCatB C D), L.hom M = eqToHom (hobj C) ≫
      (hoPointsFunctor P.monoidal 1).map (hoCat.homMk (P.one M)) ≫ eqToHom (hobj D).symm)
    {S S' : gammaLevel (hoPointsDiagram P.monoidal.1) 1} {a : 𝟙_ _ ⟶ S} {b : 𝟙_ _ ⟶ S'}
    {f : S ⟶ S'} (hf : L.IsGood a b f) (e : ((arrowsFunctor 2).obj (T.obj (1 : ℕ))).Obj)
    (he : (arrow f).edgeClass = SSet.π₀.mk
      (((eqToHom (slice_zero_zeroIndex (T.obj (1 : ℕ))).symm).app (op ⦋1⦌)).app (op ⦋0⦌) e)) :
    ∃ (C D : TensCat k) (M : BimodCatB C D), IsCpRigid k C.carrier ∧ IsCpRigid k D.carrier ∧
      HasEnoughCompactProjectives k M.carrier ∧
        IsEquivalentObj _ e (objMap (homSpaceArrow (T.obj (1 : ℕ)) _ _) (P.one M)) := by
  obtain ⟨c, d, M, ⟨hC, hD, hM⟩, h⟩ := hf
  refine ⟨c.cat, d.cat, M, hC, hD, hM, (isEquivalentObj_iff_of_isCompleteNFoldSegal
    (BrTensModel.isCompleteNFoldSegal_arrows P.complete ⦋1⦌) _ _).2 ?_⟩
  let i := c.iso.symm ≪≫ eqToIso (hobj c.cat)
  let j := eqToIso (hobj d.cat).symm ≪≫ d.iso
  let g := (hoPointsFunctor P.monoidal 1).map (hoCat.homMk (P.one M))
  have hf' : f = i.hom ≫ g ≫ j.hom := by
    rw [← cancel_epi c.iso.hom, h, hhom]
    simp [i, j, g]
  have hc : IsCompleteSegalSpace ((T.obj (1 : ℕ)).slice 0 (zeroIndex 3)) :=
    (slice_zero_zeroIndex (T.obj (1 : ℕ))).symm ▸ isCompleteSegalSpace_zeroSlice P.complete
  replace he := (@FFT.edgeClass_conj _ _ _ _ _ _ hc i.hom (Iso.isIso_hom i)
    g j.hom (Iso.isIso_hom j)).symm.trans
    ((congrArg (fun φ => (arrow φ).edgeClass) hf').symm.trans he)
  have h' := (edgeClass_map (slice_zero_zeroIndex (T.obj (1 : ℕ))).symm
    ((toPoints P.complete).map (hoCat.homMk (P.one M)))).symm.trans he
  have key : ∀ {Z Z' : SimplicialObject SSet.{v}} (e : Z = Z'),
      Function.Injective (SSet.mapπ₀ ((eqToHom e).app (op ⦋1⦌))) := by
    rintro Z _ rfl x y hxy
    simpa [SSet.mapπ₀_id_apply] using hxy
  have h'' := key _ (h'.trans (SSet.mapπ₀_mk _ e).symm)
  rw [toPoints_map_homMk] at h''
  exact h''.symm.trans (SSet.mapπ₀_mk _ _)

end Labels

/-- A presentation has labels, the classes of its own, for which framed points and good morphisms
have rigid values. -/
theorem exists_labelData_values :
    letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
    ∃ L : TensBridge.LabelData k (gammaLevel (hoPointsDiagram P.monoidal.1) 1),
      ∃ hobj : ∀ C, L.obj C = TensBridge.label P C,
      (∀ {C D : TensCat k} (M : BimodCatB C D), L.hom M =
        eqToHom (hobj C) ≫ TensBridge.labelHom P M ≫ eqToHom (hobj D).symm) ∧
      (∀ (b : (T.obj (1 : ℕ)).Obj) (p : 𝟙_ (gammaLevel (hoPointsDiagram P.monoidal.1) 1) ⟶
          ⟨lineObj b⟩), L.IsFramed p →
        ∃ C : TensCat k, IsCpRigid k C.carrier ∧ IsEquivalentObj _ b (P.obj C)) ∧
      ∀ (b : ((arrowsFunctor 2).obj (T.obj (1 : ℕ))).Obj)
        (S S' : gammaLevel (hoPointsDiagram P.monoidal.1) 1)
        (p : 𝟙_ (gammaLevel (hoPointsDiagram P.monoidal.1) 1) ⟶ S)
        (q : 𝟙_ (gammaLevel (hoPointsDiagram P.monoidal.1) 1) ⟶ S') (f : S ⟶ S'),
        arrow f = HoArrow.ofEdge (lineArrow b) → L.IsGood p q f →
        ∃ (C D : TensCat k) (M : BimodCatB C D), IsCpRigid k C.carrier ∧
          IsCpRigid k D.carrier ∧ HasEnoughCompactProjectives k M.carrier ∧
          IsEquivalentObj _ b (objMap (homSpaceArrow (T.obj (1 : ℕ)) _ _) (P.one M)) := by
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  obtain ⟨θ, hθ⟩ := TensBridge.exists_prodIso P
  obtain ⟨ν⟩ := TensBridge.nonempty_unitIso P
  let L : TensBridge.LabelData k (gammaLevel (hoPointsDiagram P.monoidal.1) 1) :=
    { obj := TensBridge.label P, hom := fun M => TensBridge.labelHom P M, prodIso := fun T => θ T,
      unitIso := ν, obj_essSurj := TensBridge.nonempty_iso_label P,
      hom_surjective := fun f => TensBridge.labelHom_surjective P f,
      hom_eq_iff := fun _ _ => TensBridge.labelHom_eq_iff P,
      hom_regular := TensBridge.labelHom_regular P,
      hom_composite := fun c => (TensBridge.labelHom_composite P c).symm,
      prodIso_natural := fun e => hθ e }
  refine ⟨L, fun _ => rfl, fun M => by simp [L], fun b p hp => ?_, fun b S S' p q f hf hg => ?_⟩
  · exact exists_isEquivalentObj_of_isFramed P L (fun _ => rfl) hp
      (eqToIso (hoPointsFunctor_obj_mk P b))
  · refine exists_isEquivalentObj_of_isGood P L (fun _ => rfl) (fun M => by simp [L]) hg b
      ((congrArg HoArrow.edgeClass hf).trans ((HoArrow.edgeClass_ofEdge _).trans
        (congrArg SSet.π₀.mk ?_)))
    exact (congrArg (fun g => g.app (op ⦋0⦌) b)
      (eqToHom_slice_app sliceFunctor_zero_zeroIndex _ ⦋1⦌)).symm

end BraidedDualizability.RigidTensField

end
