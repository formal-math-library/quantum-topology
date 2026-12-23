/-
Cp-rigid tensor categories as framed pointed objects.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.FramedObjects
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.PartPoints

/-!
# Cp-rigid tensor categories as framed pointed objects

In a presented Tens the point of a cp-rigid tensor category is the pointing of a framed pointed
object, so the part on framed pointings has an object at every one of them.

* `BraidedDualizability.FramedPointing.exists_framed_of_isCpRigid`: the framed pointing.
* `BraidedDualizability.FramedPointing.exists_tensPartMap_framed`: the part of a presented Tens
  on good cells of framed pointed objects, over it, with all cp-rigid tensor categories.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.HoPoint PrTensor
  CobordismLow.DualLink BraidedDualizability.FramedPart
open HigherCat.NUpleSimplicialSpace (objMap)

namespace BraidedDualizability.FramedPointing

open TensBridge SegalDiagram

variable {k : Type u} [Field k] {T : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}

/-- The only Segal morphism of `⟨1⟩` is the identity. -/
theorem segalMorphism_one_eq_id (β : Fin 1) :
    SegalGamma.segalMorphism 1 β = @CategoryStruct.id SegalGamma _ (1 : ℕ) := by
  obtain rfl : β = 0 := Subsingleton.elim _ _
  refine SegalGamma.hom_ext fun j => ?_
  have key : ∀ v : Fin 2, (SegalGamma.segalMorphism 1 0).hom.toFun v = v := by decide
  exact key j

/-- The point of a cp-rigid tensor category gives a framed pointing of its label. -/
theorem exists_framed_of_isCpRigid {hT : IsSymmetricMonoidal T}
    (E : gammaLevel (hoPointsDiagram hT) 0)
    (L : @LabelData k _ (gammaLevel (hoPointsDiagram hT) 1) _
      (segalDiagram_hoPointsDiagram hT).monoidalCategory)
    {X : TensCat k} (hX : IsCpRigid k X.carrier) :
    letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory
    ∃ p : LabelData.zeroImage E 1 ⟶ L.obj X,
      LabelData.IsFramedAt (segalDiagram_hoPointsDiagram hT) L p := by
  let hP := segalDiagram_hoPointsDiagram hT
  let := hP.monoidalCategory
  let g := SegalGamma.segalMorphism 1 0
  have hG : gammaPr (hoPointsDiagram hT) g = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor
      ((congrArg (hoPointsDiagram hT).map (segalMorphism_one_eq_id 0)).trans
        ((hoPointsDiagram hT).map_id _))
  have key : ∀ (G : gammaLevel (hoPointsDiagram hT) 1 ⥤ gammaLevel (hoPointsDiagram hT) 1)
      (_ : G = 𝟭 _) (Z Y : gammaLevel (hoPointsDiagram hT) 1) (f : G.obj Z ⟶ Y),
      ∃ (p : Z ⟶ Y) (h : G.obj Y = Y), G.map p ≫ eqToHom h = f := by
    rintro _ rfl Z Y f
    exact ⟨f, rfl, Category.comp_id _⟩
  obtain ⟨p, h, hp⟩ := key _ hG (LabelData.zeroImage E 1) (L.obj X)
    ((LabelData.unitAt hP E g).inv ≫ L.point X)
  refine ⟨p, LabelData.isFramedAt_of_projections hP fun β => ?_⟩
  obtain rfl : β = 0 := Subsingleton.elim _ _
  have hpt : LabelData.pointAt hP p g ≫ eqToHom h = L.point X := by
    rw [LabelData.pointAt, Category.assoc, hp, Iso.hom_inv_id_assoc]
  exact ⟨⟨X, hX, (eqToIso h).symm, by rw [← hpt]; simp [g]⟩⟩

/-- **The part of a presented Tens on good cells of framed pointed objects.** -/
theorem exists_tensPartMap_framed (P : TensPresentation k T)
    (e : (((firstDirection T).obj (0 : ℕ)) _⦋0⦌) _⦋0⦌) :
    ∃ (L : @LabelData k _ (gammaLevel (hoPointsDiagram P.monoidal.1) 1) _
        (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory)
      (C : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3) (j : C ⟶ pointedSpace T e)
      (_ : ∀ m, SSet.KanComplex ((line C m) _⦋0⦌))
      (h : ∀ (m : ℕ) (a : ((line C m) _⦋0⦌) _⦋0⦌),
        IsFramedObject e P.monoidal.1 L (pointedBelow e j a))
      (D : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3) (ι : D ⟶ C),
      IsSymmetricMonoidal C ∧ (∀ m K, IsComponentInclusion ((j.app m).app K)) ∧
      (∀ m K (z : (((pointedSpace T e).obj m).obj K) _⦋0⦌),
        (∀ v : zeroIndex 3 ⟶ K.unop, (((pointedSpace T e).obj m).map v.op).app (op ⦋0⦌) z ∈
          Set.range (((j.app m).app (op (zeroIndex 3))).app (op ⦋0⦌))) →
        z ∈ Set.range (((j.app m).app K).app (op ⦋0⦌))) ∧
      (letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
        ∃ hobj : ∀ X, L.obj X = TensBridge.label P X,
        ∀ {X Y : TensCat k} (M : BimodCatB X Y), L.hom M =
          eqToHom (hobj X) ≫ TensBridge.labelHom P M ≫ eqToHom (hobj Y).symm) ∧
      (∀ (m : ℕ) (z : (pointedObjects T e m) _⦋0⦌),
        z ∈ Set.range (((j.app m).app (op (firstIndex 0))).app (op ⦋0⦌)) ↔
          IsFramedObject e P.monoidal.1 L z) ∧
      (∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
        ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
          z ∈ (pointingsOver e P.monoidal.1 L j h).goodPart m K) ∧
      IsSymmetricMonoidal D ∧
      FFT.IsTensPartMap P (ι ≫ j ≫ repointedι T (targetMap T e)) ∧
      ∀ X : TensCat k, IsCpRigid k X.carrier →
        ∃ x : (D.obj (1 : ℕ)).Obj, IsEquivalentObj (T.obj (1 : ℕ))
          (objMap ((ι ≫ j ≫ repointedι T (targetMap T e)).app (1 : ℕ)) x) (P.obj X) := by
  obtain ⟨L, hobj, hhom, framedValues, goodValues⟩ := RigidTensField.exists_labelData_values P
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  obtain ⟨C, j, hC, hj, hvert, hmem⟩ := exists_framedPart e P.monoidal.1 L
  have kC : ∀ m, SSet.KanComplex ((line C m) _⦋0⦌) := fun m => (hC.1 m).1.kanComplex_obj 0 _
  have h : ∀ (m : ℕ) (a : ((line C m) _⦋0⦌) _⦋0⦌),
      IsFramedObject e P.monoidal.1 L (pointedBelow e j a) := fun m a => (hmem m _).1 ⟨a, rfl⟩
  let ϖ := pointingsOver e P.monoidal.1 L j h
  obtain ⟨D, ι, hι, -, hD⟩ := ϖ.exists_part hC
  have hc₀ : IsCompleteSegalSpace ((T.obj (1 : ℕ)).slice 0 (zeroIndex 3)) :=
    (slice_zero_zeroIndex (T.obj (1 : ℕ))).symm ▸ isCompleteSegalSpace_zeroSlice P.complete
  have hc : IsCompleteSegalSpace ((firstDirection T).obj (1 : ℕ)) := hc₀
  have lifts : ∀ X : TensCat k, IsCpRigid k X.carrier →
      ∃ a : ((line C (1 : ℕ)) _⦋0⦌) _⦋0⦌,
        Nonempty (below P.monoidal.1 (j ≫ repointedι T (targetMap T e)) a ≅ L.obj X) := by
    intro X hX
    obtain ⟨p, hp⟩ := exists_framed_of_isCpRigid (baseLevel e P.monoidal.1) L hX
    obtain ⟨z, i, hz⟩ := exists_pointedObject e P.monoidal.1 hc p
    have hframed : IsFramedObject e P.monoidal.1 L z := by
      refine LabelData.IsFramedAt.congr _ hp i.symm ?_
      rw [← hz, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]
    obtain ⟨a, ha⟩ := (hmem 1 z).2 hframed
    exact ⟨a, ⟨eqToIso (congrArg (pointedObj e P.monoidal.1) ha) ≪≫ i⟩⟩
  obtain ⟨hF, hx⟩ := ϖ.exists_isTensPartMap P L hobj framedValues goodValues lifts ι
    fun m K => (hι m K).2
  exact ⟨L, C, j, kC, h, D, ι, hC, hj, hvert, ⟨hobj, hhom⟩, hmem, hι, hD, hF, hx⟩

end BraidedDualizability.FramedPointing

end
