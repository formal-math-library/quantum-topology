import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.PlaneHomEq
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.InducedPlaneHom

/-!
# Morphisms of squares of centered bimodule categories come from centered functors

A morphism between the planes of two centered bimodule categories that is the identity on the four
sides is, up to an icon that is the identity there, that of a centered bimodule functor. The icons
that are identities on the four sides are exactly those of the transformations.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneHom.FixesSquare`: identity on the four sides.

## Main results

* `BraidedDualizability.BrTensModel.exists_centeredPlaneHomFunctor_iso`: morphisms of planes.
* `BraidedDualizability.BrTensModel.centeredPlaneHomFunctor_map_bijective`: their icons.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k]

namespace PlaneHom

/-- Identities of equal morphisms between equal planes are equal. -/
theorem heq_id_of_heq {P Q : Type} [Preorder P] [Preorder Q] {X X' Y Y' : Plane k P Q}
    (hX : X = X') (hY : Y = Y') {F : PlaneHom X Y} {F' : PlaneHom X' Y'} (h : HEq F F') :
    HEq (𝟙 F) (𝟙 F') := by
  subst hX hY
  cases h
  rfl

/-- An icon between morphisms of squares is the identity on the four sides. -/
structure FixesSquare {X Y : Plane k (Fin 2) (Fin 2)} {F G : PlaneHom X Y} (η : F ⟶ G) :
    Prop where
  /-- On the two sides of the first direction. -/
  fixesP : ∀ i : Fin 2, HEq
    ((restrictFunctor (SimplexCategory.δ (n := 0) i).toOrderHom OrderHom.id).map η)
    (𝟙 (F.restrict (SimplexCategory.δ (n := 0) i).toOrderHom OrderHom.id))
  /-- On the two sides of the second direction. -/
  fixesQ : ∀ i : Fin 2, HEq
    ((restrictFunctor OrderHom.id (SimplexCategory.δ (n := 0) i).toOrderHom).map η)
    (𝟙 (F.restrict OrderHom.id (SimplexCategory.δ (n := 0) i).toOrderHom))

end PlaneHom

namespace CentredCollage.Hom

variable {Q : Type} [Preorder Q] {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {M N : CentredCollage k Q A.Obj A'.Obj}

/-- The icon of planes of an icon of equal morphisms is an identity exactly when that is one. -/
theorem heq_id_map_iff {F G : Hom M N} (e : F = G) (w : F ⟶ G) :
    HEq (toPlaneHomFunctor.map w) (𝟙 F.toPlaneHom) ↔ HEq w.icon (𝟙 F.hom) := by
  subst e
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain rfl : w = 𝟙 F := (toPlaneHomFunctor_map_bijective F F).1
      (Subtype.ext ((eq_of_heq h).trans (toPlaneHomFunctor.map_id F).symm))
    rfl
  · obtain rfl : w = 𝟙 F := hom_ext (eq_of_heq h)
    exact heq_of_eq (toPlaneHomFunctor.map_id F)

/-- Over points where two morphisms agree, the icon of planes of an icon restricts to an identity
exactly when that does. -/
theorem heq_id_map_restrict_iff {Q' : Type} [Preorder Q'] (f : Q' →o Q) {F G : Hom M N}
    (e : F.restrict f = G.restrict f) (v : F ⟶ G) :
    HEq ((PlaneHom.restrictFunctor OrderHom.id f).map (toPlaneHomFunctor.map v))
        (𝟙 (F.toPlaneHom.restrict OrderHom.id f)) ↔
      HEq ((CollageHom.restrictFunctor f).map v.icon) (𝟙 (F.hom.restrict f)) := by
  have hv := toPlaneHomFunctor_map_restrict f v
  have hi := PlaneHom.heq_id_of_heq (M.toPlane_restrict f) (N.toPlane_restrict f)
    (F.toPlaneHom_restrict f)
  exact Iff.trans ⟨fun h ↦ (hv.trans h).trans hi.symm, fun h ↦ hv.symm.trans (h.trans hi)⟩
    (heq_id_map_iff e ((restrictFunctor f).map v))

/-- An icon of centred collages on an edge with the same ends gives an icon that is the identity
on the four sides exactly when it fixes the ends. -/
theorem fixesSquare_map_iff {M N : CentredCollage k (Fin 2) A.Obj A'.Obj} {F G : Hom M N}
    (e₀ : F.restrict sourcePoint = G.restrict sourcePoint)
    (e₁ : F.restrict targetPoint = G.restrict targetPoint) (v : F ⟶ G) :
    PlaneHom.FixesSquare (toPlaneHomFunctor.map v) ↔ CollageHom.FixesEnds v.icon := by
  refine ⟨fun h f ↦ ?_, fun h ↦ ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩
  · rw [SimplexCategory.eq_const_of_zero f]
    generalize f.toOrderHom 0 = i
    fin_cases i
    · have h' := h.fixesQ (1 : Fin 2)
      rw [SimplexCategory.δ_one_eq_const] at h'
      exact (heq_id_map_restrict_iff sourcePoint e₀ v).1 h'
    · have h' := h.fixesQ (0 : Fin 2)
      rw [SimplexCategory.δ_zero_eq_const] at h'
      exact (heq_id_map_restrict_iff targetPoint e₁ v).1 h'
  · rw [SimplexCategory.δ_zero_eq_const]
    exact (fixesSides_map v).target
  · rw [SimplexCategory.δ_one_eq_const]
    exact (fixesSides_map v).source
  · rw [SimplexCategory.δ_zero_eq_const]
    exact (heq_id_map_restrict_iff targetPoint e₁ v).2 (h _)
  · rw [SimplexCategory.δ_one_eq_const]
    exact (heq_id_map_restrict_iff sourcePoint e₀ v).2 (h _)

/-- An icon that is the identity on the four sides is the identity on the two sides. -/
theorem fixesSides_of_fixesSquare {M N : CentredCollage k (Fin 2) A.Obj A'.Obj} {F G : Hom M N}
    {η : F.toPlaneHom ⟶ G.toPlaneHom} (h : PlaneHom.FixesSquare η) : FixesSides η := by
  have h₀ := h.fixesP (1 : Fin 2)
  have h₁ := h.fixesP (0 : Fin 2)
  rw [SimplexCategory.δ_one_eq_const] at h₀
  rw [SimplexCategory.δ_zero_eq_const] at h₁
  exact ⟨h₀, h₁⟩

end CentredCollage.Hom

attribute [local instance] bimoduleCategory

variable {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
  {M N : PrTensor.CenteredBimod C D}

/-- The icon of planes of a transformation is the identity on the four sides. -/
theorem fixesSquare_centeredPlaneHomFunctor {f g : M ⟶ N} (η : f ⟶ g) :
    PlaneHom.FixesSquare ((centeredPlaneHomFunctor M N).map η) :=
  (CentredCollage.Hom.fixesSquare_map_iff
    ((centeredHomFunctor_source M N f).trans (centeredHomFunctor_source M N g).symm)
    ((centeredHomFunctor_target M N f).trans (centeredHomFunctor_target M N g).symm) _).2
      (centeredHomFunctor_fixesEnds M N η)

/-- Transformations of centered functors are exactly the icons between their morphisms of planes
that are the identity on the four sides. -/
theorem centeredPlaneHomFunctor_map_bijective (f g : M ⟶ N) :
    Function.Bijective fun η : f ⟶ g ↦
      (⟨(centeredPlaneHomFunctor M N).map η, fixesSquare_centeredPlaneHomFunctor η⟩ :
        { v : (centeredPlaneHomFunctor M N).obj f ⟶ (centeredPlaneHomFunctor M N).obj g //
          PlaneHom.FixesSquare v }) := by
  have hT := CentredCollage.Hom.toPlaneHomFunctor_map_bijective
    (A := TensorCat.code (tens A.toTensCat)) (A' := TensorCat.code (tens B.toTensCat))
    ((centeredHomFunctor M N).obj f) ((centeredHomFunctor M N).obj g)
  refine ⟨fun η θ h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · exact (centeredHomFunctor_map_bijective M N f g).1
      (Subtype.ext (hT.1 (Subtype.ext (congrArg Subtype.val h :))))
  · obtain ⟨w, hw⟩ := hT.2 ⟨v, CentredCollage.Hom.fixesSides_of_fixesSquare hv⟩
    obtain rfl := congrArg Subtype.val hw
    obtain ⟨η, hη⟩ := (centeredHomFunctor_map_bijective M N f g).2
      ⟨w, (CentredCollage.Hom.fixesSquare_map_iff
        ((centeredHomFunctor_source M N f).trans (centeredHomFunctor_source M N g).symm)
        ((centeredHomFunctor_target M N f).trans (centeredHomFunctor_target M N g).symm) w).1 hv⟩
    exact ⟨η, Subtype.ext (congrArg CentredCollage.Hom.toPlaneHomFunctor.map
      (congrArg Subtype.val hη :))⟩

/-- A morphism between the planes of two centered bimodule categories that is the identity on the
four sides is, up to an icon that is the identity there, that of a centered functor. -/
theorem exists_centeredPlaneHomFunctor_iso
    (K : PlaneHom ((centeredCollage M).toPlane (A := TensorCat.code (tens A.toTensCat))
        (A' := TensorCat.code (tens B.toTensCat)))
      ((centeredCollage N).toPlane (A := TensorCat.code (tens A.toTensCat))
        (A' := TensorCat.code (tens B.toTensCat))))
    (hA : HEq (K.restrict sourcePoint OrderHom.id)
      (PlaneHom.id (braidedPlane (TensorCat.code (tens A.toTensCat)) (Fin 2))))
    (hB : HEq (K.restrict targetPoint OrderHom.id)
      (PlaneHom.id (braidedPlane (TensorCat.code (tens B.toTensCat)) (Fin 2))))
    (hC : HEq (K.restrict OrderHom.id sourcePoint)
      (PlaneHom.id ((centralCollage C).toPlane (A := TensorCat.code (tens A.toTensCat))
        (A' := TensorCat.code (tens B.toTensCat)))))
    (hD : HEq (K.restrict OrderHom.id targetPoint)
      (PlaneHom.id ((centralCollage D).toPlane (A := TensorCat.code (tens A.toTensCat))
        (A' := TensorCat.code (tens B.toTensCat))))) :
    ∃ (f : M ⟶ N) (u : K ≅ (centeredPlaneHomFunctor M N).obj f),
      PlaneHom.FixesSquare u.hom := by
  obtain ⟨c, -, rfl⟩ := CentredCollage.exists_toPlaneHom_eq K hA hB
  have h₀ : c.restrict sourcePoint = CentredCollage.Hom.id (centralCollage C) :=
    CentredCollage.Hom.toPlaneHom_injective (eq_of_heq
      (((c.toPlaneHom_restrict sourcePoint).trans hC).trans
        (heq_of_eq (CentredCollage.Hom.toPlaneHom_id _).symm)))
  have h₁ : c.restrict targetPoint = CentredCollage.Hom.id (centralCollage D) :=
    CentredCollage.Hom.toPlaneHom_injective (eq_of_heq
      (((c.toPlaneHom_restrict targetPoint).trans hD).trans
        (heq_of_eq (CentredCollage.Hom.toPlaneHom_id _).symm)))
  obtain ⟨f, v, hv⟩ := exists_centeredHomFunctor_iso c h₀ h₁
  exact ⟨f, CentredCollage.Hom.toPlaneHomFunctor.mapIso v,
    (CentredCollage.Hom.fixesSquare_map_iff (h₀.trans (centeredHomFunctor_source M N f).symm)
      (h₁.trans (centeredHomFunctor_target M N f).symm) v.hom).2 hv⟩

end BraidedDualizability.BrTensModel

end
