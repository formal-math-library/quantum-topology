/-
Cells of spaces of arrows moved along invertible arrows.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.WhiskerComponent
import Canon.PrTensor.Presentation.Proofs.BrFus.Reading.CompositionFunctor

/-!
# Cells of spaces of arrows moved along invertible arrows

In a complete fold Segal space an arrow whose class is invertible lies, among all arrows, in the
component of an identity. So a cell between two objects gives, by composing with invertible
arrows on both sides, one between two isomorphic objects that lies in the same component among
all arrows, and whose faces that are arrows have the conjugate classes.

* `BraidedDualizability.FFT.exists_π₀_degen_eq_σ`: invertible arrows at every level.
* `BraidedDualizability.FFT.exists_conj`: cells moved along isomorphisms of their ends.
-/

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace BraidedDualizability.FFT

open HigherCat HigherCat.NUpleSimplicialSpace Reading
open TensorCat.TCPresentation (homSpaceArrow)

/-- The map to a level from the level of objects. -/
noncomputable abbrev degen {n : ℕ} (X : NUpleSimplicialSpace.{v} n)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : X.obj (op (zeroIndex n)) ⟶ X.obj K :=
  X.map (toZero K.unop).op

section Conj

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 1)} (hX : IsCompleteNFoldSegal X)

/-- A degenerate point has the point for its faces that are points. -/
theorem map_degen_apply {m : ℕ} {Y : NUpleSimplicialSpace.{v} m}
    {K : (Fin m → SimplexCategory)ᵒᵖ} (φ : K ⟶ op (zeroIndex m)) (a : Y.Obj) :
    (Y.map φ).app (op ⦋0⦌) ((degen Y K).app (op ⦋0⦌) a) = a := by
  rw [← NatTrans.comp_app_apply, ← Y.map_comp,
    show (toZero K.unop).op ≫ φ = 𝟙 _ from Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _),
    Y.map_id]
  rfl

include hX

/-- An arrow with invertible class stays, in every dimension, in the component of a degenerate
one. -/
theorem exists_π₀_degen_eq_σ {x y : X.Obj} (a : (X.homSpace x y).Obj) [IsIso (hoCat.homMk a)]
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ∃ w, SSet.π₀.mk (((homSpaceArrow X x y).app K).app (op ⦋0⦌)
        ((degen (X.homSpace x y) K).app (op ⦋0⦌) a)) =
      SSet.π₀.mk (((X.curry.σ 0).app K).app (op ⦋0⦌) w) := by
  obtain ⟨w, hw⟩ := exists_π₀_arrowVertex_eq_σ hX a
  refine ⟨(degen (X.curry _⦋0⦌) K).app (op ⦋0⦌) w, ?_⟩
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((homSpaceArrow X x y).naturality (toZero K.unop).op) (op ⦋0⦌)) a
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((X.curry.σ 0).naturality (toZero K.unop).op) (op ⦋0⦌)) w
  refine (congrArg SSet.π₀.mk h₁).trans (Eq.trans ?_ (congrArg SSet.π₀.mk h₂).symm)
  exact ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) hw).trans (SSet.mapπ₀_mk _ _)))

variable {x y x' y' : X.Obj} {K : (Fin n → SimplexCategory)ᵒᵖ}

/-- A witness with given sides at every level. -/
theorem exists_compSpace_sides {z : X.Obj} (a : ((X.homSpace x y).obj K) _⦋0⦌)
    (b : ((X.homSpace y z).obj K) _⦋0⦌) :
    ∃ t : ((X.compSpace x y z).obj K) _⦋0⦌,
      SSet.π₀.mk (((X.compFirst x y z).app K).app (op ⦋0⦌) t) = SSet.π₀.mk a ∧
      SSet.π₀.mk (((X.compSecond x y z).app K).app (op ⦋0⦌) t) = SSet.π₀.mk b := by
  let S := X.curry ⋙ (evaluation _ _).obj K
  have h : IsSegalSpace S := hX.1.1.isSegalSpace_curry_comp_evaluation K.unop
  let o : X.Obj → (S _⦋0⦌) _⦋0⦌ := fun w =>
    (X.map (toZero ((consFunctor n).obj (⦋0⦌, K.unop))).op).app (op ⦋0⦌) w
  have := h.1 0
  have := h.1 1
  have := h.1 2
  have key : IsWeakEquivalence (lift (compSpace.first S (o x) (o y) (o z))
      (compSpace.second S (o x) (o y) (o z))) :=
    isWeakEquivalence_lift_hoPullback_map_δ S h.isHomotopyPullback_δ.isWeakEquivalence_lift _ _ _ _
  obtain ⟨c, hc⟩ := key.bijective_mapπ₀.2
    (SSet.π₀.mk (X := (X.homSpace x y).obj K ⊗ (X.homSpace y z).obj K) (a, b))
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  exact ⟨t, congrArg (SSet.mapπ₀ (fst _ _)) hc, congrArg (SSet.mapπ₀ (snd _ _)) hc⟩

/-- The class of a face that is an arrow depends on the component only. -/
theorem homMk_map_congr {a b : ((X.homSpace x y).obj K) _⦋0⦌}
    (h : SSet.π₀.mk a = SSet.π₀.mk b) (φ : K ⟶ op (zeroIndex n)) :
    hoCat.homMk (((X.homSpace x y).map φ).app (op ⦋0⦌) a) =
      hoCat.homMk (((X.homSpace x y).map φ).app (op ⦋0⦌) b) :=
  hoCat.homMk_eq_of_isEquivalentObj ((isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace hX x y) _ _).2
      ((SSet.mapπ₀_mk _ a).symm.trans ((congrArg (SSet.mapπ₀ _) h).trans (SSet.mapπ₀_mk _ b))))

/-- A cell moved along an isomorphism of its source. -/
theorem exists_conj_left (α : hoCat.mk x' ≅ hoCat.mk x)
    (z : ((X.homSpace x y).obj K) _⦋0⦌) :
    ∃ z' : ((X.homSpace x' y).obj K) _⦋0⦌,
      SSet.π₀.mk (((homSpaceArrow X x' y).app K).app (op ⦋0⦌) z') =
        SSet.π₀.mk (((homSpaceArrow X x y).app K).app (op ⦋0⦌) z) ∧
      ∀ φ : K ⟶ op (zeroIndex n),
        hoCat.homMk (((X.homSpace x' y).map φ).app (op ⦋0⦌) z') =
          α.hom ≫ hoCat.homMk (((X.homSpace x y).map φ).app (op ⦋0⦌) z) := by
  obtain ⟨a, ha⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice α.hom
  have : IsIso (hoCat.homMk a) := by rw [ha]; infer_instance
  obtain ⟨t, h₁, h₂⟩ := exists_compSpace_sides hX ((degen (X.homSpace x' x) K).app (op ⦋0⦌) a) z
  obtain ⟨w, hw⟩ := exists_π₀_degen_eq_σ hX a K
  refine ⟨((X.compComposite x' x y).app K).app (op ⦋0⦌) t, ?_, fun φ => ?_⟩
  · refine (π₀_compComposite_eq_compSecond hX.1.1 t (w := w) ?_).trans ?_
    · exact ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) h₁).trans
        (SSet.mapπ₀_mk _ _))).trans hw
    · exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) h₂).trans
        (SSet.mapπ₀_mk _ _))
  · have e₁ := homMk_map_congr hX h₁ φ
    rw [map_degen_apply, ha] at e₁
    have e₂ := homMk_map_congr hX h₂ φ
    have n₁ := ConcreteCategory.congr_hom
      (NatTrans.congr_app ((X.compFirst x' x y).naturality φ) (op ⦋0⦌)) t
    have n₂ := ConcreteCategory.congr_hom
      (NatTrans.congr_app ((X.compSecond x' x y).naturality φ) (op ⦋0⦌)) t
    have n₃ := ConcreteCategory.congr_hom
      (NatTrans.congr_app ((X.compComposite x' x y).naturality φ) (op ⦋0⦌)) t
    refine ((congrArg hoCat.homMk n₃.symm).trans (hoCat.homMk_comp
      (((X.compSpace x' x y).map φ).app (op ⦋0⦌) t)).symm).trans ?_
    exact congrArg₂ (· ≫ ·) ((congrArg hoCat.homMk n₁).trans e₁)
      ((congrArg hoCat.homMk n₂).trans e₂)

/-- A cell moved along an isomorphism of its target. -/
theorem exists_conj_right (z : ((X.homSpace x y).obj K) _⦋0⦌)
    (β : hoCat.mk y ≅ hoCat.mk y') :
    ∃ z' : ((X.homSpace x y').obj K) _⦋0⦌,
      SSet.π₀.mk (((homSpaceArrow X x y').app K).app (op ⦋0⦌) z') =
        SSet.π₀.mk (((homSpaceArrow X x y).app K).app (op ⦋0⦌) z) ∧
      ∀ φ : K ⟶ op (zeroIndex n),
        hoCat.homMk (((X.homSpace x y').map φ).app (op ⦋0⦌) z') =
          hoCat.homMk (((X.homSpace x y).map φ).app (op ⦋0⦌) z) ≫ β.hom := by
  obtain ⟨b, hb⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice β.hom
  have : IsIso (hoCat.homMk b) := by rw [hb]; infer_instance
  obtain ⟨t, h₁, h₂⟩ := exists_compSpace_sides hX z ((degen (X.homSpace y y') K).app (op ⦋0⦌) b)
  obtain ⟨w, hw⟩ := exists_π₀_degen_eq_σ hX b K
  refine ⟨((X.compComposite x y y').app K).app (op ⦋0⦌) t, ?_, fun φ => ?_⟩
  · refine (π₀_compComposite_eq_compFirst hX.1.1 t (w := w) ?_).trans ?_
    · exact ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) h₂).trans
        (SSet.mapπ₀_mk _ _))).trans hw
    · exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) h₁).trans
        (SSet.mapπ₀_mk _ _))
  · have e₁ := homMk_map_congr hX h₁ φ
    have e₂ := homMk_map_congr hX h₂ φ
    rw [map_degen_apply, hb] at e₂
    have n₁ := ConcreteCategory.congr_hom
      (NatTrans.congr_app ((X.compFirst x y y').naturality φ) (op ⦋0⦌)) t
    have n₂ := ConcreteCategory.congr_hom
      (NatTrans.congr_app ((X.compSecond x y y').naturality φ) (op ⦋0⦌)) t
    have n₃ := ConcreteCategory.congr_hom
      (NatTrans.congr_app ((X.compComposite x y y').naturality φ) (op ⦋0⦌)) t
    refine ((congrArg hoCat.homMk n₃.symm).trans (hoCat.homMk_comp
      (((X.compSpace x y y').map φ).app (op ⦋0⦌) t)).symm).trans ?_
    exact congrArg₂ (· ≫ ·) ((congrArg hoCat.homMk n₁).trans e₁)
      ((congrArg hoCat.homMk n₂).trans e₂)

/-- **A cell moved along isomorphisms of its ends** keeps its component among all arrows, and its
faces that are arrows have the conjugate classes. -/
theorem exists_conj (α : hoCat.mk x' ≅ hoCat.mk x) (z : ((X.homSpace x y).obj K) _⦋0⦌)
    (β : hoCat.mk y ≅ hoCat.mk y') :
    ∃ z' : ((X.homSpace x' y').obj K) _⦋0⦌,
      SSet.π₀.mk (((homSpaceArrow X x' y').app K).app (op ⦋0⦌) z') =
        SSet.π₀.mk (((homSpaceArrow X x y).app K).app (op ⦋0⦌) z) ∧
      ∀ φ : K ⟶ op (zeroIndex n),
        hoCat.homMk (((X.homSpace x' y').map φ).app (op ⦋0⦌) z') =
          α.hom ≫ hoCat.homMk (((X.homSpace x y).map φ).app (op ⦋0⦌) z) ≫ β.hom := by
  obtain ⟨z₁, h₁, c₁⟩ := exists_conj_right hX z β
  obtain ⟨z₂, h₂, c₂⟩ := exists_conj_left hX α z₁
  exact ⟨z₂, h₂.trans h₁, fun φ => (c₂ φ).trans (by rw [c₁ φ])⟩

end Conj

end BraidedDualizability.FFT
