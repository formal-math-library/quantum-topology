/-
Tests of the categories of ribbon tangles.
-/
import Canon.Models.TangleStacking.IsotopicCSOfIsotopic
import Canon.Models.TangleStacking.TangleMonoidalInstanceCS
import Canon.Topology.Knot.RibbonTangle
import Canon.Topology.Knot.RibbonTangle.Core.Sanity

/-!
# Tests of `RibbonTangleCategory`

The example is the category of tangle classes itself, over any colours.  Consequences of the
definition: the vertical tangle is the identity, every word is exhausted by concatenation, all
closed morphisms are trivial without colours, and a category that identifies the ring with the
empty tangle is no category of ribbon tangles.
-/

noncomputable section

namespace RibbonTangleCategorySanity

open CategoryTheory MonoidalCategory TangleStacking

universe w w₁ w₂

/-- A word, as an object of the category of tangle classes. -/
def toObj (Lab : Type w) : List (Lab × Bool) ≃ TangObjCS Lab :=
  Equiv.refl _

/-- The unit object is the empty word. -/
theorem tensorUnit_eq (Lab : Type w) : 𝟙_ (TangObjCS Lab) = toObj Lab [] :=
  rfl

/-- The tensor product of two words is their concatenation. -/
theorem tensor_eq (Lab : Type w) (s t : List (Lab × Bool)) :
    toObj Lab s ⊗ toObj Lab t = toObj Lab (s ++ t) :=
  rfl

/-- The class of a tangle, between the objects of its ends. -/
def ofTangle {Lab : Type w} (K : RibbonTangle Lab) : toObj Lab K.source ⟶ toObj Lab K.target :=
  TangHomCS.mk ⟨K, rfl, rfl⟩

/-- The class of a stacking, with the ends recorded again. -/
theorem mk_stack {Lab : Type w} {a b b' c a' c' : TangObjCS Lab} (hs : a' = a) (hm : b = b')
    (ht : c = c') (K : {T : RibbonTangle Lab // T.source = a ∧ T.target = b})
    (L : {T : RibbonTangle Lab // T.source = b' ∧ T.target = c})
    (P : {T : RibbonTangle Lab // T.source = a' ∧ T.target = c'})
    (h : K.1.IsStacking L.1 P.1) :
    (TangHomCS.mk P : a' ⟶ c') = eqToHom hs ≫ (TangHomCS.mk K : a ⟶ b) ≫ eqToHom hm ≫
      (TangHomCS.mk L : b' ⟶ c) ≫ eqToHom ht := by
  subst hs hm ht
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (TangHomCS.mk_comp K L P h).symm

/-- The class of a juxtaposition, with the ends recorded again. -/
theorem mk_juxt {Lab : Type w} {x y x' y' a c : TangObjCS Lab} (hs : a = x ⊗ x')
    (ht : y ⊗ y' = c) (K : {T : RibbonTangle Lab // T.source = x ∧ T.target = y})
    (L : {T : RibbonTangle Lab // T.source = x' ∧ T.target = y'})
    (P : {T : RibbonTangle Lab // T.source = a ∧ T.target = c})
    (h : K.1.IsJuxtaposition L.1 P.1) :
    (TangHomCS.mk P : a ⟶ c) =
      eqToHom hs ≫ ((TangHomCS.mk K : x ⟶ y) ⊗ₘ (TangHomCS.mk L : x' ⟶ y')) ≫ eqToHom ht := by
  subst hs ht
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (tensorHomCS_mk_of_isJuxtaposition K L P h).symm

/-- Words of coloured ends and isotopy classes of tangles form a category of ribbon tangles. -/
def tangleCategory (Lab : Type w) : RibbonTangleCategory Lab (TangObjCS Lab) where
  obj := toObj Lab
  unit := eqToIso (tensorUnit_eq Lab)
  μ s t := eqToIso (tensor_eq Lab s t)
  μ_left s := by
    simp only [eqToIso.hom, eqToHom_whiskerRight, eqToHom_trans, leftUnitor_hom_CS]
  μ_right s := by
    simp only [eqToIso.hom, whiskerLeft_eqToHom, eqToHom_trans, rightUnitor_hom_CS]
  μ_assoc r s t := by
    simp only [eqToIso.hom, eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans,
      associator_hom_CS]
  toHom := ofTangle
  toHom_eq_iff K L hs ht :=
    (Iff.of_eq (congrArg (ofTangle K = ·) (TangHomCS.eqToHom_comp_mk_comp_eqToHom
      (congrArg (toObj Lab) hs) (congrArg (toObj Lab) ht.symm) ⟨L, rfl, rfl⟩))).trans
      ((TangHomCS.mk_eq_mk_iff _ _).trans isotopicCS_iff_isotopic)
  exists_toHom {s t} φ := by
    obtain ⟨T, rfl⟩ := TangHomCS.exists_mk φ
    exact ⟨T.1, T.2.1, T.2.2, (TangHomCS.eqToHom_comp_mk_comp_eqToHom
      (congrArg (toObj Lab) T.2.1) (congrArg (toObj Lab) T.2.2.symm) T).symm⟩
  toHom_stacking K L P hs hm ht h :=
    mk_stack (congrArg (toObj Lab) hs) (congrArg (toObj Lab) hm) (congrArg (toObj Lab) ht)
      ⟨K, rfl, rfl⟩ ⟨L, rfl, rfl⟩ ⟨P, rfl, rfl⟩ h
  toHom_juxtaposition K L P hs ht h := by
    refine (mk_juxt ((congrArg (toObj Lab) hs).trans (tensor_eq Lab _ _).symm)
      ((tensor_eq Lab _ _).trans (congrArg (toObj Lab) ht))
      ⟨K, rfl, rfl⟩ ⟨L, rfl, rfl⟩ ⟨P, rfl, rfl⟩ h).trans ?_
    simp only [eqToIso.hom, eqToIso.inv, eqToHom_trans, eqToHom_trans_assoc]
    rfl

/-- Over any colours there is a category of ribbon tangles. -/
theorem exists_tangleCategory (Lab : Type w) : ∃ (C : Type w) (_ : Category.{w} C)
    (_ : MonoidalCategory C), Nonempty (RibbonTangleCategory Lab C) :=
  ⟨_, _, _, ⟨tangleCategory Lab⟩⟩

variable {Lab : Type w} {C : Type w₁} [Category.{w₂} C] [MonoidalCategory C]

/-- Every object is a word. -/
theorem exists_word (Tang : RibbonTangleCategory Lab C) (X : C) : ∃ s, Tang.obj s = X :=
  ⟨_, Tang.obj.apply_symm_apply X⟩

/-- Different words are different objects. -/
theorem obj_ne (Tang : RibbonTangleCategory Lab C) {s t : List (Lab × Bool)} (h : s ≠ t) :
    Tang.obj s ≠ Tang.obj t :=
  fun e => h (Tang.obj.injective e)

/-- A ring is not isotopic to nothing, so a category with at most one morphism between any two
objects is no category of ribbon tangles. -/
theorem not_ribbonTangleCategory_thin [hC : ∀ X Y : C, Subsingleton (X ⟶ Y)] (a : Lab) :
    IsEmpty (RibbonTangleCategory Lab C) := by
  refine ⟨fun Tang => ?_⟩
  have h := (Tang.toHom_eq_iff (RibbonTangleSanity.cylinder a)
    (EmptyRibbonTangleModel.emptyTangle Lab) rfl rfl).1 (Subsingleton.elim _ _)
  obtain ⟨-, -, -, -, ea, -⟩ := h
  exact (ea ⟨0, Nat.one_pos⟩).elim0

/-- The vertical tangle on a word is the identity of its object. -/
theorem toHom_vertical (Tang : RibbonTangleCategory Lab C) (v : List (Lab × Bool)) :
    Tang.toHom (verticalOn v) = 𝟙 (Tang.obj v) := by
  obtain ⟨K, hs, ht, hK⟩ := Tang.exists_toHom (𝟙 (Tang.obj v))
  set P := stackTangle (verticalOn v) K hs.symm with hP
  have hst := Tang.toHom_stacking (verticalOn v) K P rfl hs.symm rfl (isStacking_stackTangle _ _ _)
  have hiso : P.Isotopic K := (isStacking_vertical_leftCS (verticalOn v) K P hs.symm hs.symm rfl
    (verticalOn_vertical v) hs.symm rfl (isStacking_stackTangle _ _ _)).isotopic
  rw [(Tang.toHom_eq_iff P K hs.symm rfl).2 hiso, hK] at hst
  simp at hst
  have key : ∀ {a b c d : C} (p : a = b) (q : a = c) (r : d = b) (X : c ⟶ d),
      eqToHom p = eqToHom q ≫ X ≫ eqToHom r → X = eqToHom (q.symm.trans (p.trans r.symm)) := by
    intro a b c d p q r X e
    subst p q r
    simpa using e.symm
  exact key _ _ _ _ hst

/-- Without colours there is one morphism from the empty word to itself. -/
theorem subsingleton_closed [IsEmpty Lab] (Tang : RibbonTangleCategory Lab C) :
    Subsingleton (Tang.obj [] ⟶ Tang.obj []) := by
  refine ⟨fun φ ψ => ?_⟩
  obtain ⟨K, hs, ht, hK⟩ := Tang.exists_toHom φ
  obtain ⟨L, hs', ht', hL⟩ := Tang.exists_toHom ψ
  have hb : ∀ T : RibbonTangle Lab, T.bands = 0 ∧ T.annuli = 0 := fun T =>
    ⟨Nat.eq_zero_of_not_pos fun h => isEmptyElim (T.label (.inl ⟨0, h⟩)),
      Nat.eq_zero_of_not_pos fun h => isEmptyElim (T.label (.inr ⟨0, h⟩))⟩
  have hiso : K.Isotopic L := by
    have : IsEmpty (Fin K.bands) := by rw [(hb K).1]; infer_instance
    have : IsEmpty (Fin L.bands) := by rw [(hb L).1]; infer_instance
    have : IsEmpty (Fin K.annuli) := by rw [(hb K).2]; infer_instance
    have : IsEmpty (Fin L.annuli) := by rw [(hb L).2]; infer_instance
    exact ⟨hs.trans hs'.symm, ht.trans ht'.symm, fun q => q.2, Equiv.equivOfIsEmpty _ _,
      Equiv.equivOfIsEmpty _ _, isEmptyElim, isEmptyElim, contDiff_snd,
      fun _ => ⟨id, contDiff_id, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl,
      ⟨1, one_pos, fun _ _ _ => rfl⟩, fun c => isEmptyElim (K.label c),
      fun b => isEmptyElim b, fun j => isEmptyElim j, fun j => isEmptyElim j⟩
  have h := (Tang.toHom_eq_iff K L (hs.trans hs'.symm) (ht.trans ht'.symm)).2 hiso
  rw [hK, hL] at h
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at h
  exact (cancel_mono _).1 ((cancel_epi _).1 h)

end RibbonTangleCategorySanity

end
