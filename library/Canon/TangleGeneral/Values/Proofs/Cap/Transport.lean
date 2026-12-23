import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.CobordismGeneral.Values.Proofs.Cap.Transport
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Collapse
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.StrictSegal

/-!
# Transport of universal caps along homotopy cartesian squares of restrictions

A weak equivalence from chosen components to their image passes along a homotopy cartesian square
of restrictions, and so does membership in the image.  The comparisons that bring the caps of a
symmetric monoidal target to the caps of a plane are squares of this kind: equivalences, inclusions
of summands and completions in the first direction.

## Main results

* `TangleGeneral.Values.mem_image_preimage_of_cartesian`: membership in the image.
* `TangleGeneral.Values.isWeakEquivalence_componentsImage_of_cartesian`: the transport.
* `TangleGeneral.Values.isWeakEquivalence_componentsImage_of_weakEquivalence`: the converse
  transport along weak equivalences.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat (IsHomotopyPullback)
open Canon (componentsSubcomplex componentsLift)
open CobordismGeneral.Values (componentsImage isWeakEquivalence_componentsLift_image_of_square)

noncomputable section

namespace TangleGeneral.Values

variable {X Y X' Y' : SSet.{0}} {a : X ⟶ X'} {b : Y ⟶ Y'} {P : X ⟶ Y} {P' : X' ⟶ Y'}
  [SSet.KanComplex Y] [SSet.KanComplex Y'] [Fibration P']

omit [SSet.KanComplex Y] [SSet.KanComplex Y'] [Fibration P'] in
/-- The comparison with a fibre product, the two factors exchanged. -/
theorem isWeakEquivalence_lift_swap (w' : a ≫ P' = P ≫ b)
    (h : Canon.IsWeakEquivalence (pullback.lift a P w')) :
    Canon.IsWeakEquivalence (pullback.lift P a w'.symm) := by
  rw [show pullback.lift P a w'.symm = pullback.lift a P w' ≫ (pullbackSymmetry P' b).hom by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd,
        pullback.lift_fst, pullback.lift_snd]]
  exact h.comp (.of_isIso _)

omit [SSet.KanComplex Y] in
/-- Chosen components pulled back along a map lie over the chosen components of the base. -/
theorem mem_image_pullback_iff (b : Y ⟶ Y') (S' : Set (SSet.π₀ X')) (c : SSet.π₀ Y) :
    c ∈ SSet.mapπ₀ (pullback.fst b P') '' (SSet.mapπ₀ (pullback.snd b P') ⁻¹' S') ↔
      SSet.mapπ₀ b c ∈ SSet.mapπ₀ P' '' S' := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
    refine ⟨_, hz, ?_⟩
    simp only [SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk
      (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := b) (g := P')) (op ⦋0⦌)) z).symm
  · rintro ⟨x, hx, e⟩
    have : SSet.KanComplex X' := isFibrant_of_fibration P'
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    simp only [SSet.mapπ₀_mk] at e
    obtain ⟨x', hx', hxx⟩ := Canon.exists_lift_of_isHomotopic P' (SSet.yonedaEquiv.symm x)
      (b := SSet.yonedaEquiv.symm y ≫ b) (Canon.isHomotopic_iff_π₀.2 (by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, e]))
    let z : (Δ[0] : SSet.{0}) ⟶ pullback b P' :=
      pullback.lift (SSet.yonedaEquiv.symm y) x' hx'.symm
    refine ⟨SSet.π₀.mk (SSet.yonedaEquiv z), ?_, ?_⟩
    · change SSet.mapπ₀ _ _ ∈ S'
      rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, pullback.lift_snd,
        ← Canon.isHomotopic_iff_π₀.1 hxx, Equiv.apply_symm_apply]
      exact hx
    · rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

omit [SSet.KanComplex Y] in
/-- **Membership in the image along a homotopy cartesian square.**  A point of the base whose
image lies under chosen components lies under their preimage. -/
theorem mem_image_preimage_of_cartesian (w' : a ≫ P' = P ≫ b)
    (hX' : Canon.IsWeakEquivalence (pullback.lift a P w')) (S' : Set (SSet.π₀ X')) {c : SSet.π₀ Y}
    (hc : SSet.mapπ₀ b c ∈ SSet.mapπ₀ P' '' S') :
    c ∈ SSet.mapπ₀ P '' (SSet.mapπ₀ a ⁻¹' S') := by
  have hX := isWeakEquivalence_lift_swap w' hX'
  obtain ⟨z, hz, rfl⟩ := (mem_image_pullback_iff b S' c).2 hc
  obtain ⟨x, rfl⟩ := hX.bijective_mapπ₀.2 z
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
  refine ⟨SSet.π₀.mk x, ?_, ?_⟩
  · rw [Set.mem_preimage] at hz ⊢
    simp only [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, pullback.lift_snd] at hz ⊢
    exact hz
  · simp only [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, pullback.lift_fst]

/-- **Transport along a homotopy cartesian square.**  When the right map is a fibration which is a
weak equivalence from chosen components to their image, so is the left map from their
preimage. -/
theorem isWeakEquivalence_componentsImage_of_cartesian [SSet.KanComplex X]
    (w' : a ≫ P' = P ≫ b) (hX' : Canon.IsWeakEquivalence (pullback.lift a P w'))
    (S' : Set (SSet.π₀ X')) (h : Canon.IsWeakEquivalence (componentsImage P' S')) :
    Canon.IsWeakEquivalence (componentsImage P (SSet.mapπ₀ a ⁻¹' S')) := by
  have w : P ≫ b = a ≫ P' := w'.symm
  have hX := isWeakEquivalence_lift_swap w' hX'
  have : SSet.KanComplex X' := isFibrant_of_fibration P'
  have : Fibration (pullback.fst b P') := Canon.fibration_pullback_fst b P'
  have : SSet.KanComplex (pullback b P') := isFibrant_of_fibration (pullback.fst b P')
  let f := pullback.fst b P'
  let g := pullback.snd b P'
  let S : Set (SSet.π₀ (pullback b P' : SSet.{0})) := SSet.mapπ₀ g ⁻¹' S'
  have : Fibration (componentsSubcomplex X' S').ι := Canon.fibration_componentsSubcomplex_ι _ _
  have : Fibration (componentsSubcomplex Y' (SSet.mapπ₀ P' '' S')).ι :=
    Canon.fibration_componentsSubcomplex_ι _ _
  have : SSet.KanComplex (componentsSubcomplex Y' (SSet.mapπ₀ P' '' S') : SSet.{0}) :=
    isFibrant_of_fibration (componentsSubcomplex Y' (SSet.mapπ₀ P' '' S')).ι
  have : Fibration (componentsSubcomplex Y (SSet.mapπ₀ f '' S)).ι :=
    Canon.fibration_componentsSubcomplex_ι _ _
  have : SSet.KanComplex (componentsSubcomplex Y (SSet.mapπ₀ f '' S) : SSet.{0}) :=
    isFibrant_of_fibration (componentsSubcomplex Y (SSet.mapπ₀ f '' S)).ι
  have : Fibration (componentsImage P' S') := Canon.fibration_of_comp_mono
    (i := (componentsSubcomplex Y' (SSet.mapπ₀ P' '' S')).ι)
    (by rw [componentsImage, Canon.componentsLift_ι]; infer_instance)
  let bT : (componentsSubcomplex Y (SSet.mapπ₀ f '' S) : SSet.{0}) ⟶
      componentsSubcomplex Y' (SSet.mapπ₀ P' '' S') :=
    componentsLift _ ((componentsSubcomplex Y _).ι ≫ b) fun z ↦ by
      rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk b]
      exact (mem_image_pullback_iff b S' _).1 (Canon.π₀_mk_mem_of_componentsSubcomplex _ z)
  let gS : (componentsSubcomplex (pullback b P') S : SSet.{0}) ⟶ componentsSubcomplex X' S' :=
    componentsLift _ ((componentsSubcomplex _ S).ι ≫ g) fun z ↦ by
      rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk g]
      exact Canon.π₀_mk_mem_of_componentsSubcomplex S z
  have hsq : componentsImage f S ≫ bT = gS ≫ componentsImage P' S' :=
    (cancel_mono (componentsSubcomplex Y' (SSet.mapπ₀ P' '' S')).ι).1 (by
      simp only [Category.assoc, bT, gS, componentsImage, Canon.componentsLift_ι,
        Canon.componentsLift_ι_assoc]
      rw [pullback.condition])
  have hpb : IsPullback gS (componentsImage f S) (componentsImage P' S') bT := by
    refine IsPullback.of_forall_isPullback_app fun l ↦ (Types.isPullback_iff _ _ _ _).2
      ⟨(congrArg (fun φ ↦ NatTrans.app φ l) hsq).symm, ?_, ?_⟩
    · rintro s t ⟨h₁, h₂⟩
      exact Subtype.ext (((Types.isPullback_iff _ _ _ _).1
        ((IsPullback.of_hasPullback b P').map ((evaluation _ _).obj l))).2.1 _ _
          ⟨(congrArg Subtype.val h₂ :), (congrArg Subtype.val h₁ :)⟩)
    · intro x y e
      obtain ⟨z, hz₁, hz₂⟩ := ((Types.isPullback_iff _ _ _ _).1
        ((IsPullback.of_hasPullback b P').map ((evaluation _ _).obj l))).2.2 y.1 x.1
          (congrArg Subtype.val e :).symm
      have hz : z ∈ (componentsSubcomplex (pullback b P') S).obj l := fun i ↦ by
        change SSet.mapπ₀ g _ ∈ S'
        rw [SSet.mapπ₀_mk, NatTrans.naturality_apply]
        exact (show g.app l z = x.1 from hz₂).symm ▸ x.2 i
      exact ⟨⟨z, hz⟩, Subtype.ext hz₂, Subtype.ext hz₁⟩
  have h₁ : Canon.IsWeakEquivalence (componentsImage f S) :=
    Canon.IsWeakEquivalence.of_rlp (MorphismProperty.of_isPullback hpb h.rlp_of_fibration)
  have h₂ := isWeakEquivalence_componentsLift_image_of_square (P := P) (P' := f)
    (a := pullback.lift P a w) (b := 𝟙 Y) (by rw [Category.comp_id, pullback.lift_fst]) hX
    (.of_isIso _) S h₁
  have key : ∀ S₀ : Set (SSet.π₀ X), S₀ = SSet.mapπ₀ a ⁻¹' S' →
      Canon.IsWeakEquivalence (componentsImage P S₀) →
        Canon.IsWeakEquivalence (componentsImage P (SSet.mapπ₀ a ⁻¹' S')) := by
    rintro _ rfl h
    exact h
  refine key _ (Set.ext fun c ↦ ?_) h₂
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  simp only [Set.mem_preimage, S, g, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
    pullback.lift_snd]

omit [Fibration P'] in
/-- **Transport forwards along weak equivalences.**  In a square with horizontal weak equivalences
the right map is a weak equivalence from components to their image when the left one is from
their preimage to its image. -/
theorem isWeakEquivalence_componentsImage_of_weakEquivalence [SSet.KanComplex X]
    [SSet.KanComplex X'] (w : P ≫ b = a ≫ P') (ha : Canon.IsWeakEquivalence a)
    (hb : Canon.IsWeakEquivalence b) {S : Set (SSet.π₀ X)} {S' : Set (SSet.π₀ X')}
    (hS : S = SSet.mapπ₀ a ⁻¹' S') (h : Canon.IsWeakEquivalence (componentsImage P S)) :
    Canon.IsWeakEquivalence (componentsImage P' S') := by
  subst hS
  let S := SSet.mapπ₀ a ⁻¹' S'
  have wπ : ∀ c, SSet.mapπ₀ b (SSet.mapπ₀ P c) = SSet.mapπ₀ P' (SSet.mapπ₀ a c) := fun c ↦ by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    simp only [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, w]
  have hT : ∀ c, c ∈ SSet.mapπ₀ P '' S ↔ SSet.mapπ₀ b c ∈ SSet.mapπ₀ P' '' S' := fun c ↦ by
    refine ⟨fun ⟨x, hx, e⟩ ↦ ⟨_, hx, (wπ x).symm.trans (congrArg _ e)⟩, fun ⟨x, hx, e⟩ ↦ ?_⟩
    obtain ⟨x₀, rfl⟩ := ha.bijective_mapπ₀.2 x
    exact ⟨x₀, hx, hb.bijective_mapπ₀.1 ((wπ x₀).trans e)⟩
  let a' : (componentsSubcomplex X S : SSet.{0}) ⟶ componentsSubcomplex X' S' :=
    componentsLift S' ((componentsSubcomplex X S).ι ≫ a) fun z ↦ by
      rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk a]
      exact Canon.π₀_mk_mem_of_componentsSubcomplex S z
  let b' : (componentsSubcomplex Y (SSet.mapπ₀ P '' S) : SSet.{0}) ⟶
      componentsSubcomplex Y' (SSet.mapπ₀ P' '' S') :=
    componentsLift (SSet.mapπ₀ P' '' S') ((componentsSubcomplex Y _).ι ≫ b) fun z ↦ by
      rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk b]
      exact (hT _).1 (Canon.π₀_mk_mem_of_componentsSubcomplex (SSet.mapπ₀ P '' S) z)
  have ha' : Canon.IsWeakEquivalence a' :=
    Canon.isWeakEquivalence_componentsLift ha (fun _ ↦ Iff.rfl) rfl
  have hb' : Canon.IsWeakEquivalence b' :=
    Canon.isWeakEquivalence_componentsLift hb hT rfl
  have e : componentsImage P S ≫ b' = a' ≫ componentsImage P' S' :=
    (cancel_mono (componentsSubcomplex Y' (SSet.mapπ₀ P' '' S')).ι).1 (by
      simp only [Category.assoc, a', b', componentsImage, Canon.componentsLift_ι,
        Canon.componentsLift_ι_assoc, w])
  refine (Canon.IsWeakEquivalence.comp_iff_right ha').1 ?_
  rw [← e]
  exact h.comp hb'

end TangleGeneral.Values
