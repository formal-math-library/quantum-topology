import Canon.TangleGeneral.DimensionOne.Proofs.UniversalFamily

/-!
# Capped configurations over one label

Over one label the capped configurations are the configurations there with a cap on their
boundary.  So the universal family is a label and one value as soon as, at an aligned label in
each component, the configurations there with a chosen cap are that value.

## Main results

* `TangleGeneral.DimensionOne.rlp_universalFamily_fst_of_fibre`,
  `rlp_universalFamily_snd_of_fibre`
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory HomotopicalAlgebra
open CartesianMonoidalCategory (lift)
open SSet.modelCategoryQuillen
open Canon (componentsSubcomplex componentsLift)

noncomputable section

namespace TangleGeneral.DimensionOne

/-- Chosen components correspond along an isomorphism. -/
theorem isIso_componentsLift {A A' : SSet.{0}} (φ : A ⟶ A') [IsIso φ] (S : Set (SSet.π₀ A')) :
    IsIso (componentsLift S ((componentsSubcomplex A (SSet.mapπ₀ φ ⁻¹' S)).ι ≫ φ) fun x ↦ by
      rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
      exact Canon.π₀_mk_mem_of_componentsSubcomplex _ x) := by
  refine ⟨componentsLift _ ((componentsSubcomplex A' S).ι ≫ inv φ) fun x ↦ ?_, ?_, ?_⟩
  · rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
    exact Canon.π₀_mk_mem_of_componentsSubcomplex _ x
  · refine (cancel_mono (componentsSubcomplex A _).ι).1 ?_
    rw [Category.assoc, Canon.componentsLift_ι, Canon.componentsLift_ι_assoc, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · refine (cancel_mono (componentsSubcomplex A' S).ι).1 ?_
    rw [Category.assoc, Canon.componentsLift_ι, Canon.componentsLift_ι_assoc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

variable {T E Y B K : SSet.{0}} {π : Y ⟶ T} {p q : Y ⟶ E} {β : Y ⟶ B} {κ : K ⟶ B}

/-- The configurations at a label with a cap on their boundary, among the capped ones. -/
abbrev cappedAt (π : Y ⟶ T) (β : Y ⟶ B) (κ : K ⟶ B) (a : T _⦋0⦌) :
    pullback (pullback.fst π (SSet.const (X := Δ[0]) a) ≫ β) κ ⟶ capped β κ :=
  pullback.map _ _ _ _ (pullback.fst π (SSet.const (X := Δ[0]) a)) (𝟙 K) (𝟙 B) (by simp) (by simp)

/-- Components and values over a label, read on the configurations there with caps. -/
theorem isWeakEquivalence_components_fibre (P : Set (SSet.π₀ (capped β κ))) (v : Y ⟶ E)
    (a : T _⦋0⦌)
    (h : Canon.IsWeakEquivalence ((componentsSubcomplex _
      (SSet.mapπ₀ (cappedAt π β κ a) ⁻¹' P)).ι ≫ pullback.fst _ κ ≫
        pullback.fst π (SSet.const (X := Δ[0]) a) ≫ v)) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _
      (SSet.mapπ₀ (pullback.fst (pullback.fst β κ ≫ π) (SSet.const (X := Δ[0]) a)) ⁻¹' P)).ι ≫
        pullback.fst (pullback.fst β κ ≫ π) (SSet.const (X := Δ[0]) a) ≫
          pullback.fst β κ ≫ v) := by
  let g : Δ[0] ⟶ T := SSet.const a
  let m : pullback (pullback.fst β κ ≫ π) g ⟶ pullback π g :=
    pullback.map _ _ _ _ (pullback.fst β κ) (𝟙 _) (𝟙 _) (by simp) (by simp)
  have sq : IsPullback (pullback.fst (pullback.fst β κ ≫ π) g) m (pullback.fst β κ)
      (pullback.fst π g) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback π g)
    rw [pullback.lift_snd, Category.comp_id]
    exact IsPullback.of_hasPullback _ g
  have hs := (sq.paste_horiz (IsPullback.of_hasPullback β κ).flip).flip
  let φ := hs.isoPullback.hom
  have hφ : φ ≫ cappedAt π β κ a = pullback.fst (pullback.fst β κ ≫ π) g := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc]
      exact sq.w.symm
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, IsPullback.isoPullback_hom_snd]
  have e : SSet.mapπ₀ (pullback.fst (pullback.fst β κ ≫ π) g) ⁻¹' P =
      SSet.mapπ₀ φ ⁻¹' (SSet.mapπ₀ (cappedAt π β κ a) ⁻¹' P) := by
    ext c
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    simp only [Set.mem_preimage, SSet.mapπ₀_mk, ← hφ, NatTrans.comp_app_apply]
  have := isIso_componentsLift φ (SSet.mapπ₀ (cappedAt π β κ a) ⁻¹' P)
  rw [e]
  have h' := (Canon.IsWeakEquivalence.of_isIso (componentsLift _
    ((componentsSubcomplex _ (SSet.mapπ₀ φ ⁻¹' (SSet.mapπ₀ (cappedAt π β κ a) ⁻¹' P))).ι ≫ φ)
      fun x ↦ by
        rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
        exact Canon.π₀_mk_mem_of_componentsSubcomplex _ x)).comp h
  convert h' using 1
  rw [Canon.componentsLift_ι_assoc, Category.assoc, ← hφ, Category.assoc, pullback.lift_fst_assoc,
    Category.assoc]

/-- **Universal capped configurations are a label and the first value**, if at an aligned label
in each component the configurations with universal caps are the first value. -/
theorem rlp_universalFamily_fst_of_fibre [SSet.KanComplex T] [SSet.KanComplex E]
    [Fibration (lift π (lift p q))] [Fibration κ] (P : Set (SSet.π₀ (capped β κ)))
    (h : ∀ t : T _⦋0⦌, ∃ a : T _⦋0⦌, SSet.π₀.mk t = SSet.π₀.mk a ∧
      Canon.IsWeakEquivalence ((componentsSubcomplex _
        (SSet.mapπ₀ (cappedAt π β κ a) ⁻¹' P)).ι ≫ pullback.fst _ κ ≫
          pullback.fst π (SSet.const (X := Δ[0]) a) ≫ p)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (lift (familyLabel π β κ P) (familyFst p β κ P)) :=
  rlp_universalFamily_fst (q := q) P fun t ↦
    (h t).imp fun a ha ↦ ⟨ha.1, isWeakEquivalence_components_fibre P p a ha.2⟩

/-- **Universal capped configurations are a label and the second value**, if at an aligned label
in each component the configurations with universal caps are the second value. -/
theorem rlp_universalFamily_snd_of_fibre [SSet.KanComplex T] [SSet.KanComplex E]
    [Fibration (lift π (lift p q))] [Fibration κ] (P : Set (SSet.π₀ (capped β κ)))
    (h : ∀ t : T _⦋0⦌, ∃ a : T _⦋0⦌, SSet.π₀.mk t = SSet.π₀.mk a ∧
      Canon.IsWeakEquivalence ((componentsSubcomplex _
        (SSet.mapπ₀ (cappedAt π β κ a) ⁻¹' P)).ι ≫ pullback.fst _ κ ≫
          pullback.fst π (SSet.const (X := Δ[0]) a) ≫ q)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (lift (familyLabel π β κ P) (familySnd q β κ P)) :=
  rlp_universalFamily_snd (p := p) P fun t ↦
    (h t).imp fun a ha ↦ ⟨ha.1, isWeakEquivalence_components_fibre P q a ha.2⟩

end TangleGeneral.DimensionOne
