import Canon.Lemmas.ComplementaryLemmas.CycleOperators
import Canon.Lemmas.ComplementaryLemmas.RightTranspose
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.ThirteenPair
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

noncomputable section

open CategoryTheory MonoidalCategory

universe u v w u' v'

namespace CategoryTheory.MappingClassRep.Sanity

section Balanced

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [BalancedCategory C]

/-- Sphere, two holes: `Z(R₁) Z(R₂) Z(ω₁)² = Z(R_{12})`, precomposition with the twist `θ_{X₁ ⊗ X₂}`
of the pair (`R₁ R₂ ω₁² = T_∂⁻¹`, the inverse twist about both holes).
Catches the inverse twist `ν⁻¹` in `Z(Rᵢ)` and the inverse crossing `c_{X,Y}⁻¹` in `Z(ωᵢ)`.
Catalogue: qt-con-representation-of-m0-n-on-hom-x1-xn-i-by-braidings-and-twist. -/
theorem holeTwist_holeBraid_sq (X Y : C) {P : C} (φ : listTensorCap [X, Y] (𝟙_ C) ⟶ P) :
    holeTwistOp [] X [Y] (holeTwistOp [X] Y [] (holeBraidOp [] Y X [] (holeBraidOp [] X Y [] φ))) =
      (α_ X Y (𝟙_ C)).inv ≫ (BalancedCategory.twist (X ⊗ Y)).hom ▷ 𝟙_ C ≫
        (α_ X Y (𝟙_ C)).hom ≫ φ := by
  have key : ((BalancedCategory.twist X).hom ▷ Y ≫ X ◁ (BalancedCategory.twist Y).hom) ≫
      (β_ X Y).hom ≫ (β_ Y X).hom = (BalancedCategory.twist (X ⊗ Y)).hom := by
    rw [← MonoidalCategory.tensorHom_def, BalancedCategory.twist_tensor,
      BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality]
  rw [← key]
  simp only [holeTwistOp, holeBraidOp, listTensorWhisker, listTensorCap]
  monoidal

/-- A hole labelled by the unit is no hole: `Z(R₁)` is the identity when `X₁ = 𝟙`.
Catches a `Z(Rᵢ)` twisting more than the hole label (e.g. the whole tail `Xᵢ ⊗ ⋯ ⊗ Xₙ`).
Catalogue: qt-con-representation-of-m0-n-on-hom-x1-xn-i-by-braidings-and-twist. -/
theorem holeTwistOp_unit (L : List C) {P : C} (φ : listTensorCap (𝟙_ C :: L) (𝟙_ C) ⟶ P) :
    holeTwistOp [] (𝟙_ C) L φ = φ := by
  simp only [holeTwistOp, listTensorWhisker, BalancedCategory.twist_unit, id_whiskerRight]
  exact Category.id_comp _

omit [BraidedCategory C] [BalancedCategory C] in
/-- `b_k` is `d_k` conjugated by `S_k`: `z(S_k) z(b_k) = z(d_k) z(S_k)` (in diagrammatic order), on
the torus `g = 1`.
Catches `z(b_k)` without the `S`-conjugation, `z(S_k)` acting by `S⁻¹`, or a misplaced slot.
Catalogue: qt-con-z-g-1-and-the-operators-z-ak-z-bk-z-dk-z-ek. -/
theorem zS_comp_zB {f : C} (S : f ≅ f) (T : f ⟶ f) :
    zS S (⟨0, by decide⟩ : Fin 1) ≫ zB S T ⟨0, by decide⟩ =
      zD T ⟨0, by decide⟩ ≫ zS S ⟨0, by decide⟩ := by
  show S.hom ▷ 𝟙_ C ≫ (S.inv ≫ T ≫ S.hom) ▷ 𝟙_ C = T ▷ 𝟙_ C ≫ S.hom ▷ 𝟙_ C
  rw [← comp_whiskerRight, ← comp_whiskerRight, Iso.hom_inv_id_assoc]

omit [BraidedCategory C] [BalancedCategory C] in
/-- Operators on distinct handles commute: `z(S₁) z(d₀) = z(d₀) z(S₁)` for `g = 2`.
Catches a handle operator placed on the wrong slot (an off-by-one in the block size).
Catalogue: qt-con-z-g-n-and-the-operators-z-ak-z-bk-z-dk-z-ek-z-i-z-ri-z-sk. -/
theorem zS_zD_comm {f : C} (S : f ≅ f) (T : f ⟶ f) :
    zS S (⟨1, by decide⟩ : Fin 2) ≫ zD T ⟨0, by decide⟩ =
      zD T ⟨0, by decide⟩ ≫ zS S ⟨1, by decide⟩ :=
  (whisker_exchange S.hom (T ▷ 𝟙_ C)).symm

omit [BraidedCategory C] [BalancedCategory C] in
/-- `Z(x)` on the closed surface is Mathlib's postcomposition: `closedZ z v = v ≫ z`, the action
of `z` under `coyoneda.obj (op 𝟙)`.
Catches a `Z(x)` that ignores `z(x)` or is not postcomposition.
Catalogue: qt-con-z-g-0-and-the-operators-z-ak-z-bk-z-dk-z-ek-for-the-closed-s. -/
theorem closedZ_eq_coyoneda_map {f : C} {g : ℕ} (z : listTensorPow f g ⟶ listTensorPow f g)
    (v : 𝟙_ C ⟶ listTensorPow f g) :
    closedZ z v = (coyoneda.obj (Opposite.op (𝟙_ C))).map z v ∧ closedZ z v = v ≫ z :=
  ⟨rfl, rfl⟩

end Balanced

section Monodromy

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] {ι : C ⥤ D} [ι.Monoidal] {F : D}
  {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {f : C} {π : F ⟶ ι.obj f}

/-- `a₁ = d₁` (0-based `a₀ = d₀`): `z(a₀) = z(d₀)`, here with a spectator handle (`g = 2`).
Catches a first handle on which `z(a₀)` is trivial or given by the generic `T ⊗ T · Ω`.
Catalogue: qt-con-z-g-1-and-the-operators-z-ak-z-bk-z-dk-z-ek. -/
theorem zA_zero_eq_zD {Ω : f ⊗ f ≅ f ⊗ f} (hΩ : ComplementaryLemmas.IsQuotientMonodromy ι i π Ω)
    (T : f ⟶ f) : zA hΩ T (⟨0, by decide⟩ : Fin 2) = zD T ⟨0, by decide⟩ :=
  rfl

variable {Ω : ∀ X : C, f ⊗ X ≅ f ⊗ X}
  (hΩ : ∀ X, ComplementaryLemmas.IsQuotientRightMonodromy ι i π X (Ω X))

/-- `e₁ = d₁` (0-based `e₀ = d₀`) on the torus with one hole: `z(e₀) = z(d₀)` (`θ_𝟙 = 1` and
`Ω^r_{f,𝟙} = 1`).
Catches a `z(e_k)` without `T`, or a block placed on the wrong slot.
Catalogue: qt-con-z-g-1-and-the-operators-z-ak-z-bk-z-dk-z-ek. -/
theorem zE_zero_eq_zD [BalancedCategory C] [ι.Faithful] (T : f ⟶ f) :
    zE hΩ (𝟙_ C) T (⟨0, by decide⟩ : Fin 1) = zD T ⟨0, by decide⟩ := by
  show (T ⊗ₘ (BalancedCategory.twist (𝟙_ C)).hom) ≫ (Ω (𝟙_ C)).hom = T ▷ 𝟙_ C
  rw [(hΩ (𝟙_ C)).eq_refl fun L => by
      rw [braiding_tensorUnit_left, braiding_tensorUnit_right]
      simp, BalancedCategory.twist_unit, MonoidalCategory.tensorHom_id]
  exact Category.comp_id _

variable [RibbonCategory C] [ι.Full] [ι.Faithful]

include hΩ in
/-- On the morphisms `𝟙 ⟶ f ⊗ Y` the right monodromy is the inverse twist of `Y`, for every `Y`.
Catches the double braiding of `Y` with all of `f`, which is the inverse twist of both factors.
Catalogue: qt-con-z-g-1-and-the-operators-z-ak-z-bk-z-dk-z-ek. -/
theorem comp_twist_comp_quotientRightMonodromy {Y : C} (v : 𝟙_ C ⟶ f ⊗ Y) :
    v ≫ f ◁ (BalancedCategory.twist Y).hom ≫ (Ω Y).hom = v :=
  ComplementaryLemmas.IsQuotientRightMonodromy.comp_twist
    (θ := NatIso.ofComponents BalancedCategory.twist BalancedCategory.twist_naturality)
    ⟨BalancedCategory.twist_tensor, fun X => (RibbonCategory.twist_rightDual X).symm⟩ hΩ v

/-- Exercise 8 (relation `d_g = e_g` of `M_{g,0}`): on `Hom(𝟙, f^⊗g)`, at every genus,
`Z(e_g) = Z(d_g)`.
Catches a `z(e_k)` without `T`, with the twist of the wrong block, or with the other factors wound
round both strands of the handle.
Catalogue: qt-con-z-g-0-and-the-operators-z-ak-z-bk-z-dk-z-ek-for-the-closed-s. -/
theorem closedZ_zE_last_eq_zD (T : f ⟶ f) (g : ℕ) (v : 𝟙_ C ⟶ listTensorPow f (g + 1)) :
    closedZ (zE hΩ (𝟙_ C) T ⟨g, by omega⟩) v = closedZ (zD T ⟨g, by omega⟩) v := by
  have hE : zE hΩ (𝟙_ C) T (⟨g, by omega⟩ : Fin (g + 1)) =
      (T ⊗ₘ (BalancedCategory.twist (listTensorPow f g)).hom) ≫ (Ω (listTensorPow f g)).hom :=
    ComplementaryLemmas.replicateTail_of_le le_rfl _
  have hD : zD T (⟨g, by omega⟩ : Fin (g + 1)) = T ▷ listTensorPow f g :=
    ComplementaryLemmas.replicateTail_of_le le_rfl _
  have key : ∀ w : 𝟙_ C ⟶ f ⊗ listTensorPow f g,
      w ≫ (T ⊗ₘ (BalancedCategory.twist (listTensorPow f g)).hom) ≫ (Ω (listTensorPow f g)).hom =
        w ≫ T ▷ listTensorPow f g := fun w => by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, ← Category.assoc w]
    exact comp_twist_comp_quotientRightMonodromy hΩ _
  exact (congrArg (v ≫ ·) hE).trans ((key v).trans (congrArg (v ≫ ·) hD).symm)

/-- The relation `a₁ = 1` of `M_{1,n}` (§6.3), for any number of holes: `Z(a₁)` is the identity.
Catches the winding round both strands of the handle, `Ω^r_{f,∨W}` in place of its inverse, and
`ν_{X₁}⁻¹` in place of `ν_W⁻¹`.
Catalogue: qt-con-representation-of-m1-n-on-hom-x1-xn-f. -/
theorem torusAOp_nil (L : List C) (φ : listTensorCap ([] ++ L) (𝟙_ C) ⟶ f) :
    torusAOp hΩ [] L φ = φ := by
  have key : ∀ (W : C) (φ : W ⟶ f), (λ_ W).inv ≫ 𝟙_ C ◁ (BalancedCategory.twist W).inv ≫
      (tensorRightHomEquiv (𝟙_ C) W Wᘁ f).symm
        (tensorRightHomEquiv (𝟙_ C) W Wᘁ f ((λ_ W).hom ≫ φ) ≫ (Ω Wᘁ).inv) = φ := fun W φ => by
    have h : ∀ v : 𝟙_ C ⟶ f ⊗ Wᘁ, v ≫ (Ω Wᘁ).inv = v ≫ f ◁ (BalancedCategory.twist W).homᘁ :=
      fun v => by
        rw [Iso.comp_inv_eq, Category.assoc, ← RibbonCategory.twist_rightDual,
          comp_twist_comp_quotientRightMonodromy hΩ]
    rw [h, ComplementaryLemmas.tensorRightHomEquiv_symm_comp_whiskerLeft_rightAdjointMate,
      Equiv.symm_apply_apply, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id_assoc]
  exact key _ φ

omit [ι.Full] [ι.Faithful] in
/-- `a_j = Tw_{γ_j}⁻¹ Tw_δ` (§6.3): on the torus `Z(a_j)` undoes the operator of the curve `γ_j`
that separates the holes, up to the twist `T` of the handle, for any holes on either side.
Catches a `Z(a_j)` and a `Z(t_{j,k})` with different monodromies or twists.
Catalogue: qt-con-representation-of-m1-n-on-hom-x1-xn-f. -/
theorem torusAOp_holeCycleOp (T : f ⟶ f) (L₁ L₂ : List C)
    (φ : listTensorCap (L₁ ++ L₂) (𝟙_ C) ⟶ f) :
    torusAOp hΩ L₁ L₂ (holeCycleOp hΩ T L₁ L₂ (⟨0, by decide⟩ : Fin 1) (φ ≫ (ρ_ f).inv) ≫
      (ρ_ f).hom) = φ ≫ T := by
  have h1 : ∀ (A W : C) (ψ : A ⊗ W ⟶ f), (tensorRightHomEquiv A W Wᘁ (f ⊗ 𝟙_ C)).symm
      (tensorRightHomEquiv A W Wᘁ (f ⊗ 𝟙_ C) (ψ ≫ (ρ_ f).inv) ≫
        ((α_ f (𝟙_ C) Wᘁ).hom ≫ f ◁ (λ_ Wᘁ).hom) ≫
          ((T ⊗ₘ (BalancedCategory.twist Wᘁ).hom) ≫ (Ω Wᘁ).hom) ≫
            (f ◁ (λ_ Wᘁ).inv ≫ (α_ f (𝟙_ C) Wᘁ).inv)) ≫ (ρ_ f).hom =
      (tensorRightHomEquiv A W Wᘁ f).symm (tensorRightHomEquiv A W Wᘁ f ψ ≫
        (T ⊗ₘ (BalancedCategory.twist Wᘁ).hom) ≫ (Ω Wᘁ).hom) := fun A W ψ => by
    have e : f ◁ (λ_ Wᘁ).inv ≫ (α_ f (𝟙_ C) Wᘁ).inv = (ρ_ f).inv ▷ Wᘁ := by monoidal
    have e' : (ρ_ f).inv ▷ Wᘁ ≫ (α_ f (𝟙_ C) Wᘁ).hom ≫ f ◁ (λ_ Wᘁ).hom = 𝟙 _ := by monoidal
    rw [e, tensorRightHomEquiv_naturality]
    simp only [Category.assoc]
    rw [reassoc_of% e']
    simp only [← Category.assoc]
    rw [ComplementaryLemmas.tensorRightHomEquiv_symm_comp_whiskerRight, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have h2 : ∀ (A W : C) (ψ : A ⊗ W ⟶ f), A ◁ (BalancedCategory.twist W).inv ≫
      (tensorRightHomEquiv A W Wᘁ f).symm ((tensorRightHomEquiv A W Wᘁ f ψ ≫
        (T ⊗ₘ (BalancedCategory.twist Wᘁ).hom) ≫ (Ω Wᘁ).hom) ≫ (Ω Wᘁ).inv) = ψ ≫ T :=
    fun A W ψ => by
      rw [MonoidalCategory.tensorHom_def, RibbonCategory.twist_rightDual]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [← Category.assoc, ComplementaryLemmas.tensorRightHomEquiv_symm_comp_whiskerLeft_rightAdjointMate,
        ComplementaryLemmas.tensorRightHomEquiv_symm_comp_whiskerRight, Equiv.symm_apply_apply,
        ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have h3 : holeCycleOp hΩ T L₁ L₂ (⟨0, by decide⟩ : Fin 1) (φ ≫ (ρ_ f).inv) ≫ (ρ_ f).hom =
      (listTensorSplit L₁ L₂).hom ≫ (tensorRightHomEquiv _ _ _ f).symm
        (tensorRightHomEquiv _ _ (listTensorCap L₂ (𝟙_ C))ᘁ f ((listTensorSplit L₁ L₂).inv ≫ φ) ≫
          (T ⊗ₘ (BalancedCategory.twist (listTensorCap L₂ (𝟙_ C))ᘁ).hom) ≫
            (Ω (listTensorCap L₂ (𝟙_ C))ᘁ).hom) := by
    rw [← h1, Category.assoc (listTensorSplit L₁ L₂).inv]
    exact Category.assoc ..
  rw [h3, torusAOp, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply, h2, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- With all holes on one side the cycle `t_{0,k}` of the last handle is parallel to `d_k`: its
operator is `Z(d_k)`, at every genus.
Catches a `Z(t_{j,k})` that winds the holes round both strands of the handle, which leaves an extra
inverse twist.
Catalogue: qt-con-the-operator-z-t-j-k-representing-a-generator-of-mg-n-on-hom. -/
theorem holeCycleOp_nil_last (T : f ⟶ f) (L : List C) (g : ℕ)
    (φ : listTensorCap ([] ++ L) (𝟙_ C) ⟶ listTensorPow f (g + 1)) :
    holeCycleOp hΩ T [] L (⟨g, by omega⟩ : Fin (g + 1)) φ = φ ≫ zD T ⟨g, by omega⟩ := by
  have hE : ∀ E : C, zE hΩ E T (⟨g, by omega⟩ : Fin (g + 1)) =
      (T ⊗ₘ (BalancedCategory.twist (listTensorCap (List.replicate g f) E)).hom) ≫
        (Ω (listTensorCap (List.replicate g f) E)).hom := fun E =>
    ComplementaryLemmas.replicateTail_of_le le_rfl _
  have hD : zD T (⟨g, by omega⟩ : Fin (g + 1)) = T ▷ listTensorPow f g :=
    ComplementaryLemmas.replicateTail_of_le le_rfl _
  have key : ∀ (W P : C) (t : ∀ E : C, P ⊗ E ≅ listTensorCap (List.replicate g f) E)
      (φ : W ⟶ f ⊗ P), (λ_ W).inv ≫ (tensorRightHomEquiv (𝟙_ C) W Wᘁ (f ⊗ P)).symm
        (tensorRightHomEquiv (𝟙_ C) W Wᘁ (f ⊗ P) ((λ_ W).hom ≫ φ) ≫
          ((α_ f P Wᘁ).hom ≫ f ◁ (t Wᘁ).hom) ≫
            ((T ⊗ₘ (BalancedCategory.twist (listTensorCap (List.replicate g f) Wᘁ)).hom) ≫
              (Ω (listTensorCap (List.replicate g f) Wᘁ)).hom) ≫
                (f ◁ (t Wᘁ).inv ≫ (α_ f P Wᘁ).inv)) = φ ≫ T ▷ P := fun W P t φ => by
    have h1 : ∀ {Y : C} (w : 𝟙_ C ⟶ f ⊗ Y),
        w ≫ (T ⊗ₘ (BalancedCategory.twist Y).hom) ≫ (Ω Y).hom = w ≫ T ▷ Y := fun {Y} w => by
      rw [MonoidalCategory.tensorHom_def, Category.assoc, ← Category.assoc w]
      exact comp_twist_comp_quotientRightMonodromy hΩ _
    have h2 : (α_ f P Wᘁ).hom ≫ f ◁ (t Wᘁ).hom ≫ T ▷ _ ≫ f ◁ (t Wᘁ).inv ≫ (α_ f P Wᘁ).inv =
        (T ▷ P) ▷ Wᘁ := by
      rw [← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id]
      simp
    have h3 : ∀ v : 𝟙_ C ⟶ (f ⊗ P) ⊗ Wᘁ, v ≫ ((α_ f P Wᘁ).hom ≫ f ◁ (t Wᘁ).hom) ≫
        ((T ⊗ₘ (BalancedCategory.twist (listTensorCap (List.replicate g f) Wᘁ)).hom) ≫
          (Ω (listTensorCap (List.replicate g f) Wᘁ)).hom) ≫
            (f ◁ (t Wᘁ).inv ≫ (α_ f P Wᘁ).inv) = v ≫ (T ▷ P) ▷ Wᘁ := fun v => by
      have h4 := h1 (v ≫ (α_ f P Wᘁ).hom ≫ f ◁ (t Wᘁ).hom)
      simp only [Category.assoc] at h4 ⊢
      rw [reassoc_of% h4, h2]
    rw [h3, ComplementaryLemmas.tensorRightHomEquiv_symm_comp_whiskerRight, Equiv.symm_apply_apply,
      Category.assoc, Iso.inv_hom_id_assoc]
  rw [holeCycleOp, hE, hD]
  exact key _ _ (listTensorTail (List.replicate g f)) φ

end Monodromy

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [LeftRigidCategory C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D] {ι : C ⥤ D}
  [ι.Monoidal] [ι.Faithful] {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {f : C}
  {π : F ⟶ ι.obj f}

/-- The generic branch of `z(a_k)` (slot placement): in a symmetric category (`Ω = 1`), on `g = 2`,
`z(a₁) = z(d₁) z(d₀)`, i.e. `T ⊗ T` on the two handle slots.
Catches `T ⊗ 1` in place of `T ⊗ T`, or the block on the wrong pair of slots.
Catalogue: qt-con-z-g-1-and-the-operators-z-ak-z-bk-z-dk-z-ek. -/
theorem zA_one_eq_zD_comp_zD {Ω : f ⊗ f ≅ f ⊗ f} (hΩ : ComplementaryLemmas.IsQuotientMonodromy ι i π Ω)
    (T : f ⟶ f) :
    zA hΩ T (⟨1, by decide⟩ : Fin 2) = zD T ⟨1, by decide⟩ ≫ zD T ⟨0, by decide⟩ := by
  obtain rfl := hΩ.eq_refl SymmetricCategory.symmetry
  simp only [zA, zD, replicateTail, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceIte, List.replicate,
    listTensorCap, Iso.refl_hom, Category.id_comp, MonoidalCategory.tensorHom_def]
  monoidal

end Symmetric

section Official

/-- Agreement with the official operators: in a perfect modular category, where `f` is the coend,
`zA`, `zB`, `zD` and `zE` are the operators of `StatementNotions.IsCycleOperators` (for the inverse of
its Fourier transform, as `S T S⁻¹ = S⁻¹ T S`), up to the identification of the tensor powers.
Catalogue: qt-con-z-g-1-and-the-operators-z-ak-z-bk-z-dk-z-ek. -/
theorem exists_eq_of_isCycleOperators {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] [BalancedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : ∀ X : C, θ.hom.app X = (BalancedCategory.twist X).hom) {F : C}
    {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F} {n : ℕ}
    {A B D E : Fin (n + 1) → (BraidRep.tensorPow F (n + 1) ≅ BraidRep.tensorPow F (n + 1))}
    (h : StatementNotions.IsCycleOperators θ hF Λ A B D E) :
    ∃ (T S : F ≅ F) (Ω : F ⊗ F ≅ F ⊗ F)
      (hΩ : ComplementaryLemmas.IsQuotientMonodromy (𝟭 C) i (𝟙 F) Ω) (R : ∀ X : C, F ⊗ X ≅ F ⊗ X)
      (hR : ∀ X, ComplementaryLemmas.IsQuotientRightMonodromy (𝟭 C) i (𝟙 F) X (R X)),
      ∀ k : Fin (n + 1), let e := eqToHom (ComplementaryLemmas.listTensorPow_eq F (n + 1))
        zA hΩ T.hom k ≫ e = e ≫ (A k).hom ∧ zB S T.hom k ≫ e = e ≫ (B k).hom ∧
          zD T.hom k ≫ e = e ≫ (D k).hom ∧ zE hR (𝟙_ C) T.hom k ≫ e = e ≫ (E k).hom :=
  ComplementaryLemmas.exists_eq_of_isCycleOperators hθ h

open TensorCat TensorCat.VecG Lyubashenko.Graded StatementNotions in
attribute [local instance] fact_prime_thirteen in
/-- The modular category of `ℤ/3` over `ℤ/13`, with the cube root of unity `3`: on `F ⊗ F`, with the
basis `e_x ⊗ e_y`, the operator `z(a₁)` multiplies `e_x ⊗ e_y` by `3 ^ (x - y)²`.
Catches the double braiding of the two factors `F`, which is trivial here: then `z(a₁)` multiplies
`e₁ ⊗ e₁` by `9`.
Catalogue: qt-con-z-g-1-and-the-operators-z-ak-z-bk-z-dk-z-ek. -/
theorem zA_thirteen :
    zA (ComplementaryLemmas.isQuotientMonodromy_id.2 isCoendMonodromy_thirteen)
      (coendTwistIso cyclicThirteen).hom (⟨1, by decide⟩ : Fin 2) =
        (diagonalThirteen fun x y => (x - y) ^ 2).hom :=
  congrArg Iso.hom atPair_twist

end Official

section Projective

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  {k : Type w} [Field k] [Linear k C] {G : Type*} [Group G] {n : ℕ}

/-- Non-instance: `Z(1)` kills no nonzero vector, so the zero family is never a projective
representation on a nonzero space. Catches dropping the law `Z(1) = c^m`.
Catalogue: qt-con-representation-operators-z-h-of-mg-n-on-hom-x1-xn-f-g. -/
theorem ProjectiveHomRep.op_one_ne_zero {p : G →* Equiv.Perm (Fin n)} {Y : C} {c : kˣ}
    (R : ProjectiveHomRep k p Y c) (X : Fin n → C) (e : X = X ∘ (p 1).symm)
    (φ : listTensorCap (List.ofFn X) (𝟙_ C) ⟶ Y) (hφ : φ ≠ 0) : R.op 1 X X e φ ≠ 0 := by
  obtain ⟨m, hm⟩ := R.map_one
  rw [hm X e, LinearMap.smul_apply, LinearMap.id_apply]
  exact smul_ne_zero (Units.ne_zero _) hφ

/-- Every `Z(h)` is invertible up to the ambiguity: `Z(h⁻¹) Z(h) = c^m` (characterisation item 2).
Catches a `Z(1)` whose exponent depends on the labels.
Catalogue: qt-con-representation-operators-z-h-of-mg-n-on-hom-x1-xn-f-g. -/
theorem ProjectiveHomRep.op_inv_comp {p : G →* Equiv.Perm (Fin n)} {Y : C} {c : kˣ}
    (R : ProjectiveHomRep k p Y c) (h : G) (X X' : Fin n → C) (e' : X' = X ∘ (p h).symm)
    (e : X = X' ∘ (p h⁻¹).symm) :
    ∃ m : ℤ, R.op h⁻¹ X' X e ∘ₗ R.op h X X' e' = ((c ^ m : kˣ) : k) • LinearMap.id := by
  have key : ∀ (g : G) (_ : g = 1) (e₀ : X = X ∘ (p g).symm),
      ∃ m : ℤ, R.op g X X e₀ = ((c ^ m : kˣ) : k) • LinearMap.id := by
    rintro g rfl e₀
    exact R.map_one.imp fun _ H => H X e₀
  have e'' : X = X ∘ (p (h⁻¹ * h)).symm := by rw [inv_mul_cancel, map_one]; rfl
  obtain ⟨m₁, hm₁⟩ := (R.map_mul h⁻¹ h).imp fun _ H => H X X' X e' e e''
  obtain ⟨m₂, hm₂⟩ := key _ (inv_mul_cancel h) e''
  refine ⟨-m₁ + m₂, ?_⟩
  rw [hm₂] at hm₁
  calc R.op h⁻¹ X' X e ∘ₗ R.op h X X' e'
      = ((c ^ (-m₁) : kˣ) : k) • (((c ^ m₁ : kˣ) : k) •
          (R.op h⁻¹ X' X e ∘ₗ R.op h X X' e')) := by
        rw [smul_smul, ← Units.val_mul, ← zpow_add]
        simp only [neg_add_cancel, zpow_ofNat, pow_zero, Units.val_one, one_smul]
    _ = _ := by rw [← hm₁, smul_smul, ← Units.val_mul, ← zpow_add]

/-- For the trivial hole permutation the constant family `Z(h) = c` is a projective
representation, with `Z(1) = c` and cocycle `Z(h h') = c⁻¹ Z(h) Z(h')`. Catches a definition without
the ambiguity (a genuine representation), which forces `c = c²`.
Catalogue: qt-con-representation-operators-z-h-of-mg-n-on-hom-x1-xn-f-g. -/
theorem exists_const_projectiveHomRep (Y : C) (c : kˣ) :
    ∃ R : ProjectiveHomRep k (1 : G →* Equiv.Perm (Fin n)) Y c,
      ∀ X e, R.op 1 X X e = (c : k) • LinearMap.id := by
  have hX : ∀ (h : G) (X X' : Fin n → C),
      X' = X ∘ ((1 : G →* Equiv.Perm (Fin n)) h).symm →
        listTensorCap (List.ofFn X') (𝟙_ C) = listTensorCap (List.ofFn X) (𝟙_ C) := by
    intro h X X' e; subst e; rfl
  refine ⟨⟨fun h X X' e => (c : k) • Linear.leftComp k Y (eqToHom (hX h X X' e)), ?_, ?_⟩, ?_⟩
  · refine ⟨1, fun X e => ?_⟩
    ext φ
    simp only [eqToHom_refl, LinearMap.smul_apply, Linear.leftComp_apply, Category.id_comp,
      zpow_ofNat, pow_one, LinearMap.id_coe, id_eq]
  · intro h h'
    refine ⟨-1, fun X X' X'' e' e e'' => ?_⟩
    ext φ
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, Linear.leftComp_apply,
      Linear.comp_smul, smul_smul, eqToHom_trans_assoc]
    congr 1
    simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, pow_one, Units.val_inv_eq_inv_val, ne_eq,
      Units.ne_zero, not_false_eq_true, inv_mul_cancel_left₀]
  · intro X e
    ext φ
    simp only [eqToHom_refl, LinearMap.smul_apply, Linear.leftComp_apply, Category.id_comp,
      LinearMap.id_coe, id_eq]

omit [Field k] [Linear k C] in
/-- Non-instance: with `c = 1` the ambiguity is trivial, so `Z(1) = 2` is excluded (the scalars are
powers of `c`, not arbitrary units). Catches an ambiguity by all of `kˣ` (a `PGL` representation).
Catalogue: qt-con-representation-operators-z-h-of-mg-n-on-hom-x1-xn-f-g. -/
theorem ProjectiveHomRep.op_one_ne_two_smul [Linear ℚ C] {p : G →* Equiv.Perm (Fin n)} {Y : C}
    (R : ProjectiveHomRep ℚ p Y 1) (X : Fin n → C) (e : X = X ∘ (p 1).symm)
    (φ : listTensorCap (List.ofFn X) (𝟙_ C) ⟶ Y) (hφ : φ ≠ 0) :
    R.op 1 X X e ≠ (2 : ℚ) • LinearMap.id := by
  obtain ⟨m, hm⟩ := R.map_one
  intro h2
  have h3 := LinearMap.congr_fun ((hm X e).symm.trans h2) φ
  simp only [one_zpow, Units.val_one, one_smul, LinearMap.smul_apply, LinearMap.id_apply] at h3
  have h4 : ((2 : ℚ) - 1) • φ = 0 := by rw [sub_smul, ← h3, one_smul, sub_self]
  norm_num at h4
  exact hφ h4

end Projective

section SwapModel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- `X₁ ⊗ ⋯ ⊗ Xₙ` for a label function `X : Fin n → C`. -/
abbrev capOf {n : ℕ} (X : Fin n → C) : C := listTensorCap (List.ofFn X) (𝟙_ C)

/-- The hole permutation of `M_{0,2} → S₂`, taken as `S₂ → S₂`, the identity. -/
abbrev permTwo : Equiv.Perm (Fin 2) →* Equiv.Perm (Fin 2) := MonoidHom.id _

/-- Each element of `S₂` is `1` or the transposition `(0 1)`. -/
theorem perm_fin_two (h : Equiv.Perm (Fin 2)) : h = 1 ∨ h = Equiv.swap 0 1 := by
  have h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases h2 (h 0) with h0 | h0 <;> rcases h2 (h 1) with h1 | h1
  · exact absurd (h.injective (h0.trans h1.symm)) (by decide)
  · left; ext i; rcases h2 i with rfl | rfl <;> simp [h0, h1]
  · right; ext i; rcases h2 i with rfl | rfl <;> simp [h0, h1]
  · exact absurd (h.injective (h0.trans h1.symm)) (by decide)

theorem perm_eq_one_of_apply_zero (h : Equiv.Perm (Fin 2)) (h0 : h 0 = 0) : h = 1 :=
  (perm_fin_two h).resolve_right fun hs => by subst hs; exact absurd h0 (by decide)

theorem perm_eq_swap_of_apply_zero_ne (h : Equiv.Perm (Fin 2)) (h0 : h 0 ≠ 0) :
    h = Equiv.swap 0 1 :=
  (perm_fin_two h).resolve_left fun h1 => h0 (by subst h1; rfl)

omit [SymmetricCategory C] in
theorem capOf_two (X : Fin 2 → C) : capOf X = X 0 ⊗ (X 1 ⊗ 𝟙_ C) := rfl

omit [SymmetricCategory C] in
theorem capOf_comp_one (X : Fin 2 → C) (h : Equiv.Perm (Fin 2)) (h0 : h 0 = 0) :
    capOf (X ∘ (permTwo h).symm) = capOf X := by
  obtain rfl := perm_eq_one_of_apply_zero h h0
  rfl

omit [SymmetricCategory C] in
theorem capOf_comp_swap (X : Fin 2 → C) (h : Equiv.Perm (Fin 2)) (h0 : h 0 ≠ 0) :
    capOf (X ∘ (permTwo h).symm) = X 1 ⊗ (X 0 ⊗ 𝟙_ C) := by
  obtain rfl := perm_eq_swap_of_apply_zero_ne h h0
  rfl

/-- The factor swap `A ⊗ (B ⊗ 𝟙) ⟶ B ⊗ (A ⊗ 𝟙)` by the braiding `c_{A,B}`: the morphism of
`Z(ω₁) = Hom(c_{X₂,X₁} ⊗ 1, Y)` on the argument side (`A = X₂`, `B = X₁`). -/
def swapMor (A B : C) : A ⊗ (B ⊗ 𝟙_ C) ⟶ B ⊗ (A ⊗ 𝟙_ C) :=
  (α_ A B (𝟙_ C)).inv ≫ (β_ A B).hom ▷ 𝟙_ C ≫ (α_ B A (𝟙_ C)).hom

/-- In a symmetric category the swap squares to the identity (`ω₁² = 1` in `S₂`). -/
theorem swapMor_swapMor (A B : C) : swapMor A B ≫ swapMor B A = 𝟙 _ := by
  simp only [swapMor, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
    SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- `swapMor` is the module's `Z(ω₁)` on the pair of holes: `holeBraidOp [] X₁ X₂ []`. -/
theorem swapMor_comp_eq_holeBraidOp [BalancedCategory C] (X : Fin 2 → C) {P : C}
    (φ : X 0 ⊗ (X 1 ⊗ 𝟙_ C) ⟶ P) : swapMor (X 1) (X 0) ≫ φ = holeBraidOp [] (X 0) (X 1) [] φ :=
  rfl

/-- `Z(h)` on the argument side: the identity for `h = 1`, the braiding swap for the transposition,
transported along `X' = X ∘ p(h)⁻¹`. -/
def permMor (h : Equiv.Perm (Fin 2)) (X X' : Fin 2 → C) (e : X' = X ∘ (permTwo h).symm) :
    capOf X' ⟶ capOf X :=
  eqToHom (congrArg capOf e) ≫
    if h0 : h 0 = 0 then eqToHom (capOf_comp_one X h h0)
    else eqToHom (capOf_comp_swap X h h0) ≫ swapMor (X 1) (X 0) ≫ eqToHom (capOf_two X).symm

/-- `Z(h h') = Z(h) Z(h')` on the argument side (no multiplier): the four cases of `S₂ × S₂`,
each a definitional unfolding followed by `c_{X₂,X₁} c_{X₁,X₂} = 1`. -/
theorem permMor_mul (h h' : Equiv.Perm (Fin 2)) (X X' X'' : Fin 2 → C)
    (e' : X' = X ∘ (permTwo h').symm) (e : X'' = X' ∘ (permTwo h).symm)
    (e'' : X'' = X ∘ (permTwo (h * h')).symm) :
    permMor (h * h') X X'' e'' = permMor h X' X'' e ≫ permMor h' X X' e' := by
  subst e' e
  rcases perm_fin_two h with rfl | rfl <;> rcases perm_fin_two h' with rfl | rfl
  · change 𝟙 _ ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _)
    simp
  · change 𝟙 _ ≫ (𝟙 _ ≫ swapMor (X 1) (X 0) ≫ 𝟙 _) =
      (𝟙 _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ (𝟙 _ ≫ swapMor (X 1) (X 0) ≫ 𝟙 _))
    simp
  · change 𝟙 _ ≫ (𝟙 _ ≫ swapMor (X 1) (X 0) ≫ 𝟙 _) =
      (𝟙 _ ≫ (𝟙 _ ≫ swapMor (X 1) (X 0) ≫ 𝟙 _)) ≫ (𝟙 _ ≫ 𝟙 _)
    simp
  · change 𝟙 _ ≫ 𝟙 _ =
      (𝟙 _ ≫ (𝟙 _ ≫ swapMor (X 0) (X 1) ≫ 𝟙 _)) ≫ (𝟙 _ ≫ (𝟙 _ ≫ swapMor (X 1) (X 0) ≫ 𝟙 _))
    simp [swapMor_swapMor]

/-- `Z(1)` on the argument side is the identity. -/
theorem permMor_one (X : Fin 2 → C) (e : X = X ∘ (permTwo 1).symm) : permMor 1 X X e = 𝟙 _ := by
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  simp

variable [Preadditive C] {k : Type w} [Field k] [Linear k C]

/-- The representation of `S₂ = M_{0,2}/⟨R₁, R₂⟩` on `Hom(X₁ ⊗ X₂, Y)` by
`Z(ω₁) = Hom(c_{X₂,X₁}, Y)` in a symmetric `k`-linear monoidal category: a `ProjectiveHomRep`
whose multipliers are all `c^0`, so that it is a genuine linear action (§6.2). -/
def swapHomRep (Y : C) (c : kˣ) : ProjectiveHomRep k permTwo Y c where
  op h X X' e := Linear.leftComp k Y (permMor h X X' e)
  map_one := ⟨0, fun X e => by
    ext φ
    simp only [Linear.leftComp_apply, LinearMap.id_apply, zpow_zero, Units.val_one, one_smul,
      permMor_one, Category.id_comp]⟩
  map_mul h h' := ⟨0, fun X X' X'' e' e e'' => by
    ext φ
    simp only [Linear.leftComp_apply, LinearMap.comp_apply, zpow_zero, Units.val_one, one_smul,
      permMor_mul h h' X X' X'' e' e e'', Category.assoc]⟩

/-- On constant labels `X₁ = X₂ = V` the generator acts by precomposition with the swap
`c_{V,V}` (with its unit bookkeeping). -/
theorem swapHomRep_op_swap_const (Y : C) (c : kˣ) (V : C) (φ : V ⊗ (V ⊗ 𝟙_ C) ⟶ Y) :
    (swapHomRep (k := k) Y c).op (Equiv.swap 0 1) (fun _ => V) (fun _ => V) rfl φ =
      swapMor V V ≫ φ := by
  change (𝟙 _ ≫ (𝟙 _ ≫ swapMor V V ≫ 𝟙 _)) ≫ φ = swapMor V V ≫ φ
  simp

end SwapModel

section VecModel

/-- `ℚ²`, the rank-2 test object. -/
abbrev VecTwo : ModuleCat.{0} ℚ := ModuleCat.of ℚ (Fin 2 → ℚ)

/-- The model: `S₂ = M_{0,2}/⟨R₁, R₂⟩` acting on `Hom(X₁ ⊗ X₂, 𝟙)` in `Vec_ℚ` by
`Z(ω₁) = Hom(c_{X₂,X₁}, 𝟙)` (§6.2, `n = 2`, `I = 𝟙`), the hole permutation `p = id` on `S₂`, no
multiplier (`c = 1`, every exponent `m = 0`). On constant labels `Z(ω₁)` is precomposition with the
swap `c_{V,V}` (`swapHomRep_op_swap_const`). -/
def swapHomRepVec : ProjectiveHomRep ℚ permTwo (𝟙_ (ModuleCat.{0} ℚ)) 1 :=
  swapHomRep (k := ℚ) (𝟙_ (ModuleCat.{0} ℚ)) 1

end VecModel

section VecModelNontrivial

/-- The model `swapHomRepVec` is not a trivial representation: on the labels `X₁ = X₂ = ℚ²` the
generator `Z(ω₁)` is not the identity of `Hom(ℚ² ⊗ ℚ², 𝟙)`; the form `x ⊗ y ↦ x₀ y₁` is moved by
the swap `c_{ℚ²,ℚ²}` (it takes the value `1` on `e₀ ⊗ e₁` and its swap takes `0`).
Catalogue: qt-con-representation-operators-z-h-of-mg-n-on-hom-x1-xn-f-g. -/
theorem swapHomRepVec_op_swap_ne_id :
    swapHomRepVec.op (Equiv.swap 0 1) (fun _ => VecTwo) (fun _ => VecTwo) rfl ≠ LinearMap.id := by
  intro h
  let φ : VecTwo ⊗ (VecTwo ⊗ 𝟙_ (ModuleCat.{0} ℚ)) ⟶ 𝟙_ (ModuleCat.{0} ℚ) :=
    VecTwo ◁ (ρ_ VecTwo).hom ≫ ModuleCat.ofHom (TensorProduct.lift
      ((LinearMap.lsmul ℚ ℚ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 1)))
  have h1 : swapMor VecTwo VecTwo ≫ φ = φ :=
    (swapHomRep_op_swap_const (k := ℚ) (𝟙_ (ModuleCat.{0} ℚ)) 1 VecTwo φ).symm.trans
      (LinearMap.congr_fun h φ)
  have h2 : (Pi.single 1 1 : Fin 2 → ℚ) 0 • ((1 : ℚ) • (Pi.single 0 1 : Fin 2 → ℚ)) 1 =
      (Pi.single 0 1 : Fin 2 → ℚ) 0 • ((1 : ℚ) • (Pi.single 1 1 : Fin 2 → ℚ)) 1 :=
    congrArg (fun ψ : VecTwo ⊗ (VecTwo ⊗ 𝟙_ (ModuleCat.{0} ℚ)) ⟶ 𝟙_ (ModuleCat.{0} ℚ) =>
      ψ ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] ((Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (1 : ℚ)))) h1
  norm_num [Pi.single_apply] at h2

end VecModelNontrivial

end CategoryTheory.MappingClassRep.Sanity

end
