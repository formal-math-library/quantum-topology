/-
Quantum group categories at exp(πi/l) are unitary modular: proof.
-/
import Canon.Bridge.Proofs.QuantumGroup.UnitaryModel
import Canon.Bridge.Proofs.TensorCat.PositiveTwist
import Canon.Bridge.Proofs.TensorCat.Unitary
import Canon.Lemmas.StatementNotions.UnitaryModel.LevelTwist
import Canon.Lemmas.StatementNotions.UnitaryModel.Spherical
import Canon.ReshetikhinTuraev.Tilting.Proofs.LevelQuotient
import Canon.Tilting.Category.Proofs.Fusion
import Canon.Tilting.Unitary.Proofs.Positive

/-!
# Quantum group categories at `exp(πi/l)` are unitary modular: proof

The proof of `Tilting.exists_isUnitaryModular`.  The work is in

* `Canon.ReshetikhinTuraev.Tilting.Proofs.LevelQuotient`, `Canon.Tilting.Category.Proofs.Fusion`:
  the modular quotient and its simple objects;
* `Canon.Lemmas.StatementNotions.UnitaryModel.LevelTwist`: the twist on the simple tilting modules
  and on those of the alcove;
* `Canon.Bridge.Proofs.QuantumGroup.UnitaryModel`: the unitary model with the same twist;
* `Canon.Lemmas.StatementNotions.UnitaryModel.Spherical`: the model made to lie strictly over the
  quotient, with its canonical spherical structure.

## Main results

* `Tilting.exists_isUnitaryModular_proved`.
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory TensorCat

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)

set_option maxHeartbeats 2500000 in
-- unification across the bundled category of the quantum group is expensive
/-- **Quantum group categories at `q = exp(πi/ℓ)` are unitary modular.**

Route: modularity, the simple objects and their twists are those of the quotient of the tilting
modules at the level `k = ℓ / m - h^∨` (`ReshetikhinTuraev.exists_isModular_levelQuotient`). The
unitary structure is that of a unitary modular category equivalent to the quotient with its
braiding and twist (`Tilting.exists_ribbonEquivalence_levelCategory`), its dagger multiplied by
signs (`TensorCat.exists_isUnitaryModular_of_other`). Its objects are then replaced by the objects
of the quotient with a presentation by the model, and its duals by standard solutions of the
conjugate equations (`StatementNotions.UnitaryModel.exists_sphericalModel_surjective`): the model lies
strictly over the quotient, and its ribbon structure, the one with positive dimensions, gives the
canonical spherical structure. It preserves the trace because the dimensions of the quotient are
positive too (`Tilting.exists_dagger_forms_positive_proved`). The model is unitary as in Wenzl's
proof (`Canon.LusztigSpecialisation.exists_levelCategory_isUnitary`): by deformation from `q = 1`
the forms are positive on singular vectors of products with generating modules
(`Canon.LusztigSpecialisation.conj_twistPhase_mul_weylPairForm_nonneg`). Departure: the generators
are those of the minuscule weights and of the highest short root, for every type, and products of
two modules are enough, not paths of tensor powers. -/
theorem exists_isUnitaryModular_proved (hC : C.IsSimple) (l : ℕ) (hd : C.lacingNumber ∣ l)
    (hl : C.dualCoxeterNumber < l / C.lacingNumber) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (l * C.index))) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, isTilting C (s ^ C.index) M → isTilting C (s ^ C.index) Mᘁ))
      (_ : (isTilting C (s ^ C.index)).IsMonoidal)
      (_ : BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory)
      (θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
        𝟭 (isTilting C (s ^ C.index)).FullSubcategory),
      IsRibbonStructure C s (fun X Y => β_ X Y) θ ∧ TensorCat.IsRibbon θ ∧
      (∀ (x : I → ℤ) (T : (isTilting C (s ^ C.index)).FullSubcategory), Simple T.obj →
        IsIndecomposableTilting C (s ^ C.index) x T.obj →
          θ.hom.app T =
            Complex.exp (Real.pi * Complex.I * (C.weightForm x (x + 2 • C.rho) : ℂ) / l) • 𝟙 T) ∧
      (∀ (X Y : (isTilting C (s ^ C.index)).FullSubcategory) (f : X ⟶ Y),
        f ∈ (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).hom X Y ↔
          ∀ h : Y ⟶ X, PivotalCategoryB.rightTrace (h ≫ f) = 0) ∧
      C.alcove l = C.levelWeights (l / C.lacingNumber - C.dualCoxeterNumber) ∧
      let N := TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory
      let V := N.quotientMonoidalFunctor.1.obj
      (∀ x ∈ C.alcove l,
        (∃ T : (isTilting C (s ^ C.index)).FullSubcategory,
          IsIndecomposableTilting C (s ^ C.index) x T.obj) ∧
        ∀ T : (isTilting C (s ^ C.index)).FullSubcategory,
          IsIndecomposableTilting C (s ^ C.index) x T.obj →
            Simple (V T) ∧
            (TensorIdeal.Quotient.natIsoId N θ).hom.app (V T) =
              Complex.exp (Real.pi * Complex.I * (C.weightForm x (x + 2 • C.rho) : ℂ) / l) •
                𝟙 (V T)) ∧
      (∀ x ∈ C.alcove l, ∀ y ∈ C.alcove l,
        ∀ T T' : (isTilting C (s ^ C.index)).FullSubcategory,
        IsIndecomposableTilting C (s ^ C.index) x T.obj →
        IsIndecomposableTilting C (s ^ C.index) y T'.obj →
        (Nonempty (V T ≅ V T') ↔
          x = y)) ∧
      (∀ X : N.Quotient, Simple X → ∃ x ∈ C.alcove l,
        ∃ T : (isTilting C (s ^ C.index)).FullSubcategory,
          IsIndecomposableTilting C (s ^ C.index) x T.obj ∧
          Nonempty (X ≅ V T)) ∧
      TensorCat.IsModular ℂ (TensorIdeal.Quotient.natIsoId N θ) ∧
      TensorCat.IsFusion ℂ N.Quotient ∧
      ∃ (U : Type 1) (_ : Category.{0} U) (_ : Preadditive U) (_ : Linear ℂ U)
        (_ : MonoidalCategory U) (_ : BraidedCategory U) (_ : RightRigidCategory U)
        (_ : PivotalCategoryB U) (_ : TensorCat.IsFusion ℂ U) (_ : TensorCat.DaggerCategory U)
        (η : 𝟭 U ≅ 𝟭 U) (F : U ⥤ N.Quotient) (_ : F.Braided),
        (F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ ∧ Function.Surjective F.obj ∧
          Functor.Monoidal.IsStrict F ∧
          TensorCat.IsRibbonFunctor F η (TensorIdeal.Quotient.natIsoId N θ) ∧
          ∀ (X : U) (f : X ⟶ X) (a : ℂ), PivotalCategoryB.rightTrace f = a • 𝟙 (𝟙_ U) ↔
            PivotalCategoryB.rightTrace (F.map f) = a • 𝟙 (𝟙_ N.Quotient)) ∧
        TensorCat.IsUnitaryModular U ∧
        (∀ X : U, TensorCat.DaggerCategory.dagger (η.hom.app X) = η.inv.app X) ∧
        (∀ (X Y : U) (f : X ⟶ Y), f ≠ 0 → ∃ r : ℝ, 0 < r ∧
          PivotalCategoryB.rightTrace (f ≫ TensorCat.DaggerCategory.dagger f) =
            (r : ℂ) • 𝟙 (𝟙_ U)) ∧
        (∀ X : U, ∃ d : ℝ, (0 < d ∨ Limits.IsZero X) ∧ TensorCat.IsUnitaryDim X d ∧
          TensorCat.ribbonDim η X = (d : ℂ) • 𝟙 (𝟙_ U)) ∧
        TensorCat.IsUnitarySphericalFusion U ∧
        ∀ X : U, (PivotalCategoryB.pivotalIso X).hom =
          η.hom.app X ≫ TensorCat.drinfeldMorphism X := by
  have : Fact C.IsFiniteType := ⟨hC.1⟩
  obtain ⟨κ, rfl⟩ := hd
  have hm := hC.lacingNumber_pos
  rw [Nat.mul_div_cancel_left κ hm] at hl
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hl
  set k := n + 1 with hk
  have hκ : C.dualCoxeterNumber + n + 1 = k + C.dualCoxeterNumber := by omega
  rw [hκ] at hs ⊢
  have hs' : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber : ℕ) * C.index)) := by
    rw [hs]; push_cast; ring_nf
  have hsR : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.rootLengthRatio * (k + C.dualCoxeterNumber) * C.index)) := by
    rw [hs', Nat.cast_add]; rfl
  obtain ⟨_, _, br, θ, hβ, hθ, hR, hsph, hmod, hfus, -⟩ :=
    ReshetikhinTuraev.exists_isModular_levelQuotient C hC k s hsR
  have hrib : IsRibbonStructure C s (fun X Y => β_ X Y) θ :=
    (isRibbonStructure_iff_forall_isLongestWord C s).2
    fun w hw X Y => ⟨hβ w hw X Y, hθ w hw X⟩
  have hord := (orderOf_of_eq_exp C hC (Nat.le_add_left _ k) hs').2
  obtain ⟨_, _, hsphT, _, _, h1, h2, h3⟩ := isFusion_quotient_negligible_proved C hC
    (s ^ C.index) (isOfFinOrder_zpow_index_of_eq_exp hC (Nat.le_add_left _ k) hs')
    (fun h => absurd (hord ▸ dvd_mul_right _ _) h)
    (fun _ => by rw [hord, Nat.mul_div_cancel_left _ hm]; exact Nat.le_add_left _ k)
  rw [hord] at h1 h2 h3
  refine ⟨inferInstance, inferInstance, br, θ, hrib, hR, fun x T h hT =>
    StatementNotions.UnitaryModel.twist_app_of_simple hC hs hrib h hT, fun X Y f => ?_, ?_, ?_⟩
  · rw [TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero f]
    refine forall_congr' fun h => ?_
    rw [IsSpherical.leftTrace_eq_rightTrace, PivotalCategoryB.rightTrace_comp_comm]
  · rw [Nat.mul_div_cancel_left _ hm, Nat.add_sub_cancel]
    exact alcove_lacingNumber_mul_eq_levelWeights C hC k
  obtain ⟨U, _, _, _, _, _, _, _, _, _, _, F, _, ⟨S⟩, hpos, hF, hFa, hFl, hFθ⟩ :=
    exists_ribbonEquivalence_levelCategory hC k hsR hrib
  suffices htw : ∀ x ∈ C.alcove (C.lacingNumber * (k + C.dualCoxeterNumber)),
      ∀ T : (isTilting C (s ^ C.index)).FullSubcategory,
        IsIndecomposableTilting C (s ^ C.index) x T.obj →
        (TensorIdeal.Quotient.natIsoId (TensorIdeal.negligible ℂ
            (isTilting C (s ^ C.index)).FullSubcategory) θ).hom.app
          ((TensorIdeal.negligible ℂ
            (isTilting C (s ^ C.index)).FullSubcategory).quotientMonoidalFunctor.1.obj T) =
        Complex.exp (Real.pi * Complex.I * (C.weightForm x (x + 2 • C.rho) : ℂ) /
            (C.lacingNumber * (k + C.dualCoxeterNumber) : ℕ)) •
          𝟙 ((TensorIdeal.negligible ℂ
            (isTilting C (s ^ C.index)).FullSubcategory).quotientMonoidalFunctor.1.obj T) by
    refine ⟨fun x hx => ⟨(h1 x hx).1, fun T hT => ⟨(h1 x hx).2 T hT, htw x hx T hT⟩⟩,
      fun x hx y hy T T' hT hT' => ⟨h2 x hx y hy T T' hT hT', ?_⟩, h3, hmod, hfus, ?_⟩
    · rintro rfl
      obtain ⟨φ⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C (s ^ C.index) hC.1
        hT hT'
      exact ⟨(TensorIdeal.negligible ℂ
        (isTilting C (s ^ C.index)).FullSubcategory).quotientMonoidalFunctor.1.mapIso
          ((isTilting C (s ^ C.index)).isoMk φ)⟩
    · let _ : IsFusion ℂ U := IsFusion.of_otherFusionCategory ℂ U
      obtain ⟨_, _⟩ := exists_isUnitaryModular_of_other S
      refine StatementNotions.UnitaryModel.exists_sphericalModel_surjective F hFθ
        (isModular_of_otherModular ℂ) (isPositiveTwist_otherTwist hpos) fun X hX => ?_
      obtain ⟨_, _, -, dQ, hdQ⟩ := exists_dagger_forms_positive_proved C hC _
        (dvd_mul_right C.lacingNumber (k + C.dualCoxeterNumber))
        (by rw [Nat.mul_div_cancel_left _ hm]; exact Nat.le_add_left _ k) (s ^ C.index) (by
          have : (C.index : ℂ) ≠ 0 := Int.cast_ne_zero.2 (C.index_pos hC.1).ne'
          rw [Units.val_zpow_eq_zpow_val, hs, ← Complex.exp_int_mul]
          congr 1
          push_cast
          field_simp)
      obtain ⟨r, hr, er⟩ := (hdQ X X).2 (𝟙 X) hX
      rw [DaggerCategory.dagger_id, Category.comp_id] at er
      exact ⟨r, hr, er⟩
  intro x hx T hT
  refine (congrArg (TensorIdeal.negligible ℂ
    (isTilting C (s ^ C.index)).FullSubcategory).quotientFunctor.map
      (StatementNotions.UnitaryModel.twist_app_of_mem_alcove hC hs hrib (hord.symm ▸ hx) hT)).trans ?_
  exact ((TensorIdeal.negligible ℂ
    (isTilting C (s ^ C.index)).FullSubcategory).quotientFunctor.map_smul _ _).trans
      (congrArg _ (CategoryTheory.Functor.map_id _ _))

end Tilting
