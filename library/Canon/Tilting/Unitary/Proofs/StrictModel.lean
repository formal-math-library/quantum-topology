/-
The C*-model of the category of a quantum group at exp(πi/l): proof.
-/
import Canon.Bridge.Proofs.QuantumGroup.UnitaryModel
import Canon.Bridge.Proofs.TensorCat.Unitary
import Canon.Lemmas.TensorCat.CStar.StrictModel
import Canon.ReshetikhinTuraev.Tilting.Proofs.LevelQuotient
import Canon.Tilting.Unitary.Proofs.Positive

/-!
# The quantum group category at `exp(πi/l)` is a C*-fusion category: proof

The proof of `Tilting.exists_strict_cstar_model`.  The work is in

* `Canon.Bridge.Proofs.QuantumGroup.UnitaryModel`: the category of a level is equivalent to a
  unitary modular category;
* `Canon.Lemmas.TensorCat.CStar.StrictModel`: a pivotal fusion category with positive dimensions
  which is equivalent to a unitary one has a strict C*-model with positive trace forms;
* `Canon.Tilting.Unitary.Proofs.Positive`: the dimensions at `exp(πi/l)` are positive.
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory TensorCat

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)

set_option maxHeartbeats 800000 in
-- unification across the bundled category of the quantum group is expensive
/-- **Quantum group fusion categories at `q = exp(πi/l)` are C*-fusion categories.**

Route: the source only cites the theorem of Wenzl.  At the level `k = l / m - h^∨` the quotient is
braided equivalent to a unitary modular category (`Tilting.exists_equivalence_levelCategory`), whose
dagger is multiplied by signs (`TensorCat.exists_isUnitaryModular_of_other`); its signed words are
the strict model (`TensorCat.exists_strict_cstar_model_of_equivalence`).  That category is unitary
as in Wenzl's proof (`Canon.LusztigSpecialisation.exists_levelCategory_isUnitary`), where the
results that he cites are as follows.  Tensor products of tilting modules are tilting modules
(`Tilting.isMonoidal_isTilting_of_isFiniteType`).  The Weyl modules of the alcove are simple tilting
modules (`Canon.LusztigSpecialisation.isSimpleModule_weylModule_levelRoot`) and the simple objects
of the quotient (`Canon.LusztigSpecialisation.isSplittingFamily_alcove`); each of them lies in the
product of a smaller one with a generating module
(`Canon.LusztigSpecialisation.exists_hom_tensor_generator_formed`); the form on such a product,
twisted by the R-matrix, is non-negative on singular vectors, by continuity in `q` from `q = 1`
(`Canon.LusztigSpecialisation.conj_twistPhase_mul_weylPairForm_nonneg`).  Departure: products of two
modules take the place of paths of tensor powers, so the bases of Kashiwara and Lusztig are not
used.  The trace of the quotient is cyclic and positive at the identities of the simple objects,
hence gives positive definite Hermitian forms in every semisimple C*-category equivalent to it
(`Tilting.exists_dagger_forms_positive_proved`). -/
theorem exists_strict_cstar_model_proved (hC : C.IsSimple) (l : ℕ) (hd : C.lacingNumber ∣ l)
    (hl : C.dualCoxeterNumber < l / C.lacingNumber) (q : ℂˣ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / l)) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, isTilting C q M → isTilting C q Mᘁ))
      (_ : (isTilting C q).IsMonoidal),
      (∀ (X Y : (isTilting C q).FullSubcategory) (f : X ⟶ Y),
        f ∈ (TensorIdeal.negligible ℂ (isTilting C q).FullSubcategory).hom X Y ↔
          ∀ h : Y ⟶ X, PivotalCategoryB.rightTrace (f ≫ h) = 0) ∧
      TensorCat.IsFusion ℂ (TensorIdeal.negligible ℂ (isTilting C q).FullSubcategory).Quotient ∧
      ∃ (D : Type 1) (_ : Category.{0} D) (_ : Preadditive D) (_ : Linear ℂ D)
        (_ : MonoidalCategory D) (_ : Bicategory.Strict (MonoidalSingleObj D))
        (_ : TensorCat.IsFusion ℂ D) (_ : TensorCat.DaggerCategory D)
        (E : (TensorIdeal.negligible ℂ (isTilting C q).FullSubcategory).Quotient ≌ D)
        (_ : E.functor.Monoidal),
        E.functor.Additive ∧ E.functor.Linear ℂ ∧ TensorCat.IsUnitaryFusion D ∧
        ∀ X Y : D,
          (∀ f h : X ⟶ Y, ∃ a : ℂ,
            PivotalCategoryB.rightTrace
              (E.inverse.map (f ≫ TensorCat.DaggerCategory.dagger h)) = a • 𝟙 _ ∧
            PivotalCategoryB.rightTrace
              (E.inverse.map (h ≫ TensorCat.DaggerCategory.dagger f)) =
                starRingEnd ℂ a • 𝟙 _) ∧
          ∀ f : X ⟶ Y, f ≠ 0 → ∃ r : ℝ, 0 < r ∧
            PivotalCategoryB.rightTrace
              (E.inverse.map (f ≫ TensorCat.DaggerCategory.dagger f)) = (r : ℂ) • 𝟙 _ := by
  have : Fact C.IsFiniteType := ⟨hC.1⟩
  obtain ⟨_, _, hmem, dQ, hdQ⟩ := exists_dagger_forms_positive_proved C hC l hd hl.le q hq
  obtain ⟨κ, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left κ hC.lacingNumber_pos] at hl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hl
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℂˣ,
      (s : ℂ) = Complex.exp (Real.pi * Complex.I /
        (C.rootLengthRatio * (((k + 1 : ℕ) : ℂ) + C.dualCoxeterNumber) * C.index)) ∧
        s ^ C.index = q := by
    refine ⟨Units.mk0 _ (Complex.exp_ne_zero _), rfl, Units.ext ?_⟩
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Complex.exp_int_mul, hq]
    congr 1
    have : (C.index : ℂ) ≠ 0 := Int.cast_ne_zero.2 (C.index_pos hC.1).ne'
    have := hC.lacingNumber_pos
    rw [show C.rootLengthRatio = C.lacingNumber from rfl]
    push_cast
    field_simp
    ring
  obtain ⟨_, _, br, θ, hβ, hθ, -, hsph, -, hfus, -⟩ :=
    ReshetikhinTuraev.exists_isModular_levelQuotient C hC (k + 1) s hs
  have hrib : IsRibbonStructure C s (fun X Y => β_ X Y) θ :=
    (isRibbonStructure_iff_forall_isLongestWord C s).2
    fun w hw X Y => ⟨hβ w hw X Y, hθ w hw X⟩
  obtain ⟨U, _, _, _, _, _, _, _, _, _, _, F, _, ⟨S⟩, -, _, _, _⟩ :=
    exists_equivalence_levelCategory hC (k + 1) hs hrib
  let _ : IsFusion ℂ U := IsFusion.of_otherFusionCategory ℂ U
  obtain ⟨_, _⟩ := exists_isUnitaryModular_of_other S
  refine ⟨inferInstance, inferInstance, hmem, hfus,
    exists_strict_cstar_model_of_equivalence F fun X hX => ?_⟩
  obtain ⟨r, hr, er⟩ := (hdQ X X).2 (𝟙 X) hX
  rw [DaggerCategory.dagger_id, Category.comp_id] at er
  exact ⟨r, hr, er⟩

end Tilting
