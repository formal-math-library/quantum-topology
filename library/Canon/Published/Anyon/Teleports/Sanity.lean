import Canon.Published.Anyon.Teleports
import Canon.Lemmas.Anyon.TeleportAttempt
import Canon.Lemmas.TensorCat.Measurement.Loop

/-!
# Tests for anyonic teleportation

Forced measurement, which measures the two pairs alternately until the second one is in the vacuum,
teleports the state of every anyon in both directions.  A protocol that makes no measurement
teleports only if the charge has dimension one, which is not the case for the Fibonacci anyon, and a
protocol that never ends does not teleport.
-/

namespace Published.Anyon.TeleportsSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory _root_.Anyon
open TensorCat.Measurement (Carries IsMeasurement atFirst pairFirst)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a] (p : UnitaryDual a)

/-- The projection for the charge `c` of the pair `A B` or `B C`. -/
noncomputable def proj : Bool → SimpleClass C → (a ⊗ (p.dual ⊗ a) ⟶ a ⊗ (p.dual ⊗ a))
  | true, c => atFirst (chargeProj c (a ⊗ p.dual)) a
  | false, c => a ◁ chargeProj c (p.dual ⊗ a)

/-- A strand with a normalised pair at `A B` or `B C`. -/
noncomputable def pair : Bool → (a ⟶ a ⊗ (p.dual ⊗ a))
  | true => pairFirst p.unitPair a
  | false => (ρ_ a).inv ≫ a ◁ p.unitPair'

/-- The state `ψ` beside a pair. -/
theorem teleportState_eq (i : Bool) {t y : C} (ψ : t ⟶ y ⊗ a) :
    teleportState p i ψ = ψ ≫ y ◁ pair p i := by
  cases i <;> rfl

/-- A measurement acts by composition with a projection. -/
theorem teleportPairProj_eq (i : Bool) (c : SimpleClass C) {t y : C}
    (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) :
    teleportPairProj p i c φ = φ ≫ y ◁ proj p i c := by
  cases i <;> rfl

/-- The pairs are normalised. -/
theorem pair_isometry (i : Bool) : pair p i ≫ dagger (pair p i) = 𝟙 a := by
  cases i
  · exact pairBehind_isometry p.unitPair'_isometry a
  · exact pairFirst_isometry p.unitPair_isometry a

/-- The projections for the charges of a pair are orthogonal and add up to the identity. -/
theorem isMeasurement_proj [Fintype (SimpleClass C)] : IsMeasurement (proj p) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  refine ⟨fun i c => ?_, fun i c => ?_, fun i => ?_⟩
  · cases i
    · simp only [proj, IsUnitaryFusion.dagger_whiskerLeft, dagger_chargeProj]
    · simp only [proj, atFirst, dagger_comp, IsUnitaryFusion.dagger_whiskerRight,
        IsUnitaryFusion.dagger_associator, IsUnitaryFusion.dagger_associator_inv,
        dagger_chargeProj, Category.assoc]
  · cases i
    · simp only [proj, ← MonoidalCategory.whiskerLeft_comp, chargeProj_comp_self]
    · simp only [proj, atFirst, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
        chargeProj_comp_self]
  · cases i
    · simp only [proj, ← CategoryTheory.whiskerLeft_sum, sum_chargeProj,
        MonoidalCategory.whiskerLeft_id]
    · simp only [proj, atFirst, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
        ← CategoryTheory.sum_whiskerRight, sum_chargeProj, id_whiskerRight, Category.id_comp,
        Iso.inv_hom_id]

/-- The projection for the vacuum is that onto the normalised pair. -/
theorem proj_unit (i : Bool) :
    proj p i (SimpleClass.unit ℂ C) = dagger (pair p i) ≫ pair p i := by
  cases i
  · have : Simple p.dual := by
      let _ := p.exactPairing
      let _ := p.dualPairing
      exact IsMultitensor.simple_of_exactPairing ℂ a p.dual (h := inferInstance)
    exact (congrArg _ (chargeProj_unit_eq p.dualPairing p.unitPair'_isometry)).trans
      (dagger_pairBehind_comp p.unitPair' a).symm
  · exact atFirst_chargeProj_unit p

/-- The overlap of the two pairs. -/
theorem pair_overlap (i : Bool) :
    pair p i ≫ dagger (pair p !i) = ((p.dim⁻¹ : ℝ) : ℂ) • 𝟙 a := by
  have h : pair p true ≫ dagger (pair p false) = ((p.dim⁻¹ : ℝ) : ℂ) • 𝟙 a :=
    (pairFirst_comp_dagger_pairBehind p.unitPair p.unitPair').trans p.unitPair_snake
  cases i
  · have h1 := congrArg dagger h
    rwa [dagger_comp, dagger_dagger, dagger_smul, dagger_id, Complex.conj_ofReal] at h1
  · exact h

attribute [local instance] homNormedAddCommGroup homInnerProductSpace

open Classical in
/-- Forced measurement: the pairs `i` and `!i` are measured alternately, until the pair `!i` is in
the vacuum. -/
noncomputable def forced (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [IsFusion ℂ C] (i : Bool) : AdaptiveProtocol Bool (SimpleClass C) :=
  ⟨fun h => (Adaptive.alternate id (SimpleClass.unit ℂ C) h).map ![i, !i]⟩

/-- Example. Forced measurement teleports, in both directions. -/
theorem forced_teleports (i : Bool) : Teleports p (forced C i) i := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hm := isMeasurement_proj p
  have hfix : pair p (!i) ≫ proj p (!i) (SimpleClass.unit ℂ C) = pair p !i := by
    rw [proj_unit, ← Category.assoc, pair_isometry, Category.id_comp]
  have h1 : Carries (fun j : Fin 2 => proj p (![i, !i] j))
      (Adaptive.alternate id (SimpleClass.unit ℂ C)) (pair p i) (pair p !i) :=
    TensorCat.Measurement.carries_alternate
      ⟨fun j => hm.dagger_eq _, fun j => hm.comp_self _, fun j => hm.sum_eq _⟩
      (mem_reachSpace_of_comp_dagger' (P := fun j : Fin 2 => proj p (![i, !i] j)) hfix (j := 0)
        (proj_unit p i) (by simp [p.dim_pos.ne']) (pair_overlap p i))
      fun x => ⟨_, (congrArg (x ≫ ·) (proj_unit p !i)).trans (comp_dagger_comp_self _ x)⟩
  have h2 : Carries (proj p) (forced C i).next (pair p i) (pair p !i) := by
    have h := h1.map ![i, !i] (𝟙 _) (by simp [dagger_id]) (meas' := proj p) fun j c => by simp
    rwa [Category.comp_id, Category.comp_id] at h
  obtain ⟨c, hc⟩ := exists_factor_of_carries h2
  refine ⟨fun h => (c h).arg, fun y t _ ψ hψ => ?_⟩
  obtain ⟨B, h3⟩ := arg_phase_of_carries (p := forced C i) (meas := fun j c => y ◁ proj p j c)
    (h2.functor (tensorLeft y) fun f => (IsUnitaryFusion.dagger_whiskerLeft y f).symm)
    (fun j c => ⟨by rw [IsUnitaryFusion.dagger_whiskerLeft, hm.dagger_eq],
      by rw [← MonoidalCategory.whiskerLeft_comp, hm.comp_self]⟩)
    (whiskerLeft_isometry (pair_isometry p i) y) (whiskerLeft_isometry (pair_isometry p !i) y)
    (c := c) fun r hr => by
      refine (congrArg (_ ≫ ·) (TensorCat.Measurement.history_functor (tensorLeft y) (proj p) r
        (forced C i).next)).trans ?_
      exact ((tensorLeft y).map_comp _ _).symm.trans
        ((congrArg (y ◁ ·) (hc r hr)).trans (MonoidalLinear.whiskerLeft_smul _ _ _))
  obtain ⟨-, h4, h5⟩ := h3 t ψ hψ
  have hproj : teleportPairProj p = fun j c (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) =>
      φ ≫ y ◁ proj p j c := funext fun j => funext fun c => funext (teleportPairProj_eq p j c)
  rw [hproj, teleportState_eq, teleportState_eq]
  exact ⟨h4.trans_lt ENNReal.coe_lt_top, h5⟩

/-- The state of a single anyon is a unit state. -/
theorem isUnitState_single (a : C) [Simple a] : IsUnitState (λ_ a).inv := by
  rw [IsUnitState, stateNormSq, stateInner, daggerInner, IsUnitaryFusion.dagger_leftUnitor_inv,
    Iso.inv_hom_id, ← one_smul ℂ (𝟙 a), endScalar_smul_id (k := ℂ) (id_nonzero a)]
  rfl

/-- Without a measurement nothing is teleported, unless `a` has dimension one. -/
theorem not_teleports_halt (hp : p.dim ≠ 1) (i : Bool) : ¬ Teleports p ⟨fun _ => none⟩ i := by
  intro h
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨θ, h1⟩ := h
  have h2 := (h1 (𝟙_ C) a (λ_ a).inv (isUnitState_single a)).2 [] ⟨rfl, by
    simp [AdaptiveProtocol.probability]⟩
  rw [AdaptiveProtocol.finalState, teleportState_eq, teleportState_eq] at h2
  have h3 := congrArg (· ≫ 𝟙_ C ◁ dagger (pair p !i)) h2
  simp only [Linear.smul_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, pair_overlap,
    pair_isometry, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
    Linear.comp_smul, Category.comp_id] at h3
  have h4 := smul_left_injective ℂ (fun h0 => id_nonzero a (by
    rw [← Iso.inv_hom_id (λ_ a), h0, Limits.zero_comp])) h3
  have h5 := congrArg norm h4
  rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr p.dim_pos), inv_eq_one] at h5
  exact hp h5

/-- A protocol that never ends does not teleport. -/
theorem not_teleports_forever (i j : Bool) : ¬ Teleports p ⟨fun _ => some j⟩ i := by
  intro h
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  obtain ⟨θ, h1⟩ := h
  have h2 := (h1 (𝟙_ C) a (λ_ a).inv (isUnitState_single a)).1
  have hu : IsUnitState (teleportState p i (λ_ a).inv) := by
    cases i
    · exact isUnitState_teleportState_false p (isUnitState_single a)
    · exact isUnitState_teleportState_true p (isUnitState_single a)
  have hw (n : ℕ) (φ : a ⟶ 𝟙_ C ⊗ (a ⊗ (p.dual ⊗ a))) : AdaptiveProtocol.notHaltedWeight stateNormSq
      (teleportPairProj p) ⟨fun _ => some j⟩ n φ = stateNormSq φ := by
    induction n generalizing φ with
    | zero => simp [AdaptiveProtocol.notHaltedWeight, AdaptiveProtocol.applyHistory]
    | succ n ih =>
      rw [AdaptiveProtocol.notHaltedWeight_succ ((stateNormSq_eq_zero_iff _).2 rfl)]
      exact (Finset.sum_congr rfl fun c _ => ih _).trans (sum_stateNormSq_teleportPairProj p j φ)
  rw [AdaptiveProtocol.expectedSteps_eq_tsum] at h2
  simp only [AdaptiveProtocol.notHaltedProbability_eq stateNormSq_nonneg stateNormSq_eq_zero_iff
    stateNormSq_smul (fun m o z w => by cases m <;> exact Linear.smul_comp _ _ _ z w _)
    (re_stateInner_teleportPairProj p) _ _ hu, hw, show stateNormSq _ = 1 from hu] at h2
  rw [ENNReal.tsum_const_eq_top_of_ne_zero (by simp)] at h2
  exact lt_irrefl _ h2

section Fibonacci

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion Fib.isCStarFusion Fib.simple_tau

/-- Example. The state of a Fibonacci anyon is teleported by forced measurement in both directions,
and without a measurement in neither. -/
theorem fibonacci_teleports : ∃ p : UnitaryDual (Fib.obj complexDatum 1),
    ∀ i, Teleports p (forced _ i) i ∧ ¬ Teleports p ⟨fun _ => none⟩ i := by
  obtain ⟨p⟩ := nonempty_unitaryDual (Fib.obj complexDatum 1)
  exact ⟨p, fun i => ⟨forced_teleports p i, not_teleports_halt p p.dim_fibonacci_ne_one i⟩⟩

end Fibonacci

end Published.Anyon.TeleportsSanity
